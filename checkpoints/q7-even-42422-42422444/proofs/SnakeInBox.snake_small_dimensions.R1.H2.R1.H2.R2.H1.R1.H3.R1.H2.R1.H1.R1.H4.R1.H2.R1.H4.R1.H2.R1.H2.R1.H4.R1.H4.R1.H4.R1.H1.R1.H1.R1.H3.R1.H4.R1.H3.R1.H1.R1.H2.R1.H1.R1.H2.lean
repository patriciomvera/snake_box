import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36874 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 999900283084193824) (lf 90117)) (node (lf 2214846487) (lf 131950455947328) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297269) (lf 981879282807259180) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892579) (lf 882806691161735176) (lf 1892579) (lf 1892579))) (node (node (lf 10268844169) (lf 3473785) (lf 130853024677926) (lf 10268844169)) (node (lf 55528357404707) (lf 1117019160485757030) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543875) (lf 9150593965840568942644) (lf 15369543875) (lf 15369543875)) (node (lf 16040681643) (lf 7305676342096147333132) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879587985) (lf 85770967367708) (lf 107764890763326) (lf 11879587985)) (node (lf 1400875) (lf 9150485864056349065240) (lf 1400875) (lf 1400875)) (node (lf 114362766885004) (lf 125351037157434) (lf 114362766885004) (lf 114362766885004)) (node (lf 7986798679) (lf 93468420816916) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261025489527685140) (lf 1080962874132037643) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16174686383) (lf 8043681221830785957916) (lf 16174686383) (lf 16174686383)) (node (lf 12618104422856248672326) (lf 9150666034429723279432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227925) (lf 114359276273686) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3342673) (lf 1071984265401319456) (lf 1204359)) (node (lf 12819095703) (lf 1080973871060746312) (lf 12819095703) (lf 12819095703)) (node (lf 12685058205) (lf 9150666019036560490540) (lf 12685058205) (lf 12685058205)) (node (lf 125909249589412) (lf 1044943974328483848) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 9887652990688889487364) (lf 9060220939) (lf 8781541985277836836906) (lf 9887652990688889487364)) (node (lf 12148056197) (lf 774702702684110872) (lf 12148056197) (lf 12148056197)) (node (lf 56630687899719) (lf 900819985864589366) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194343) (lf 7453340366678639755276) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403111059) (lf 94561892663303) (lf 114362363281476) (lf 10403111059)) (node (lf 1351104630041640972) (lf 8855464059666025971736) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 1117019159478976570) (lf 14027448519) (lf 14027448519)) (node (lf 140754200477928) (lf 7674737328758622568468) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 828750302635278472) (lf 981884783385329718) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170899) (lf 8486511165991677591580) (lf 12148170899) (lf 12148170899)) (node (lf 122060489244826) (lf 8412724223781565628506) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178785) (lf 7305676349792728727578) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 7305766427282834440228) (lf 2483134469)) (node (lf 87046201075363972785569808) (lf 1008926169741606919) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12819284126) (lf 1035926877187293236) (lf 12819284126) (lf 12819284126)) (node (lf 131407143526567) (lf 81373255860236) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 83566776221707) (lf 114361021104176) (lf 1187979)) (node (lf 12282290339) (lf 8412526029114077249560) (lf 12282290339) (lf 12282290339)) (node (lf 1477224663142154308) (lf 1008906378532274230) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 141303419363505) (lf 15570403340) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339658901) (lf 1026915279751708679) (lf 122059347443786) (lf 99516339658901)) (node (lf 3288719399) (lf 7379508363183486566428) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078771728) (lf 1026940568519524416) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3162371) (lf 7305631311597431685142) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 9060401210) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916265447573) (lf 9150395803058917769260) (lf 103916265447573) (lf 103916265447573)) (node (lf 105784551419033653416149022) (lf 7453115184498247565320) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375405) (lf 7305793443383040573466) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3309935) (lf 127555698212902) (lf 73735)) (node (lf 2885984291) (lf 1080987064931844192) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 8855337974269622157364) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915977) (lf 7305631306099873546252) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 1026904284635267083) (lf 936857586492899398) (lf 2214731789)) (node (lf 15637733513) (lf 1026904284635545624) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249747592) (lf 109955995140154) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1666396739890462770) (lf 7305631310497920057364) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84022336846697872777953286) (lf 98965375156276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 85767678803996) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 1035937872303800392) (lf 5839151123) (lf 5839151123)) (node (lf 3227913) (lf 891813891356016662) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 136348770959418) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015777091751) (lf 1080958476085575724) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025113761) (lf 87970057289736) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408183) (lf 91270202834976) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 7453340377673756033056) (lf 155659)) (node (lf 4228112411) (lf 136348770959424) (lf 4228112411) (lf 4228112411)) (node (lf 12416622745) (lf 1080958476085805100) (lf 12416622745) (lf 12416622745)) (node (lf 1859747) (lf 999900281473581064) (lf 1859747) (lf 1859747))) (node (node (lf 1138699) (lf 3219847) (lf 1044931881982099498) (lf 1138699)) (node (lf 55528894275589) (lf 6641530511643681980440) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369576645) (lf 8855473082258443518004) (lf 15369576645) (lf 15369576645)) (node (lf 15973564586) (lf 828759097855049740) (lf 15973564586) (lf 15973564586))) (node (node (lf 1204243) (lf 981870490002604060) (lf 8191246185913173721150) (lf 1204243)) (node (lf 10994520702000933650442) (lf 1035911484024733720) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 1008926169741606970) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 96766955749396) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 1116991671687872523) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686353) (lf 8855337961075482624028) (lf 16174686353) (lf 16174686353)) (node (lf 6376087635) (lf 1080983764853276758) (lf 6376087635) (lf 6376087635)) (node (lf 3227927) (lf 130851950936086) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3424599) (lf 828755800930730020) (lf 1335435)) (node (lf 1318945) (lf 119852807929867) (lf 1318945) (lf 1318945)) (node (lf 35738356244535) (lf 819754093999734836) (lf 35738356244535) (lf 35738356244535)) (node (lf 56631493189671) (lf 122054918258696) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10537279629) (lf 126452897726475) (lf 999900284157935664) (lf 10537279629)) (node (lf 125905692565637) (lf 8043555118842196099096) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 1026920777310011446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911055) (lf 1044939576550342668) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 94567328645164) (lf 111063962566726) (lf 14161240211)) (node (lf 103915460059301) (lf 6641602571436743295004) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 1008916274136809536) (lf 14966972619) (lf 14966972619)) (node (lf 140754200363192) (lf 111060607123476) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 32437539397651) (lf 1026920779659116598) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482805) (lf 8855464061865049227292) (lf 1482805) (lf 1482805)) (node (lf 745501) (lf 8486529214475047567450) (lf 745501) (lf 745501)) (node (lf 3227941) (lf 7305703371390492999706) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 108862657576996) (lf 9463472261)) (node (lf 88521223381137) (lf 1035947770123173978) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356162593) (lf 98961818386484) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394278) (lf 7453160222693544607756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 900803493189844999) (lf 891817192172601406) (lf 1695889)) (node (lf 15503646887) (lf 819738698957897752) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 8265123229802647207990) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789224625) (lf 1071984264059142156) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516339626117) (lf 1080958476085460999) (lf 130855843250256) (lf 99516339626117)) (node (lf 4228243499) (lf 8412526031313100505116) (lf 4228243499) (lf 4228243499)) (node (lf 15101206729) (lf 1026943867054456896) (lf 15101206729) (lf 15101206729)) (node (lf 3227907) (lf 90170020102166) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 123151745236999) (lf 1286173) (lf 1286173)) (node (lf 846777897163571348) (lf 8043600165833586163756) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1008928926708908190) (lf 5903633718300100444168) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506477) (lf 1044943975536443418) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122439) (lf 3457393) (lf 7305793449980110340134) (lf 1122439)) (node (lf 6644097059) (lf 1117015860944044043) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 1026919677798563892) (lf 14161600707) (lf 14161600707)) (node (lf 132506789388489) (lf 828752500785184780) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473609) (lf 1080947480969019403) (lf 1071965575314260038) (lf 3288473609)) (node (lf 15637880997) (lf 900803493190172696) (lf 15637880997) (lf 15637880997)) (node (lf 12175256455500754599946) (lf 125351036977210) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859795) (lf 8781370836397368541204) (lf 1859795) (lf 1859795))) (node (node (lf 100615582834835) (lf 98961818288139) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416622125) (lf 1035913683047759900) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 8412697192288196706376) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 127555698081814) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 5771886603) (lf 103914386186381) (lf 103914386186381)) (node (lf 135802102669479) (lf 981879282807078956) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709957996704) (lf 1044925282630533128) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391803) (lf 93469226123296) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3408201) (lf 108862389141536) (lf 548899)) (node (lf 6375858207) (lf 981894678989979720) (lf 6375858207) (lf 6375858207)) (node (lf 1116994424628740248) (lf 8486484153190006341676) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 195719848542244) (lf 7305766411889671651336) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 614411) (lf 3408255) (lf 999900283755282474) (lf 614411)) (node (lf 11611185315) (lf 7379400274593406222360) (lf 11611185315) (lf 11611185315)) (node (lf 1613957) (lf 900819985864540214) (lf 1613957) (lf 1613957)) (node (lf 7584211047) (lf 8191147079233580695564) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 1035913683047514123) (lf 114361960628286) (lf 1812127763)) (node (lf 783720904639398026) (lf 8412697165899917639704) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1026943867054456890) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 7305766418486741418004) (lf 25233924214) (lf 25233924214))) (node (node (lf 88520954912905) (lf 100064618348598) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 1035913683047989276) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905947) (lf 1080987063388209238) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490073) (lf 7305631313796454940698) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597603) (lf 3490139) (lf 828759099465662500) (lf 1597603)) (node (lf 53328528777241) (lf 125353654517846) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592311) (lf 8855256909476329340980) (lf 4362592311) (lf 4362592311)) (node (lf 13208400242012121219110) (lf 5534689831825006821388) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11610988677) (lf 702645114081869848) (lf 1044939578966261808) (lf 11610988677)) (node (lf 56628540137507) (lf 9150359763266782461976) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035937878814244998) (lf 900819986804178998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856716849) (lf 8191246158425383026700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004465171) (lf 94567060389932) (lf 114362497499206) (lf 29139004465171)) (node (lf 103915728511117) (lf 7379472334386467536924) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1117002666804314176) (lf 16040845519) (lf 16040845519)) (node (lf 210014640652382) (lf 15570468884) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85231410240267290920763402) (lf 1080963973643681803) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 169328347856916) (lf 6715425585324827770924) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034775) (lf 9150666044325327929434) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 855785094605422618) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 7305676356389798494246) (lf 10000375941)) (node (lf 725166411895472272) (lf 1117012563415990362) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 175926222913568) (lf 1035926877187342388) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 7010456379322219577356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 83571944112152) (lf 999903583229689918) (lf 1302663)) (node (lf 12416508069) (lf 8264961083723387158552) (lf 12416508069) (lf 12416508069)) (node (lf 128107132035269) (lf 9150566945342316298294) (lf 128107132035269) (lf 128107132035269)) (node (lf 1085498367650955440) (lf 82473304375316) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6641530511650192507012) (lf 1116987273641295883) (lf 1071984269562069086) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 819740898383806492) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 1080989262411497536) (lf 15101206673) (lf 15101206673)) (node (lf 3318163) (lf 91269531746326) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 125351036928011) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499191) (lf 9150404810258172526636) (lf 1499191) (lf 1499191)) (node (lf 122610177917086) (lf 82472499068936) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244337) (lf 15570518042) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3391859) (lf 7674737338654227218470) (lf 1122313)) (node (lf 15235063971) (lf 1080989262411497479) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 8265123228703135580212) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 1044925282898968588) (lf 15638241481) (lf 15638241481))) (node (node (lf 5436219409) (lf 810733703893778460) (lf 127557308973136) (lf 5436219409)) (node (lf 15637815433) (lf 1026904284635594776) (lf 15637815433) (lf 15637815433)) (node (lf 1663171) (lf 109956934729786) (lf 1663171) (lf 1663171)) (node (lf 2023543) (lf 6494001592850987663380) (lf 2023543) (lf 2023543))) (node (node (lf 819738705199775878) (lf 1008905279020367879) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 62126769446957) (lf 85767678853148) (lf 62126769446957) (lf 62126769446957)) (node (lf 1720516) (lf 8412724213885960978504) (lf 1720516) (lf 1720516)) (node (lf 3162383) (lf 1044939577221431318) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 123154362794048) (lf 103914386137229) (lf 103914386137229)) (node (lf 7010591510958326464662) (lf 1080958476085624876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 7674593206973476683784) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 96767761055776) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1044949473497317408) (lf 1204357)) (node (lf 14966595743) (lf 1026930675532202056) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371814563866) (lf 9150593961442522431532) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 125909316706469) (lf 1044939576281907208) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1663115) (lf 3539327) (lf 7674701312056231444522) (lf 1663115)) (node (lf 125905692565667) (lf 8412417942723020161048) (lf 125905692565667) (lf 125905692565667)) (node (lf 47833655337027) (lf 1026920777309962294) (lf 47833655337027) (lf 47833655337027)) (node (lf 7584210991) (lf 12349177868) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 1116978477548142603) (lf 1044957172092092478) (lf 10134659219)) (node (lf 24741897609229) (lf 8412724187497681911832) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1035953265466703930) (lf 6375989319) (lf 6375989319)) (node (lf 141303956300009) (lf 7453367392674450538516) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6789122479188201341064) (lf 900819990092513334) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 8486484144393913319452) (lf 3959840803) (lf 3959840803)) (node (lf 122610245066907) (lf 1117018059967332438) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 7305658335394219212826) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3293533) (lf 1044931881579446308) (lf 1409359877)) (node (lf 53330676293649) (lf 131950455947350) (lf 53330676293649) (lf 53330676293649)) (node (lf 4228309039) (lf 98961818337332) (lf 4228309039) (lf 4228309039)) (node (lf 131407277777095) (lf 7010429357724455305228) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 253963) (lf 810731505138958360) (lf 7674737344151785357360) (lf 253963)) (node (lf 10847144912192639614982) (lf 7379508360984463310872) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 8486403093894271664182) (lf 44535120453701) (lf 44535120453701)) (node (lf 141303419363561) (lf 8191264172823892541452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876947) (lf 981879286095626284) (lf 130855172161606) (lf 10268876947)) (node (lf 846773498580123788) (lf 9150359765465805717532) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 62128917192777) (lf 126450683002944) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018097) (lf 7305604289999667413014) (lf 17249018097) (lf 17249018097))) (node (node (lf 120407194837147) (lf 9328656442) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740181) (lf 8043591158634331406380) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087639) (lf 9150621013826612281444) (lf 6376087639) (lf 6376087639)) (node (lf 3195179) (lf 999900282681540634) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3408231) (lf 891813892429758502) (lf 13221666949)) (node (lf 1008894837821472912) (lf 1026943867054456843) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5033746499) (lf 8043681235024925491252) (lf 5033746499) (lf 5033746499)) (node (lf 15638257893) (lf 8191048000041778364428) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695903) (lf 1008889888475185176) (lf 13154844740) (lf 1695903)) (node (lf 11879637129) (lf 900803493190123544) (lf 11879637129) (lf 11879637129)) (node (lf 1044949476249747652) (lf 9150611981338590085174) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 974899) (lf 7010456383720266088468) (lf 974899) (lf 974899))) (node (node (lf 30238650343447) (lf 98959939239947) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 8855256896282189807644) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906933904) (lf 1117024657037197376) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3547567) (lf 7305703369191469744150) (lf 3547567) (lf 3547567))) (node (node (lf 2214830093) (lf 131948912001035) (lf 2214830093) (lf 2214830093)) (node (lf 11437512784544503578662) (lf 981879282807029804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332689952801) (lf 6125039683181291503624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 90170691190816) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 111061815083046) (lf 9740205138888510980100)) (node (lf 12013887651) (lf 1117018060974129252) (lf 12013887651) (lf 12013887651)) (node (lf 13490495683) (lf 9150566944242804670516) (lf 13490495683) (lf 13490495683)) (node (lf 16712016073) (lf 8191102043237306908684) (lf 16712016073) (lf 16712016073))) (node (node (lf 14026940557) (lf 85765799510023) (lf 127558248497246) (lf 14026940557)) (node (lf 1044931881714614408) (lf 8043681219631762702360) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027415693) (lf 1035937872303685690) (lf 14027415693) (lf 14027415693)) (node (lf 8121147447) (lf 91269397528596) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 1026919677798285323) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124826914795126800) (lf 1035913683047809052) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1605780) (lf 8486529204579442917448) (lf 1605780) (lf 1605780)) (node (lf 3293455) (lf 7674737329858134196246) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 125353654517824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076653869361651826838) (lf 8412616112101741101100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 93467615510536) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 891813892027105312) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 127555698163744) (lf 155653)) (node (lf 4228128799) (lf 131948912050187) (lf 4228128799) (lf 4228128799)) (node (lf 12416639129) (lf 1008900880974135340) (lf 12416639129) (lf 12416639129)) (node (lf 15504007363) (lf 891813890416492552) (lf 15504007363) (lf 15504007363))) (node (node (lf 13490069641) (lf 3506553) (lf 1044957170481479718) (lf 13490069641)) (node (lf 55528894275619) (lf 1117019159478976523) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646789) (lf 8486529193584326639668) (lf 1646789) (lf 1646789)) (node (lf 15235375275) (lf 7453250294686092181516) (lf 15235375275) (lf 15235375275))) (node (node (lf 14027071633) (lf 85767678558219) (lf 1044942878440718398) (lf 14027071633)) (node (lf 32438747504683) (lf 981868287690981400) (lf 32438747504683) (lf 32438747504683)) (node (lf 13960298636) (lf 126450683002938) (lf 13960298636) (lf 13960298636)) (node (lf 7986798647) (lf 7231916391796985692180) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261025489527685128) (lf 1080962875944468532) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11879686289) (lf 8265042150715703230492) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672278) (lf 1008926169741606998) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277077) (lf 1044949472826228758) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3162451) (lf 7305658340891777351716) (lf 1335431)) (node (lf 14966579351) (lf 1117002667811340360) (lf 14966579351) (lf 14966579351)) (node (lf 12684992669) (lf 819754092120686644) (lf 12684992669) (lf 12684992669)) (node (lf 127558718357668) (lf 111059801817096) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 9887652997286160605194) (lf 109960223064075) (lf 891813893100847152) (lf 9887652997286160605194)) (node (lf 15369412773) (lf 774702703086764056) (lf 15369412773) (lf 15369412773)) (node (lf 56630687883331) (lf 100061330014262) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175194319) (lf 7674701295563557027852) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 94561892663307) (lf 1044949475913236548) (lf 12013723795)) (node (lf 1351106279510409228) (lf 9150611964845915668504) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966989007) (lf 1117024657037197370) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315186360) (lf 108861583835156) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 828750302635262088) (lf 1008906378532012039) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12282388643) (lf 8855446047466539712540) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 8486511200076538052698) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244321) (lf 7453250302382673575962) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 104464611000356) (lf 2483200005)) (node (lf 88521357631641) (lf 1008926169741606923) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819218590) (lf 1080962874132086836) (lf 12819218590) (lf 12819218590)) (node (lf 135805726941383) (lf 8781316788803793485836) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 83572212318232) (lf 122057602613296) (lf 1187975)) (node (lf 15503515811) (lf 8486313005409049673752) (lf 15503515811) (lf 15503515811)) (node (lf 1477220814650114056) (lf 1035927976699150390) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507191877809) (lf 130851279847436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537345173) (lf 1026915279751708683) (lf 15570911306) (lf 10537345173)) (node (lf 4228259887) (lf 810733700605444124) (lf 4228259887) (lf 4228259887)) (node (lf 14027448521) (lf 1035947767908483136) (lf 14027448521) (lf 14027448521)) (node (lf 3187075) (lf 87970996813846) (lf 3187075) (lf 3187075))) (node (node (lf 981871590655615114) (lf 5771837451) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 101716973625493) (lf 819749694074175532) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195727) (lf 76974940848136) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 7453376403172240179226) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3375473) (lf 104464745218086) (lf 188423)) (node (lf 3422855203) (lf 1080987063388209163) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 9150485879449511854132) (lf 14161584323) (lf 14161584323)) (node (lf 16712016103) (lf 7453205258689818394636) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473613) (lf 1035911486239457304) (lf 13289062470) (lf 3288473613)) (node (lf 12416589989) (lf 1035911484024504344) (lf 12416589989) (lf 12416589989)) (node (lf 1044949476249731208) (lf 5771886650) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023651) (lf 7453205263087864905748) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 900818890580885556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 981870486714007580) (lf 16040452263) (lf 16040452263)) (node (lf 12470404365078690807826) (lf 1080973869248593992) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3260681) (lf 936849887629803542) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638235) (lf 109960223064128) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015777091735) (lf 1116987273641410604) (lf 105015777091735) (lf 105015777091735)) (node (lf 141302345490593) (lf 8191075019440519381000) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424567) (lf 8191102054232423186464) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 104464342564896) (lf 286731)) (node (lf 6375596059) (lf 109956934729735) (lf 6375596059) (lf 6375596059)) (node (lf 16711622837) (lf 1116987273641639980) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 127555697967112) (lf 1876069) (lf 1876069))) (node (node (lf 106507) (lf 3416479) (lf 891813892698193962) (lf 106507)) (node (lf 10773132750418740527108) (lf 6715317487938654404632) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 9150620987438333214772) (lf 13490495621) (lf 13490495621)) (node (lf 15168258218) (lf 7010555458514021908492) (lf 15168258218) (lf 15168258218))) (node (node (lf 1543675923) (lf 1008892087498440732) (lf 1044943977952362558) (lf 1543675923)) (node (lf 11745468587) (lf 1080947480969527320) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 1026940568519524410) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 8781442893991406600212) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 1116991672963498036) (lf 101715094462613) (lf 101715094462613)) (node (lf 1080961229026328720) (lf 9150485866255372320796) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6376087579) (lf 1117012562409111638) (lf 6376087579) (lf 6376087579)) (node (lf 3277079) (lf 1044957169407737878) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3490135) (lf 7010528450110397169700) (lf 1597579)) (node (lf 35736342749209) (lf 123154362794070) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 8043600170231632674868) (lf 4362592315) (lf 4362592315)) (node (lf 61029808136231) (lf 15570370568) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11611021453) (lf 131950455947275) (lf 127555698294832) (lf 11611021453)) (node (lf 8412526040113556504708) (lf 8412490000317058220056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 1035927976698970166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 107761535320076) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 900814488306286599) (lf 8191264204709729747014) (lf 7748434236364146507923)) (node (lf 95119232770189) (lf 6715389547731715719196) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1026930672914726976) (lf 16040714443) (lf 16040714443)) (node (lf 2105533) (lf 8781559987581718446100) (lf 2105533) (lf 2105533))) (node (node (lf 50031738724379) (lf 1026920777309929483) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 9150611967044938924060) (lf 29140480991253) (lf 29140480991253)) (node (lf 794653) (lf 8855464095949909688410) (lf 794653) (lf 794653)) (node (lf 3309861) (lf 96767358402586) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 114360215797796) (lf 10000343173)) (node (lf 123705863938201) (lf 1035947767908483083) (lf 123705863938201) (lf 123705863938201)) (node (lf 175926223028272) (lf 981883680853590068) (lf 175926223028272) (lf 175926223028272)) (node (lf 8781695141208057757862) (lf 82472767504396) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302667) (lf 900803497418096664) (lf 909831590682116158) (lf 1302667)) (node (lf 127005875298467) (lf 819738699360550936) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147973) (lf 8412697182392592056374) (lf 128106595147973) (lf 128106595147973)) (node (lf 141303419117745) (lf 6124994653782087483412) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10537312389) (lf 1080958476085461003) (lf 15571075166) (lf 10537312389)) (node (lf 7449468971) (lf 8855247889082935050268) (lf 7449468971) (lf 7449468971)) (node (lf 16174948553) (lf 1035951066443415616) (lf 16174948553) (lf 16174948553)) (node (lf 3252619) (lf 1044925283570057238) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236565) (lf 123154362794042) (lf 18143888236565) (lf 18143888236565)) (node (lf 828761849185206420) (lf 8264961094718503436332) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123160269373598) (lf 6124994647185017716744) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522861) (lf 114359544709146) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3482023) (lf 7674728331454972461094) (lf 1237127)) (node (lf 11208532131) (lf 1035953267681312868) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1035926877187522612) (lf 15235342531) (lf 15235342531)) (node (lf 16175145189) (lf 7010501415318493364236) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435957257) (lf 1116976278524854279) (lf 13557497930) (lf 5435957257)) (node (lf 15637717129) (lf 83568655597592) (lf 15637717129) (lf 15637717129)) (node (lf 14698537163) (lf 126450682822714) (lf 14698537163) (lf 14698537163)) (node (lf 1859763) (lf 7010501419716539875348) (lf 1859763) (lf 1859763))) (node (node (lf 100615985504407) (lf 981883683873701940) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688749) (lf 1080949679992553500) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 8486484168583169130568) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 7305766419586253045782) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 9328836672) (lf 88521223348365) (lf 88521223348365)) (node (lf 135802102669463) (lf 1008900880973955116) (lf 135802102669463) (lf 135802102669463)) (node (lf 140752589668512) (lf 828753600028393480) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440955) (lf 8191120068630932701216) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 8191246169420499304480) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 1008916274136809479) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 8855419034664868462636) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 7674701293364533772296) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 3441023) (lf 127555698245674) (lf 1155211)) (node (lf 12148056227) (lf 702645110525100056) (lf 12148056227) (lf 12148056227)) (node (lf 15369543813) (lf 100061329965110) (lf 15369543813) (lf 15369543813)) (node (lf 62129856897103) (lf 1044931879968833548) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3422740499) (lf 1035913685531148316) (lf 8191291221909447508030) (lf 3422740499)) (node (lf 1417261) (lf 8486484142194890063896) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1035951066443415610) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 7453340371076686266388) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715631349909) (lf 100059853537291) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 1116978477548617756) (lf 3557187619) (lf 3557187619)) (node (lf 52232909840411) (lf 1117015860944044118) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7453205266386399789082) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7010555471708161441828) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 126452897726550) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 9150404814656219037748) (lf 4362592303) (lf 4362592303)) (node (lf 13208400238163494748198) (lf 5903624713299868942348) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11611119757) (lf 774702701744422923) (lf 7305793455477668479024) (lf 11611119757)) (node (lf 56628540203047) (lf 6715425574329711493144) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177416278150) (lf 8043681236124437119030) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317723713616) (lf 1044943974596919308) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 29139004497941) (lf 94563771711499) (lf 1044949476047454278) (lf 29139004497941)) (node (lf 103915460010125) (lf 8043555121041219354652) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 119852807929920) (lf 1712209) (lf 1712209)) (node (lf 210014640652350) (lf 6272586621870053474326) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85232590831888008332066826) (lf 1116992772206690358) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1387137825643986964) (lf 810742494819418156) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510338139) (lf 8855464099248444571744) (lf 6510338139) (lf 6510338139)) (node (lf 3260711) (lf 891813891624452122) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 1044928583178731558) (lf 11074117765)) (node (lf 8264866511433774596240) (lf 1117012562409111563) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4765294659) (lf 1080962874132135988) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404901) (lf 7305604284502109274124) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1433735) (lf 981868290710913048) (lf 127556101013566) (lf 1433735)) (node (lf 11208532105) (lf 8486322012608304431128) (lf 11208532105) (lf 11208532105)) (node (lf 114912455598217) (lf 8486511180285328752694) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153054011731607728) (lf 1044917586854330388) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1237015) (lf 819754097288069172) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 7379517370382741323804) (lf 11879702699) (lf 11879702699)) (node (lf 16174948497) (lf 1117018059967332416) (lf 16174948497) (lf 16174948497)) (node (lf 3449251) (lf 8191102048734865047574) (lf 3449251) (lf 3449251))) (node (node (lf 1946378261) (lf 125353654517818) (lf 1946378261) (lf 1946378261)) (node (lf 30239992635415) (lf 94562295431212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 1044917586049024008) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 8781650062872800903194) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40133852209157) (lf 3424627) (lf 108862791794726) (lf 40133852209157)) (node (lf 11476983971) (lf 1080989263955099748) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 8412697181293080428596) (lf 55530236715075) (lf 55530236715075)) (node (lf 136905372803273) (lf 6272640659568023879692) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731940489) (lf 810733698323546123) (lf 14899675230) (lf 9731940489)) (node (lf 15637880969) (lf 1035911484024553496) (lf 15637880969) (lf 15637880969)) (node (lf 1794251) (lf 981894675969933370) (lf 1794251) (lf 1794251)) (node (lf 991351) (lf 7231871355800711905300) (lf 991351) (lf 991351))) (node (node (lf 819742003801809030) (lf 1008905281637974068) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 62125695672337) (lf 981870486714056732) (lf 62125695672337) (lf 62125695672337)) (node (lf 1720468) (lf 8486511190180933402696) (lf 1720468) (lf 1720468)) (node (lf 3211535) (lf 7305793441184017317910) (lf 3211535) (lf 3211535))) (node (node (lf 720662262378037388) (lf 123151745286155) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9076653869361651925158) (lf 1116987273641459756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 91268592222216) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 1044931881311010848) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 122056528871456) (lf 1335429)) (node (lf 10671579287) (lf 1035937874518523976) (lf 10671579287) (lf 10671579287)) (node (lf 1414162721943142426) (lf 8855464070661142249516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474179749) (lf 107761266884616) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 83571943604235) (lf 8191210146121038413866) (lf 1155085)) (node (lf 12148121765) (lf 8486204919017992585240) (lf 12148121765) (lf 12148121765)) (node (lf 56629748359235) (lf 1035927976698921014) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449927759) (lf 999900281742016524) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 1116978478823964700) (lf 1071984267414585406) (lf 10403094675)) (node (lf 26941055082509) (lf 8486511163792654336024) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1080989262411497530) (lf 7449731143) (lf 7449731143)) (node (lf 141303956299961) (lf 107762072190996) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 720660063086346376) (lf 900819985864507403) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959840787) (lf 8855419025868775440412) (lf 3959840787) (lf 3959840787)) (node (lf 122610245001371) (lf 1080990361923141718) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 91269800181786) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 891813892295540772) (lf 2483101701)) (node (lf 87045020344130017658339344) (lf 131948912230411) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96111964126363120197550110) (lf 981883680853540916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777063) (lf 7231790286609372577804) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385035) (lf 819738704125280280) (lf 108863462883376) (lf 385035)) (node (lf 10847144912193109417990) (lf 810731501582188568) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 8855337975369133785142) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192074449) (lf 114358605185036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516339626131) (lf 1008900880973791239) (lf 1044957172628963398) (lf 99516339626131)) (node (lf 846771849111306380) (lf 6715425576528734748700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843385361) (lf 131948912230464) (lf 62127843385361) (lf 62127843385361)) (node (lf 17249018081) (lf 84672461881366) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407060603027) (lf 109955995090951) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995733) (lf 8264952087519248678956) (lf 103915996995733) (lf 103915996995733)) (node (lf 6376087631) (lf 9150666049822886068324) (lf 6376087631) (lf 6376087631)) (node (lf 3244331) (lf 7453340374375221149722) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3424615) (lf 936849888703545382) (lf 13221798021)) (node (lf 1008894837687255184) (lf 1026943869671735392) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5570617411) (lf 8265042163909842763828) (lf 5570617411) (lf 5570617411)) (node (lf 136905372803303) (lf 8781343810401557757964) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695919) (lf 1008889885857349643) (lf 127556503666756) (lf 1695919)) (node (lf 15637815463) (lf 83568655548440) (lf 15637815463) (lf 15637815463)) (node (lf 936859236700815496) (lf 8855473083357955145782) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 811091) (lf 7305604288900155785236) (lf 811091) (lf 811091))) (node (node (lf 47830836387863) (lf 98965375107124) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 9150404801462079504412) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 981894675970048072) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 96767089967126) (lf 3383707) (lf 3383707))) (node (node (lf 1946329101) (lf 131950724382778) (lf 1946329101) (lf 1946329101)) (node (lf 11437512784544503578646) (lf 1008900880973905964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223393) (lf 828750301493461000) (lf 6510223393) (lf 6510223393)) (node (lf 3473717) (lf 1044925284241145888) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9731907717) (lf 3408249) (lf 114360350015526) (lf 9731907717)) (node (lf 15235113123) (lf 1117018059967332363) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 8412724202890844700724) (lf 125907571876035) (lf 125907571876035)) (node (lf 9150666052579048063176) (lf 1044926382410612748) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10805715081) (lf 85765799510027) (lf 130857454469230) (lf 10805715081)) (node (lf 1044936279761125512) (lf 8412616101106624823320) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13624713357) (lf 1080973869248479290) (lf 13624713357) (lf 13624713357)) (node (lf 974951) (lf 8191102047635353419796) (lf 974951) (lf 974951))) (node (node (lf 13745439023113) (lf 1035926879402246196) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124835161333678096) (lf 1080949679992602652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641470487) (lf 8855464086054305038408) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326223) (lf 108861718052886) (lf 3326223) (lf 3326223))) (node (node (lf 846764701413179532) (lf 126450682822663) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9076653868811560468630) (lf 8486403088396713525292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876195) (lf 96766150443016) (lf 1876195) (lf 1876195)) (node (lf 3440961) (lf 909828290536620064) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 1071957877122252832) (lf 286725)) (node (lf 6375612447) (lf 136348502523968) (lf 6375612447) (lf 6375612447)) (node (lf 16711622839) (lf 1026915279752052780) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 936849886690279432) (lf 15504007331) (lf 15504007331))) (node (node (lf 13490135177) (lf 3539321) (lf 828759099868315690) (lf 13490135177)) (node (lf 55528894341157) (lf 1117024658043895920) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 8855464075059188760628) (lf 15369576645) (lf 15369576645)) (node (lf 15973761226) (lf 8191120057635816423436) (lf 15973761226) (lf 15973761226))) (node (node (lf 14027202705) (lf 981870486713761799) (lf 7674737351848366751806) (lf 14027202705)) (node (lf 90067113590792198824411146) (lf 1008889885857857560) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13557596300) (lf 131948912230458) (lf 13557596300) (lf 13557596300)) (node (lf 7986667575) (lf 7305703368091958116372) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261025489527668744) (lf 1116991671687872519) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16174686381) (lf 8412616103305648078876) (lf 16174686381) (lf 16174686381)) (node (lf 12618104419007622332438) (lf 1026940568519524438) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 122055857782806) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3227987) (lf 91270471270436) (lf 1597575)) (node (lf 14966841503) (lf 1117002668079775816) (lf 14966841503) (lf 14966841503)) (node (lf 103915929829532) (lf 819754092523339828) (lf 103915929829532) (lf 103915929829532)) (node (lf 1892455) (lf 114358336749576) (lf 1892455) (lf 1892455))) (node (node (lf 9731940485) (lf 9060401163) (lf 909828291610361904) (lf 9731940485)) (node (lf 15369281669) (lf 7379472332187444281368) (lf 15369281669) (lf 15369281669)) (node (lf 56630687948871) (lf 981884780365217846) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194287) (lf 104463000387596) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 94567328596012) (lf 122058944790596) (lf 14161207443)) (node (lf 103915728511147) (lf 9150620972045170425880) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 109956934729792) (lf 16040730831) (lf 16040730831)) (node (lf 140754200477880) (lf 1044943975133790228) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269787) (lf 1008906381149601846) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 9150593952646429409308) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 8855446081551400173658) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 93468823470106) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 1044939578160955428) (lf 4630683653)) (node (lf 123705863954589) (lf 1008926172627337306) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015575691422) (lf 1116991671687921716) (lf 105015575691422) (lf 105015575691422)) (node (lf 135805726941351) (lf 7010438364923710062604) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 83571943931928) (lf 15570698288) (lf 1302673)) (node (lf 12282355879) (lf 8855247886883911794712) (lf 12282355879) (lf 12282355879)) (node (lf 1477224663142154248) (lf 1080963973643943990) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 141303419314385) (lf 1044957168736649228) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268876933) (lf 1026915282369413164) (lf 122059750096976) (lf 10268876933)) (node (lf 7449485359) (lf 8043591149838238384156) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 1080983764853276736) (lf 15101206735) (lf 15101206735)) (node (lf 3195139) (lf 1044923084546768918) (lf 3195139) (lf 3195139))) (node (node (lf 981870491076804746) (lf 119852807700491) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 103915996881045) (lf 819749694476828716) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025195679) (lf 81372987424776) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 7674737332057157451802) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3408241) (lf 8191210143922015158310) (lf 319495)) (node (lf 2886000675) (lf 1117015860944044039) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 981883680853770292) (lf 15235326147) (lf 15235326147)) (node (lf 15638257865) (lf 87970325725196) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435957261) (lf 1035911484024225803) (lf 999907981276201030) (lf 5435957261)) (node (lf 11879620745) (lf 1080947480969297944) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 119852807749690) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 87970862596116) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 900818890849321012) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040583343) (lf 1008892084880883740) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 1117002666804428872) (lf 1794259) (lf 1794259)) (node (lf 3293449) (lf 12349259798) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 109955995140107) (lf 86322065875085) (lf 86322065875085)) (node (lf 135802505339063) (lf 900814488306450476) (lf 135802505339063) (lf 135802505339063)) (node (lf 141302345375905) (lf 1044923083607244808) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522871) (lf 1044926383752790048) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 1044939577892519968) (lf 286739)) (node (lf 4228112407) (lf 109960223178824) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280857) (lf 8265123224305089069100) (lf 136901614280857) (lf 136901614280857)) (node (lf 55531981545509) (lf 1071957875511640072) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 221195) (lf 3359103) (lf 909828291207708714) (lf 221195)) (node (lf 10773348923200854310916) (lf 702645108646051864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571875973) (lf 9150666023434607001652) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857051963562) (lf 7305703363693911605260) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1812111379) (lf 1008892087766876188) (lf 111063425695806) (lf 1812111379)) (node (lf 11611234467) (lf 1116976278525362200) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 1080983764853276730) (lf 5436465223) (lf 5436465223)) (node (lf 136356019617974) (lf 855785094202769428) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 88520954929289) (lf 100064618299446) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 981870486714236956) (lf 1466419) (lf 1466419)) (node (lf 6107586587) (lf 1026943867054456918) (lf 6107586587) (lf 6107586587)) (node (lf 3293463) (lf 6125039693076896153626) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3391835) (lf 7305676355290286866468) (lf 1335443)) (node (lf 53330676293663) (lf 123151745466379) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356211759) (lf 8264961099116549947444) (lf 35738356211759) (lf 35738356211759)) (node (lf 65427854647335) (lf 130851011411976) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95118293049477) (lf 136348502523915) (lf 7453340386469849055280) (lf 95118293049477)) (node (lf 1368103) (lf 8486276976612030644248) (lf 1368103) (lf 1368103)) (node (lf 927851487757353094) (lf 1080963973643763766) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1080995317645164718) (lf 7453376395475658784780) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220629) (lf 900814492534374444) (lf 1044946177512521798) (lf 1220629)) (node (lf 103915460059277) (lf 774704901707366428) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972615) (lf 1035937872303685696) (lf 14966972615) (lf 14966972615)) (node (lf 2097340) (lf 114359142055956) (lf 2097340) (lf 2097340))) (node (node (lf 50031738740763) (lf 1035927976698888203) (lf 50031738740763) (lf 50031738740763)) (node (lf 1387137825643986964) (lf 9150620974244193681436) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 191321466421276) (lf 9150612001129799385178) (lf 191321466421276) (lf 191321466421276)) (node (lf 3162407) (lf 8191147086930162090010) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 122056797306916) (lf 11074084997)) (node (lf 123705863938193) (lf 1035947770391609434) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926223028256) (lf 1008905279020466228) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076843046387410583718) (lf 8781325796003048243212) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433739) (lf 900803493189845003) (lf 936853188446388286) (lf 1433739)) (node (lf 127005875364007) (lf 7379517368183718068248) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 8486484158687564480566) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153054011731804368) (lf 7305586274501646270484) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12147990677) (lf 1116987273641295879) (lf 130856782774366) (lf 12147990677)) (node (lf 4228243495) (lf 9150395794262824747036) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 1117015860944044096) (lf 14027399313) (lf 14027399313)) (node (lf 3260675) (lf 828753600967917590) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236557) (lf 123151745237003) (lf 18143888236557) (lf 18143888236557)) (node (lf 846776247694688404) (lf 8412535047308448284716) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1008928926708908190) (lf 828744803935240200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 8191291202118238208026) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3539313) (lf 107763280150566) (lf 1368199)) (node (lf 11476967587) (lf 1035953265466703883) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1080962874132316212) (lf 15235375299) (lf 15235375299)) (node (lf 136904835899593) (lf 7305649320498383061004) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288604689) (lf 1116976279532273688) (lf 13960151120) (lf 3288604689)) (node (lf 12416589961) (lf 981868287690801176) (lf 12416589961) (lf 12416589961)) (node (lf 1695947) (lf 131948912050234) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 7305649324896429572116) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 981883680853491723) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 1116978477548388380) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 8855419050058031251528) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 104463671476246) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 119855827861568) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015642742935) (lf 1026915279751872556) (lf 105015642742935) (lf 105015642742935)) (node (lf 1153045214564843680) (lf 7231871349203642138632) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473723) (lf 828759099197227040) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1044943975939096608) (lf 1106053)) (node (lf 10805829783) (lf 1008916276754251848) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371814629418) (lf 9150566939844758159404) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603336999258325028) (lf 104462731952136) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 3473791) (lf 7305766430581369323562) (lf 1269899)) (node (lf 15369281699) (lf 8043483061248158040088) (lf 15369281699) (lf 15369281699)) (node (lf 15369543813) (lf 981884780365168694) (lf 15369543813) (lf 15369543813)) (node (lf 62129856897071) (lf 891813890684928012) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570224147) (lf 1116978477548142599) (lf 122058542137406) (lf 5570224147)) (node (lf 26941055131685) (lf 8855419023669752184856) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1080987063388209210) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 104463537258516) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715094446217) (lf 100064886784054) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187603) (lf 8265123215508996046876) (lf 3557187603) (lf 3557187603)) (node (lf 12765570287405265141786) (lf 1035953265466703958) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244315) (lf 7305649328194964455450) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3178845) (lf 7305703376888051138596) (lf 1089541)) (node (lf 35736342700049) (lf 126450683002891) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362592287) (lf 98960341942324) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777123) (lf 6124985642184786214924) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 6346382602072256233604) (lf 774702708119928856) (lf 107763951239216) (lf 6346382602072256233604)) (node (lf 10846928735012479320070) (lf 810731499703140376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 8265042165009354391606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317723713584) (lf 8781541968785162420236) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 29138736029701) (lf 981879282806915079) (lf 122059079008326) (lf 29138736029701)) (node (lf 846773498580123812) (lf 8264916049926136627228) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 62127843434569) (lf 123151745466432) (lf 62127843434569) (lf 62127843434569)) (node (lf 210014640521278) (lf 828747003898052630) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85232590957989897410068490) (lf 9060220986) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 169328347742228) (lf 810742495222071340) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338135) (lf 9150612004428334268512) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 909828290133966874) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 7305703377987562766374) (lf 13221601413)) (node (lf 1008894837821505688) (lf 1117012563684425818) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5033730115) (lf 1116991671687970868) (lf 5033730115) (lf 5033730115)) (node (lf 136904835916005) (lf 7453178237092054122508) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695879) (lf 981868287690473483) (lf 891820490707484740) (lf 1695879)) (node (lf 15637733541) (lf 9150404799263056248856) (lf 15637733541) (lf 15637733541)) (node (lf 128106595131529) (lf 9150593966940080570422) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153054011328954544) (lf 8781325800401094754324) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 30238247673875) (lf 819754091852234763) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 8043600157037493141532) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353737) (lf 1080990361923141696) (lf 132506252353737) (lf 132506252353737)) (node (lf 3482023) (lf 1044926383081701398) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 126452897726522) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307581975) (lf 900814488306401324) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338129) (lf 828747002958528520) (lf 6510338129) (lf 6510338129)) (node (lf 3375413) (lf 828752502127362080) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40133852274697) (lf 3539315) (lf 1044943976341749798) (lf 40133852274697)) (node (lf 12013854883) (lf 1080989262411497483) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715013) (lf 8486484157588052852788) (lf 55530236715013) (lf 55530236715013)) (node (lf 16712081641) (lf 7305658327697637818380) (lf 16712081641) (lf 16712081641))) (node (node (lf 10805715085) (lf 810733704162213916) (lf 1900728) (lf 10805715085)) (node (lf 828759099600830600) (lf 1080947480969347096) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698504387) (lf 1008916274136809530) (lf 14698504387) (lf 14698504387)) (node (lf 8121147495) (lf 7305658332095684329492) (lf 8121147495) (lf 8121147495))) (node (node (lf 819742003734659206) (lf 1008905279020367883) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 62126769446929) (lf 1008892084880932892) (lf 62126769446929) (lf 62126769446929)) (node (lf 14094467220) (lf 8855446071655795523656) (lf 14094467220) (lf 14094467220)) (node (lf 3244303) (lf 107762206408726) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228692) (lf 125353386082368) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9076653869361651925142) (lf 900814489246040108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778806339) (lf 8191102041038283653128) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 855785095008075808) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 15570567200) (lf 1597573)) (node (lf 12819095707) (lf 1035937872303685643) (lf 12819095707) (lf 12819095707)) (node (lf 11584834533905444192282) (lf 9150611975841031946284) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 127558718603460) (lf 1044942874816839688) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 80999653353768227677749252) (lf 94567060045835) (lf 1044939578563608618) (lf 80999653353768227677749252)) (node (lf 11611185285) (lf 9150287705672744402968) (lf 11611185285) (lf 11611185285)) (node (lf 47834058006599) (lf 1080963973643714614) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927727) (lf 127555697999884) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 810742494416699403) (lf 108864805060676) (lf 12013707411)) (node (lf 1351106279510458404) (lf 9150593950447406153752) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1117018059967332410) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456441) (lf 8781532965983954173972) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828750302635278484) (lf 100064618528822) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12282405043) (lf 9150566931048665137180) (lf 12282405043) (lf 12282405043)) (node (lf 120410684874907) (lf 1117019159478976598) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 828755800259641370) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 12349374500) (lf 4630585349)) (node (lf 87046200935750735069642768) (lf 136348502523990) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015575691422) (lf 1008905279020417076) (lf 105015575691422) (lf 105015575691422)) (node (lf 135805324288199) (lf 7305577262904345001996) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385055) (lf 819738698689216523) (lf 1044943977012838448) (lf 385055)) (node (lf 88859811120685952352403462) (lf 8043591147639215128600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192074417) (lf 8191291194421656813580) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10537312403) (lf 1008900883591462956) (lf 8781650087062056714310) (lf 10537312403)) (node (lf 846773498580074636) (lf 810733698726395932) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632502259728) (lf 136347495612480) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248952545) (lf 8191048005539336503318) (lf 17248952545) (lf 17248952545))) (node (node (lf 120407194820755) (lf 109960223064122) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517816152213) (lf 8412526040109193527340) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054863) (lf 9150666050922397696102) (lf 6376054863) (lf 6376054863)) (node (lf 3260715) (lf 104463939911706) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 12349390886) (lf 7231862348606289805445)) (node (lf 1335331) (lf 1035951068658057312) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 8412616116499787612212) (lf 6644359235) (lf 6644359235)) (node (lf 132506789404873) (lf 828750301761896460) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842271574581133446) (lf 1008889888743620632) (lf 1071964475802632260) (lf 7600842271574581133446)) (node (lf 12416508041) (lf 981868287690752024) (lf 12416508041) (lf 12416508041)) (node (lf 8560226109437932765320) (lf 9150620988537844842550) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 98965106720820) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 85766202408988) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1008916274136924232) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 1044931880639922198) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 136348502523962) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11437512780695877238806) (lf 1026915279751823404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457250336) (lf 7305631303900850290696) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522869) (lf 828753601639006240) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10268778629) (lf 3424633) (lf 122056931524646) (lf 10268778629)) (node (lf 8338730055520019054755) (lf 1080990363466727526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1614019) (lf 8486511179185817124916) (lf 1614019) (lf 1614019)) (node (lf 16040878283) (lf 828755799320117260) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456905) (lf 85770967187484) (lf 7305793463174249873470) (lf 11879456905)) (node (lf 1044936280432230536) (lf 8486403077401597247512) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027366541) (lf 1117002666804314170) (lf 14027366541) (lf 14027366541)) (node (lf 974935) (lf 8781397857995132813332) (lf 974935) (lf 974935))) (node (node (lf 18143619768329) (lf 1035926877187244043) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702701) (lf 1116978477548437532) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 9150611991234194735176) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 1044943975268007958) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 126452897726528) (lf 1302559) (lf 1302559)) (node (lf 12416639157) (lf 8855337969871575646252) (lf 12416639157) (lf 12416639157)) (node (lf 15369789635) (lf 1044931879700398088) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 936849888300892192) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 7305766425083811184672) (lf 548869)) (node (lf 2080595991) (lf 136347495432203) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297241) (lf 1035922479141011500) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859779) (lf 12349145096) (lf 1859779) (lf 1859779))) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7010555475006696325162) (lf 7379382255801213173892)) (node (lf 55528357404677) (lf 1117024657037197323) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490495621) (lf 9150611980239078457396) (lf 13490495621) (lf 13490495621)) (node (lf 15973761194) (lf 1044928581433901068) (lf 15973761194) (lf 15973761194))) (node (node (lf 7674638256168252833928) (lf 981870486713761803) (lf 108864402407486) (lf 7674638256168252833928)) (node (lf 10994466657705893576714) (lf 1026904284635775000) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13960249484) (lf 136347495612474) (lf 13960249484) (lf 13960249484)) (node (lf 16712130791) (lf 7453277320681902964756) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954929301) (lf 1116991672695062580) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833297) (lf 8486403079600620503068) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 1035947767908483158) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 15570485270) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3359063) (lf 1044926384021225508) (lf 1204363)) (node (lf 8191210140627843104918) (lf 119855827861590) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 7379517383576880857140) (lf 1564735) (lf 1564735)) (node (lf 61029808365607) (lf 1044949471886704648) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95118293082253) (lf 123154362793995) (lf 12349472816) (lf 95118293082253)) (node (lf 99517413499013) (lf 774702704563159064) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 1008906378532094006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058031) (lf 8191210129628363997196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013756563) (lf 94562295316491) (lf 15570862148) (lf 12013756563)) (node (lf 97318390292621) (lf 9150666008041444212760) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 981894675969933376) (lf 13893198023) (lf 13893198023)) (node (lf 136905708339384) (lf 8781541973183208931348) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 32437673631771) (lf 1008906378532012043) (lf 32437673631771) (lf 32437673631771)) (node (lf 819754100241744018) (lf 8486529180390187106332) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794715) (lf 9150593986731289870426) (lf 794715) (lf 794715)) (node (lf 3195173) (lf 828759098794573850) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 107763145932836) (lf 4630814725)) (node (lf 123705863954585) (lf 1026940571136852058) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015575691422) (lf 900818886352961588) (lf 105015575691422) (lf 105015575691422)) (node (lf 9076870068535266394310) (lf 7305586270103599759372) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433745) (lf 83567178874891) (lf 130853695766576) (lf 1433745)) (node (lf 15503581351) (lf 9150395792063801491480) (lf 15503581351) (lf 15503581351)) (node (lf 1477224663142137864) (lf 1116992771199778870) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 141303419314353) (lf 8781650055176219508748) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147957909) (lf 1035922479140667403) (lf 15570960464) (lf 12147957909)) (node (lf 3154468903) (lf 8264952078723155656732) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 1117012562409111616) (lf 16174948559) (lf 16174948559)) (node (lf 3219847) (lf 7305649325995941199894) (lf 3219847) (lf 3219847))) (node (node (lf 981871590588432522) (lf 119856096297018) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 846777897163571364) (lf 7379517379178834346028) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123160269373646) (lf 1044916486537379848) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457325) (lf 108861986488346) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3441009) (lf 1044939578295173158) (lf 581639)) (node (lf 3422871587) (lf 1117015861950873696) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 1008905279020646452) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803301) (lf 1044923083875680268) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731785) (lf 1080947482513244184) (lf 127556637884486) (lf 2214731785)) (node (lf 12416491657) (lf 1116976278525132824) (lf 12416491657) (lf 12416491657)) (node (lf 1486230763019452426) (lf 123151745286202) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023603) (lf 1044923084412551188) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 98965106901044) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 1026906483658801180) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 8265123239698251857992) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 999900282413105174) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 9060401216) (lf 103914386186389) (lf 103914386186389)) (node (lf 101717107859607) (lf 94563771875372) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589668560) (lf 90169080578056) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 7010528447911373914144) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 107762877497376) (lf 548883)) (node (lf 6375596055) (lf 109956934729739) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 8412697176895033917484) (lf 16711622809) (lf 16711622809)) (node (lf 195719848542276) (lf 7231979435594699227144) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 352267) (lf 3383707) (lf 12349423658) (lf 352267)) (node (lf 10773348927598900822020) (lf 702645109048705048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1876165) (lf 100059853570102) (lf 1876165) (lf 1876165)) (node (lf 1957999) (lf 96766418878476) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 1026906486276390940) (lf 8191264200311683235902) (lf 5570207763)) (node (lf 11745452195) (lf 8265123213309972791320) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 1117012562409111610) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 12349243412) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462601) (lf 100059450884107) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691421747) (lf 1008892084881113116) (lf 3691421747) (lf 3691421747)) (node (lf 6107521051) (lf 1035951066443415638) (lf 6107521051) (lf 6107521051)) (node (lf 3326231) (lf 7010483408616565243930) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1044928583044513828) (lf 1597587)) (node (lf 35736342732825) (lf 125353386082390) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356211743) (lf 8412535051706494795828) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012121219142) (lf 1071984263790706696) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 10537246853) (lf 702645113813434392) (lf 104465416306736) (lf 10537246853)) (node (lf 30239724199971) (lf 8855211858086892765208) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486430125394151096454) (lf 1116992771199598646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974385) (lf 108861046964236) (lf 1974385) (lf 1974385))) (node (node (lf 29138736029715) (lf 900814488306286603) (lf 8781560015069509140550) (lf 29138736029715)) (node (lf 103915728511141) (lf 774704902110019612) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 1080973869248479296) (lf 16040714439) (lf 16040714439)) (node (lf 7449862207) (lf 122055723565076) (lf 7449862207) (lf 7449862207))) (node (node (lf 50031738707987) (lf 1080963975187660854) (lf 50031738707987) (lf 50031738707987)) (node (lf 169328347856932) (lf 9150666010240467468316) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 9150621008329054142554) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 1044931880908357658) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 15570599972) (lf 13221568645)) (node (lf 123705863905425) (lf 1080983764853276683) (lf 123705863905425) (lf 123705863905425)) (node (lf 1441187619047604256) (lf 1026919677798383668) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870068535266164902) (lf 6272586616372495335436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695883) (lf 900803497686532120) (lf 12752191550) (lf 1695883)) (node (lf 8486322024707295297670) (lf 8043600154838469885976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 8855419040162426601526) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153054011731804336) (lf 7453160227091591118868) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12147925125) (lf 1116987274648551468) (lf 15973810286) (lf 12147925125)) (node (lf 7449468967) (lf 819740897981153308) (lf 7449468967) (lf 7449468967)) (node (lf 16175079633) (lf 1035953265466703936) (lf 16175079633) (lf 16175079633)) (node (lf 3293443) (lf 7305658333195195957270) (lf 3293443) (lf 3293443))) (node (node (lf 2214830107) (lf 123154631229498) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 8486322023603420708908) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123160269275294) (lf 7305586267904576503816) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211569) (lf 122056126218266) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3359091) (lf 7453376409769309945894) (lf 1630343)) (node (lf 12013838499) (lf 1035953267949748324) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1116991671688151092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712016101) (lf 90169349013516) (lf 16712016101) (lf 16712016101))) (node (node (lf 5436088337) (lf 774704900767711243) (lf 999913478834339920) (lf 5436088337)) (node (lf 15637881009) (lf 1008889885857677336) (lf 15637881009) (lf 15637881009)) (node (lf 14698504387) (lf 136347495432250) (lf 14698504387) (lf 14698504387)) (node (lf 135255098540210) (lf 90169885884436) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 711652314142883974) (lf 981883684142137396) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416605713) (lf 900805692213428252) (lf 35737416605713) (lf 35737416605713)) (node (lf 14161584277) (lf 9150566955237920948296) (lf 14161584277) (lf 14161584277)) (node (lf 3293453) (lf 8191210135125922136086) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 119852807749643) (lf 103914654638221) (lf 103914654638221)) (node (lf 135801968320663) (lf 1035922479140831276) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589553824) (lf 7305658325498614562824) (lf 140752589553824) (lf 140752589553824)) (node (lf 3506491) (lf 7305703374689027883040) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 114359947362336) (lf 1138821)) (node (lf 12819112095) (lf 1026930675263766600) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814629402) (lf 8486511174787770613804) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 195719848296484) (lf 8191210127429340741640) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1400971) (lf 3506559) (lf 7453340383171314171946) (lf 1400971)) (node (lf 99517413499043) (lf 8264843990133075312664) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1008906378532044854) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 909828289194442764) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570256915) (lf 1116978478555529244) (lf 15570812990) (lf 5570256915)) (node (lf 26941055131661) (lf 9150566928849641881624) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1117015860944044090) (lf 7449731147) (lf 7449731147)) (node (lf 3080313) (lf 1044939577087213588) (lf 3080313) (lf 3080313))) (node (node (lf 101715631349897) (lf 900819985864507399) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959873587) (lf 8412697168098940895260) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 1080989262411497558) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 6272640667264605274138) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3195229) (lf 96768029491236) (lf 872488965)) (node (lf 53330676293657) (lf 126453166162006) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341815) (lf 900818886352912436) (lf 4228341815) (lf 4228341815)) (node (lf 135805726957799) (lf 6493920523659648335884) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 139275) (lf 810731504870522904) (lf 7453376415266868084784) (lf 139275)) (node (lf 10847144907794593103878) (lf 810731500105793560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 8412616117599299239990) (lf 1646665) (lf 1646665)) (node (lf 202317723467824) (lf 111060070252556) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10182728842672787832836) (lf 981879282806915083) (lf 15570878534) (lf 10182728842672787832836)) (node (lf 792728653582860428) (lf 8855211860285916020764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192783) (lf 125351037157440) (lf 62128917192783) (lf 62128917192783)) (node (lf 210014103650366) (lf 7010456384819777716246) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 87421711769747) (lf 4295442443) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447603) (lf 7379508371979579588652) (lf 103916265447603) (lf 103916265447603)) (node (lf 6510338127) (lf 9150666047623862812768) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 12349292570) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 96768163708966) (lf 11074183301)) (node (lf 1008894837821505680) (lf 1026943869403299936) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5570601027) (lf 900818887292551220) (lf 5570601027) (lf 5570601027)) (node (lf 128108608659657) (lf 84671790792716) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433759) (lf 981868290979348504) (lf 936856486981271620) (lf 1433759)) (node (lf 12416589991) (lf 83567179153432) (lf 12416589991) (lf 12416589991)) (node (lf 128107132035209) (lf 8855464076158700388406) (lf 128107132035209) (lf 128107132035209)) (node (lf 974947) (lf 6493947549655459119124) (lf 974947) (lf 974947))) (node (node (lf 47830433718291) (lf 98959939239943) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 8412535038512355262492) (lf 12819243183) (lf 12819243183)) (node (lf 132505178546321) (lf 1117019159478976576) (lf 132505178546321) (lf 132505178546321)) (node (lf 3514795) (lf 93468555034646) (lf 3514795) (lf 3514795))) (node (node (lf 2214830101) (lf 126450682773515) (lf 2214830101) (lf 2214830101)) (node (lf 65424633159703) (lf 94563771826220) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338081) (lf 84671522357256) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 7305649331493499338784) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 8781541983078813581350) (lf 9739988966106397196292)) (node (lf 15235080355) (lf 1080989264223535204) (lf 15235080355) (lf 15235080355)) (node (lf 1459205866317692932) (lf 8855419039062914973748) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16175145161) (lf 91268860657676) (lf 16175145161) (lf 16175145161))) (node (node (lf 11879456909) (lf 819740903148535836) (lf 15973417070) (lf 11879456909)) (node (lf 1044936280432230564) (lf 1116976278525181976) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027415749) (lf 1026930672914726970) (lf 14027415749) (lf 14027415749)) (node (lf 8121147479) (lf 7453232284685629177876) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 1008905281906409524) (lf 1253401) (lf 1253401)) (node (lf 11215908654132681342992) (lf 1026906483658850332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14094467220) (lf 9150593976835685220424) (lf 14094467220) (lf 14094467220)) (node (lf 3260687) (lf 1044942875756363798) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228684) (lf 125351036977163) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9076626847213796245654) (lf 8265042159511796252716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806307) (lf 1044926382142177288) (lf 6778806307) (lf 6778806307)) (node (lf 3375425) (lf 882806692772347936) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 130852622024736) (lf 1138823)) (node (lf 14966579355) (lf 1080973870792310856) (lf 14966579355) (lf 14966579355)) (node (lf 12685058221) (lf 9150620983040286703660) (lf 12685058221) (lf 12685058221)) (node (lf 127558718603428) (lf 108860778528776) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 9887580933094851559428) (lf 9060171787) (lf 1044943976610185258) (lf 9887580933094851559428)) (node (lf 15369347237) (lf 6715389545532692463640) (lf 15369347237) (lf 15369347237)) (node (lf 56630151028807) (lf 1116992771199549494) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503521126143398363182) (lf 7305766414088694906892) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161191059) (lf 819749693805658123) (lf 1044943978355015748) (lf 14161191059)) (node (lf 1351106279510458380) (lf 8486529178191163850776) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448523) (lf 1080990361923141690) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 7453376399873705295892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828746454143238280) (lf 100061329932299) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148170915) (lf 8412724189696705167388) (lf 12148170915) (lf 12148170915)) (node (lf 122060489244874) (lf 1117024657037197398) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490077) (lf 7010528444612839030810) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 999900283352629284) (lf 1409392645)) (node (lf 87046201075363972919787536) (lf 136347495612427) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819284142) (lf 1026919677798334516) (lf 12819284142) (lf 12819284142)) (node (lf 131407143526599) (lf 7453151215494289850380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 83571943882776) (lf 111062486171696) (lf 81605370723245044590002182)) (node (lf 11745419427) (lf 8264952076524132401176) (lf 11745419427) (lf 11745419427)) (node (lf 44535120437257) (lf 981884780365398070) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363537) (lf 122055186694156) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925139) (lf 1008900880973791243) (lf 1071984267951456326) (lf 12147925139)) (node (lf 3288719403) (lf 810733699129049116) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540187664) (lf 1008926169741606976) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303889133792) (lf 828750302432985110) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 711654513434574986) (lf 109955995090955) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 103916265447589) (lf 8486313016404165951532) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376054815) (lf 5534653800828964536328) (lf 6376054815) (lf 6376054815)) (node (lf 3309867) (lf 8191210137324945391642) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3285391) (lf 999900283486847014) (lf 1105927)) (node (lf 2617548835) (lf 1035951066443415563) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 8486403092794760036404) (lf 13356277955) (lf 13356277955)) (node (lf 16175145191) (lf 7010483400919983849484) (lf 16175145191) (lf 16175145191))) (node (node (lf 1140957193) (lf 1026904286984699928) (lf 909835988728627270) (lf 1140957193)) (node (lf 15637880999) (lf 1008889885857628184) (lf 15637880999) (lf 15637880999)) (node (lf 1044945627757707400) (lf 9150666024534118629430) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 679987) (lf 7010483405318030360596) (lf 679987) (lf 679987))) (node (node (lf 47832447049751) (lf 98960341893131) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 900805692213379100) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 1026930672914841672) (lf 5839151171) (lf 5839151171)) (node (lf 3211529) (lf 855785094336987158) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397525) (lf 136347495383051) (lf 88521223397525) (lf 88521223397525)) (node (lf 101717107957927) (lf 1035922479140782124) (lf 101717107957927) (lf 101717107957927)) (node (lf 141302345490641) (lf 7453205256490795139080) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 7305658338692754096160) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490004101) (lf 3449251) (lf 15570616358) (lf 13490004101)) (node (lf 1351717) (lf 1080990361923141643) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 8855446060660679245876) (lf 15369543875) (lf 15369543875)) (node (lf 16040878251) (lf 7010528436916257636364) (lf 16040878251) (lf 16040878251))) (node (node (lf 14026940553) (lf 85766202163211) (lf 7674728344649111994430) (lf 14026940553)) (node (lf 1044936280432214152) (lf 8855337958876459368472) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13960298692) (lf 123151745466426) (lf 13960298692) (lf 13960298692)) (node (lf 974903) (lf 7231889370199221420052) (lf 974903) (lf 974903))) (node (node (lf 18143619751945) (lf 1080962875676033076) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849709) (lf 900805693153017884) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 8855473093253559795784) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 111060741341206) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 126450682822667) (lf 2214846491) (lf 2214846491)) (node (lf 101717107974297) (lf 9150485875051465343020) (lf 101717107974297) (lf 101717107974297)) (node (lf 15369789603) (lf 855785093397463048) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 12349341728) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p36874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5c94e474f80261d3c3da52cb821605e40b052c9812a087c96052c7842a0372962c4fd0ae14b0e0b4812aa2f3013c8bc42b780ca0ada3bbd1910aed02fe3bb80bea4870384921529380ca4a4a960c105257f148c06e47ad8f5a02823c2cb4f08622d723c1c38101b91df642f87828ee31e14443877d026d14fe05f853f0ee14af6403875ca57721b440087ff08a14ae620183f2a56f024c04c8502a46348c405f481991122062919c0bf2466058a95ac3ed088d4ace40e853ca56301b41aa80dca55f148c2e852ad87aa4872955c03701414aa63b087baa54b142c030845925494a9e03092a5897a129a951c7ad01391d2e3a580be8ef71dec05f453f910e207429f52a18ee202fa94fd20f056d21c644588710dc14a7604e9277a4ee1ed294cc06125314a6e3b087d0a53300ec03b529782fa039c1a0921ca47711241bd521d80c248ec42087b5056a0034002921ca47701843b2878d247548c691882baa52b10ac64a47f390be1fca949c111040e023c20983d503624a1c3c48794a427004c05f92130e891efe42087bea52309b419c480f8fea203a3d6c7ad017d1dce3b980bea43f104c05f921f03614a3e1ac86cca51b49d4228528ba4ba08ea944c7610ed54a1e0888160860b104c182528586ae110a941c08f06094a06215844aa4ff22443f4c88b0fd149f642f87bca4f708741b08442a4f31efc93bc8410edd49d643e87fa8e9f21043a751c7912220b6445882c8fcf471c3f3487d90fe21f23bcc779017d20ae4158849112d49ce0bc83b0a4e30e441d8526f889647368e687e6a4db148c2948502a4d747941d752698a9e1b4a933c6fd0b6a1cd2932c391075d498e1cb8437082d480e07a9202911b223c44691eaa4c30e4420b875b8eb61f9a92fc52501b91d460798750a4b30e4492c47b380ca1ddc3d980bf0d360af23dcc307017e484c3dc47b190ee1ec292ec7a30ec321dc3b0524d80ca493292dc063017e48cc0b35259875e46e420b5257911e1f9a92ac08b06360282929c0d9088d49461d7924fa3ca1c4a91bc7b9246e0de28c8c04b2321493601c80768ed322243b45207a40e0de2925c6750d9d49268b5884ca42b1b8490a884ca48f11c42b8523d811e0194132923d060e1ebc44487b8a46348c43d8524580ca48f2921c1ff039a02fc04f87ad8ee2221c3b347518126012405a47438092012c0fc40078f5a1ed43a187510eba203400347758eea02fa003c00700f1202643b8808a4831ed4420880ca47f14a42e8523d84ca0ada91dc077000605821bbc09d06ee48e63b4923791121f3a91ac51f01b948be91780be8f1321dc3c452338f1248c643b8774a45f1ddc8c781608fa71d443e94007800e129a916c47f0c39480e04981eb240548ae44387848e8f018c3a3522980c600ec073817d244f01dc902c0bf240a1d72912c85f0f2d486690c87aca447081c0b05221910e1eb23c9c8890f25201e4438806a43f1e4c909c8890ee51e863d0823c8e97484c3bc41c3812a070a3a3c111017e1dc43b987750e861d1c3a587a10f261e2411e81b30b62058a3c5c78b10be1eca90ec16100ee486e3c29219910e1d7290bc8890efd4856447886ea4270ad4908c7510f69483e3da80bf0ea21de20e3c095038d483613282b4838f04840e3520b8ce21872904c377240f02fc3e69205910e1dc2901c0510169480606280c7088d47fe202872290d3225435a87558eaa21a28fec48f0c3947ee04a81c6a2df1bcc8b751f98a5a179a220c5490d9910fe22080d7087d1f9606c84428eb31d643f251b9a3721f9a13ac27504ee1bba8fbc6610e410eb6096827f075947d68e591f38eb622328f8c0a90a0d47be37a8710a3db04b40cd51eb8de61cd28d9d1b30fcd47a61c891e78e2a0ec48f2c87b0faf222c3eb51e38aca47623a9c87d0ea61fec2254827904e1d6e3ad88790e294786210872ca3bf1c042508580a3bb0e741e451db8aca15ca8e0c2252382110a8ecc4830ae1475e09683b0a3ab04b42b951d38e7219d439151b18e7246c28e8c6f30e29473e33c8726a39b1d6c3fb51cb8dfe1cd28e4c2370899471e3ad87f70899471622683db23871fdc3efc88f0fbd470606d85cea37f19cc36651bd828615ca3ecc7d9089a1d4c3fd51bb911a46e644787d4a36f0e3c1d851b5810a1382439c15d07b51e4643986e08eaf1d5c3c851b3911e21e28d8c65b0e4146be3398720a35b1d4c3f183daa357223c41351a990fe1f628d3c35d0621469639d8720900711dc0098803110e1d028d1c4f309fd468639886b3233f22344478862a33b1bfc21883d8a33709b41948310a3330ef408e8150a32f04640a851958e761ca28c9c0c901b2094a256c06f0959464603480fb0322021a8c7c85f0f15463606780d5006509be13782710ddd462e03785270959462603787210e0e12d28c3c53101b94616383872684b7030c068825684ab096c0628254a30717848c0c5230ab145fe080838aa2fb0d64356517b8bca1cb22e5c5df0e59171e2e580d90b8d45e603480ff09a6021a8bbc4230e5945d61398310a2e71c4c308917190f6213e445884ea2df1c4c399916d90f245ae447888ca2d31bdc38a51678dca459639d9163880e1c928b0c1290381457e37c8714a2bb159c2b48032a2b70dc435b5159872e10a420a515784e60d6c167515586e20c728a9c4a10981) (ReplayFast.packedGroup 6 0x4e6e1c7843107b54e662478578a72f0e741e5539389e616929c7c24b0bd14e1e9c79387149615942799392a72b123c3105393922216ac52f93871496167c2d285c52723046c0df538f829a25f4096938f10f61f5c93889d6a70f04b42d48911029a25f49c389d6a71f45a451a5387a70e4e363f5938ba35249c29c4c5fb0d094e1e046808f083210ac4ff538589e6167a9c1c72b0d994e0604284e2a6ff0d74221537da6ea0ec29bdc4710c1d4de60a58576a6ef17fc2fe8032a6eb1b6438a53738b4e297a9b8c5650b3d4d66046808f083e4d629b7d27508994db6126824501b94dae0808250a6d305341e6535ba6b64d9e4ff842913ad4d961b8831ea6c70234045808f0b5224443968421084627fc4be894713ae0e441b8841b063e4d863e387eca6bf123c2b8535d8bf6187a9adc08d011e10644eb535993ae25f49abc39108353efe048851710013cf604980f501b93cde79b820726ad3cde79e8f37041e3efa79ec20d0412084479e531582064c529abc20b04123dba95ec4a7257a01e295fc21902064afa9aad22b0ecd398e30086849bbf12ec85a4dc19b82377c06f8e629b83039c0708dc0a6a7086c09081bea6a316648b0534f824e06fa9a6d19504ad4d2e224820325154d2610683d502c14a5e074834704ca4a5a9a3c11b0426077c0df534588be4c1a9a1c1bf038604a42cf5341862a098491b474b811a01941a682090e954cfe10b8258a5b702cc0fb46438c124b6a31fc63f0c861bba99ec5870ba14cee2b285a4a673152c1c55337842e094299ac46b08d21bba90fc08f0692487a999c421078d4a1e1ea92870f160ad2998d17b04a94cbe29084aea65b085c221532b84be4a6490c82b4a6530e741e353278a5a12d2992c4cb095d4c8e035822101b94c862f08258a63f062c0a8416d844605b2360c35907161b04396531da386112a98dc5fb0c394b1e03592c6911300dc44446cb8d961cb298cc5f30c294c5e06f803700ed4c562f08256a30f08948c3488b84c20c1c445828ca6271ab4988c6010d154c3e35180dca61b04640ba52dd844201ac96e518786ca461a985c5fb0d154c26300864ca4bb497411e53078a5a12b2444c88900ed4c161c88414a60714842565301875e1f5c3fc844aa5ff1e2c15e43f9a5fa03d41fc52fd8d8a1cb297dc5a50ba14be606380c508854bde3ae92d2a5eb0ccc39652f38afe059a3d0c8010f414bc601682aaa4c308f493087a2802704dc3be8012a5df1a2c2fd860905554bb622f84b4a5d70f4421e5297862e00dc94b52e98ec201e2973c52f25cb117c257529f81d20cfc18a929ea5c70d9435652e188a6129a96fc52109694b462a492d0a59f047c8ec52cb8a961b5291bc33f246e0c1a955c05301ea0ccc954c1ef01694a9e3b08076a54307fc0e5803925154a7e130803b252f0c1c95480768eff00e43bf8076a4c31e0409b44658ffe1132231c46508c61bba920c20b100148f603b921b244548ee1b28444a4630f64914c7df0fa9223e39c872891171ea43dd43778682038c020831b06ed22263af8769013d0fe68bd855887e30fc437383f8910f4904253487f84224b3a3a3c20b0e8d0dde04583768f6b022c3da47ad81161eb243bc065253d21d6032923090df1be493047b3869e1eca003c067000d21ae1009228860b023c1824861868648ea42fc20125952176100929690b71434953485781164aaa429c347247901e6030807880ef018403b41b1811a06c215ac0650569028604580a0860f023c18341b3811a06ca0dac08d0369129e03384a6813b022c04e44e78122139a255c067095512a603384a88573019415c42bd80ca0af215dc0650575059e031816682c7018c0b1416580c605920b0c06302c1027e045809e8147022c0514309811e0c22274c09109d11e4643f879090a321fc42d482990fe20a2409c87f10251f8e43f87e2909321fc42847c391161f0a3cdc88b0f35158e43b85628e9321dc3a447a990ee1ea23c0c8770f011d36443874c9003221c9504741910e1d023ffc8010ffd1fc640087f08fbb20043ee47cb90021f2a423c849108d20c64248830902f212440b479f90921e7a421c86b10b920564358814908321ac4294835911e20d241fc88f10ad1fd63fa884290431fd44104839908221823d5c8410f5520de42f883e8f4b217c3d248239112208a3a2c8890e891e9e44487a68dc321d4370483590de1b822d6c8350b59209641c85ac904720dc2d64563904a158a3a6c8230ac5004e3a680128e931d2400947458e8a004a3a0c74100254a2e07380612515488e08880632445469e04b91a6a35f1ce48d7519980ae46628cdc0972335460e0819182859f01b41674311812e0c428bac09722e912be03784ae82db01ac0b6417380d605ca0bac06b02e9021e0348086816b024c05a417180d605c20b7c06b02dd458604a9160838302540e041bf812a06fa0e2c095038912c603784b0896701bc25951b18e0e46c28c5c4672315455e0369156a5bb0d9492f524d81da04340bf81cb00724932945d28b00ed4b6e3038032a5b303a4926d24d0eff1d7c444877f026d4b5e19092d58fb61f1e43587c6a5a703a492652d18e7a1b52943c20900ca0f5494352cf8b7216ec92d44b580de12d2966c2190ba149f618d828a8f2f49f43cb529d8b6a3002906c54b09fd1ed61a080e3241a)) (q (ReplayFast.packedGroup 6 0x38b43158e1ea5374a6c1bc546181a201bc0358f8122620f54315911124764522a2cd45928c151b621383faa8d701b403580691be63d440be8fe0a8cf035406191b10cc21562a30c06d20fa01ac7c2946528c2034c06880c328ce096480d817d080a22ec1ea8445222951a624184dea8cf103ca30546580d238a2a31c23720355186a2c90f2a8bf1beca2d545d81aa030c2ac9144a8b71a448d0545981aa515e06885ce857b0af43c58166a8ab05f4800545381a2030c12c5151a10644ec3159150a1df156487748d38b4e234aa28c0d301a201b4035944f88860fc2a26c4312396512e22594498ffe22624ebc42313ad511e50a88cb046e278aa22c06d00d60e741fb54438bf21932a04c0d501865022a20c6810d06191a8e2c34110ed001e00382b68413081c10491c4a387470c226543f8dd21bb413e543d84be4ba61a782b6903f14f4974881e809301240798086804b0074012802b00624ad68ae8574a4f314bc257481b8d52180432347bf86c24ad23b6c7490f760c1a2ccc34501c61dd2273c59923f5104e273869f1072206a182c413062e0c140d88003001a49e2182c799244a1efc3b68305000a027293cc33f24f150ee031820f0ef1061e0c3816ea87308340b34495892a015c3105437846e50d69b78716a867079c9c854318e7a153c2f7542f80d605bc01380dca85b21eca15c84f0c1d4b7e26f92df09c550a638484050e49509e36e83b2a84b0ffc51a5423a846210430886d70dba1c4c8f283b2a8471f6c4409375076550862b285e10b424d1c8ed541f842e4ec2488c5fb26162444342541d89e6141232bc5f90cad4ece9d983b0a83713b42815419874204fc1e65311827a07ea246c42301660ce223dc47b091a00ca874c4310899437604c80972621383686e8e0d097643a2a0bc84910cd4d9e9b38854a82b0a6c1e754138912137aa08d1ab0b05503e04c80970dc61a2a32bc6570c3939f618d8e7ca81b026404a85a2a817116490954098d761562a03d16b0e6550163478732a8071a84367540190f61f5c93853ff8c224ff642087daa7f70e3c09983b0a7f3024c04a81f8a7ef10dc8b74e8b86320c54745503390f61f5c9324e6b9cd60c5c81953f58132024c2a78502a7e71c14439533b8132025499d46358c6a1bba9f8c1ab1f613b6620f8ed89dbf14cc2704995886e10ac4ca4ed985360cea71cce391db1397e37c93f09c7338e476f81d11cbd46b63f487e09f1f46b44494ed99db23e3a9f8c3db0e2a1d6444253ef8ab2140a9f6d3130d114fae7de900b039a3a929f4c5490bdd4f9e049809503ed4f963c88892a7c7032c01381749db33b640ea8e509c73072c0e68e38938f16cc4e353e1a436058236dc6d70db616029efc27904f61bba9eec06504be1d02992c45f26494f6e0889232a7b3024428a8800a7af0d341088774a7ab097c14553d38df61cca9e8c101279f085c06e53cd8202086406e53cb8a5e12ca9e4c26d062143267fc90a321924f1e10b89ac8947044410380630ee61dd492d87450f62128c15e53c5809a021a446c88d10f14f0e8a7907f0c5644da9e0c61722e345c438953bf8d6a4ef63aa8880a7774dbc8af4efd86820d1477e5279862e49e2941c4bf1ee949e604e9279250529fe0208a7ea7734a2404e53b1812e0d7406e538b81d201da9c3c12723f54d8e3768572a6b71d143af535980ee1d7c3b48856a467018c919523980b600ca8fac6030e161bba541c45508a642da130c33f04c20c541834a7f86360284536d23906f10dee358837a94bf086c0908174949714b4259482f8a4e20ba51ac39d08420f2250ed1a90ff527fe21b91f493af02cc0fd49ad86ae111a4bec5f30c21225e3188833907e2132206c40d02820f222cac29b078d0c7e9c38a83063e16543398a7f112e297c39d897d26c6292a2cac89714be4e1c541873b12fa292c04680910e4228d4384855d0b7226b42ca88330fe24d6a44bc89712fb478c18f49478aca15c2488c35f233520be23384ae863f4e1c541882f0e76297c18f85710aca225e2d38a4a905f1cb418f882f14da23949c38a830cde1c82417c31f112e04b49c38a830ae21b949d88725105e20cc1e091a90fe225f41da9359050a251a472c6e50ae10c7e44b812d270e2a0c18f894711ca1cec3969359083e1fac4eb938b12f9239618f894714be239439684230b562442472ca5f063e251c44b8a1d270e2a0c046808b0e7227fc53f85390b562444059814311ca08dc7328ebb1cae084c08182588f9302cc19e431f863e225a3cfc7390e590c7e238812d270e2a0c2478a6d277225f40a681471222239418f873b0b56297a18fc79f270e2a0c045808f063e102c39489ff0cea0dc453f479f811a022c3e4879f03ba08bc4ff53b98116023c14283210f8a46a442483b30dba18529b9c7210dc6187a9b3c7dd075d459e11485ea912f476c52585730ab64ec451a882f10621bf42dc8829112e160c39a93730dca4e1c541873b0e4a4e1c541916711ca057420289aca2cf4e1c541916726ce26b29dbc4830af14e1e9c393b590f647429d9c6dd0c1d4e1e41693870ae64ec604680910ab615945258a35275f16e42ca53ad88e2468a9d5c5650aed4ea62158418a74f19a430e539f8de617ec279859f273e1a129d2c48f0aed4e8e39e872ca7431cf42aa85eea73f1a3c9cec5af0e61) (q (ReplayFast.packedGroup 6 0x108c98d82aa9dd30ba41e180d301a2008400a802302a215c40bb84030dd24d4430e82ab06520ccc21e806d00d601a46e88df31bc2370c6eb8df91c2a07349494ee38df2493c8db4edd868e4f6a76ac45b1152519427b8ed50b953b5e51c89e706e224c276ac0d1286603542b792fa9d9f034406185eb03260944765c1ed0e59390e8f488be9c6f3ff425e8ff89c630f0439648a99152055425b80d501a2525425e8e3114ba1f3c2e7865f28b938c62508a2a915322a406a80d100de44d4a4d857091530554453845b01a201bc03580691152202489b8e1f21c63dec17480eb20920bbc85d83411c664044a3b820110ba21ac95683d10a22441c91d91389153055422d945914ce22a406a80c3096e1564238806f21c6130489b8811102a4bf43eb888107821c444b986d9076122a60379130901301bc036907288bb12f4796445b9e5e035406883d7a3b61742134c26904ce20d21e9c62b069e1dd440484ab001e117422d925b07ae0f4c40bc711106a21e2316c0691b8913a6114819a82ab01a42e984e91b8a174c274806f00d2387c316815509d201a46f382e91c5518b603484e91c0d0556274815500d2381c6f09453032637820aac27f09d212dc06a80c300da01a40aa85590c5a205c36182f8903317e430f481780da01bc325806b00d24f0c7168dd11be622a44fe851b069e080412f823910ed18b606a80c3096e13a40aa8559295651640348021002a206497e862d08e2123c40b81510782381a40bc14d0846205ca43481989d252aca2c81430c5a11c440c88178e2e131c40b88829033245c1198a048c5b035406880690ae215942e48e2882ab52ac0348e2482270d0402f87730ef247143a292110c5a18a40898115056a20d40aa88790e2223b22ccc49f056d13a63e78599296652ac25b8e31097638dc38b887b1106221442787d7108e1ffc2ee85a70b560ba4a2c806d00d63b2c72194090d923b3427490251e920ed497e885d07820f44a4488f089d3039c114806d00d6017c01d84e920da42047a8946b09ee0d14100807720f23efc3ae44e9851e3dd47c484f70a3618ac7bf943d08b213a440c87ae851f097c1a0803b01ce05f442e807707a61d743af83b124421e9c1479483056d3b36036806b20ae42d48638f5b206e13dc28d834f217e02444354e4381ce01b40358f8120f6412c0be82010076097c03b928b0eba4884721844b069a4ab2765c0e701aa030c036806b0ab23e0483d904b02fa00ec12f80770eba48847218e6185de4302721c06d20f601ac7c0834110ba38fe15b83d128c138de3e794b3295612dca2c80d5018601b471b855920f60ba4825803b04be0bbc86080e9068238ec47680772656100c3ae946124420ada71dc06b1f020344061817702fa096480b4e379c621f3ca2c865f1502128451e4e358b56245a718d4b30b321f3ca5584b701aa030c03791310ab250243649139217638c48088e338326514a718c06f00da41cc074834f00d63dec06980d102fa08046e0c85d255a21161e894a0902701bc89b47cf81aa515c8a545998b323cc2327c7d70769192e32786e30c951666a5994ab096e516406a80c300de1664790855928123c9c3e7806f1e421b2478280e91b8238c44228813098211c42bb85a70aca2942718c8ad00da01bc77a834f00d63b342ee886b0b4e145c52884f31e3d370601d806d00de3bd41a7806b1d9a3c8402f87171106211c2ee817d040216ac94c875d0ebe3efc3b48f1f013e13e471e47cf80de39822ccd4ab096e12ec796841381aa030c2ac9409082601b47798f1d0c560d3c28d86af0b3252c478c459980da3bcc3648f0301d23c741a786af01a6008c27c92fd1c76022c3e783111dfe0c5c922927710ad104e36486af09ee13f497e85991e52034c01180910a261f3c188841328a605dc7848e41252e3c023e7c0d10186017c0108313084606fc12b87cf1dba38dc7858ed7006e0d3c92147cf80d6017c0748341240e0de43e7876910ae38cc1008e308b330344061806d00d6017c0108ef11d963bdc71a80e91dfa144c01b85990626108c3d681bf04ae081c1008f8c8b33034c01183110d11104e035805f08263b547858ee91e56390c074834102fa08040488513006e489a209c06b00d2017c28d84131b823b8c7678f071c7e05f4100808b006e01dc3b085988827144c22c834f0c56104aa59d4ab096e0354061806f00da43d482e90e321da12ec2ac940921b21abc87b84f70a360d3c31590eb2963116420950d79eca05f47ff4f918976435a776c1f1016939861748eec9ca7394c7c881d11cc1394e0ea81cb1ca552be8ed85c8a95b1b7c36c8580a957035406885cf28f152a60be8ed0a94f01bc0358f4102f63b82a52c6f30e61528e2798684a9431114883549f80d201bc70f459b8b361732a4ec0b30a0d526e2b285c8a933097c8e2549780d238aaa4ac0d501a201a4a49c5cf1c51524621591eaa91f034401091faa91b034c0688444a9170bbc36954898782050c2085487929e261c1428a78a90b1f5c1d754838be6183aa00d4010e2d52061428616a8ff4354701547d8fb249c2a3dc40528a14af60088005257905560ac81552425435625e84bf21a951e603780691c5212f489a547780de01ac25e8f7b28eb05f48085473a5321d741598800a6030e3c9805471a6ce25f2a37c06f00d2) (ReplayFast.packedGroup 6 0x1464107857f1c562294034806d1be601ac6e8806f1c3e0354061855900be4bf4a048ef11c5a51bc6f08a3301da519c1e98a3c92ff18b411f803d0b5e01bc03580690bca37ec70f8dd10a32083c2bf949700d24bf451c88a500da37cc0358dd100de387c02f872d22f61c7c4f38de1147a0dd422483d322dd22ae29982e909fa0cf4498872d0e3e28f44f3915b277a47422f2c72b1de217aa11fc23f1e620bbc787445d80de18b422e8f22847f00f42f288ab047e2282455c72b06ce16bc25b80d501a60344061806f00da01ac455897f21ea1b242ac85eb045207b48bf8251064a0cbc1988177268e37347b090592076422c74a8fb30076097c1a380df247a4a1c1e890c89b9b01b403585191eca417474c908f1f6e083c2bf808b01be3b724bfc72b0b5e12dc06a80c300de01b40358ef10bd60bbc2ac86c30c96204c83f8f87229e15fc3158a3291571cac2d784b701aa030c037806911563bc42f582ef0ab21b0c70f806d00de192c03580691ba237cca37857f146522ae39585af096e0354061806f00d601a47018dcd0afe382c36485590bd607b44809421268e270451381ab1ba9179601e80690bca381c45084b701aa030c03790f50d92156487188a9914201ac0348f650afe45ec0d090d711a122860378ee921c6227625e90ec8bcb179411f484582aa525a2f2c72d096e035406980c300d61b2c177855905c60e2c2f283131026525c3da84fd203a3e1c8278ec101ce05f401d9299251202823dac4bb224d116e2bf8a2a847f0d9c17794971dee055625e9146807b055422d88a9115600f425e823f0f6a451c17790ec8f6b228406980c300d601a439688450f6a43d40d086c9071620460108015083e108c0a847b581a60344061806d00d60b8c177904f203a41fc7c3803b01ce05f410080770eba1d8c91087a5047a1ed41c586c3229e18aca1e47b5866250cc76081cd1fa10a3e86c82ef224d08fe455803d097a116c45488a1051e08fc8768ef10bdd08fe22d88a9115600f414784bb00da01ac422823f201e3dd48368ddf01ce05f4100885d06824ab41e8948d220116661328876847f116c45488ab051e2114036806b047e407483f8f87218a039c0be820110ba0d0495683d1291a445a11fc45b115222ac01e828f108a01b4035823f1e863d947ad8f5101ce0f0417483411e9200ec2cc830580d63bb4725806d1ea20d0406980d100be008ca1983111e763d5c0ff81cd0f6a0c141e8843d1ed91666035806d1ea2097c07380d100be008400a84232866054479d8177011a07fc94c875d24421664400423f88b622a4455884502aa034411f90a71fe20ba4073817d040240dc94c87630f4a08f4a198fab039a13f4747423f88b622a4455884502aa01b4074881120ba3f84a3582e90402409401d80770ec61e9411f844920c6034c068806d286610f47cd83d1247921162f08ef121e52046455803d09ee227427e8313108a20440488eb6913b22ac01e88a90a9e116c776889d091e3b5c4bf8e99063640f276bc01500460f14155497f915600f425d845b07823b5c250897f06e225744fe89f50cc60a14a118efc92ff25fc5398285076a3b3e9fe8616913b2274422c34109ee204474c8e651d6e0ba4289886b1cdd20461a080e900d6017c01b80a10ed61d843d8807721ae05f41748fd904be1eb40ac82b4851f2284396403d88b622a445588a1007a01bc77990e2807b01bc89b88ab00d601bc7bd88a908b63b3c2f0901102fa039c8718155051e447401e807700d601bc7bd85e1202208040be80e700da41cc06980d10ec61e9411f82ef217621742248844851f01ac0378f7b1152116c4558ecf0bc24044036907321c614cc23882e909824124408884f0fae0bbc14790ba9dfb2a141b88a049ceb03a4037806d204639d401d831b26b13b5601b923c9d9f22840378ecf21c9228603788a11daa438c77bc06f226e0bbc85d4ed5897a22b42ef91471cc243b2456d0f322960bbc86148a180da01ac02f80e9114212f425d88ad1daa43cc89291451f0a452c17485e5209a406c27e803b04021eb475f4ed581a6034403585e30bbe405c7c0885d07a20f542229110915b41f42ef907a914301bc8718809114201bc82482e9226d228677a873b00de3b5477e825f068203a442e88a110d622b48e8916d23953bd6037806b1ef53b5639d873d1daa3bfc77b8ef49dff01bc77ed1350bc6404277bc0d301a201bc03584491dee11141e8885d1ef53bde88285df22113bd65008a0523a21bcc34b916d0e613b5639d873d00de51e428885350bc628045429011089245ba455c8a908b601bc0348ed51c3e3ba403494651c4a38ac28682e91bce3bcc03680691be6097c715806b1ba2034c068805f0e7a1cec2f182ef1bc237ec10080ef0682228470a844507a20ad43d88775115a22ac358916e91430d04100805f07aa112415a88a1241d223644691d09de717bc3968ef18326008400a83c103da0542774c0691c0d3b560348e071152116ca3285e101a60344037806d00d601a402f8021002a3b547748e1f1ba237cc6f08de71c3608040238e2b05de37ec1a080ed0b960f043d68dc309f207c47768e2302a20c4c04885130806482421e84491c291eb61a0825f06361eb2776c0c3002a3bb23d6c7ad0142127c3b587b1056d3ba617483c30bc2005401185cb1dd2)))) (q (q (ReplayFast.packedGroup 6 0x3906037806b1e8e410408593489c7738cc01e4a8386e21142430d11f097e44ca408c2ef10251dfe0f7872c847701bc11d8ff90efe3fbc03782ef20291dfe01e949f047601bc7fc806b1e82042c09694a700da3f7c969875d24564d24803834101d24054036806f1fbe529c3bf82e91fad1dfe06980d10c5b4bac995423b80de01ac11d88610efe18b41008f7a8c5b527c01e817f007201bc036806b0c5a41c47bc90b902164b62316d49f007a05fc07380391c7618b23bfc861293e039c01e803900de01ac3bf8e3b150620447b04a838efe38eca4f8861007a039c01c8811150538ee2e98e40950701bc03582ef1ef91dfe430823b293e00f4035806f1ef2042c0bf80e70efd218611d803d01a201bc01081c9039621840df8fc490c300840e480d1007a527c25f81bf039605fc073806f00da01ac02f8e531f323ecc79c8fc11f92080427d8fc305de02442858fa9104f4b4c1a092049023080440847638dee209c2c044558402039c408423b81a60344037806b0476080410184431ed50cce0fd88ae8477527c01e84b701aa030c755855904760ccc22a806f25fa1b2c0bf80391d6642f4716928925a5115606a80c3096e156427c806f0e5a4bf436586bf227e0d3c0bf80e700de017c89690bd1f7e4bda199c0d5018612dc2ac806f00da4bf483a423b896e03540618eab0ab2527c01e823b06661b24357817f01ce00e406980d100de01ac02f80770eba1d7c3b2922b0ed21f4c7168e471d1a217c43083d1087a3a7a199c23b293e00f40bf80e7007201bc03b875f0ed238b4759423b81aa030c25b8eab0ab2527c01e817f01ce00e403780d300d6005401184fd09f2115403b875d0ebe1d8c3b292170f4a1f4c11d8a83066602d42108311055619ac71d8f731d9b042c09b4e3b807201bc036806b00be41d47be912d213e042c71d4a8381ce01bc069805f00462a0c1c286c30d920c447668ed1227e3efc8964ed1869e0d1c8504a838d5e039c01c806f00da01a402f82f90d762a0c768906f20ee0d147df4ed181ce034c061801500460d041bc8313016a07a41888ed0950701bc85b809115053b460bf80e700de11241a083791da249347ca4ed18682034c068806f062a4cac97590949d9b01bc036806b1e9e41bc828902320ee02441a5851710d52a0e037806d00d641547ac90b3206a042c54193dc9d57527c01e817f01ce00e47558eb7a54e1e8a755c5d3293e00f40bf80e701a201bc010823d03923aac0df8e529d5713f4719c12d0af1115606181c9002a02d40e5817f01ce00e4068806f00da01ac02f8021065a0ccc0df8fc31f2a3e847e08f991e72115494c810b1c661d7a720c5d9295538ee22a8e329c5b07547164e33811e09943a24e2d81c2027a6eac6e50ae53736247861d1b831ba42bb48ab8cd6295a454c3d510b920460be862da4ba01da2f2c5f90c39117644087168827097c15a43058d2218ba11fc69108624f4a089c5a30b26289a01ec03d00da01ac034823f060a228422e8113293e14644228dfb1c4a37446f980f1068215fc45282e92876379c908825f056a0f4e1e883d5291a3852089c8a1022601bc89b88090b5e01ac89890bb1ef603ac2878341041e0ba4824803b07a638cc80885d9114e21aa1e9c0d1018601bc02f85e9032609440e481eb1d5e022c18d92a2822722842d7806d00d614640aa84bd20f63e0486082e9041e15fc074897f209622940bb807304be38ec8e285e709361c7c0894305847e00f42d7806b00be0f4c3168305082612ec40888a91da23d6c7ba8f870bca03a4174917b1e923d0c01d84fd040a1eb472548a9807a08fc1e9862d060a104c25d88110b5e22a479890c50bca25fc8bd817d203922a601e84130afe08fc1e9862d060a12ec40880d1018622a4784897f02ee05f41748ee504a23bbc8bd842303de24c418d8e40915315fc10784b7097616bc06a805f0bca4bf451c88ab1bbe03a44bf807302fa0ba4807904707f21eb475548118b5e01b40358ef91ea241b483f85e50afe2042209c06f00da104c8394811a5fa2042209c06f00d63dec11f806f082642ea408c8ab1471104e01e823f07a618b418285af00de104c0be8f23202217948bd441386820f4c074803d041e487495683d100de52348834305896e035406980d1018601bc036806b0ab222a41828f2321763dec83980e906824bf41078ef1202205f46e04305896e22a4a0480d501861564069806b004612ec97e84131de237340748e2d1baa05dc03988111dda0c4475b83051e853ade2bf817d1262399418b8fe89c5b1464036806b1ea242047f0857f05d20d14452886b2049375607484bb00d6017c4bf8f431eea081417484fd1e92392c01d87ac92ff146402f820f0afe22944bf4dcd89763fc41748ecc92ff03a41a0880124661d740018076915301b4035806900be008400a88130f6a3cc4862907f1f0e13dc27e80e90682083c8a18ec127b200dc17c87670eba027c1e18077039205dc0a8462d807a12dc06a80c321ea18b42ac940900de01b403590e31eca417487b857f0c56197c519462d87a601bc87a823f007a16bc036806b00d2017c78790e31eca41748538519097622a4107857f068203a486c872b114a17ac40082f50ece186c9558ed71d320c4c42b43d380d2381c316823f007a25fc25b806f00d601a46fd8e1f1ba2) (ReplayFast.packedGroup 6 0x50b438940a181a2030c0c981df04a500f631592e8804701b403584b7007a02840cc8023057600e425d84bd1ea23dd47c08f8709fa0bbc7258f5b01be0ccca048f890c560ba47a4925524ee50f2199c06b00da008c050803d03320aec7a88069097a3e0425d8f751f0e0bbc7ad84fd1c96037c01c812d06663e142f0819b1e860ba40ea817f26963d247b68e47080a5232199c06b057612ec7ba8069097a3e0427e8e4b025a16bc1e9819b1e8617ac0ea817f0e560cca1e9c2bb00d612f47c084bb1eea16bc0368f511f0e0bbc7ad84fd1c96037c27b8f7f00720344061917b05d23d2418d83d304a2072421181e31c8e24c479d85a30cc612842c98a4887a701ac03682bb1ea23e1c25d8f75097a3e041778f5b068213f472580df025a13dc7bf85130122017c0bb92d30eba200410591db291e3cea15dc06b00d23742157c76b0f520a32147d1f30e6107463d782b48227161c2e440e1840203b491940238142008c25e80e1108a00f40cc8e6100da41ec0bd80e925a60d043ae922105d2412c995825f1c7d038601e802302f604b4035806901c2066c468803d004605ec0508069025a01ac070819b113612ec036805f093a044c836828f201e377c0738201104d044e050849d094200f4011817b00d204b403580e10336226c0cc806d00be13f40898e65203a3f8406f82ef1fe24b4c1a0875d244220040af82ba822704b40bd811323b6523a089c069025a01ac0cd81f3115e07540e58e5681c303840508023007a05ec08585e1055e13dc27e811311a215fc0e842af81c2178401e802302f6028425d806d20da4494147897f1bbd044e01e80e10bc208a42e980a1004605ec085819909ee13f40e8820f0a3215fc3b28113114a279c3c787f50e2e170444287ff089a1144218843301d221fa0e8c0a1007a00e40cc806d229641f475f9141115a022c22c92d30eba4f74174904c822715fc08940e1807a008c0bd80a1033203840e8857f022623420e8c0a101c20744011803d02f612f40cc812d00d601a4a2c88ed033608a42ee884b0ffe08a4502844d13ba10a420189b283a3299c22d945881c312dc011803d02f604b406a80d1018601ac03482af0ab2038446c819b03a21b1497e825723c2108c38b8973127a272c43d83910fae0ebc14288aa83a30284070845b0f9d038615780a1004600f40bd80e10f6a13f476080df0b562222070c0d5018612dc1578559007a008c0bd80a10976042c03686c901c2377c83692d30eba48ac3b293491119038605080230e2e220c42380d5055e00f40bd84bd025a0344036805f09fa476c2e481d1093215fc24e907d1d7e03842ee42af8142008c25e803d025a035406881d10afe52bc8a241d1807a008c0bd80a1097a00e4085812d00d601a451588d10e2e066c4418229108e17743b285ab0ee1044e2078a3c804700f408580a100d2008c0898de104020744286849d0a2638940b18e230f0e13dc3b48e1b008a38b427c8dc283a3008c034803d025a01ac089819b1bc201b46f9819907a6226c10080690216017c157922f01da0742157c06d00d237cc1a081d19bf60bbc715411380460664050803d00d2044c4228e250972143470d81d107f20abc1eb810b00d2017c917808b0122370c27d8e2287af01a40898e25007a04b406a80d1041e0f5ca3c43f980d201b41e98df283a301b40348df306820742157c06901e207461778dfa822701a405080d1018600f4011811304ae03540e88dc30392524c01e803f021602843b8876483a301a425b80d503de0fe471541138216034403480210ba61784714820f0a3215fc3b288d10f1e092c3fa89010b82161c0e08dd703a2164c6e184f91c45008e01e812d0af201a401e81791bc205dc06880c300460962072c6e50dda0fea011c0a100d200f40bb81791bc2044c71280d10186094401180a100d23894286884500da37cc01e810b03321cb4177871f0bc61cf46fd8e29068203c4107857f1472229451e86b124b60f548b740238392143403680691be6042c06980d100be008c0f781e30846370c6eb8311011600fc07282071bf20d1c132921f09464bac70a411380d2034406184f71c46514c2f0917b1c5215fc12881e30226375a0ccc03d00d2066411d817b1c0d08ee0358f6481c300fc045810b040238b4070876b0ece1e243a48801055e05820ccc0691c0e066406f80a10976228474c84fd21b1066601e803900ee228411d819900d63d9403480a1007a04b4035819f28a61784879857f11a106663ae922b0ebe00f401c80a1025a01b4035806900be066444d88091ffe3d9482e84f710be080408590eb0a261164316480980d200f4096806b0332226c3ae922b0ebe028425e803900da017c7fe8f6320b6217c100810b02c6126424e862d8c5a1d123b2c20f0afe058a316c2af100108ee05084bb21b1028603790e300de204485d84b71c7608ec01e949f007201bc0748ef502f6042c050881310120d04969875d0ebe1d9491092170fa60ba4824825f056e189406880c3002a123c09b81c9016a0c4c1bc86af04a2103c33d40a180de44dc77a810b02f603a401c806f01a6034403b875d0ebe48ac3b482e91cea0d049a480a11d3e18b473640a180de008c050925506260c5c72091a72059391e18d825f0682391c3b587a90f624f5415a83a907a21042723c31b0139)) (q (ReplayFast.packedGroup 6 0x19e43904f21850a3c8419054b78b4e2ee295dd2bb0d6d52d61b8915b2967526c22554b1a39252be50e83b0a957120c9504fb38a863ecaa53d3fd0c29528699a84b4a93f03242e7549b8eaa1ff2a4bc237155152560928170a9271014393548f8df63582a46c3710d69522641f8862a90f081490b5485a6564ef48f7547985861932a3bc38f07b551be11b8450a8cf013c17c5461854a188aa2ec3710ea54b5e96b83aea8af1bfc39943d78dfe0f5aa25c38f0df20f62a1dc52309d613faa16c5290b9d4fbe04980990182033c9f748cb8046232aa12c5c721e5508e8a3901d0bb2452aa04c5b922694f762ff82950c414f6e2da85b318c94f6606080cb04b24f9a9ebc5d921814f5680591110bb2445277ecefd129d4f4607c8558a77f0dc422553b98dee1be466053af8e160b242fc86590c914ba62ad86df25d14e2e2da8d32a12b1c2c84a5367a8961cca450c5b911414d662ad8570a6a316e4a52534ba77e4742995c6910d654c563268649260314bc25652fb862a1ad297bc12d23cd4bae2da828ea5d3475c2bb4f219e421f1296cc663230913763a884dca5a7128418252bd8a724ab637d86910b6a4682954c6f325514aae1b8828526013d5e7ab83b4a55347448b9887b0dba5212953c285284604b495384710af14a9e14293c129021b649b352a380a202d28e3d1c70e694a860a18578a52f1a3c36750238b66408a949c43124cd4a3e099822f1e714a3666884311a8d4a2e38586050ddd36d66d685a71b694a1e02880f7016949de2dc85b31b2549ae92e8da70b522e9292ec5a70b562e72785cf0b18f9496e05792558922141a927d24f168e16a4638524f8b4e16ac5a2524d97d6169c5f44b7396e6169c5ba5245a2ba15c2921c5b91b1948f6428862ea47704b48db522b8aca4d7a90fc5ff052a187a329c5f90ca6187290ec3950761485e0769498a41f04b48ed47658e161d92902c23321d147ce02b8576a3cb1ce483a47538ea61c4a8dfc68f06ce1b4a8dcc431260142de1b390b6902f0e3c40b51a781ea02d28b6c4a122da1c528bac83f10f145b644088430c5d45062f986f522e544fe1c78703106944b61c486d4a23f153c7cd50d7a51e1b52864c70b07ed42fe06b8250a09f413c8af50bd871e494284fc739213d42e62a785eca16f08a422850b58a9e1b323c1c3890f0542ce2a5865d0d9942862a591bea13f1c2433a91fea12b0b2495c508b86ce1b42840c28520f30e3c1d750778e72199c36647238e460b5c3674f0784523c1a83ac6750d9941be0118998a0b70b2432850578a3a481a82ac36706693ce62188f38a0a30e1436a446588ca2262827c38f24d5411e28f8558a0831c1c3284b19846608bc58c50378cf2136281ac233203540b60d58b849e3b3c7438a5025827a00ca73ace7516ed408e2da8d84a00f12449bc4ffd823605423d6c0e30f593fbe21493ba9fd3008c5114fe18046278a7efc2331faf10c49dd4a3994c216d451c4fc586ba3f0e10e84429f8306949ab4fbf805a47ea7d9c54d01b93eae39d872c9f530d9c2284fa1a51a1c527cdc73d0bcd3e6611489d69f2b0e1419e4f8d88e214cca4e4f7f8dfe10c43994f79848603727bac12d034a07e27b9c10303ed3dae2a7873d1e3d3d8e8dc93049eb310ac8e891b326093d5e8f291d088db11b4230861c9e933ca4774cee911253d1e8dd87328caf121432b4f418206156279dd26b0e2d3ce63ec91b69e5719542fc8f269d1b19bc74645e58caa1792794c6fb0d221cc2793c7070c8d3c868d483b49e3f0e143694f1d8c9e21ea78cc5b91b1d3c2e2d38c749e132874228453f81e214fa783c73d0bd93c1641381a09e07035c12c4f01a6ae46e49324d058856341277fc42b1a393bde2a485e69deb19843244ef38cb2187a778c54d090f121c2834eef89260aa43104eed8a9619a424284dc9dd321f48e84edd8d224f4a76bc21301b93b463f491589d5710ac92c49638046258a746c29f0c453a2e14f861e9ceb08c45784e6d8cca192a735c66b0c4539961c1833c9cc310dc9318e4ba4fe1cca40fc0eb103d27fe37f89fe860b1bec1824e479d1639aa1bdc0f106f5390603293d6902314cc4084e3f808249523dac7b5226d38ee12585ea86af0d5c9e84e2d8aba4eba711c17f2541166e10f859a9bf300fc7164187842a061a3dfc2210f7d1036210840c9bbf10c48e54dd784324c5242fc06310bd215e06f885689cf087c2734a49828250924eec21f26a10d6e1ad917493a324044e8497f85da0bcc36840078c56001a498c67709b92406046808f26ad22be298835f01b922b614283209157103c39448a58dca1c92450c6fd0e61226e3728720912f03d495448898e160fdc43fc6eb0c992186074800690971bb41fb484582fe00e49a5482782e64c340d14007a57a001a409c70b0961204625e8860901338ac0aac155226d18b601b862c8feb185ca0b86b489cf04a427341658f1605923e7c25f069a0ad23c7c5650b411dc610f93908ecb1bbc231875f8c0a00ca147c6f3051d1b1622f93028c7318e493c462d81be4ee403b45e3825216748fd459b8a52166a2e4c60709e21a1226ac4232745128e01c938a88b7088422243f984d60b3a1ebc6910e66224c3f1885107b21b7431843d38be625f4348889686671e9c3d742bb80aa02d2129c04f09aa021a0ccc6f50be6) (q (ReplayFast.packedGroup 6 0x299c036806b071a0fec213916e84c701bc0358f7b0476098c2048973080626941c789f12c1605dc0118a152c1e299c37b88a700d601a46e890bd1cbe479c217812d03363e1c11486651f42297407484a528e5098e035806911b2514c7a18dc504c627c4117814d1215098e03580692c16299c46c8dd12c1e514c7a180e72b16008c37b88a712e645a48f38f1d10f21b7c131803b235601e42c1875d0ec214649108e41007a45bab07c06b00da3d42b06d35b00f1582eb05947b1349582eb05945900de28ac2bf815d11b2103c871560b81a60344035947b134a27c422284311ed958261cb842907b13bb603780691dd9581e037806d00d61c2cade86eb07f558166e086208e9f097c3a787ce87a71bec1e9437b868a0deab00c1792c01580e05985049c7f038c71f4e3b8e7638ea0c3c119030d45963849164a8e70194a3947ad80ce1eb2917c063245d08260ff82088e8f02343a348878c56221c01e560184025632784cf0924e157fe02580868b2b107c2ca55fd8c3a487c23d55fb8d1e1acaafcc41f0e59497e081925ea6df4dbc389444f86e2113aafbc3912beb04cc8f355f386b24f32a57d4af2b0157c67878e0702f63d92af7c5b3239557b6343835b0ca157ae853903d1d320ddc82e55e98cd6579e247931aabcb10ac9b355e38126026428255e1812a02642d247b58f6a38aaaefc82f265e13faaeec72b0da9576e1fa82d107f55766879857f21c5575e1f286eeabab05a41fb55d3872210ac3ec55d187021a9436855cf8e160b2498a522d8bfa48b2ae6c42b186d572e16b83faab931bac37183f4ab8f0b0413e551b8de6546aae2c6450ddd570e2d785eaab8310ac56455bf844a110aadec70b0c9956ee2b2856923f556e69bf8217043a07daadbd3f902864f62adac0c71e0556ce10991faaabf49dcaaf8da6ab63151ca0d55af8862308aad6c09523f6034401955ab8286092c2f581f309ce15ca843c42103f607dc09d90869e8f10ac7a39264ab531a94ac886d2ab4f15942d281e70aed56962999152ab470c54225448189020092ad0c6a10d0d564e18a9304a10f0254019508586b6564a815c21725f20962814c72b03f539f68428e7d20513efe7df83109c8f391c8438e7f063640aa772c0991dc9567e39586ceab3b0c049d4559ba09a3afc18d90c2ab3310c42158bc2ab2f10ac20b55958a46173aac9d18b0c9554b60dd952cab230d4c1ac8686ab1f0d4c18854a9843605ba9ebd3d71fe13b9623080329b8b562c77294a91b8956360858162ab17562c6e8817f1e85562e0bc817b1bc156261fb83f3044205ba3ecc7d9075d53a606294e8ab0f1fa44388591082d546e37e951aab0b05040cf542da85a169283fd01d1c5643147c3885d20fd560e0db81f5042a04aa9cdc6ff27355606215844caaff05bc1f84e379c6e376aabed0cf21e61cbc87b5229a0f248a49cd557b83721682abccf651c0e429c82e885d1ffd552eaa58f14aac31c2cab486eeaa8f551cab0557788563242abacd170b6a341aab9c3f7024a1bbaab8c68b0d4a0c42ab7c13b006555b61cf83a1006555a61d19568aad7088c0d05569874a00caab3c7310e6e1bec690842b1aad55961b182ceaac7417c70490a91ece2174800556199de10dc657555f8b6a362aaaec42b0e6a49fc20c555ba8320f341cf8032aab315742dc91deaaaf4574019813d0ae555562d7828eaaa702cc28155518dda0fca725c42b1c961062649c42b0862324aaa5d54b1ed9553e86790a708923ffaaa6c42b0829552e0bd8e14a97752ec58785b91609552638686eeaa8f10c42158c9eaa8b06e42d255438856105493f8736aa831f8c449553f885626f2a9ec11d023e1bbaa79c6f329e554ee06480d904b154e610c85ce9ef309247bc5537880e0fcaa9ad26508563d8aa99c391071e325aa98d03323a154be2158edcaa5b15b42d0552b8a6608a42f755298a5a1382a93c43122dd3b3e76783aeaa4b3494650815d15d1548e33b84d8aa430b24a36551f804624b2a8ec73b2851546e37d8d9caa33307c1428c8aaa2f09fc17a5515810e0bd2a89c2c107ed544622f84b0a8db1bf4a36550f8aaa1382a86c54909b5542e0ae8f64aa1316bc6ef55078e161922a82d4d5078d540e218844aaa0311c40cc54b98e7652e2a7fc6750e4153f66108285191953ee14286ff210253041c787dd0b121b82a7cc709235d53de37e94df0e6153d61b89366a9e71bf437f8cc6a9e319e48a754efa8921ccaa76c43108ca3dfa8fbc70723ed53ae2a285eea3ef1cec8fb54e981921742783c5af1e0d539e2a8854501b9539637494e38ace4c523afc6030ebd4836241920ca8f31814a3c546da35645ac2ae85b90b061cd40a9946ca9c31bf40ae8ddf29bf20ac2c1445d88ba1842774cee924cd5046a088878a9bb491c30a54db86e2456c2ed8450a98f21248d483b5075e04b436e94c70aed4b5e1c792d6a9b3159c2b954d788fa15daa6ac293054200caa69c38f0dfe1e42a68c7c30ff11176420845ca99f03c43588345240d205e37c88168aaf0e242ab86d0a80f501c4314837817e20dc2e054cd88623322a65c0af03f553260d281f4a98f11c430a54c58dda47626c4c5b30b6a3622a61c53925754a762d9929ca983377c8dd9078a5af0a1496b54bf88e24a82a5ec47d0ae152ee2d985b516054e2e2d9938aa973) (ReplayFast.packedGroup 6 0x519489a907d1f0a3cbc6fa834d0afa28ac085820d02f6058413492fe836304d405080d501a2173c0d8802300de01b40358069226a41f47c28e291e5e0a3c4468a2b0a3612a4085820d02f6202c8c78162826b028409a8a3d28b206c68ed89a4826b098c2da945923b6169c52840a381be3b52050c2630142289c05089a528b2035406885cf014629442d382628147028c37e812d01a201bc036806b0042005489a907d1f0a15f450a8135039205440e081771f9e488c3c69211111a1f3c78e41358dfa01b483e806b1f0a01bc89a857d142a028c09680d10042005409a8151038205dc7e782070222488c3c3879323d206c209ac26300d63e14a328143026a05f4469413581a2030c12c901a8147098c2d3896a8143098c06a80d10b9e15942d080a10146519409a851911e2096c81a895c8a3301ac7c291bd03be146445b4135a8ca51642b285a100d604d41f28917237a077c7c288ed0a3305f480d43e58b56098a09ad4650dfa15942d080d1004204d48de81be826b01ac7c2812d004200540a881df203605f472140a3a8b204b44b38a3d28022702050c2630aca008c8ec8972807316ac47e4005a8925602001c0030072035406885cf28b2098c00286e5018616ac48b91bd11da0964a3140398006001413180d301a200e451e8709088a229c21890cf0e3a445a002c263140a0014a2c40038006279c05080398b6a098a002c5b513cd000e05089a504c602842eb86e5014216bc2d083e50de21c5443d87e9113e000c13180a1004625cc03780690a3228e2001c2630baa1bc438a88810eaa000c28e86b28007098c38a88850ffe11441ba8a830baa16ac2268343042221ec3eb802300de01b4035805f017e1dec3b98779231e203c3b492110146000c8f38f1d071e0e543e785b5290a50e42548f4e8007017c10888010eba1de490880bf231e1df4036806b00d221740018005008600e409a9079245e0ad46e5485d842201bc036806b00d201e442e8dc91bba37641ea810b25e5217613185ab01a2030c035806904b2095c0f081771d9a36fa1f2c0a104c616d44b340a18142098c37180d501a221842e783e5051e1a3c34285a709e627b21f2c3d10de21c5444287ff00da01ac03488bf089a112c11483672ac60f948328e1710ba3dba45fc06d00d6109c20183f090c31bc438a887922d6218445f8ddf12a522fe13186f10b560284372806b00d246f412d88f703360e3c97b486181421bc4372806b00d225744c8838f237a096c8f691e68143098c37880d501a2030c037806d00d2096445f80230142279c2e78860918b3d9ca2a8e088143035406885cf117e030c12c82630de21b8c372806f118a2574050823712f6404a462c2630e2a21ec3f4828f0d1e008c06a80d10b9e01bc036806910c2169c4f685a1034a26d4343830126ad2186446828f06a208dc7f190131bc63e8428d8a2b10c122fe462888d085622fa443c51b04be221a6fac06d00d641f41ea8f8494cf1fa452e489f9202227a530c6e523b1289e2d38a2694bb0e4420b4a57890615da349c5ab11ed028613189670b6a01b403580d501a2173c7a980691bea22dc0bd817d1df61a4c7f180a10b4e16844b5497b8de228ac4bd870b12a628542be806b1f1619944b14a2b8c560a3a50ac88d07aa50448b449cb8976448a4d2c2630b6a16cc51348d18b6a23424b9c5b51419236624493a6914f16d44ce426384c628aa28cc6770a311d8603780690a33152c27044a58d6a10b69de871284c710b452e826312e612944d288a7086227c2252c70b07fa5112131c42d14ba1d844d2870b04c6582c53386f700de01b40118a150cca192cb0385190d1e109c46c89f10e2a129444291e70ffe24f60bc844c8ec310b452e826300de01b41c78023142a1994325868f114e0f543b048a780da10b452e806f00462854332864b0d1e582c8b78a668ec327c47bf954123391a4e037806d20b215fc82f442d8ec2008c50a842d14ae18a62fd84850c3910b6b058a670dee272c4d2862912e61c4c44287ff11021d541c7876104c6229c036806924a209fc14282f9127a0d9c1c289f108a229843a9842d07aa1ad46fb869310d518a613189cb134a057446c87612c16299c037806d00d2102417d827f054641848738a570c5211724e5d44f1396582c533840311b20ff44b98023142a030c06882590ec2098c0368069217a3d5c13f82f9070a24f4776828514ad513e4e5960b14ce100c46c89f107fa25cc06180d104b21d8431282630dee0354069806d00d2298485e8f5704fe0be41b386ad1f421a440be8e2ea17b05ec0bc8de493971d84b058a670dee01b4035806905fa0fc41b384270ea627c2485c6eb0dc60fda3b0c761134a582c53386f7004628543388a571396242c4b94e03872220d24e5c0d301a201b403583fd289d242eb058a670e2621ec42785f30c1e11c443c89cb103f1f5c1c892e910691d86131960b14ce1bdc035806902ba23643b0840900461c4c4b98a1510f60e3c33887d714ae0ec40cc812d08e24a8412d819a8ec31d84b058a670dee01b403482f506ce582c533806f00da01a40118713142a21ec44086770ce2213c3aa8a6114ae25f435a81990d6e1a4c023881f111337ac3158e028ec3582c53386f704fe008c3898a1510f619c4427897d14ad1466037806d00d6100c44444a5ac16))))) (q (q (q (ReplayFast.packedGroup 6 0x98ab27c4ff0a0a03e607c80b4ac9b02bc2488504ac97557c39856498dd61b8c1f955c1853e27029e7c50f04222002844c365279d40e6ae08431086e2b5a817d02f21120c6481c502f86360c5c817564786b21b0c1c552998d5a14ac345521b89da398a0b0c16124364a62ae2c45f09590ae625e80ea80230ae401d8010a5c3143425c92e0a47317ec310521987aa0ad2320c6412b89009622f80248f170074043453f8d86156215ec6010d021922005c101258d0026004800b057901e6358853e8023486403c400f801e00440b1878b056d48462319238901b088c0b7400d801a0ad2255c4ab0c562034908943c81d703ac03c4599811e1662b22c0f1069e12f40035643862a214a255c62b08a6146c2554637a71a29722a0c0f10a221ac42a046358c6e18d2890c3890daa03fc17f4e1bac86386c25e9120ac8712e425d8e24ac830e14b07563ba3de45d4b1d4eff9dfe354a91ad235195210dc6745235886210ac64c4c9ba46a10c42158c9aab3356645e2843717a558fe1fc82feac7b329c21b8ce6ac7717cc3195639884a1cb2b1bc0ed26810d260478348ac5b58b419d56358e0e28e63508a38ac67091c2f555c1ab822b2ab18c601208155de2158431192d503e07f95fea1af10c4abb49e38e721c844f1854f0dca148cb1849e393c61ce436686a321ae1b54390940f279a1b9477996318b8e173c10f9392a91f316c9388cf4a3671bf4a474ed9a9aa0f2a70ec4bd09723872508c6810a05278e01187391db21b5450883670e421c244cc944d13c53b662a78ed894231ce439085af0dca4e140118a0d0b72284276cd45904c6008c4b94a458ffe4a02486c3ff272d24268af91b322b100ae04980971db1007e00f80930056005c014933b148a58c484389090b4e2432b18c96f0b4e4fd44bb490da7ea2432522c5ab0b524fd4522562d802e00a4b16562f884205349fc4a47948e16a44875209a412377ab16c385055558ae39593d8a45f024c04b872b06750d261a4922eac530e1436754af9fea05f47af54938aba44faa05c391295d4f9e38494928a27144ca054e5388464f9a71ece531c7921fe373887eac4f02640498500ac4b03340658442ac47032c06093f504ad588604c80970d15587e33c91feac3b20bc9978502ac3700c401783a6ac330b241c2865f05ee0be42018049067a1caca015605891e58125bdc02f0ad606fe2d281bf0b3d27c65bd8edd16f100e601c89f0ac2b585468496178b562d8ab0ac5a90b4e2d925b9cb730b5616a469f45c388fa13bc28244eb89d6170c2cf5613812e026498556118bfe0a649ca560f883e0a6c19a54ef885653bcac04131872a04c41d8560b89da13fa944d28910ad581e07d93c4abe725f4318827f2b430ab417a558b8b5e4e12ab1c20f10ed099e12f8267075d0ae612f82b8aaa31b741d752cb8cee0e1496547cfa5ee1f3a90ad2150c1d545e286853ca9bf17cc89f54a9859e0bd2a42c21f0bd551ce11285eaa8cb066c179819c96472b1c1428b22a823504436654638e160feaa2ac6010d0d3b4676887f8a0ab10a48ac844b06024152a29c7d708e24ba2a27c3f307ee0884ab9816ea88b15942b994398b4a1dc42cf54178cb217e48fe54118a6257ca8ffc70923fd14a629885291cc51d96ab487649b9f01846e753e587260ec29decbef1dba2fc26e7c06300ce373a9aac6fd29be1cd2930c10b04024982994c0590ae14c7e21b839708294bfe30095a0a5ef1ebc3b48e3ea5e7046c08f85a0a5370ff4994526f8a9e13fa928c6a11cc548f63729550a46b33ac21b8caa800f146c00352298a4212ca911d159085249ba414c7e310520f6c36f8584a41351248744edb8bce040c2f54d059a0a34ea71ecedb1c793b8698486ac9db73b840e68eda885b10b435b42af80820c6c1578e3e8edf1eac3b751ed9c0e05f47b251979bf605f47ad518f805a0542891d53d02a14196355830f0d0d3ade9ef831084833adc120505f844615cc2b4816e8383161c0e044c989921b1282cc119263d04960928174a06b0e5c20b41bf843e06fa809c22302e5393e047808d1c9d3f8e047833f062a48227c7c709080a473a7c5c4231f553dbe33c804897432e8454d823716f13d4e55f85b515753d3e07d821504b13bee5c185b317013bce39d85ee9ddb17e432a861e82430484a544ed58096465a766c0fb04b139b60b98171018a00640434e438a4e119c25a4df98b6a37e411b8233152537e6575823116e10f76031806507b9378e3c487490abe56320c5c18b1bbb04640b84dd9844205ca6e5c0e9253601e26e4c05b055528d60a68a3490774f9439a47938b8206cc3c9883a9b7f1acc533d4170c1d295e1648a518e1628e630086489457109c15683f2944f210c44a4a158cf20bda4e0c5fb1de526d627a859e8873084421c88f6934b19ac9ae497b9dba49244be495da47a224a47bc0f10a1e4822469c05b1dc922fe27b8570916f1bfc914489f8c56439a430c6ff1f1e472a42fc213012a040c91a485da32a1ca439c855884f70c4413d8684901737e49aa885e8f1b19c49ae477d8bf61a1a3bdca670ff11de61b395168a3341741ea90ce895301bc0358f430afe4042134c4272c0d096e037806d1cd906c62b28a56826b1bf47c792668143028406a80d10b9e098c037806d00d604d437991d110f245ac0d885b524ce) (ReplayFast.packedGroup 6 0x19d44f157258b4e2af2b91c65f28051f9e21487e72de15c865cf85a91b4140be81786d2ae3f03b43dc477b8ef61132b8ec5a715295c6e2d48a96ae332d940998adeae271cac2f385ef0b5e5c4aa84cf39236e08a43ea85eb22d65422b8bc5a919295c5661585a916755c4e1149208ae23024c19b56f38e5614848fc5285a50a5bcab87cb172e1b16a454e570b804e0542b84c42301f60942b83cb5d0b523392b82c6ab1cc55c0603784e11fc11e16b808784ae070a4414e8032ae0310ac21b8b509db73b6c12885eaadff08a4ae1537d889a1fe43fd87d710fa4df2b7ec0f504a15bee61a926318495be60e7844cadef04ccb75563b8dea58eab7ac5ab16d95bce9bf8336acdf59bc59356f1885240d2130c42b04c15bbe1199580addb45ac9e94ee79dce42f47a256eb845e502ab30c4f30a053a2e3378e8aac8f08dc1178b64ac7f02c40a84f0d9e1a3fd40bc8f5eac6b1a0c37743a79f6e3a640e683a6a88f008ca23562984fe3aaaab9d2f904ad0986a7f92812b0207fc130556783965602a7fc42b14b916062ae85b90b01533e21b9266a8ff10dc8e5534982720514019476582d21d92990c23724e94b8633a9628a4330d3490c4b7b89de2dea952c219264114fe082853e915719d4455528b881e4b62910c65b2c69482e08296469dab062476a50658c0a41927a7c5fb24153bde0c68f4e8aaf19dc2ab4e4f8e763bda10dc08b1c9d071e10d81c6a2db5294ab350a1874a55ca778c73929fd356e28894ce94ff1bdc8b6487781c629fa407c3a325151b1639c90a0814b029477845419ab616d46b3451ba3161b1428144a7ac7e0bf222cc15100b2251a1bdc195281d00363c487b1001a4d2215cc25f007a1edc407862b0a364b8486c82b91d320dec25b84a708b2150215cc25f007a48843ae80410572381c87a92f705e2429a1bdc25f007a1edc407862b25c243641bd854189f643aa1bdc25f007a1edc407862b2dd61ec43e888210f5e0d3c28d806708b24a94a3f8e07214e0124078837b0a82598443b822d1ffd5bae12f803d0f6e203c315808b01223a6487584f921da4b8427d90d8acc346440c68f0f1eca010c0858744a8ff18aca1e87b7101e216c70382f121e929b60718a6d0139212e372884a9c37386cb30911ca1c351fc87056e98e76179a9a6d34d1e0949d6ac0927523a11a561b686950d695b9e1b385330d6d5b9620292d8adc710fc86956e18b4a5b7e0f48502adbb10a4b6356dba3b21b948d75025891e48b430e86e90bfe15dc8039024adb3123c9504e8d891e3a32b6bc7e307b15b460ae96d0adab199427156d389c64bb42705181a302148c06285cea32708648c956d1886e0e5c09a56cf88461e7ab66c23324115b2e39d8724ad93198c8d256c7872e4fcaa24c6fd08564a04a248734ad8b05bc8b28174a61b17c43074125824a4c342b9447b8ce211eab61c4790ae15b0609694c8ad7f1a448b756bd8d221beca0356bb881e4652b5cc15b02ae484ab5bc36305f95ad6117916924ea5602b59c5671d0e535a85cc73d2171194e2478652ad6317cc3175661acc244c2b57c6f5033211c48f7887b103e21e2a57c28528e14ff630893fd076537fea578dfe8a7f149429f56ad840a080c4464a278be63ca45138304ad571a2c34296a986be1ab2a03d4070d6536fe3488dbea823504436a56a783da09523dcc08f0f715a9608082589fbb199c30f43b387220eca7a6c4050e1219bc3934deb9fba3d340be8deaad4705747af56a18dca38c4392569f8b5e1e3ab4ec1ab20695a6e348934aad330e5c43855f38be62244449884f10a257caaa8c851060909861d59597021a4c14acb879704c1509e1429426a80b0a1442787d72aa2184236bc5f10dae50143435697aca2060e374939280c3018c0308182ad2b10ac8e8888d110a175c3ff9580914b46f420788a4ad2710ac9335691ab7607caaf5c6430d150e9eaa795ea84eb0b24322864104ea0e9ab47d16f1fd15a36100823cac531ce4b1446e18be61c043704ecf87223b3ab45c56509e650e42bb4623890a188ab44c09b062e39f299ad335095942fe06390bead0f198c8ff568599ea08dc67045138122144a8eec0c10196095a76cc409028e15cc37685670ad23b62200c40123b95a0e32896818d1e0a3a651cc93194559fe34584fb067555ee2e2957aacfb00c4188835f0b9159ee3049650abfb0d2c1a88fe691571ce44555427909e1f5ca1386109f2b0a747ca5461885208bc9dd530f8ace573a23dd5fd243e4ddc23d9460a37741e48dd8f7e8d4b1a949875679892215dab3bc22f286959d621181f4809b015c026819eace70e14b38c54f0da952cea5986b4a937107c14d929aa05f284419b444f86e2113ca4d86b49d0f00bc00e81509ce340bc7498e71062a3a1ab37cbaf02663232b36c5490a0d59ae6c385b51b4559a66c48da4accf169c58256658906141a8c9d1930b9d598e37286ed07e9598670d84bf1c3d597e30085fb0cf536fe2f98dbe8b330d1c2cc565d820a46028f6d1ed1ffd596e1c795f4a5ab4b541d743ad8dba17c42479395075a15da9d3c4890aea1ba49d356598d1e1df29b4c42126d1595e0769206acab4c7c93183070f2f1e5c0d95653886e0e5c0ae8e5ea1174744218888522de1ffc347908b089514a63729393270a06e429485ceaca313cc3454e359c6a)) (q (ReplayFast.packedGroup 6 0x9fc238868f05ea0d9c1c5842d0b2a14cc3758687064e141a3bcc06d00d221ec440884f0eaa18443bc86b490ff00e443f8a050cf227b68ca80a090ff1b0c33889f50cba280425289fd0be64504034803900da09fc17a887f0c1e11c41b386f500de136c4c8c533085921fe37a91708d87197450084a513fa00e406980c300de01b40348e2705fa09fc1b3838b053e27d44be884f10ca3b7c35b44a58cba280401c80d3018601bc036806b00d21994325887f1c4e1a3c17e836707160a6c3618a05094a43244c846c3a3ee0282252c6f9094919767f089ed13fa1974036806f0c9600e43614e27807201b403482fa93db3f8433b89ec9beb01bc03693c293db27b401c806f00da227a4f6cfe10cee00e40368fe100de1b0e03482fd0d8613824f3c54904c523f62448f4e87ff528c3749384836301bc03588fc807300e40d8826301aa0344036806b13ce02842e785b528b22814774828f084e37d4348899107fe27f20d8c1b113cd0ffe1ce9462836300e435780d501a601bc03581b107fe189434886ad11fb44e42bf8f8887ff01bc03583ff0ce73e1c2bf913687ff27f43328fe087cb3d747b641b180720f9450286f30e2a21e48b58fe11e5206c439843e58d5e3f8406a80d323ee27f4356869129e106c6347825b13f900e650080391c4e3f8201cc03904c63f84050814d0b4e06c44f6403994023f8403783e50072155433983ff082219dc8da46739fc2155403486732e010ffe7f080d10186102412893a087cb23f47f080d1018644cc1ff825127420f92899cfe10142389e2aa8fe100d219dcb8049cba2fa1a1a408c8111c4e272c899575180d201ac0cf4e1d8d0a1a2c1af8eb69023204470e8e20ae9f0e5c1c88c2cae9b462c9c446298cda18a2ba5c15d116d458e3849162abaf2e542dc8b8e9daf025476b53dba7b6575c63857498e5617aa734c3151cd15d1e89391370972451a72ac08b01223952800d0011d3607347dc4faf973a16e45c94e939fe63a4c0e68fae8693042c1a45131a2621ac485d4f5da22a15fc8834f459e8a3dc42248f5c8ad715b42b58032869308341a45745a04240543158fe4ae8717bc10c85e6ae8317ecb9fd7052d55548e2aa9522ae7b19bc8ff56ebae7a34bab37cb272cde348c6ac96eb19195cf66c08c611eb233ea71ec4a11c795cee16082f4ae73010c445430784ca0d1c183571f8c120c343435415a2ae1a1a90cc41f2829059610683d502ca4862457c097115d49060469240ac7f031406c8558abaf16e463355c78c0e18249a450618cf643d244fd0fb113e418203cc51100f1500eab495d69d03023c19f8774923704142ac42b9a1ee40f487690e30572417242cc08f01163a023b8c6ed0ace15a4a6a936888cb119476e476d89ce1dc42b947018dce1bac32442bb8a060aec27f42618cee4b4205ec30d0c12571a03bc30d04f9004e21187651756004c20f8b4d16da0e4448a891916fa2e4c395831304c20e14965854f0daa1b4c5c5865f0d1e2eb438085f309425ac442c87d70fd221c41d7855d0abe158414182890e9201dc3ca87bb14ba4c140d980bd060d098621187651756245448c8b6d16fa107c5a68b9306262ebc48d828305121bf421594032e3e49c4b1f84712e72224444c884f0fd21ffc30794ff260a4a0413085f5035e0cfc3b657398dfa1ccc39a868f0b722e74b9bc4f31cc55c7e21587d50fae45ac92b87f90e661cd4982958125021a6434b82052e3d58fe7199270a8070e445d685f32a5e224442787d710e25cdc974525da66a1942915c56902a1246e2118b7d083e2d345b6891b1725489e2b4963e923749943ea916b0dfa10ac7558735034a162c2d7878f17391d96247829f24711b869af86e92729004e2118b9316fa2db45d2801311325a4a1d6c1a50ef5004e211801316fa1ffc226807788562db2009c42317261d945d6870100ee1fe43eb87ff083e2d345b68391122e246c0098b9d0aba1b844388bab0be20eb4777961122b9004e2118b930eca2eb438080770ff621443fc87d70ffe2df45d28237083e2d345b68391122a24648f1922b17162eac25085f30dc218cc2af856124e24994133804300251d9603b87fd0ff21f5c2118ba5083e2d345b695c11756500c5d7973924e20a24913407788462e9403b95c12806108c20f8b4d16fa2db45d58baf046e2a74b9c827f05125cec938812d0b4e2e742b28b7b2cf215dc3b2844b244e1fb492e4765922e246c213842916b60b24ab4876528c549761b3844914ba4c140d283010b4a13ec19b522788462df40968b930eaa205411b8239045a245448c925d0bb615948f186b70aee2e2c1b684710982131c24e9226ae77107c2118b4d17562db45be8baf2e7209fc3ed87d50eaa495c92e85db0aca1adc1b3844914ba4c140d283010b4a0cdc27d8946ae730e441d787db24ba176c42087550c221acc2f8868f2945500e395865f070a500a9adc30d098b182413e407788462eb4b9c926b083e108c5a68b6d24e2478c5c58423174a176c2eb87d523561f6c5be8239046e245448c841f169a2e4c25091df0abe158403b922b175501de40a884112fa1314141828926b601dab9cc423025a476c9355737975a11c4247948317555cd62028b54ae6716a459f57318b5231dab97c5a918e55cb62d58abeae570c0420c572998962cfc0d58c34ae4f) (q (ReplayFast.packedGroup 6 0x286c050c06d00de192c34780230072549c8b782691331008621e80d1018609643b094472039005601191b11436239c20580a08007034c0688015004206c439c87210e12111421e823b004600e4035800311ce232c4cc8a0d086205747b840038046098ca2c800312e506c600a80d30c4a03543568df48043005425481b1087a008c01c80d3018601ac0348a2311da29e426f8021046e098c473838b1dfa465a26fc06900de008c51184e10a66137c23885f300da165417c829b1b7e2a1447380a08b2b0d9c1c28a8514ce1ada010ca790be601a403780231446138406980c300da008499c82f8804329e44a7806900de008c51184e109be11c401c827f0c2a21543ff8a830a962a1200ac4a9036210f411d803900de01ac0348595114623b453c867705de17cc5428015129e3bf443f4015807206c4451823b05d20bbc21e88ed002a08bc3498916802b06c4451859504760ba4177843d11da08ec06880c300d6008400a869304a24edc0a883fd147a26cc0ae8f42914719e42ca487f91be465c95d87f90a66213c9bd84da8b2b12a40d8823b00463fa450b840b080a0bbc174896313320e3ca388285125a1a4c255c43d11960344061806b00d2008400a89a8895306c425486710cde3fa2254c06f00d2504c2544003a35e102c00144a9836210f411d80230072034c0688fe91196102ca3d89631332111421884a9143e1ce49b98a0d04fe5d2a254c62501aa034c357887f0d5a446a0d8c43d0476008c37a84a9114612ac38988850ffe06c44658a170b2a4d74171829f11be547a2cac23b05d2008c3708a168363165433884a9114606c425548df807201ac0348371232e2a0a0d8c62501aa034c3568691036228ba451c4a90046237c4518a17135e4c6a46fc4a9087a008c4d789871196122446f49af8cee19ac50b4987887a00e406880c3130e239c4d0c26304b208dc80e49878046123c50b48e780de01a4a8744ab804601bc0348a1f14e619c4a0944a9807208ec2f991ef10f621e4427916b130e239c255950109520ff44d08f7f135d27b621495a322b1268611d83fd23de21ec2f986f51342228e03780690cee137a255d501087a008c06880c300d601a401080151146287c4b192a7125a12aca4e89a984a205446e244ab8a9e0282254c5f3007208ec8f7887b109e261c4738883108e10f406880c300de01a4a8083fd1352137c26d82e90a6615241318259046e1774a358fd92022403c25484aa93531bd44d0c023133215c42ad9699137926760a6857891cf10f403780691196239c33b937b09bd261e8f788810eaa21ec42785f30c161c3c312806f00da01a4357897d0c1e09fc238969b06ce0be433d84db0a664caa451c0a100de01a4a86443d8476100c21e41b183620a3a274c423066910f611d8023087a13a42078a2289d308ec21e88a3087a008c4cc84e90d5e1be401c871310f61fa48278023137a10a48ac87532c6e4eea274c43d047613a4451c40912c513a6011843d13321be401c8a1f130e285c38988790fbe45ac44087550e1e228c0368069071e4aa413f828309d20d9c1b6837505f219ec312899d0d66377c34b939b2ac646724cec6f900721c4c43c916b0d623dfa274c023087a266437c838f0072479c0968713110a1ffc035806909d211424c3c43d0476008c50f8999007210244b1898704fe0a7ca8f898d86e246e24c3c23b004610f44cc840912c60e3c37c91e712d704b4b0248f1a78229aa2cac06f00d251a221ed4ab04761024207843d00de01a49db812d23c6120c26d85491c6a1be4389887b0fae46dc2ca88f092cf11c44a3495386ce1a4a45dc9e709c11a4e21187c8887b10f42a4806f00d2120c26d443d887a098c03580690336050c349443d8476064c13185a723b6268211dc98d047627b4a2888ba847708ec06880c300d601a4ba881a10286095a11dc43d00da01ac4fe823b12a601a403581a12ea208a409680391e7226724a9d751028e259a2cac5a912d508ee11d9751028e27b4a2889528477165437b806900d610f40d0824b04525d44096806f00da261c1f889a92bb208ea4d4c6f700de01a46eb84db08e212248f387130dba0e3c43d942b1351261e01c842726dd1656034806b03425d442ca8147130e08a4096803928a23ce44d94a0181ce03a47d049fd909647624f6c03901a603441e88431088a433a4c6c06b00d247b406980d100da01ac4c683d1088a146628c8f64931b01ac03495f1025a08a401c89ed28a2254ca05898c93eb1cf4afc49ed82ee0344061806b00d227b4128814d2be127b6035806923d923460a68421106715dc37683c8887b00e42ca8fe9004601b4035843d07e2109c4198a0d0dee08a49b7483380d601a40d0806b00d247b4465443d8046266406980d1087a00e43bcc431219d19762d7888c8b2b51442ca867510661de432e8595007201a437f8023143e285c43f8f7f112a1d5435a83670cc657cc50d487f80de01b434786912c62286a419c66f0b291de632e906e8d8717cc250860f10660c1232ec6790b2b00e406980d1018601b40358069088a46541319459114e16544688259046e37ac6ff83d51e7d16564f680d1018601ac034958526991296037806d0e0e4c2201ccfe10cba280401c80d3018601b403484a513fa21fc36186790ce228144fa86f50be647bc8a081990ef2) (ReplayFast.packedGroup 6 0x1a5ca434a1989e606fa02fd2c92582017c50c90d71fc2051c8e8888d10f616bc3f49035034a162c3c78b811a4e518457c4fe1a1ae476c2b985790dda11c437c91d1278221ec442827f0fd23f843ff83cd206a4eec4f6841f039e2cc250cca19142e4092967cb89035635b2964d2c116a6435c65092c9028e2b341179244a593476c65952c1ac5e05343b8405f80be435c446906b0b5e4afe2b2938480bf324437c805f19ed45f60598f7880bf053402f857904fe45f295ac3010dad3fbe30096508b3310dc1cb86f32a4e457c7f7887b10f222144ff82050fd21f7c3ff851d263e0f6494080ed0b31497e3479736948b0dc4522502da05a35a292ec3712a05491665e94351941484635486ab01b9435e86b92111941115601d8454a423435c21b8ce08a4f1aa440d85271cc5470e7b68e1502fa402a453c8a71cc546be2d58b6ea30f16ac62d51718be65aba3b8c7710ae540ce6138bc7192245c41429032a2fb11c49e05171997a45a4658515d917615ca899d2f308b144c6376944ea1ef08bc541490d828e243285bc5ab1ae9160e2ae858b0b0542265b785ab1a51421e2d58cb4a0df2d7c2d58cf4825704acb3c803299672d4c2d48cb2a0d72d7c2d48cf2a04b33dc6be8d2b170a2beca308cb69fd3107c2bb80690ad2159c153829700650e0e1be838301b93f865b78fd98b52349a7d9c21502e53e2606480d904a13de68ed85730ad209a613481f89e87169c6934f3f84fe3b6279ed6e729393ce683c91b704fe04b476c4efd8ffe3b62772c2851d9d3b7e214823723865b1a76cc9d7216e1a4a53eca7d18c51656211859490b733dc6be8d7b1a5632dc42d8c5c9daf19ec713c2fb1c4e0bda71ac2fb05ee013c713c0fd010d37d616188bb04e937aeb0d93349bb30d64b5b4dd5a282317a542c6e9261d2a0637486ed24b929f61428bfe94f356ac0a1824b0af213f42f74a738b562e2a001c003256922be00188ae94d7000c76b456b800615aa533c0032b8d1dc60018770947b000cb814a3380064d22517c0032805288e0019410943f000c812478380061e0a50dc0032bd5285e0018ed88ebf000c3af46a580061a92506c0032421234e00188d2940b000c8444a01800655824fec00326ed279e001924493ab000c92f447b800611ea4dec0031ef126d60018ee49367000c84349af8006555a4d4c0032ad9268600194e69333000caad4987800655a24b9c0031f65258e00194d4929f000ca0f492d80064f3248bc00327610d5e001835691e3000c79e48ed80064db2473c003257d238e001918691bf000c96448cb80064b0206ec00301b900ce00180329177000c8ae48a7a3161942451c22f026651f244bc3e31bb1221e9a185a290bf000c05989d7293a580c42f81f890ff112c18083670919216e21486f90722479c4378753277604b40d28371045259d45fc4807a13e2f1a3b0d09f19211d761258ef28ce31804af6464386021a1a30ac055112d177e3e3884122aa184418085f10d0d177612589d68b2b02cc19d41af835a06bc90944e18be6485226fc0510aed12aeac880f781ee0e2a254c66f26351296432948c88ef000c2b589b50065114e37784418006190a21ec0032a090e1e180965886ff108c5ea4269ab6607ea131c21303be094212dc1eb259e05420b0c0e902c108ee00181492add06c600180b30d260dfc1c389d703f23b5c2a384ed2aa5056e39e844081d70b2ca8340d5823205ba068c4bb20d5030e2298476814318ac87b406f84fe1a4a036c55b0ae501ae9b183c880d300441e6405f829a4d8c9b440398b6a43ca011c17d2e8900869b183cc802b37548d240118dda15da003c29b26d1000e21e823b004600e406a80c30006005401082ef01a200444658a1b05d2028402f85330ab2283437b9169085a22041b8836d06ea1d5449686b30d26001c255815b0bbe57e2008c0390476008c00180150042034421e867905d219944718a8100be14cc51986f722d210b4440888306da0dd43aa88470d66001c075815a800f01bc0358069000e387c2bf8dd0800f01bc036806b000e41cc7bd904902ba0042003c06d00d6001c2bf8f5082b701bc03680691c5241f4003913481d714cc21e88e3007216bc4f380d3846e1772068ca1f0cca29f2050c6630cca288a02fc02300060084050805f1466199450640a18cb219c450d405f80721c3c01180a100be54fcb47405f81420084037806909b611c433286f70e2622043aa887b109e000c21e802300de01b4035806911c60c7c53588f10c1e1ad435985f70bea03c402f8e1f1be63744286815b2931017e037806b00be00ec075960d0eba055c403885b1ef50286010823b0dee0bbc03780690d1e028426d847122621a3c01c871310f61fa44278003004601b4035806900be096c18f8a6b11e2183c2f886dd0bee17d434389d5110e0c0420d8df31ea22804088803b2c190286010870f002a10f4011806f00da232c33d86010ca21c2c4de96531331008600a802100da01bc325843d0072035406980d100d63b84252870b088a028447689b3147a10c40ae8f6c8143034c037806d0c960354770870b00da01bc325868f007201a414795270142229c45d40218006008c0378069143613842a4843d11c600e406880c31341005600180150046197c33b8a1a802b000c11d80150006008c01088e71fd2)))) (q (q (ReplayFast.packedGroup 6 0x1043d655f38df2596a05cc3672d11002605c8008943f584c50f55ed9bba05c4af5c5690aed0cce199828cabb311cc2fa860e96ef2ddc54c8237173d5756b978b489f2b02c47ca4a818dca2a02ae3c5d11db539960558e64ab6752f48df55aba216386425d910287431bb41d055a382f640e2ac9c6ed297a26a2a71c6e529c54d0e2a793f5268556169fa8a16aaf71bb42b4856712c60f2aab7c5ab0f0955b623c8570803f03040658259003d55a62159676aac711f48df55618b4e16ac5cb54d78dda535ca9f555b965a16a45ec4b03952616a45815557a37e258c1e7553f873e46fcb3c89a887430e7c1d083b92cf2535c019552586e24a02245c4372d8d11e62458479237e4572a8fc2c305ee0bec13e835301060e2a2afc55f10e1543e39583349fd305c46ee85690ae52e8e5d185a91b4926667f4848b08f20a6c4cc5243887e095411348e58c96192426488e4a047408c9215425a7b65092a83c423015a3e5278cd66b0b663c62a82d7292df513762a58483241a141c72184dcaa03122c23c89a8890f02bc243414988424ccc1e78149135153c6210823b13520f22036c06d10e11d1e3878746a9cf06442b954d58de61cca8afd15f110a1ffca93851d1fae540ca64c2052cad527e08c880ca91f3e242f4548781920e2a029c05300ae07ea4dec9bd03f551f62fc944308be4c52a3dc2ff07c20be2a35c2a30dc151a62b4943aa8cf373409e847aa8c3159c2b854598ad6167aa28ce4309fd50ee152829500654d3645d934c8bfb17f42ff91be974310849d140a3a3da52ec75f8e291f0a028c7e746a7987a10ac626416b82d60fc2166c70b0d4e0b343244b1b974208bc1198b1a8b9f50ec2e754478bfe28ca12bc0c901b2095aa15c73d2ce5507e8e888850ffe21ec3f4842b2a62564c94051f98e7a29e28dac5550e7a46d49c091f925d924c62a5920d09064b2c72185070ea224c2a09ce431261504623c89aea487490c6d054038c121a1a13dc27b0d114f36062949ea7871a8436653b1ab7a0b2c9bb53798aca1bba9bbc8bb140115d60258574a37f053c8df5373a6da15cc2b8847d14654db62b388bb146612442bc46038c0a180a9b4c5cf043e1692301c6e90c064d365198572a6930d9c3675329a65215ca9a1d11f144650c28b3d167089942d639e90b4a6731cf4b38532380b6519a990c38525a1068699181a0a5e7148499a52c9823607126e5c3431b960612930c5b929214916376898709164de28dfc13f0065421e5bb85a91a8140ce1d295d4943b499450e92809fbf0b2cade4fd9827a000a77dc11907ed29f67bf91bf2a0529ce45d94bc93ff13c4b27495382f249823b8c27f12a5017e3a3805f1aee29cc3a3805f1aee34c467e8cbd1afa1dc463185a71ade32cc2eb944d29820d9c13f869314f9017e3a3805f1716491467e405f80be1d1c65e8cfd086e10fc4ff873d14f2104486749ff8e8e33f496487718ee21d1e3a3805f21ae3f7c7ec89fe9acf1fa49da49ffa3a222344ff887b10f222143f4885b0ffe40d477d81ab1a4e5bbc6b34fd99fbe1be486b9033072e19745b78fd90b5e16a439a88611a4e22448ed87d72a4a04b40a391b7188d3f6639e85eb0bce50847ec465d8e7a50d4114865d0bd540ce6708d5d9aba4ce49044fdf99222d4c65090871dfb3bf46ae95809dfb1fdc8b5933929213576114943093ff33845af8fdf19e91d1e86b903313fe3bf43a38d291dd234922a0c5410b6616e46ae4747872e07248af92750e8e397c43d822902f24c843eb87e9291e565c210814d29913bf681989ff00be1cf453c8efd15d2594c69249ff80be435c81989ff19ea3ba467849ffa5e633823a3c39722be27fca9392751cbe21ec442851d0fd21ffc98f959725020cfc3a353398b5e447a77ec9ff1dfa49d2987c22921714bce7eb888d1dfb08a477e52cf88464b6a819d0d700be32dc8198cb51dd232c2819d2c109aa40ca77ec5af2171017e02f8cfd1dfa4b265c592458b5249146b74fe182ba0e5c21b8fe127e5491665e8d3110b61f541cb8cb3045e075c58083b123b6051c631485b886e45ac92b885b239540b60ae81349fc31f8443087e910b716bc42d90349dfb017c77e8d6f0aca46f402f8cbd19fa34c47f08efd1ade32cc2b2843f086e104458082371aee55ec0b996a31ac93bf67f0805f1a62318c67e8d7d197a10dc37f902d028635942dc87352982226413f8efd14f940b602f8cfd197a0e5c21b8b011aca40960ae85b910c13f8602f8770996748243f38af98b5e216e0d2878e8ee30534512877080bf216c02f8fe1204a32cc21b91d1111a21ec2d787e9206a06943c792cf086e22342d791d110f61fa481a81a50f1e1f5c1cb8af90b52074c1d88c5899673f846139401241e32ca812ccb718ba10dc437888d034a5a7c8164fe1992230dc37c838f23ce483c8354af9886e0e5c37c91d127ee223443d88790d3216bc3f487df263e498c1ed83d9034a082c08882652049216e0e4805f21ae216c8e8887b10f21fa43ef8af91fc21be41cb9035082a0f6c1ec81a5068e081c0888265111a16bc812c78f20491d1e0768746a04b223481a858b18b24a9cb2a4fe1a3a221ec3f48c27248a4a9ca008a5d04522f1c0968b81834a59d257cd1d110f21f7c8b590d719f626fc6488c3719c245bc37c92a92896223476e93bb0ea6) (q (ReplayFast.packedGroup 6 0x11044ca80971ea13a4e06d80c920960e2c13982f49bb750342b585a0938f376c4e38ff69c2f0d64ab282f69bb326e41ac914706c60bd2651d40f0bdd324e376976694e7198c79342a3854648e2468c6070b0359f480c401f803e1604468801e93b75aac06d90e09373031c06486ac932b110433f80cd20e12376303943c86b30d641c548b59bb21ab4a4384a691631bfc39996d7112513d665184371926338a237c4f508dd20ce70b9109097a444a1e3c67b22350ef632f90850d42056a1aacd1d1b76354ca978db885cb0bfc1aa82fa80d71a2c1af8684803f007c0a3806a854f08c41178d4c80f7377496485c72485007e03d83c705260a8400f83172676033c065806b05360b94153808304a21744b394317917655b2153c43f14e6025c04980c1019603349f18251054e4e8481c88b507160c5a172c01f00f601ac1e382a10526199433c82eb077a1c3417283c92ada4cec2b8956d09a2032c06784798ba217a21e4c6e92c4222ea172cf8905ca11e406080cb04a10b96a50950c803f01ec1e382e505260a8445883c90752007c4194317a13a42c418b8ea891af11043509548906746fc45d96c285cb0f1c41982eb05420a4c21f82e51176159486989952c290b9621f807b078e0a6c12a883311620f2417582e50ea20a4c46b809521a61e14acc89951d26276c1b889b891af5b0c8df48b18dda0ef42b94833878e0a84149807b10660f241e78a7290670ef41e7950110650f1e03d94c5078d0ddeaa790431d4a418c85793eb06ed0f3e21f88dc80f722c41e7807b0182555c1499068916350b406580c104a210fc99d93e3012a47b481c88c311624fc446b5593a222385425e9106aae319ec88b49c789763fe246ed33b27c6033c06582550b9a23746ff88c5132a271c4e748dd91ba169c46b5557ab260f1a539ca73237d50b6a1683c728321bb41cf94bd2aad53c606d94869dcf3b9c70a488f8cea223a93cc4af24f220bc06d827aa10b197c97f92510d4242124ffc47d13fd52a657685b315dd50f6ab88684a85b0a4c150906994e641a286dc02f21b5463681c918ca78b035c062838aa507385425d9106a31b171ca5d9114a28f0e2ca54463b85fe0bd431d86aca24f0d6c17a51058e7e1cb287fc4b509b5212642486dd0c2143f63039018a1c30c4482550db89ea06fa7dcc20f1f7114062e38500a0e3181c7a8918d0d594066278868a9ed350b42d04501aabe43ca153ce0b200605f47b44297905e14020a4c149052e0a9ca784f77a7de110275dd0711d753b9e88884bf22013b4e80c84bd20293846773817f02fa3b4a707ce0f1c2212ec25f91049c1f43fc70784bd21f9374e7bb8dd2952f5c7454b50c789fe20bc40850c19f024a0c6e84581ac5e05342c04dfb9bf6430425e90baa17b449c8a384bf1c5541ee85e8dd29f07032415d42b7a87a0adc1a090c699af346c5908cd72ca6365a7bbcf83097e3dda709c6ed0ace46fc1e64e119c2212e47094447842e111a838c4bd1d5d41b658685b9162d41a64d49764913b438c44e8e06a0974a64343435f86be0c427a8c6870d1202642204ef9a03a38ac0be8f869bcf379c82584bd209137ce77c817b1ea137be6f78df29be337cc83984bd20f537b69e5846e81a303446f64defa0da12ec8394ded9be237b425c8dee81a3034425f84bd20d1034606890709f2343c470584bf21b538166cc85b91b590f3e9e28087029e0f3a700d0e11c023e44702458188fa16028a7d14f218a1ac48a350d59c1643c425e90e69b13362486a57678dd611babb2d1bf079159a6bb290d89b272c346c98231172543566c885b92cd1380686a84b91c01494e06d9252aecb381c25d90e2aec719e48ca536b8aaa1cf49d0974326d545d68ba8712aec353a42f4523f8e7a447c2a7926f2e8648fab7ed7432df95d6e04285492eb5291e99d8a46a3eb2dec4c3475fa3ea1d7c5005567a9fe559c938575f84fe0c82baed203016a15442f7575ba702136c332945093fb584cb029395027205144fe575984fe4aa2babc4371db95d56b02848f2c220aa4001575383ae43a2ba8c09701260ceab16c097012658b419c5731a862480cb1845dd82861772217d7311695057e217815f07b55d2e59e85a918751e0e3c186d2a30f461c5a0517d8846050c8be5745818203341c5572fac2658449b6935eae53584c247935f27ba4db2b81ce4309b546d633b91b4ae031cac53c56e78cb218722c0c58107915ae613f86e0ad6f0c0498f56afac0a4e54b53c14b027a27f2b51d605272a052c09e961313f95a7ea4e89b52aa53cf679e8692a76711c409693b2ad1f49cc9cd56898cb247f2b3ac5ab165959ce2a485e892ff1a3c4bf435586aa0b3a0b9cf8702e6062c73682152ce33cc4715817f2039560eac18b70acd719dc26e55838b5634d290cc5ab1b1d0e8601284b0824705c40b981232b05001eb17814d000e0e8490c565ba45a12c2a9fc1d7150539d68278ee312d709fc4b545fda72a584c2fe960496ef12848734b1996ee2c6473a8d488b031bb4a9f41b1884606c205dc6fd0b01002605d8008acb319a431153218cee4c82075c60501d558c62a78506ac37064cb5352a582064a9272ac08d1ca9583603196b89bc704546f1474f881e0672289c0650e9d0906033851280f30d1403c40e781ce0902414c70510511e4e10587928f5b) (ReplayFast.packedGroup 6 0x1b942b3931505860b441638069083e4374293835b000612b4343931300ba13e440842418c020044205805f00420f0c1dc83c1029e04fc120856f0dde0adc40484fd076e43741e7c33b061a0f3a1dbc4c1076e0be2260c60105860d6c32289b50d190ede905864a856f462c31f8e62848300441dc840b00be008485e87b50ae214843729334838b16a40e28431086e5c1a0e2d2951949008600882df05d20bbc2058409056e017c01083b70ae615a42b386e90dca008420f8fe90af2476c24881c5087e189445390dd0c721aa4019825d04fa1a04260954704811306238843f0de61c4c4408815048240e4acc84f51b8a18549668e550a063cdcacd85330982131c24e857f00ea37cc8e28f5a8483385483190af20863c547b6910d1f7a441c074803b0682042c1038240856f004416f82e905de102c1dc83c100be053c31283a90c0243741e7827d061a19442b786350dde398c31e84fb09ee0ada3d3ca9d15ce2bdc58b906d03565572328c5712c9e1b948c586810ca10f3e70995b2878b004420583c50cf60f3c21f857908e2137488b43cf8e7e38c21e2c011078a0bcc16e83cf07821e0e2b986e529c9135e0278576878b4b041e244639c2241ec6e343c58022102412a83c5079f004420591048797403c80b84bf1bc10f161e083bb8ae6476c2b4910902e2371215bcde71bf637c412f82b70f5e1e9c1c4804124f90e2675d8dc286ef4f2c91486cc84ef1a943c1401f905e49e401888dc802309dc0089585003e09dc0a3842106ee4f8c8ee819c86ef09dc0a38a1684ef0ddc241801104ee0e249fa8a168713007c008827706ee108439583bb09ae0e221ddc37704ee1244a6c83bb04a60bac06089a907950eee00f827708420e261e78a1686ef15e413bc37709060044447801f06ee1cac00888e5078a01641c482771946007c395801111ca0f141bb8059071209dc1dd841f0842017c02c8471087e137423180310a9e5d74b0e959288c704fc02c870d08c64fd401943898cd6487c890808705c909de1bb8059003e0eec008872b027e15bc13b9179010e03041c488d70da509de1bb801f00be01641e288e50022107c210872b13b6448417282ff1c6a02d4018915704ee5874404853f0d0d276e00f8421083e23941bb83c50022276c6ec86bb0d92463417a4dd988e2017c26e8dd9105e3e0c9924dd9887e564a4edc3cf2ac5137664d9547033248d21bbc377003e004420f973086ef007c210814f083e1cac00883c506ee448405a813f11ca1374713808722ae0bfc7a8853f0a0d0dde00f80110cee19d41e2842104aa053c21f841f13b6551c6ec875105c20bc404380c527220dda6ecc0110cea007c4ed95470cee0f14735805f029e04fc472843f083e10841e784411bb1276e008801f0cee107c2109069003e004433a83c51cd619dc02f814f027e239421f841f08420f3c22089db1bb337647a8868506b620bc17a86c91c1d376635d8ee693b7053c09f801f08420f3c22088e5002219d41e28e6b0cee017c8e8888110861bcc20f8c9b246a17cc4ed8f510d0a0d6c41782f50d9238024edc68f0d7a56843184261a6d60982472c01f0e56107c008865f0c021a8497f93c306b6239233ec04f010d135e0279179225a021a1cfc21502490a8e469907113b5004600884830545004600f839f078a00421cfd0191bb20a8c00f84210e5619f470b839f09ae021404189948cfb3764151801f083e1084893867c932b5d0c12885ee8cfb007c1dd9019083e10840a7813f0ae22654374867ca24f1d44b364317829e0c5a6eccdd90021385e70b83ca873f007c20f839e802300442bb829305420f226ecc01f0546107c2108147128e09546ee8dd90ea243d426b85069bb347b48844995932a3762838c6091329406686e901920e20a4c1508002a0e34064008438bab220e2a80cc01f083e0f14151866507761804a8f90dd1d2716048df467d9d265aac33e9070873f0f2c375839f1bb34384ac88dd89fef5bcc25948b5a5064402151c01f05460f14188c293054248e2151cff720320a8c18888b5003e107c210872b028e328c39286e327d642fc825917f224d4fae39585ef0bd64e8629192c989ee5aaa94cd56b1e0922d645a80109bb33764a0a82f4916b0a8c45a801ea487160401950718d0e0d6c83882f48cfb19f49218dd8916b1cacb508570854722d415152438d020afe94c82bf04f922d618888b5091e19ea45ac3112032007c20f8e170796053c0a38ca31c4e0b9445a918da2ae500a70bc01f083e1bac1cf90e1018e564470b941505ed0a8e00f8011028e04fc0a78311083e0a8c33d8e2722ae3d444dc808711693fde9b183ca99471cac0a391911945004600883ca862343741888a17aaf615ca188c01f0e56108420f901907760f1486e8a17029e0c4483282c3029e437450b86011fee15bc8c68e63294613b427b85e7259a17ba7fbcff720d20bd2188c60121ba22ec8c6868706b60c44ac780c72a29463632086351c4d406600f918d203148e61e48572a31b4fbc1508293078a45728a3c3c90aed406680c83cb27de535a889c2571e81411e8238504a21310fc8c65071ab223fda834c751281e141a80cc01f087e10840a38ddd219e095421f878509ea40e4a8591ed21ea0bc42d5954f194d3fde943838b020a141a71ec78521ae13d471e8c9a932b))) (q (ReplayFast.packedGroup 6 0x1fec3fb8209035206ac28e884f0fd21f8c8b5931f2d8e0c042e086d7107a3664307969908ae158a1e6cb6d045e4824a7685af0d1e16a41ff8d0e84c301ec0108ba10022102420583bb053601ec21f802127460f045738ad5153a16a458b83bd164a2dec1308cb3161a12c402f81d709423c421ddc02100f6197414d43b786ce4a5a14dc07b00422e8414d801108162df46778caf08122bdc2d48d471fc234f214dc02100f61cf4afc802100f62e841de829b16a232a4655819908e216a4b458ca485370044010807b08122e841de829b076e594c5b880110812008403d83bd05362e841db8d67206a069498f83012ca606acb4b8d32876f2a3c5658af30b5247bc576885b10f10a6e5d08ce919d6066423893a32e0e05661e093aa80f7008403d829b070a0edc0ac83b9016655ba0acc02100f6590418083130022102c357840907760f3468b8cd514ca353458e8a690dfe45641cb92230fd61fc43f487e311321fe4b0483db23963dfc226834f02b21474b2b43cd804201ecb20830107760f3418986af111a45bc8e8851d10f622143f487ff089a112c076834506f21f3420a89090832268c9204415992e27244e6915e879b339c65383c58de61d6c98f43bb8022102c1dd802100f65904180838505360edc20483c501665bd41e68237089a1fe43fb87e922d64c7cb498cc6879b2a7456a8ed12ddd0f166578cef0dfe4c7c3f888992bde1cd439982b71a8d0eee03d80212c820e1414d83b70022102418080b3077622348b791d10b5e1a3c44283ff0ffe113411b8233152d0eee446916f23a216bc2d9868f10f60ffc3f48ce5263e32921dcd5772c790d560888792862f533469f42bf86020694b4b407ba58201ea061c43f222d01ee010807b2cd60a2c06142a7854e00ac11b8ba481870044205926b0042004420480c30782476c3798713110a1ffc43c916b04aa10fc0e2916f23d61a3c15f959f201a3c5c1b382ed089638640bf94a8857f095417983ba8187030c145c4f32889030e008840b00be008403d801f087e071488b843f0042004417992fd2b2501ee01080110812197c97f92510d42437484290b306b613b4279854b0aae1cac38095d12792037403d83cc80d31d44281402b95ee0a9c5be4021a8d601a401080110816102415f802b096e0ea40618b271ab2337c691828b25822eba145c5a9045e32cc6d840c3aa8e0ee418b8355078a1bec3488edd0be625ec4488893112a213c4288755290618c4317948d008e097c061828b0f5620121e2ccdd183e0e5c1b89281289a1fe43fb87e910b6105c2c58dae86ab34845f186911dba467ca46431786aa347418b8c1c8773355c6a98caf17e633bc3488edd12f60e5c44888950fd21d5497d8414862f291444c42bf80d2008400883c500570a6c20f9419005626641dc814f062e1104b8f830d057d0f1600880690de61024210847909820f1466b91ef22820664a1a887b110a11c43f487ff133a112c076934109ba4c7c9d481cf16b11376572822f16d513066568ced15ea594c69d44798e2621e48b58edd246a0664238899d2d160712210c6f31936108468f8cdb0b323552210c4210e2622143ff844b06e22f3c2cc8bde884333ac5798cab2ca634e21e7c69b240d0f1e2389482878b10ac2188c9c864f06ec220431b818e26e413d42b78b5e1a3c1ff429780b20144b36406980d24edc01040e3820a0e2a05ac38b05f101a60a6801107820ee41e180210816038c24180b509fe141c86e84f10ea201a48df40e38022102c07183c1016a0082071c02109065b5401040b58a92441204ed16b28ad011670c817d1ee10086008840b00420adc4ce80110816008433d8409075202d414b804905da0b9c16e843f008a11c4027951109ba021c88590451d5242c483389b904be4bdc01e83c6808b10fc19390451e2e3aa485890672206011418d80e304be0a2c3d4876b03b60272193d3ab03890a5e008840b0042017c14b82b788e210fc26e9570852f0a5c05a8011081600841e282b709f215146e096aa856f19ec86342978022102c02f80110816008423c40b58022102c010840907860ee41e080b50092012c1bd80870182017c14b856f28321104aa442978cf60a5cba340b580220f041e1840b004219ec19382d722ae0adc028960f00be02d407c89b9218e13ec34442b7a2ae19ec02f82b700b250641e7880909ee41c434543cf905e4b9c344432780220f0c20580210cf60be41e78093250e0c9c1be904b0c0e18248df43cf8022102c010867b07860be41e0842100560f3a23cc67b056d108633d805f056e0164a0c89ff20e258741c5810510110ade282882f0f6900861e2801108120084179804905ce0b7415b8421029a07ec1e6824d0dce1bac043801d26290ade008802105ba0b9c176840905e60f1402482b7076f107c19e42b7856e0edc37386010b024c521dbc049079a1cac1db804f22f2021c07d85ed2cc253a21dbc60129c615da15bc04b23220dec04380c527220adc2b785e9272653a215bc0c9018a251c23c4021a5820082120c5310ba101de27e917b03f501a630082c300ed008612093630022102c1e2824100be008403482b7099218042b987830dca13dc16882c70c8e206c1e6841f06b64c4a15bc2b7002107160e28784856f15cc3c188090dca1bb416893352de60f32034c6010aee) (q (ReplayFast.packedGroup 6 0x2914b7795af1351293663883b9185a2d1cb4e8c3c948b1e1459d95ef168918563878a1b09e64944379871310f6213c2b2968b26e24e4c238821f0e1a4c3430a42b79efe0adc6ef4a1b837e1cf437980550a9e1c4c50d8a350de61c4c43c916b00aa29147b5868f149929862f98a7e949b4d4427a916e948b1bcc38988850ffe21e48b5887b0fd21f5c2a7873d145629f46a1917119c928ae5158ca4943722143ff887922d621ec3f48a1b2a0a29f46119261185128d62a7873d0d423c7a515cc952ace2d5250dc8850ffe21e48b58c2b14fa312a02ad3f50a9e1cf4279872d2346140c02a80ab06620cb43699697143606f435241bf8de60f04389887b037e27fc2b293850b5e566444641bf909e4a9c0df924e87831cf4b1c41bf8aca13ccb4581bf08e200b41e0860e91bb305c5e58c0311ba303250bc68f1cc5173e279856509064dc49c9821f0b9d27fe4ff85a70b522cd24ffcc0d0b562cca4fac601137916062b289b50b025a2a4edcc0d17b2533c60049bd8aca26d6a5193850d1e5552321d1d110f61fa49fb931f0d1e190a4d4c2332869268e2da8b8c933b25f4b76884c9333015c978815092a7254c1ed497390f622143eb87e90ffe559a489c3011225258e44c8f7e92271a3ca2a490d8c022802484cf5908564ad2478c3012a992396827838f2a4e4e6ca8184311bbe467434b820f242e4eea46ec5f32925235e2f992d290bf108c42f400d87aa0032453c56729790e9e1d38ffe910f00446fa41af811a06ba095d4d9025509d60088274907b018c6f1481ba7f226f212dc05104b511dea068476900b036cba0400d869a00323f2d13323b51eaea5b8bba8f531fa498243558a3a0d523d3d33b0aca28023c9d3db29211dbe4da94588eb7061c40685ea8e03100c87a46bd81b61f92346c2cb07f5197637496a70aed19462b993291ff918562b2861526f109a600c814b04d1192eaf5816e8c8b171c87990e321da381c25e85408c7f088c3c7463d988208fc61a463588e2569230ad34f1ed10a3627994a32d5614c406c888680830104703828d0ede215a2fed289262d170621f90cf21c611e627a90d70942326a21ec247049e1a92210c21502e9102e15790a6807b097c97b803c88131cb40fd824b0e7d029e0538f7287fb0c34b3f43c992e6141a188c3110ddd0e764d0816911e217ba188c27d11750a9e40683fa85471804453414f9fb63d2c0be8de880435584b90401180420ff41ce82a3002104fe0638558802300840088f8f054e00440108709213e0e7420593ef062204fc0a7814707910c460088021213e0a9c9f7840b142d0a9e010951d00210a4e5d185ab0b4e2e6a0b4c9a10a050046960801080d3128458040118042526c23c966b073a0ff40b48311027e053c0a380110812170422083c900620a4c160827d0de210f471383010e561e9c03484210d92137412a85c72abe0a9c80d4479862200841fe949b028e04fc0a7840920e2170414985fd08f10c4601083fd06224e5a249c4930c41181ea9496d28ac7030404340118022159499d814721b604fc4b1856287931104a2786ef05820f22237c2c1058a4382150c46f006506a6180922282d305a4a4d802082d351ac0d481690542197c008870b059228e22c0c5f126f5155e35f8502854316042ab82a1052600840d483c90b8204fc2b945c1881213022c0c55705420a4c0a3923888df15ac23745578aae008494d872b073a06a4999939702d2053c09f89310812007c2608441058209f4713858100d31a0435e86bb00d20bd22c0c4210d920ae2051c5c70145158e9cb813f029e11041ce93330aca436c8df82c104fa0c3c22e957f07e2088c9a9878e8aaf243401044c18882490a0b5d4e90ba2238c0b5445d9f8656fc2d044218da6503c17a440981965894b10816f2b910f1e4bd8a2b07a505a6010839d035205a4151c70b05921804377944f028e4374abd41698352008426082930542155c13f8a3502d20a8c09f86f30e2221ec4278409210e27fc1e3803288131bcc388887922d622043aa887b109e102422e897d0be2108474942a382d209fc51a914708e21bcc388887b110221e4427875522d6185c204908682d30f2451a839d028e451c15181692586070c06b821d2b924382204c5630812346c5d495691641158e5d38d19163e5ad46ca45578aca13041498021035228d41ce84f327264e1403593530dc60fdc1fa82c52b7d0f1e21083c72bc513762f394e91329130601081a9272e04fc0a7870f20e2588423cd397028e053c1ce8581237e0b04a278a611dad108648985a91499105630784712bc51026a978691291a2f721e6d2110d0d0f062f8806a877f17cc31843bd8a625aaa1ddc69129190a6eb8184fe84c316a45b541c5ade20afc8ac41a987fa00820adc67702b505662a7948b216901ee11b822f17490086a358159004227d403d41598352008403d80110816551c5d09235077a326c0cc8471274605640e241a980f600844fa807b00422e84130829b0022102c1dd81a9193e2d6c117844d0b521fdc668916b29e653bc15b87348353098414d80110776008403d843f08160f340d48b3927460efc1e08397081208a485c85af1bbe2184448889902f21fa43ff89ed1dd5102637f87e7241253bc2c585af0d1e0ffc5ce41a9872e1bfc2e9822f089a1f9c90494ef0ff2) (ReplayFast.packedGroup 6 0x11c437993c08487018c121854b210a474443d884f0aa6060c13b933b09e60c9c29486a50aca5512294c4f32676528c13d86890dd20e048ab85a503761104057932328390c9e27986bb29461ba42f885a525fa07a49bd941c84ef018c121854b210a10fc2a791d110f200442e785c70c2a4452121c0630486060c9d194310493091412682768487060c92d801100c61c3c2e08243064e42142088248864f018c2e082430022197c29442438b82060c92d801100c61c3c12191d110f2421438683270b8e18548a542498e1e474443c81830e1a0c9c2e3861521f1090e0c1814329b2170492d801100c61c3c32f8717096221e438686430486092413b872d0d721b1c19385c70c2a1e5c16f82f31c52451489a914d2186591483e47978e2e21e400885c70c2a43ca321c0630cbe1c3c0c1860b0b82050c386871710f25364258925b002210fc3a383270b8e190c2e7861505e620ca30ad3db254e1852193d33b09e61594aa28e1d064e3da2321c5c70e2e21e421f85cf1fea434486693db0bb24a9c46e45cfab32173c9538a648b83004403181830e1e52ac8f186770822171c87c93db254e493494e908b179514a6387841100c6007c2e043fd8fae1fa42c042778e5607bc281809909da09da1c5c4fb043e276a031c5290306018c21188a7058e45eca4e955324b602644d782910c120ff2163c8a70846394c4eb8963027a26bc51e816d861a1652031c52903061c3c3d5806313e243740b685450aa20e2c122917b11da48440f682c7150215ca1c5c70f0a521eac03189f10c0205b42a8838b0022104421f86f3219e553c38a9599110a4a9c3ff87970c8630d20b6c8a70e1e060c29487ab00c627c486e801124b626bc0169065058605b4122824d11da484490d416d8e1e104429485e902da1bcc38a88850ffe10fc86785192b324a9c3cb49f180221044305906080f30aac13692ee80c714a42a484b70e1e00443d584110306120c8ec93b721da3fa4b3686e91eca07ac25581e500c617a47ff90a71f6e16bc100808d00f20a3a4edc5030d0a1a2c05488ae8f571eac29481830496276c86e8601028646f4a6c86e526da0b0c98a9465024a297c111974903e9276e29481830496050c8de85790dd2276c2a292c893b717bc2f4902909f60ef23d5d4ab030519c6374844103764e4a1dec3bd0d0914a600885288c7713c40194529830614a4387873f22ed173e8a092a91e151666148829d1fb228f2294c70f0a5210440c1859926761594279900727264e1439f85cf03761cb42608f772b4e5b84b3d830f294645e4291965d233618ea2ccc70f0a521044a1292a70e2e1eac31285988a53060c387873f22ee1c5c0c194ab14d2180433885650a5119c638b8183295629a431286f3028653642cc92a714ca4f6c9e084710ae227c437284ad2d0219c22ccc71710f245ac4ed85a717b62fac2cc8bca93b7276c5e44a698e1e060c38687ab0aca13cc80393931c3a06ec7bb47ab910a1ffc440875510f21eac9538a652282314463e94db1911299644287ff10f61fa453285a7185630ec4f68c4a94cb22143ff887b0fd2313461689ed18791eae3d588dd0b4e30448b88bd8949b17f474c4a459c1617f474e4149abc6580c278814888ef54b423b4a2b8a9a47c250dc8a7135d285e13682f493e3036c276827b135313b429284fe92c7052ca65452989e614a470e48e59176114a437c86f1f723cd2437c20704163d9a400c2f309b11f3602485048c2b4a7446e436586ca1a1a2c0d2712d8229720c1c0110305082673d862b1d650716885862b20cd06fe8ac91ad2c11069e0e294a30fe21a3c4b14183837e1f34189818304121be47718713110a1ffc2c097530df21c4c43d88790fbe3b8c096904f05060a2430a87e912021f5c9fd838f0df210dc321931f24c6512c1ed85f1060e069c438883d0f7518562d491db19c9160637c8713110a1ffc43c87df22d621ec3f48ee3071e0c4c3c2944b0b0220040e291592de2214c2f9913f0b1a1852400cb6b11f623922c0c6f90e2621e48b58b5d10de27c2104c183276a08242c088012e2e23be4b991d0900316043f48785169e2d54446858b14b918f690792708b03213c2c04209991e2d448e8940110f6221409685a90fae1fa43ff91db1455060e3e68313037e1bcc389887b10f222143f4916b0fbe1ffc40081830c7a5d2c8ac96f1085258241cb8209089a112c0328265068e03b43dc81cf16961a5c7bf463d89e607146219527142e18f20c1cc352df6541432181a503052006379871310f245ac6128c23085652448b785af0d1e0ffcb8a47cd837e1bcc389887b10f222143eb87e922d61f7c3ff87cd254e56644008ee3135211340eb88ef166e239611f88e493532f4c9de886f8c02190a400cb2b178a559c5e147cd837e1bcc38988850ffe21ec3f488790f2e1f34a82886f10025bc421496f890df1e145a5945d16511f363f487cd038a2006621925d17651f3642d8c348f2f30946188c232a4a2ec230acb63171a4564b78960902be0c1c0868796837f06fc50d861513521abc18987cd0b561e144468ee90b662e323e6d1d1110a1ffc43d87d7077254cc446916f075e1474437844b089a03b41a2820526820de47ac87cd139a2724400486f99ce329c5ba8d3f035621ba4d4c6f30e2622143ff887922d621ec3f49505149a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f0c6b1861f06260f143478a0f14163594379934b22de0a3c3898343042222043aa86b30ca623da5e1c6a10789194e2158cf08c3f17e46af83c50d1e2fd40088c57050a187c65891bb1a49187e5fa801118ae17e46af92a72dca35922fccb4f2b822fd43298d631a4a32c432c85f90c3e0dc40088c5704fe46e21e2cbc31aca004462b8bcb17ea0f149538d5e878b4ebc3be8bc31aca32c4678830107892f2eae08bc31aca1d1c5e2c70b05920a8a5e1c60114e6462c7314bb1ae9a3caa5d2c57f1f0d2ca6945866316511a3637686e50d192ca637291a504aa1c843958f789647309c1428bc68ac7005c2b14b1f83da109258dc7ff0fba1fc4ab34aef9a6235bc6318b8b19fa06ac7554ad19a6210ac67e42a9ab9a311a14cc2a9053200ca540ced31bc929f62da944894d31b8c37595cb2b9128e681c90d288270d0420949e78d7200da478d00712191ed685e932f0f69237651c8f28918b1b7447886d6900b08a4ac047e5a61620149e4462d850a18b23c5c28526311dbe6f584ac8c8b050cb80824b03f518b60088c328c2b1524b324501a37a1b9439344a3aa7626e478186ac88d32b442188aee88bb0c2c19d4459a17a4bcc3da4453a01e404425d8de087eb292c2599229291d0fb60fd8ba503f109667a2844902fa37f20bdd53b1e8105860bd8f7a814712cc25880c90f1501ee01284b080572c7c034870f00564174051807b21e9028e87a83d100920bc41758e99214e40f4050c341164501ee83089a320ba15c4a88825921c6171c32290f30d76028478c4069805601ec38592d90a5214044d1806911ba4ca40b0857080d34b64034407b805601ec05190610a02268c12cc3d1265218fc1f8845d25f2035c1c0808704b255e2051c02b0e1214a43848a69135e028a0b0c63f0ede47041f840a39d0e05444c38efa80f701a45408572805700ac87a82e105b60b5416482c1135e40f48538e0707a209547ff96ad00f604b474384b10146438c12a8fff0de6171c87985411e324f6c6fc84a123d233fa051c63f08b21f947b2810902c101ee7ff90a71c0e3c3c251812107da3edcaa78e2280d3476c280402b8146427c28082c9058211a487189af04aa3ffc0158d9300f601a458d40a381460b2483093e70592418438482c505820b8416d82d50d26185474384b108a6279cb1f959501aa18b4028898708860fd2316c0d50d260954189833d066e141494294330d02598c7b4862d1bfe23142a0872f1c1918b6a5d8e091d36400431649e785820b2417082db05aa1a4c30a84530a0e01444f3445384aa41843848a7d08a5185616a82e105822ca430a8bb096530b04437c49122b9028e164906101464f9a3dfc72b205207e41098ecc8147028c16486e905b60b841628b2888a7171c1e8849108a6042408c811b23da21bca5d8e09215240fc0b08f66898b149435640a3858226bc16482550cf61c2417082c507a229f4262857325f23f0c3df92a301452ec602e800296474bdc2094a7f96462ac24d1c6e514fd128e7b28e0707a257c478784a302164f82310c02d00320aaa2bac08704a615d22ffc6212bad0d1e2ff8ba70ae1099613283470f7118862d989a28bff17fc14c8620974f1ba477788ba974b084cb524ba3947a0cda5bac70b20b511a65258e43096211a42cf482b90563ca25b5ce432452544427f4b598e765cf25a8c7092d95236633488d9274e48b4a234a338bf65a242fd848f13fa4f7415288bb0006154c5194b4f8e161964164947d26352d2e45386e128d24d7a2f2c7090caa179440c85f90592510c850845f287513161ad82c50e1214a482584c52b924ca42b9811909812cee1558dc923e520ce3858832966f226493343a58f56523213bc6ed07460e94994857304ee0542012ce8700492cae16a82db0a8d2ca6825846f164b4f2417a4b1f8e1614a416488a714d222ec01988dd0ae52c76a8d8734817b0e8c05e47e58aca18fc3f29329279a464c04391ec95eb203c4d74ad5819213b42a282ba952f2a5c4574acba76e0a5c12144c5a13e1ba42378a8084df0e8c160826f27be131254bd393037641c2317c68f0c5d2a063848a7f8dd244c231fc1210c7e2812150d3ab029604f422082a094fb1594457938527261bac09091c107e929b62789602935f229c4d78491029615e246ec3a502322372534c01926521bb4ac44a658be64ff235cc70b05921ae228dd18b0a36141251cd24929050d664dc8358817b0a4405e48afa70a528cb289393279a087c4574a058aca3da24f8c68f22d9276e9c284f30779237616490c880d713cc8d1941d00d6006c07c427b89da09ea419d0c90232562240dc58b29211eae34785de8f2f03242a690fe8d73197c51c46a5aaa2219a295cf510d1614ac5024643861a11da30ac0b1000509a605682688b8301f42e0413b82765a7a2e7c2cb2b1117060588145092201722a9c47d0b9213c46f64453917600cc229847d0b9213c49e58c92865743f423e84f106561412275d5e109d603722a3c0972e2114a601683a30582562213bd41113cd090e8ec922b276d018e008848323b24edcb36975b244d00de0c182430166108c18980630d5e07243878011070a541c246830b087e09dc2a585470aa64bf41938411010e382c8558e9d21a60d0c01b43278286206a01bc03714d909de121806303060e14349827f293a) (ReplayFast.packedGroup 6 0x321463b91d110f245ac6214c858aca15b44de90070881310e6368c5324c2310a14bc297276d31862b2939e98af15448f8442f885e15944c188a7128e4d7c9948471190a06640c1890d191130d6028811b03ca0542619cab7158e305c55a4619ab9201141fd423b8dd218642bb416d8b7235020a4d60309e205241e1816d04752e2621180b317121652612c6f522ea18c200ec031003a0aaa611c3670d1e4d9a60fc27f1dd9305e215916e97fb10c49b34bf5899654425e7d0810fae1fe437f838f0faa20d43ef94fb237646e445b94c1233a43a41a7836f041e15ec28e85d7106d2f0e297852509b12eb69b485c6823f054408f857094db13cc21b8a6d0d1e0ffc34485af0602472c93f931e974f13cca5183bd2d56168c29296df0e591bae375935c876f46e41db91ba941b1c0c218869126cd1bae27987e488ff02cca0e856d09e6528cb8f86890dd21bac371830b272611fc506833c971307e41808fc096ff108c8e89275085621ec44282290fd21ffc96d844b06ce0694b95848c883749c43ea92570722108c2ca869306020d9c20d8f09034a08a496d442988520eb22b6c1bb0ada4e4a321c7092a6d02b6211833d066a02b43214aff88560eb2536c6ff086e1ccc44887e9263e0afc9314a2184fe26324b5c4fb0b49237e9e792b288ff554c46f859e853321fc09e847f0bf63bbcb09829902da00ca23fc47f14d921feb099754908f58445d3935e839f073c69043ad875a04b493887d50fae495c3fc887f26090eb6059842313ae07e411483ac87cf49c44b59264839f073c1f347718aca28620e7cd5708560ea442383670ee24994a9a87db0faa0c04420916b039e123460f83711b7a1b5caf486111b711dc642383a91aae28843b88c1f2a320dc46dc95e91b791dc63b8884694430ea40e748478752355c215844b143a1fe43eb87e924e24c14096830104fe073c2ca95192c0a36e20e7cd570856322c5d68b1b1132211c938940b0faa495c0e78a5c908f04b46ce8b1d0b72476c6d74669885602cc33487f90fae1fa49388f7514b919a6ac0928104520d9c96d8693034a58a222ac66928cd0f9e0088c8a87c3551c01b9234877f4374908436386c6455c82542a187a205dc0ae825902e23dec1798fb30316387c808817f1e4505c625b80a32a2212c4914802f02e2430212cc177096e09640519511096248a401781711ba509660bb8f7b1f66062c73690151e4a05fc710414f8a964834241941281a7313463f837117750116379801105ae0b7416882df055a1c4c44088431442100c1f083e7058201149ae80d3189e0efc347869118a61b3c39e8c4d0b4e312c4b3819881a7004437987131102210c9ae80d3158222e4b1d83bf092e1a3c3488ac50d9e1cf455f81990b5611c42d38a8905422af2069c0110de61c4c4408843110a1ffc4418847029e560412c83bf0d1e1a4462186cf0da21cf42998c3d01a61cbca1b42598de61c4c44287ff2b024d7461f4045802231440228ac2829f08a412c8237045e053c7a284551c3101160088c4124ea10ac0224a21a6ba1bcc38988790fbe0ab401b8c4f185e582461f48f78036463a3a6d0111bc212f480b46538b0e171a30fc033130e544a0a5c14b117510361128916828334bc5bf840d028236048b7868f0efa004430f440d828236042068b890022194a333cf6324e110360a08d8123a221e48b58bc323d616bc2d492bf1ad905063338d7502822bfc697874d19f505066978bc30cce35d4007926711321ffc44887d717ea32ec5e78b8911ee35ec0a08c6121023ce45fe4141979e2e24510814129ae10325fac00f179e2e245248c610cce35d45e188f71af6499c448884f25424a2c8be84711afe1e2c5fe4bcfa16e199e697873b0cce50a465d4667801e33ec39d86670b5e16e42f585e7284235b2333cbcf1712377c44c8b1b0ccd2f3e39d8bc319f6547465d8397001e34bc5e58a7915fd2f2e0ae93f310c21f8c2d787fb22cd2f0e67d842b1a5d2dfe2158cfa91ef3d3467d843f197610dc47b90ce87b31bfc1ec95412395283e1c784312961282e21b902c91ef10140078cbb002231842078aff02ba19bc69788b704fe4d723a6c237001e001600296928ccf004463046539af631849538bfd0ca609fca988cfa8ca71c3c2ca861f86025baa007c653001e34922fcd3890cce41dc27b931a801f003c678458d8e2621ec3eb83b5025a4e62007c00f23660e44215858d1e8e1ccc13f889111321fa43ff8b1b2a9a4a045bf830106ce0c542748bf48b1b16346af800f1ac21a3c3488d630bf61df4180953504fe3f747ac8d648b1b003c6b08a0f141646cc6788d25094a35942c68d630e7217e41428f47143a1a3c1b3924a8bf3003c6b091b319e234942c68d630bf22fd22c6c42b072217cc76e84652d7a224444c85db109e1f5c3f488711636183c93894ff021e115c2c6874d0b5917e65058a0f001e35848d98cf11a4a12946b2909f25c232c434791bb1efe09fc44888990fd21ffc58d905508462dfa252c42b24ea3d64953916f111a1d4c076820506961a4482b43c5a80a1292007cd250c3e003cb728cb0801f2f0c6b185f91abe0f143478625141e282c00786538022315a007cf7f11321ffc44987e311221f5c21891bb071e46dc9cd844b089a0a0c144919d24e60804b00810b06da1e1c00787448c3f)) (q (ReplayFast.packedGroup 6 0x28e84f96db0cea316c63384a1185a189405186f48cef1c0c348867681a731340a78c7f01a631f45dd86fb0d221a9ca7a44a9891e12a237ac8ab157d053e0a78c811156121484f8c2d18ce313421886f518e24094ba782588deb053c640909f1156319c61684851fc20962069c14f19021bd406987070e72488432d872281a7313437a8601029e32043318a57185a034ca2694a327b51bd66268bbb0d1e1a8463f80d3291a21b43ff928104b11b463478bfc8cef10c4a7a463fadca32021c3c71310f622043e18755064745541c3948c829f0c8c63e814f18fe034cb4d414f864631f40a795e918f606642388947249d053e1918c7d0dea25dc38988792356053c62d8c8518e25564633414f98ce19dc63e86f50e2621e48b58977190a053c2a58c710b8e4f6c9a8897f21f10c8ea0b8c7b006e505c63d870f0d723204305863f064627d463e432398f618fc4b383228c7f320463f863f18fa4f6c7a4463f98e225dc385860123a221e4927916b11a223c43768c6726a21a3c343835b28d90c8e0cc8c8083b318fc1428371064607640ed83b483b31f5c3fc81d9150518fe14287c50f8e46a43fe953f0769115624185490ae2141c2b292a324065d820eacf31218a38ac760911703aa407212cc58504b223f4688425988aa004461e863f04b2345a31fc03708ab339c0088c3d0b0a1794a7c8d1708aa18fc68891d110f6193c38885850bca53e468b8011187a4a9c5ed838504fe1a4c1c286770a96483449886d10d02543a388c6b90bc918fe2c285e529f2345c0088c3d0cae5964689827f0dea3c7222ac5e5002230f42c289cf0c7e344446c84552e3118fe09685850bca53e468b8011187a4aa413f87108bcb179468b8f8f0b09179668a8011187a161431f848319fe1bdc389887b11021f5c3aa83b504fe1e3468892a717b63cf42f2471199fe1bdc38988850ffe476cb0296151a22004461e92a725523cfc5ed463f825a4edc2c245e5a3c658522c2c5e51a2e03a40088c3d0b0a39d464b458581d2505c0748d130b0a345433585e51a2e1bd4388887b0fae4d7413f8011187a0ed40968dcc8b0b33fc2f28d170dea1c4444287ff10f246ac43d87d70f860f440088c3d01d233d425085fb272a339c13f829f075e0ed45ed86df06e22a0c2c2880b064517960748cf5139e19bc31f84050bca596c6898b7719fd18fe074866f151103a66888011187a18fc68b803701d22b7c67f86f70e2221eca028bdb139e127e05e937281d30044688863f1a2e33d461e8ce7254e1c5c5ed887b1102221442787d70eaa1ffc0748d152552576413f82890506127c309cf3d27663b6224fc717110a1ffc441875710f61f5c3cd89c9139a2d94b238133026259dc22881810e9208342d4876b0f2a38fc0da81dc81d31abc67a8d11002230f431f8d17006e339c38b88850ffe220c3ab888110864a9c5ed89c9139a1bcc1c2861304fe1a4cb0c8b652c8e344c099967708a2061421a843301d2481c34d849f2d61184e38b887b109e4a9c5ed89cf1e763d5c36e812d0266184ca6c8b6508e216640d8463f802230f412c96e51a22004461e8ce719ea096484f8d151a261a441e28bdb19fe22e4361853308e213fca4e84f32c29096631f928b04b118fe31f8011187a2a2433c8cf515be344c64b8cff108a1284150463f9566103c31f4ab38cde344433a8d151a26004461e8c97156611c495089472c292ace4e489cd290621543ee90810873520c4278865109a45ac3488edd1b7e3ca411f84390d6918fe1dc96e284b354cc56f8c9719fe057412c863e908b2b7c21f88448c7f198c1dc843f1ee1096631f83b904b12a261dc80c284b3409468440a382ee057412c90e7014654449148f90908b33fc64b815d02ee21143958ce707724a3c7af812316c9211667f8c9702ba05dc39286e51eca37742b941d583aa2112104c2091d9129ce6838ae702ba327a21dc43b17a1237e43c916b0b4e2b74b498aec8ce3143c1a180f111bd145e00884858ce22b142428ab90a2e2a2455f853915662b0c383866315763d4c37e91a10d1e18042938a730b9212b2559c6fb090a2ae43388ac515122afc29c8f5328b52a2628b86710e76289ca148ab315862b1455b843108ca54acb5e4a278e0e5b2245cc69111ae522435944858a2e121455f91e32e4920ae41595588c472e9c1464485a3ee15247278ac30b5e22e4560866d0c46121414d82e7232922e63388ac51e5222444278a272906125c23890368ce322e428b96db0ce22ae245cca89157a5cb2338c517096e5b3c8428ab9157a3d4c55d88b91586128445384b1226a171c2b288af265219c41454abd91721cf42a78abd158e30ceb748ef30cea288a55ec70f0a2d2ad6a0e8565275630d49c945178a2e2ada0f3c1e72725145e5638517158618048e8887922d621ec3f48c330d1e1a1cb9b8ab506022af4a48858b2751145e56391d1110a1ffc43c916b156e30cc3488ab5158a5244ac08efd0bae2afa28ac5170a2a14748974517a256145c89e4cad8b522e2a655c01118c5090612092af0da5328e02b8150993b00442124c8f8df64d9a577caef23a221e48b593511a4e305c6794c8b8b8a168a316cbe308562fca21dc62d19b10846108843a82473774a4a8122985330a42dc8c2a9887454439781c48b3b16748b04983823656b2217c983085e) (q (ReplayFast.packedGroup 6 0x4d442798adc8f1b1f943c6497782222b9c467887922d625dc6308adc92ef2b6c467887923565564a0b8ae291bf57a45708adb15ce230c4bf825925d616ac3478a8d12ee108c23f8adb11be233a4bbcae712ee2a824bfcae1119e21e48b58adb15ce25dc550805515ba4d443478f6a92ef4a9c28b48cfa3a22b9a45ad09f159d0f3e1e7951d087d0f3e41f83cf0e7622d43318b51207204448bb88cf11af1bd476e48cf95a62b8c54d85a914da2c4a45ad1ff14710f3e41f873b080a1cb44679039079e38642fe8ea9065a0cc497a909d21624a7c82243cf8e76101481c8111119e45dc33183f52b2622d4299847109ee511481c88d7160616a42ae8a9b151617cc1e748d7ad7a2c4a08fc11f0af1233e39d84050e5a044402482e705da39b416e82f30a3640e4822910b21623aa47b890670f5a07f41009709201920fe553811111922abc39d8a2728522ab454f883f109a1f54a4188cd88e248ec2bc483f907e235a464c6750a4e2a9c37e9339216a0d9c347909f15462ff454f45278cea50aa1e7c38f0dfe4852088c52702820444af4826482232ba40088111119e2c042938141119a232424283cf154a46c457e85f3179e25da1e7c11106260f3c56c4977a13e2b321e7c4850a4e050446688c9072210ac50e92652a6a3aac3ec87d506020cfc0ff80ed22d64bfc57e83cf27a504464678b010a4e05044648011090a0a141418aa525c2427c56c90390d1e2b341c886ff29de04449b380ed246e550a467c527119e145c8e888850ffe2b6493a92812c6e3d62467c01125521212293c5170a4e2c04467826523a222143ff887b0fd21f5c9538aa515b250040968ae92b02559ca7f822917022a42467c5fb119e09fc9ca48cf8c16149c580904f07cd149e57488cf0862004424288cd119225dc13292ab0a4e2bf411f85f31122224ca6994530871149e3128ae900221214467843112ee0994955897f0dfe0e3c1e888c915b2149c8dd81112a86590c1ec45278cc61c1c29386010d1e1dbc793497f88621bfc5068bfd08962bf434787f90c021a1c3f496b715b125de746866f154a28849ae48cf959a004438788cf0d4e10145a880688ba313d445a800e87870f0c651439da17e3e2410c85d109e60e724bac237000925c637c947692631cec1dc44898cae2d3a1a3c489068d09a62118268814f108c05346058c0a3f7a46cc42f19192316354921a82d714c40b5417382ee05ca434d66f175d1d6e08c875a8793578c1e441598e7a0562422c60120e1057e382815e901740b436f94e08f77048c7af466b885623121f3c26507ce19aa391cd3106e22ffa38bc8bb076a04b49d246a7ac262d2a1f3cf4d0d4e17ec9ca829f07ce1c4c37b800e87cf57a40a0887b11021f5c3aa83e719c22f541b8948d2d361a3c9d78cf88e234994701827f0be24e52353ca25169519c66bb8cfd171634c411980048cd70994af3899b132e19ac3378659028232f465c91d111021d543538b5323a222043aa869122de3d24b4d932b0b5619c2353c69105322f1ca468ca084cb33dc38b8d2b085609946be86f30e2654c47ac875312e609fc1808367062a2e142748bf884cb34ac21583a904ca1c4484f8cb70dfe1c8c35386750e721e7c2a787ba8d4f099484f8cb70d4e35c23ddd38318461b52391c2650e7258e2388c2650e7234ac2158711170a16ac4518d7115f61cb42a791652e2632da388caff1a551c0e7f0800e84cb099469546a7802231741c78431001e04d42da902d02a6482457d822902861d3a132c14119ee10ac38182651afa45bc34887111af109963818cf70d4e1cec13291fe8e0733dc65b805f0e061c8c6b883970856003c09a80051dbe1eec0a9822915f6050ca3247bb9dbe2bec280c40f0a011c8e67b805f0e0632dc1cb842b0e76003c53c8bcb15f51c0e5c287031af21c1c2d58d7104ca469238bc01118b91c4621587111afa22348b794350d1e175c6b8826514ad1c462dd86a780221a9a381c1412a5e22640088b1b18b91a9e6b88c5d028233dc21585ab170a0eb45fc837114fa003a2ddc73b2d0d09960a0842b04ca2fe41b8928129661fec348887d1af247443318d7c84cb10ac0a0831304ca35f4008916f18ba1a64a988f592e725002132cf8b170a16a41458d68834f334c2188d4a8147099461685bb168e09640518c7d0c0231342d481a718e116ee0518c7d02c631fc1328c2d189a034c4bb85bb0c7f0c344d745bba8aa1234347836710d23dfa132c0a318fa1a9c132863e860f198c52b4265814631f4300888d22de47442d7868f10f60ffc34387e918e20964180858b0831058e0518c7d2362320430086a1294631c497f830101a6096462686a716fe47445a3887b03561fa420c41119efe22443f496f10416456444987e308622ff4b0494ef07b603b4183811104ca1eec3de85bd0b761e2491281b3045e058a051c0d30e06028c64091d1110a1ffc43c916b189a0c4c4b889750d4e45bc8f5869b0d3a0964ac094c925011c0e0518c8123a221e48b587031899028e0518c7f0d2231343888c2d047e22444498895109e21443aa871718b618a463d85f329061acc18284710a66125c81b471781a61bd47468c7a8e23034c4bb8711108e31ea388cf8f014631fc6268c5b0dea1c0ea9782588deb17cc34888911126225442788510eaa520c18284b90d65) (ReplayFast.packedGroup 6 0x13763d580a28133025c04c80cd019e4fb226bc3e718c5132e8f6889d02211316059904729390fee948833c87df026431d43e98af215c4a1f814a809715e4025811e86af0d5c98343e189964c1a1efc9dd0ca10e767d990130bd50d5e29693270cc24622197c4850cce030a194c8092a2242f2192cbc32d5109d689a92292289094e0bb815d094205c47bd8ddd1e4507f61a08876830f05740884151a74217ba06fc01118d50116395917704aa57e47c4802500160474a22804523224d1c0c390bf259a094c247872b2bf245dc012825300b20544016944509ba13f4ae381fd0a9e4fb4194832504ea1a1473186e328521c9416780df09ea418c82190af1d4a1eb488340df87ca48d464d903909420a848248eaf1c3e3f1c89a851520e630a414180df0e9509d6262867f0e0e54f2129c72b22ee57e4129411d808a464439595f922ee061c12a8f89004a002c08e821704325d0c27c84f70ae2047c37280570e4a1c841778a27080a0b7c2e883e521ae326c81c84a11bde0a848248eaf0f9e42ea095cd01085634da08ec72b22ee0954afc8f89004a002c128810303ce1372022c72b22ee57e47c4802500161cac8bb82550ae61ba400a857923b642fc26e84f709fa1a1459486bb0989009601284ac80171cac8bb825500164fd42a7839d1f35002e005872b22ee42fc7c4804527da0cb42814045823a1cac8bb90bf265a002c7c482552bf25084ae396b301960854095825308e2124413a896b065e073c4c3832f2d561bcc37485f10dc65724389857307f621ec0968045109e1f5c938860f1a310cbe30093b084eb19ec4b582c911bd094e08f80b10a0904ae48886e0823b1cac8bb90bf265a002c7c495f90c4a1becb5586ad2cbe1a24196811d028221a438988810a0a140c40a84710a66454c6829116823b002c3959177217e3e2431286ad0d120c941968329012e5aac2fd965f0be21ba499682550a0a05a4281835708e2084c10c8c8b0a66047417c82ad0d22309208ecdbf1dfe381488c400b8eca1cac8bb90bf265a25ac197835709e6047412980990e5645dc85f8f8900160f84095400ba65a002c53482748257026409582ff05f20f7c3778683066e13ec2b843e18e5645dc85f8f89025657e4b59932d04aa0a744c395db042a571a095c72b22ee42fc7c482550dc61c3413a80bd267204ac194904a82571b9c1f083e907d604ac17c43e18dce0bdc17f83ef0257464407d8a6b02550cbe08e82530132159c2b48a3d0aca1ba43959177217e3e2412a932d259a09d499c904b061a0cb445d84910a0e040c2bc92c7025a464417f82f90f6a003c1f286fd15a201148f4906a84eb0c941c289ca823b094c04c872b22ee42fc300932d09ae09d4197811d0dca15a4542864d110e0b6402f83e1092256aa08ec11d2b7a104417d8e350eed09d612984d70d02180404c8275058604742b38569117602c45d14275ab7a104417b960705f904763208275023a15ca26bc6010d0e191c19483250dca1c2c20882ff06af464407d84d7010d094e3959177217e0d5c340897704a60b7c2ba82c9265a233a2bac72b22ee09547b5867a84a71cac8bb82550d020cb4129832505ea10441f881590cf50fc638582a284a703ec2ba82e104a61b9415196310cf50d5e4bb835700920bc419b435792fe25dc04c8357066e1cac8bb80f5132a09521abc72b22ee42fc7c4800b06ae0bbc16d83f1113a017a4bfc97701321cac8bb90bf1f1209542f0810309f213dc76d92c7066e15c410b82db01ca25aa4bbc72b22ee42fcafc83292c0e0a74174897709ee047a4bbc2d504fe2274007805f265a5924343868f09e62bba408c81105de38024b5c411119d237e1f8898728c6101433d48cf87c2433a461c01111b11f96950824b0c8a5c048de814309fa07d4273938e8f5749c412c478d8022028a3b1c56512d64eaa1e5c74d264a0f2a375c7390cea4142336d26504b1195e016802726e519561c79231236d188ea0287f910ca536a061cad715b600442aa83471186030c56480698e1e3e3c9f384050cde01a2061c55504b216d4008848501862b94a6096cd289a09fc546836706e21a4c55040c3868e1ce431187210e1240e406146238cea0d1a2aac01115ae0d1c31184850caa2b8432b8ae50aaa53e47cd8ac90b5e4c84a6082851541195e1a3862323ee2b8c3488ad70df61cecb0f903908ca54aca03465595ae0d1c8fb8ae30e7619b4af4872115ca1b8c3848ac91d1619dc55046238cae2b8432a8a8d0532188c5504655868e16a40f38adc8c4757a41a3873b0626188c56e85a9151a19bc50f46238bf61bac32a86228caf00442428763050a0d1c32b847103ce15e456e8adb247e04b437e85b915ca509c44883b50e622b5c3d587da8ec70d1c46483cf15c9195e0088485290221543ee83472102547456441e78e761cb48ed856503ce0a2a303d2d10aaa5d8c8fb82ed0c0e3e6a1a3cadb0cae2b742dc83468caf237c57286570d22497c571434795ce0d1c46f8ae50cae1a4457186010d1e2b6c2ae870b0ec6125c82d434795ce0d1c01b8ae088230044208465795ce237c57288cf10f6213c1a38ae110f245ac56d935115ba22043aa86b30a66195c2f889bc8caf4eb430743478cae2a844bb88c3068d195e4bb88df15ca195c571869115ce237c4bb83130f1a233c43c916b15b6)))) (q (q (ReplayFast.packedGroup 6 0x6e60dd808d011e557478086fb0dfe09fc142831f134e26ac0dc865b1031053e046808f0dce248a004c1270b5e06ec008819d0012053a0cec1bb124e26dc4af808d011e11dc7808285025a09fcb0289f6801306ec004909f091900260dd800906b6049c2cd85af011a06743fc909f037227641b8844b28de109c46084070c863e9c13c958e83730234047955d08561bec0dc831e833b0234045808f0f861fa49b293a9213e276209fc40f1f610026093859b011a023c004821b136e0234047843f132610dc7cf4009824e166c046808f0012087c21f898f08623e7a004c5af011a023caae842b0df61bfc37e8f9f087e089422183611f3a3e5c1f180091e65049e0dd808b011e0e0c093813f1d0a07a40ce879f091906760478127027e0e0c0458e8503c23fac0ce89b7046e2304104843f131e10c484d4209880e42420cec13f011e049c046819d0dfa55741048405212108260478208833b06744f44209887e264c21b909a833b06ec09f808f024e0234aae842b0df60c7c97f81b8829f023404789271246557437e8932827f04fc12c85b309e6271209fc13f063e049c0dd814f25fe12320a7c14f011a023c20c87e90ff206720dcc08d011e10643f487f92b02112c11b928b0f9d06762d985d7089a13cc4f7414f83761eac2da872f04d104fe0dd813f04d2023404785b50df6270c72589e8827f18947218127070604fc0f0819d0e5e1a3c0478fe709f242642ec814e833b049c1c186251c8604fc0f2821d09f6178c2bb413f8116023c42c862b1ce61cbc93d8e7e824f0e0c7e281bb0d021a0c0dc91e5091a04fc0f084ab024e4f548a787ac824f07a439686810d06479425587190e3e06747b7820901ae0c3c27d85e30dde049c320420986b62c9209fc1bb0d0204fc0dc91e507063f140458ea71d8e3af43d686b11d8a3a44ac78353278a006c33185e3152e3efa0dcc13f0d0606ec340835b0706022c28f84f903721ce48d8831f041219fc36784cd105d06e60458ec703760d6c0dc8ec507fe19342ac43ff8116071c266867f063d04fe34181bb0d020d6c1c185f90eee0ffc434813f037306ec24681b92c7e1d2c0e38691063d071e3838ef4827f147c341868106b6178c0e387070c92198409f8eb6838f1a0c7e286812946071c3978e430b8521a60dd868101161ce48d8831f24960826340835b2b1e1b24018854b2c3a08221ffc68123ca1ddc2fc81bb0d020e0c4348353278a0ffc7df48699f8a022c4348e8f1d4a1ac43d6486981161cbc75147778bf21a0c0dd8681070607a427c91e50e5a1234255877710d106760f081e5033a528c0e3486983c2405c9eb86b10e961eb40dc937f20151dde341868123ca12ac2ec8777229e1c7c87647cf9166231c1b888e88bf317e41c1464d818e528c7df45f98bf21a040458ec28bf306ec134868103c213e480f85d922910e0e1c18681070606ec046808b011e1a0c2fc8e591fa613e47e691e509563eb43588a0313b2557437e8a3a8bf317e4046808b09f2395a2fcc5f9011a3f2a0a7c1bb091a1ce40a745f987061a0c0dd87cf0c9a12340a7c5f9029d193632690750eed1f3e39c848d0c9a1dde2da8a3a8c9b176432685cd0b66528c4f7464da94616cc49b45cd8116023c326448d811a022c04789f304b224fc53193a926c24d920a7c08d0116023c4f98259127e29649d487ed0f8e4d944568a6323c2053a1c1c08d011e3e92134c08d0116023c4f98259127e392c9d486fb0fda0c7c3e391b126ca298a10fc08f011a086e2028f9c8377024410d808b016606ec72a81c71c92087c75c808f1d06108c28196032b723a843d584c90afe3ab210dc4ed016609a410d80890b2a12341c181b709e228f2134c21f037602cc045868104d21c24383843f063e390c8ab87770cfe071c2e6426983761a04134937f0eee4e1c2f196348eef087c059808d01161dda134c21f0d0202cc211808d011656e413487779cb2396c3978e5084d31724b8f81bb011206dc13480328b9b170c3d5808b0e5e3ad42bf8e4c8b87022c7538e9f1c8a15fc51685b31451087e05984230b86087c10c81f68b8706ec059926d0b9906eeb6780b3084602248f185c30aca1ddc8de9007037600cc1fd836707da04b40a687cf04b226dc4ec80c3137e08dca6147cf88ee028c4af8a7d12d11eb6501842b13b11eae4f4842b13851dde0fb878f043228123a5c5a7149d1c363f88b3683c73e2c0f1467f9cf23b1c3158eb083c7004439d81e327d21dfc30a41e38e76022c047867f12be24747d5895903c626049b287c514f21f8c24289692dba54744aa41e3811a022ca1881e30efe395a33fc67f1f55199e33396ba8dcf247c344c6ff2ab919fe33f808d012224cc491890108ee1fbc096883123b638b449b467f8cfe289c4df89c3011a022c18f8ff709423abc0f48fc68cff0234045808f120211dc78087ed025a0a143e380150cce4d9433789f68ccf19d43378a748ca32384af488e88c9b4d94a688a828c8f16a45294477a71a2402056c0111891014eb8f8423015a014c23b45d18ba2191c9538011014625842d38c851895191e00892a70ba2028c2d3969512b6321461d45d18ba24a9c0088b3f01465a5459e427b81b609ea320c4ff0a0e02bc1f7463b80224a9c05145d1a54e16ac3c64575802e5c2a0b8cfe902e23dea28ac5ab11e5) (q (ReplayFast.packedGroup 6 0x1dd21a9c0010e910c7e0008874863300043d943038002481a0ccc00110d5002e9d1830303320a2414286b923a222143ff88830eae21e48b5873d0d5e05dc38780110de60c6403d831f1ed6002c347939d21710c7e5f28b31026608bcb3b8dcb08a10c6600086f322ee0dfc4958bfb094a2f920ccc6b923a221e48b581770022317c623819908e2003c18c8ab518b10c669308c3686074aa400893a30632279c181431980222edc2118b41188e0aa4b3b4303a54e37520eac09303a90afe85c88e324d109e6ae280d902dd09a68cb8ff0846351540e7421f8e1a4c1210dcbe9292e303210bc28527fe41e2104c209046208bc69f420995da08cc58741e99ba2387c0ae84a11999078e63b8c13254e36aa0f0cb89239a3b620e1d2d522a906ee855853f21e102e673e80b9063240c20dcc6df26a906866fb8e210c5638ba0a7c35d012e253c0d041278dfe3982069c4f323c615b42b2964d1eee22ba05bc001087102260448af6811b19a40614089818602245938011090a10ac05b83ad01190226af48089162e5c3400080c308560044242839101122c5c47581c9075a2ac453f8eab24ca54d43ec8a1d0b1606b43ea8301060603b42d3916b25fe1e8439b869b039d02de044970e812304b45c44089868e00442428089011a2c9caf48a7f011f3aac15f9534811b2ac4008848506e24a0450e87f704fe29fc8b5935d2a5e19640e7408988560044242856501122a7458d8899161a1bf4ac58734811310ac00883ad09090006000808910f6053a045d375075d022604487e9016e0234047801127522562044c7e90f86022c04783a91202022449188ad01a617ec093939481130ea43f481b904fe022437080d2811300044278089006e02f40488471092211f445d890d29060c7a048c7e91202270c416808d0122251c71689c483731fa400083a90fae0ed41d7812d0dba1b6443f917301a5067627689a90d09053e38986f30001049e49187c30116023cbaf40d393a225e205bc0b700021c4c37b89e8816f21ec3f480110371002623f84f30aad00060008009118e0044093892712be023c04580b702663c8435389f68013000405b80090b5227ba004c001001222ac501928b063e251c23891e32e5227944fb86c313d10006093800101a6004448e40d38002049c05b80d30b5624fa069c001024e0024069894b029e22ac459414f8002049c069894b016e0024046808b045e04cc0ee879d23524fec84f891e81a7000405b81270012023404580d3116608bc09981dd0f3a46a49fd951d123d034e00081270012459448f840f2d765d8c96c866f125e0c7c21888d712850006004808b011e00040e180090002034c0a788ab14c5000606980b7033a00042d588da8003034c00880010376145405141bb816e08bc0698009011a022c09981dd0f3a46a49fd85ab14c6427c4d3419d81a602dc045808f26ca1f1c3fe85ab21ee236a069c00901a606740dd81e103c6547445e41e38012022c069808f033a06ec9b28a27063e1f048b5823e83c3022c04781c3a6ca1f2c436840f25b20eec18f41bb8376070c33386508387022c04792d6837706ec4d888ab117906ee84f916511d1067606980b700120234045808f045e04cc2e68f2103ba1e748d493fb033a427caf489aa833b26c45ac8a7481a7174c00880b7024e00240ce909f01a6260411785cc833b004405b800912aa0674242822f0b9a260433a89690c0e057433a8173111d0676008840f25b222ac18f86771301034e0699165090904fe8e69280824f053c09380b7027e16a4521413f80121cec05b812700020234047819d13de06ec20f896d138a28a421586fd1146557446a85af22ca58cc21f81c3027d06ee7d580088373257c48089b6833b16a405bc19d106202da0cec1270002241c04680911c5a240a05bc7ef016d053e09380010b56169c483412780020a2a07bc01102c502de000808d011e23ec9d488fe8013002451f86fd0aca281c046808f270a277c2d7955c801300043238918800300044ef8001140e00444c4800912a20234047890108ee3c043f4812d04fe1fe476c40098002281c046808b011e00444c489df12023c043f6827f050a1f1c53d9365134a2a1a000c1e30002101405b800100120234048808b1d2e3ed40f481e50802067205bc001001202dc202808d0122023c7da908d1f8a10ac86540b780021c2400481bb0122022c0478259016e109c07b84051d2e42340f0835b1ff60fcc22482792b1e429207bc08d012210147da40b7811a024404780f71f463eec7da937f042e101c05b8f9281ef024404780f71f8a101484640f78122022c75090cb03c2101c80480b7846e030a000c00903760234048808b011e10fc09380011246263c2188fbb212e3a840f4879f13b20dc4856835301ed00060dd8009024e10fc04680910116023c9d4842b0fda1fc47dd8ea10f8e22640f281e11e264024000947f0e6a053c37d9365063e46c44d84001811a023c9d487f1113200044d39693133d0006046808f27521fac3f1842b03921bfc1cb80b70002175c4a94127811a26dc4f9899324c61fc444c94cf13d1002604681270b5e00240dc89b71326498c93f947e8373004400481270b5e023404781b912b21a244aa41b98376049c2d78009029e10fc2cd808d037209644c7843124123ec411b840f1181) (ReplayFast.packedGroup 6 0xc261e3830917ca0f1c1848bd508560c141f34309861245dc2328c9116a603a46504465a852002a184c00b0e760c24007906f21121a4437d80e929de2e0c2ed92ac8613002c39d8299061209942a0945f1f1a2372184c6af01a50c162f9869127a61194a5996bd1126225407683090bb621443db83051042545a1e3c5d90b02050426b800b07ce52bc142838d072232443848405078d1766008858102821a4437d8c37188e17361b895e48b87002c5ac866f143e461a2c0c4d70016004484f8c270b020e4464845818016427c00883130d4e09945918c270be61bec2c083ae89af135c35382650be6004437d8c4721020e3c2c0c7db0faa20d4420855b248e1e2a26bc00b0cee050433a873908620f4418984d70d1e1b3c4f1868f0c4a10fc00f90d305ae310a26bc6a704ca17cc10b801108621bec7bf9367133a224418a87e9263e30da200c6e323f903a6a978b1b1131017e44887d724e500fe34883c48017017c00591d1110a1ffc0a0801101d200fc62382a9186e4efc5bf8bb6807f017c353826500164a9c0748401007e2f942c08f591226305a200c265255209fc8e8887b0fd21f5c2008ce1012249c2200c141255209fc8e8887b110a1ffc44087550fae213c30943ffa4ea08a42b640e980be1a9c00587470022050413280e916822dbc5af828f1eb2305c4898b8681d300442d483ff23a216a4442828b20d62c6c693400b8d4e099402f80370d4e017c26b85c300be474443c916b0022002c8c3800f01d22d7c5c1969316dd03a62d580e912e634a2005c05f23a222140088265001604442008bb717ca2cc458d803e88031cf49fa84008b87017c35384d700be09944f380110b02108c2cbd62d0166108c2cb89af0d960fea2cbd25b017a286a2c0c01104ca017c4958bb717f600fc5f286f3000115b6215858089af474443d801104ca1744a02800b090a47e45a085a907ff0a2c62c42a5847e0eda02fccab00be33f2047d395091e0a9414a8fd92875017e02f8b8b0752023c698814108560eb45ff8723250228743fb827f050a135c8b582652eae0ffa02fc08f028233f46988b1b113254bc0e78ad1114602240e48a250b5235bc2b28b7b26524d7c30187a700bd023e67e801118c615b45ff808f1ade34c456883ad195915b60088c6319fa023c6b78d310ada165c13282851d56287493283670faa169c2c586b922d635dc8b6873d0b371a3c93445978ada0f44008860b09ad15b6af4805e811f023c65544a5ad26003a047c4a517fe57a4132828519fa023c69844a59a62015467e800f002219c457f8c62892749442cb8a350b8d11ee152849288db03b422444679b76236469194fd14c9118668e8285188902e673e80b91cd23a2221ed1432296164c7e843ff9382073a1b5c3e501be071488d43218cda028a020d03d20ba097c02040df8642365406f8a37108d0c861908b0906d6073c8e8887b0fae34e40088c6b01be340c932927104fe04b409981e117210c861b581cf23a221ec3eb801118d6037c1ff8385087a0c84349443d87fe2e4490c80df146e1cf4200c54f1ed610f42f743ff9b360ffc5c885a90516361a1ffc01118d634e41b581cf255209fc8e888850ffe22043aa887b0fae213c30980de86d70ffc1b591651b1e037c2d5917d17210ffe1b580110c1628dc2028f8f16a200aa1b5ccc31a72004463580df06d6363c01b81cf0e76340c2148b91163622646ef85af0bd608a4a0581d30fcd0ede7bf8ddf0a3a10c41c787ff0fba1d64225844d20f24674076820508010dae661801118d60dac69c80df112222643eb87ff1e7248145c8436b9a7210c415b95ef1b0d037e06f83ff1b2a301c1428d3906d60ffc6ca8461002231ac60382850cea427c6618739076e34e2230c3ff1b2a301c0e78011254e31aa1ffcc072bd200446358d3906d609fc14286e11b290dae6cd8371143a340a190c27f24ca340a18ec40720650c2637d86910be62104421897d082618c2147c6910be60f448e88c251e925a6c8a0916f1102104c42187550f620c14995850d01e20ffa108c9ed20f1076e16490950242518a068c86f0af1022e39e86010d4243742a7911f2862231493495a9125900fe5ea801119fa09949538c36805f09fc04587c510ce0c8c0178301063a0c841b58373042209fc04588930de61c4c43d87d7075e0ed436e839303b600fc068421184fe022c43386b30d1e4ebc04588670de61c4c43d87d724ca4cac67540d18de61c4c440884301360f4429986b1013e1dac3b387b1056a18c450893af13f65354266828e805f09fc04587c510ce4a9c1e8877d26161a3c35a86b306d60dcc299802f0de61c4c43d87d7075e0ed41c982110642076c01f809f0ed61ec415a80d10c36424c1689052842309fc04587c510ce0c8c3be868f0d6a0dac10840d18bf63d3c30e83e70c720bac16a80d0805f584c1e8802f08ce11b4230847b05d20bac70083e6842309fc045889307a21bcc389887b0fae49941d7839306121ef43f994d504220a3a045d1a910fa022a0e8c38303a1000600084a48aaf0004401451580021e82289c0012c19133600093ce8957000441b448d800220f223bc0010a2511260009212887300046ad440180025262070c00101c10ffe0008e4087c70004919438380021d121bfc0010e8102fe00080be86c300043b9435d8002))) (q (ReplayFast.packedGroup 6 0x1bcc030848f23a239d443d88790fae4ba438880c3192a34345ec802f13f901ee8e888851a822c6c6854061841200440bb80611596002a03ac6a7199501860b9807b00c2351c11781e90266502c687406182e607a409986f30262081c1178f1d26fa3e8438a95f32bee57d41a1887b10f2220c1c983950f3646ac3ab8061030a0604157807300ea08340ee81b50f2a48943c48353017e059c24c85bd2959081e3798d412d723c72098c6f302e607a409991d123d221ec441884f0f361f5ca02864f0eae04c49f28289040e08bc672420780c206140c082072bb20d4a103c76b0f2a215c0ee8207036907a60088c3b002205cc625807b2ad231e20b9c20903d2174c03d8b9d0de6004438a887b109e24145a2817309122e5c95495d905060a245b191e90b5a04bc1bf41e980f62e345ce8b9902e60f4425082090ba61bcc38a887b0fae00445a281e9172e2984b1d834f04ce0ad441187ae83d305cc0088b452bd22e6c2fd9395053e00bc599417380222d1415b830880f701ec5c68209096e05dc0b983f51732128487182a12e6905ce513820880f705cc104833900f61cec2b986e50e4a12dc0bb8a27080a0e84a4a81e880f70ce410481730e7612dc0088177144e1d6c03d81e9aa3a1cec0f4928f197e333425090e30e3a44da0f4c1330e4a1c8477882f30cde094c9478cbf199a333c0f486c3097e22e2129cccb1b0a094c6d44339841205cc0998a271a860c149f38d3304a63292182cd4304121cec33a866f285235146a08ca50dea5d5c672417382e654741044173802231940bb8c2b02ba3fa40b98f651de21c747c34173802230ac625829300223194615815d041212dc0b99194852731dc337866318e631d437a823e8413004492783390526427c1e38b7304122e545aa8a95071e10c48168b8c84130c141e3820916e64a3ca5d9208878f0ce4455829286732dcc19c8da7172a004405191d112e6096219cd61724d616ac1e3430981ee060c665429385262dcc19c85ab16c60f5c5ce8309087e2d542158b8d0bfe171c76f90d1081e2a52184c3390b560f5c5ce8b63085617fc2e383091f1e434400586bd25f214e487743d7867216ac5b183c788563ba45c64339802234fc0518b9504b20ce44778da68673369421588a3161e03a49458da2861310145ce43058b56332215bce7516a90aa63538d8483af11549db40f787a203dc0c1828b210d03de1e881830df203dc008871310f222148b583b7169216a415b8c7281ef0f4407b801108625afc37c888d26de16bc11490b907a2060c3878ba903ae236207bc18308621be4389888d10f222148b587ff01ee48142d982b7172d03de37c8713110a1ffc21896bf173e43a407b81d783ae3b8a132c5ab01ef03dc6d941878de645bca0095310ea61a6402183151115057e0768205060505061a28876808f0c2cac8833880170044005400f8dfa10dc439400b801e057c005400f808e34b40c3800b001e1cec02381410dca1bc43848573197204b421891b70faa1f5c8b587f90e6a0786b7f844c8283003c0058187008e46940f08cf9085605041548bfa8283002c0a0866f04c90aa602383ad19f105060058187050a28747788371028107860238b870b520a2c6b541878016011c62f815f944e003e007801102be002c0c3896500d1061e008815f0016011c9458c5e82bf011c0af8d2d008e061c0af8cf8830f003c005840525b2078400783d107ce0a140c3804717f610ac2d583ad170d078693287d522d612940c3c0471ae6057e00796e50015045e09681e0822304b442f400f801e34a48d7800f194234a46708f430aca46f43818110801f045c00583050552003c5c1801101464a3c9458110801f0c1400582a90022028c1c781870392284c08b800f02be1f5c1849079183e09920afc4310fc21fe4448919d27e6057c2258ddf1efe0d3c07685bd0a290c2618282a90022028c0c382290fae1fa48408bf7084615b412c418785520c142188117089a1fec3f1801101464e6c005928b030e003a154c3050552044411b92090b6a003a182c2a9196a044411b8cb5001e001464842a9822e4a2c00541e7846e482208bc0471ae6003c2da800b197234b421892931122224c44c87d70fc61ffc0088c5f236e4e6c8e49209025a054c08880e184521d3a05bc57b01c1011e02381e700160044613909f0b8605041328c4705520c12023c1e7008e004461b40478d4e10dc1cb81e7078e1bec0058265008e003c00888ab176e0444970815d0d1e0f6caa093d2808f17cc21b83c70df60504348975712f60f5c093889100ca0ac4b4c80b708ae045c023855683cf0f1c005830903ce119435382651156044400785f3086e0e3c37d96c7204a05743f0875910c21f5c3f49699113216fc83c93fb260a15849e9828306965952232c30903ce10dc1c786fb0c4a0504bab88911126213c3eb87e324e20f6c0968465001600542bc866f08e2520c132446587a2003c21f91db0742171c7ae41e7878e2f5418483c70016119483581e720dd119623281411376135c262829904c91316211838f28e202dc13f84711cca131226bcf8b00151196005867511564b840888ce10d1e53b4a1596848613002c18481410ec20f1c184814108ca002c37d909f11564b840888ca121ae1a3ca7793d3114608a44488b5308460ff2232c8070015) (q (ReplayFast.packedGroup 6 0x553420c86dd07360e640d98799244a20e418c80bf0d3e019c319412985320182048c7e90fae01ee932927104fe0242017c111002200bc09481e3002204a463b8d45022201848e8887b1a1a1f5c1c883af04fe01ea094c0610222052409892a702762fa48e8887b0fd204a46728091280104ee088814902624a9c09d828302a624d45ec816ba3a222143ff887922d621ec3f494ff1eb249d4a489281182e082c1a580ed0a3a1ee20a9c149022204c48e888850ffe22043aa887b0fae213c094861300c104c60a9801118960444098806082a70044625811123a222143ff8bb906e24a0461d4149805e00446398d410222342c21581871eb104a613f81290277044401792a923a221ec3eb92651a1504a613f8111005e00446398c4b12de450463a860102524744440813b05220a74195937682771d5463983a5177104c65bf8c3a8253044401b8ccb209e31ca017c0110222018414c81291a8a312c5f4813b04fe00bc8278ca482530184b5181110252474443d87d7002231dc2fd847b2c2604c2094c13b04fe044409486f3070e044403082992a622f6209dd6a300c104a6030829900222ee48e8887b11021f0c3aa8129064504c613f82950e2d04a613f96a2801f1bfc21b947f001e498c399835507b504460888db1025257a46d641299a1e01840948cd11a8e04ec60a8429026104ee6878d47025233440888db10276456418092ff039e17cc008821718f104ee3f591a9210204c2094cd0f022236c46a3842b02521cf409d8c15002231e41c882850fb22874932822906ce1f5485c92692e4645ac2d789f08277343c215813b00c104a66878d47085601840948c1502770eb409841299b4e04c46878d47085604446d88391050a1f6493285d70faa45ac35c8b1c822301840888dad025217ec0ce8a552dce17ec35796ab09e2023a094c111091e36b2088c1111a1d045e2a1960a8223045c3f487d7109e044460a8011280a31e2088c111026209fc1c8813a82230184059842314aa04a4308861718f217c423883b3008e044209dc0610b2a0c04aa68d46825302cc21186110c2e17c423880470292217a08bc86500c2045c09496031e7a527429986b30d1e03a4b8f830b10be015c09e83ee8253219460a801102a631e460a83011a1e0a14a9a8d46822f343c2388117182a3b94098411782d60c0443281171a1e0184aa98683061a05cc34881cf0252004463c807b1a8d04a6030955309e202cc211847114aa09fc02d88d30c2e213492b812919a20e5c21b9305083a31e40d2813b03f104a6385890d2a7a04a40fc417382d60184185830d10ca045caa984f109da02cc2388d0f1122295435a83670d2609fc02d8ecf18f2362c4d986fd11da592a0b5c47102d609fc68780111d9e31e20b5c0610b2a3054432815381d252346a34131802231e208bc4710a6613dc3598dbf0d1e398c0e740e98d1e1a44118407b822e106a030c0e900f6018409897291b5904c6074807b02d636c45ce81730262076460a80e900f6054c66882091b161c140308a5502e604c49b9971f0c120c34946868f0d164d9c8dd836704fe0cd419b84f92e2506162ad84712429054e0b5807b01d236c452a8b9d02e604c403088a726e65ca401683a3058236b40ec8c15147a4d6a074c13100c208248b2816b02a6333c5aa8173081e4b6466680e91929054e10480610e7605cc0988153030310c43ea87d722d61fe40f08dde82a746dc0968573081e1b94b6540e182a603820b9c01100c2082403d8c7922ca30ac0b58131081e5aecbb18293001505ae03d820900c222ac0b581730806295439e91b50016153ca18911f16d65d0c511889d05e209020b5c07b0412018445581730592197c2018a550e161cf430182cd0c9205ac7cd963313aa17aa0b9c061115604c4104807b1aba3342098c061041201ec6a381310016103cbb1413180c2082403d8d47081e5aec96c830480c301840988b11041201ec044873b26be1b8424786e50ad215e41e187248263082403d806101121cec5768011090a04c45678173162a060414291b923760d9c2cd418180c205cc58a807b041223240444173802201842428aed00f608240448a9503b22b2c1e7413180c201ec104951d011101ee8e888850412018409881810de601ec0c191d110f604c4a028173255209fc0c29373036a2ccc20182c120ba2f64a0287e90fae49c48b881d310a64d5a0dac6f300f6060c8e8887b026250140b992a904fe127c0c2c9390a8e0d9c4c892b683032bb454a8b1b0aa905ce0b991d1110a1ffc1048d0d19ca1cf42a785ef223e5d0c1148fa9048105ce098807b23a221ec3eb9271025a49941c8940510f21bcc2b9855b1c0617cc10481671a8a2fa46a18493223d059e44287ff10f61fa4ac092812c6e5532098c2090022312c0988c77286208a493a8c3a826301ec0c1801112de018424293730746059c13f818118ea1c2c16581730261060603d828f030505ce1d182cb26b5059e03d8183002225bc030848526e60e8c62591d110f245ac43d884f0de625f48b98c750e160b2c098830d187610ac36b4131802201842428c4b0306474444287ff17724efc21392b880f71bcc008806100f6312c63984852bd227f463b827f0e2621ec44087c30eaa5cbc1918bb880f71bcc030807b152a2e5c4fe827f0b1901ee03d87652bd2) (ReplayFast.packedGroup 6 0x14c61783ff1931014e379842300221c4c43d8879110a45ac3ff923526de08a42258367011a472c8b785af0b721a3c0298000811b31a41fe8d0080eb3b8c8278043071e1be41ee87ff1fae549c218888d1cbe0edca81919d0a3a0d141028627056203b41ae848d102d01862d48000807f169c000402fa336412a007c5c5037a376a000c173005e002c007800100c201d4299803f0eba34fc29c88ab1a8901d600780751a8a0004455803f807e003c6528aed1a660574017800b0022312c1c78001011a289c0b884a11a85023601f800f194a34fc5058ce480eb00040078d4100ea350c3318a271a7e171c9c5914a80eb00bc005800f117234ca037c6f51e5100fe0078d330002101438491d31a8a061c6a1802f00162d4495e8d3e805f00043148001007e5d8c0088001007e003c62591f7005e1014652838f001e350c0008061295e3e2c5f4403f807e003c6998d3f194a01bc57696d119c901be00080610cf21402017cd41001f0044007802f0d4e31ca017c011005e003c6158001213e31dc037868f0d220c1c63a406f801e00bc615800100de5b9463a406f801e00bc6158001213e31dc03a837117720d9c030808d055a01bc1e9408d801e00bc6158001213e31dc03a8367080a023446b899d001609fc50a408d801e10ac61d4075801e00bc6158001213e31dc03a8c750d221ad4431916b2a5e30ea03ac0010592198c03a868f14a101d6000909f18ee5a1c39d80a30cc6101401f800b0a7206ec87d403f9f1e0002017c011001e00bc63b803f17720dc437f86d1001e00bc63b803f177219dc63a8371187606a4a2a403f805e000437f800f00c2004463b8c3b007e1a3c3488c750e0e198ca2a8e63057a0c0415681be807f3dfc0938899034a1ffc40292ce805f00bc0bb803f0dfe000433a90b526721a3c1b38bfc807f003c008803f02c500be007802f0a2d00fe2e9800f002212149ed81e6805f22ac000400f800200bc00788a500c100be000802f007e1bfc1c7800f00c21cec03a808d022101d6000873901c200bc01f8431071e003c030944d29820f641b3827f050a0ab42078c1305ee01d43318c1081c3000401f800f00c20384452873b028604447cc9208822300049458f1881c300bc01f86ff071e003c030808d8be646f40c292a0807f000401f909f0002003c01f9165011a101c2e38d8921e50236007803f005e0004203916500c24a842e384711f1e4a2c005808d00ea36fc36185d51b05023678c90f2807f00bc0078001007e22ac667403f800200fc9458ccc807f00fc664806100ea16d465f4075a97e237201fc001081e01843ae8e3b11564b6429985af199e517c666402f80c2003c950802f091e04a2017c00f00c20004017873b14f100be218838f00c2003c0a18001005e36148118da1026a0384904402f80c25b64007c02f011a00fc0078237050a574c03a81231a1a000484f8c9480eb003c0178623007f0234007803f071e10c481682a8807f054c03a400f801e054c03a800f011a00041c78431007e1cec5e582a8807f1a9c6d0400f801e000439d802f050a04c401f909f000246c47788ccd0dca17cc2b98571025a11c4a5383b4807f00bc000873b02620444513803e82630604840403f805e333c01f8ccc801f00bc142800f1b4a26341b88cc9143a1792007c02f011a0a141d4800100c2072412c832107221f548b587df24ae427c0078cc88253054c6654123871e10c43ec402f805e0ea4030812908464f640008069005e04c45208d8300c204a4211808d19920c5c1c7815d27e621843f087590fc6048c2df87d711321fec8db8f7f089611340968439045215e46e291791f0104c601780610252108c0468237026206cc65f838f0862283c3ec812d04fe02cc1f68692836708dc2da800524123252098c02f07520184094842327b201a40004129805e0ea40008939181a086c94e920900d22f22017c1b5005e2f24218838f00021cec0d9808c805f04a40da8c0f00021cec0e98c11005e304c09888d708562f620e9c5bb000106d6000873b22ee0182094c00100c204a439d917702520234305815317920e3c5e4843100021cec0d9cbcb180104a6046860b02a604a45e48c0d071e10c48168c00811b0234554800103663eac06181b5050a28741b38371162a153c33a95dc836b1a9c58841b380022c3c0d984a9162106ce0468aa900020a14061842b072228743ec83710bae2c54a6088b4811b0184211808c82a700040d98b5902a6303c03084230cd2342a0d9c00103661a9c84f8daa836705cc6d08001030e3e3c6d48d85257a002a0a9c15302e6061c6d486fb0d2217346854187adca00020b9c173143e01820b9c66f0001054e01780011b5619bc9f380008263587c0054111aa3a0002017d09f000300bc08880012bd205ca000c111006e061c0a9802f022201840008be9254e17445d08c4a800300bc0888061030e279c0a986f3026224d45ec8c1124ea00045dc8a491742086a098c02f022201840c389e723a222143ff887922d62204421887b0fd20f4437986af03924a9c2e88ba123f230ec63a848524ea4a0460b94910d36450411a9341040a0da40984187830e04440b9c17323a1061eaf4802e82e721ec3eb802f0d5e35040088d0b18e649941c8816682a70184094802f0293108c0088596827702f44d741318856))))) (q (q (q (ReplayFast.packedGroup 6 0x49845a1413f8022474443c916b10f61fa43eb884f0c22185c2f886dd08e20ebc03580010b522cf43358b3e8277474443d87d70ba22cd45f58259110a1ffc3f480112ace028a09ac5070ea23802099d4351e0e2232075c28302d503866a980e101d6347477f83911b32381437e94490e6a0d9c44888990fae1fa458d92652a9a2eac13f8301062a13a460e4131a63a4fca075cd1d1dfe366437e80eb175600446438b1b113204c439a40eb9b32347437e8d530022321c215839102661cd444888990fd21ffc20b844d045203aa099cd5308560044643813195f2483c31b412983560002093c2f32039045e2f89378822304fca7f40eb9a3a1f5c938812d034a1d8c0f940e18022321a069c27f0fe902be99b8044815b386c26d800a814b5bf42f7408f95261574047409d907e2aaa047ca8b15262a6454d838f0e0a1382041c00102da20aa036c0ad00f634ec3538d3700da023c0008083050a2f9cb6785272b05023e036873913d6169c69a854f1865020e3538d3719c6259c767407b80f634d435785ab0b4e2dc4069800080f7018c353808300da1cec0058d37285201b4331807b01bd020e036873b23fe020c51380de8107018c00586a71a6e01ee27a88d680db00446248d3d00f634ec036808280f734f4029808f1a6e01ec5b8828f0b52037c4fa800080db023c69b8d3d00a601b42f986b901bd01b60968d3d0de6004462491d110f6023c69b809d075601b204ecd3d00224aa4624408f9a7a018c04e8aeb13d628ca03dcd3d013a2bac4f5807b011e34da03dcd3d014a21ec3f487d7002231249538be700f6338a047c14329b227f411d808e814b474469e409d813a34dc38780a4813b474443d87d7013a27ac0088c492d5e09fc1da848f025a1974240808e814b02b469e809d254e2f9c4f5813b006d02765b88011189204cc041d40119c5018e008808300c6476437294b88107018c8ec86e50906029495086790e4258ac03191d90dca01fc24180a5016a19e4390872b0ace020c21f96db23c6171c00086e9276e04b44d780e1058651e40e380eb099e0274b0186c105f209fc01f80a31262096492c858b0b1e443a04ec68f05861c84395800109f202bc13f81110452169c05189312a660c843ec87d5013a329a088c72b000207dc0d285a7014624c407bc63704b103ae03f8483254257b49db966503d60794113921081c3018c8ec867900fe120c95095ed23c6171c2b380012db64b7c17382dd07d20c9406e84cf28a1037621f836b09ea0ee464d85b122a102d603191d90dca473a052c06323b21b948e78063081e018c8ec8483009601fcaf6856723c600040528661016a169cb8d40b584aa3be2057c2bd05f20cec07140a58cf24b7a031c011016a01fc03180af006e02948f18020816b02d405284830ae24edc08f86e9092903562d380a2816b4edc096806300fe02bc05a80dd2a664ee48f340b5a76e051c03191e3014a493a057c0a50222018e052806303ad029603f84832542104421f88fd119d01fe03f84832542049a03fc01109062ad400080d500fe15248e8887b0fae38cc070407f8906578cb3284ff09da13c4052807f096a02bc950949d016a15c4a9181290dd211bc4d140b5890604c4057c0af0906578c8d1800101aa474443d87d70022049c56580b5017a000c09680e0816b049c00884831596468c47e80b501a902be241966511fa035405782970162468c05ac0010b4e008431d89fe814b1bb426f898680ff120caf1866527021c2c16484ff057a03ac35c86012cca1bbca27856901ee0c4403f80a5016202d207bc3c3276d03ae00884832bc6199438582c909fe0af407586012346000427880d523a221ec3eb8487248a0c4413f85a7064103ae241866527020b24af1801115964edc13b84e307d20b9c41940d58906578c00880f72542045c07593b70a9218542b889af04ee096c37280d5058214a42f48129293e0894a3140eb8022120c07b92a1156a3e3caf188fd276e26bc09680bd026a14cc2a580eb039e557ca2f846681d702f400080110cca03ac34785a71b6a028c6a68c19078a36da09ac48301ee04c695095e3135e15c43728529276e045c7c7966503e21cb409486b90e7d04a64538483096a200414d40f78022120c0938acb156a03da093c4832bc6021420193b714ce05149b98571114e020c16080bd247a212c951964f2cca13b496e814f0d0d04468f1926a81ef3e3c93540dd8b4e478c00040838906020c2a696d50f2d035637486e50022120c06a80a51456448a06ac6e90906035400880dd048601441e480db058a039448b836481bb1ba4b10819d02960374160830f06ca039206ac0d50c9503862d384dc811b146c29093d080a71a9c0294075a37a191412592a12e0213f40fa84e70bd1014e01b8053195248d46748d3722d2223443c885b02d9014e04680110862014c070838f23a23f5c7718e5f10f222140bc916b0fbe01d2070c43101463ba46344053811a10c407b801100a61c3c07091f9082210fc86740e18df203845de8c1b0e2621e4442916b054903862e9843103921be4a2e842f14e247441c7843110f621e444287d722d61f7c3ff83b71efe377c4b89503089a1a6c34e9273041e0dbc28a408d8022014c5e68c2f283e3262029c01100a603dc5ab8c2f11de3262029c0110846474443d87d70fd2) (ReplayFast.packedGroup 6 0x1740614035808e0ea407396b3006e02ac031800b23a222043aa887b109e0f4401a8019021215a448680eb0516000413092a92bb216a4144828316c22d7447c8b690d2a12840e8963a81d7011c01b80350032007c05e91d110f61f5c938812d22b901768e8887b0fae011c938812d0aee11c4073887922d6213c2d491710c1e24245bc4035808e0ea407396b3006e007c05e91d110f61f5c3b88033006a02c424892550a0a14cc27280eb24e204b402e807123a221ec3eb804724ca018c0058881102a21e4263860d0de6207a075c5330002011c07380ab00c6002c8e88879235622043aa887b105a213c387834704c24aa435995d90b521adc141834516c22d741ba86f71c5a1a5c289858281cf007c21185952ea218fa068c4b123164942055c0370156007c1c28547093d027e1c28693013d02ae00f83850d2602ac04fc54f0e7a029404f40ab806e007c1c285470d2602f402383a923a221ec3eb828b0002169c26e812d01a1027e19e872b205d018621180b30362102202ac30d2cf5011e0088037003e02f402380610d72027c055805501ce00643b840e789e647d42b593930b3e22bc9a991c10dc61862055c01100020184055873d01a902ae008803700c21ae400f91d110f246ac8b592cb001600040a780ab02963102055d49124ea16bc98793da813f474443c916b012a025c9fa895b12c25a5c3c94061808e004404f8095012e23d4b4b8060813f00442178047006e007c05e91d110f6213c453809f0032051c279856b2872243407586e30519027e8e888a710f245ac4408755006602c404f80010b52051459f409f89e6286428186e90a6657eca51400f803213cc2b5800f02d202ac2754047803e00dc305870f008e05244614047803e00dc05e91d111021d5443d884f0d5e007c8bb80b308461c3c04c873f008e09fc3498f3d08ba0d9c35a86b70d1e14cc23f85c9283623b40fd81f700b2260a023c0b30846184430b85f108e2011ca4e8f3d0a0a067447689a1053a0fbc0db81f680f7167c000406ba3b6000200fc01100f6039c2e8806b0392007c8e892a710f62204442842f0f861d543ff915b06e252349df8a830d1e14441a8820301de0eec940895718820d84a2a85df0ed20c04143809f26c904eea7f9491034a16bc2c581338f1e000203dc01100f60004099803723a221e48b5801f085e0a3c62886012e6e13cc4da868f0dda52948b785af084e076c2d1407b826600dc8e88879003e039c2e8806b002210bc4b0828f18a21c2c16488d111e21bb4a36807a82674a9c073c01101ce2f4c5da803723a221ec42787d724e204b409d8beb0b4e45c409980008277039c0088bb517a600dc8e8887b0fae49c4096801f10f224a45f8806b027600048b894d917de01ec38582c911e21bb4a36413b81ce00445da8bd3006e474443d87d724e204b400f884f17e20a3c099cbef0e1603aa073c011003e00dc8e8887b10f21fa48b580e7176610bc60b9491051e1a3c5df97370c020004343858b2b39039e00f803725520a0c14491d1110a1ffc43c916b10f61fa43eb884f01ce174c09d81c90de6045c5f08921051e2f7c099875308a24d2c216843508661a3c34b80ef02a504ce387801f01ce174c09d803723a221ec3eb87e910f245ac954811705062f84490828f17be0b243798289109e0f441ba836d027e47ac39884350d1e1a5c52b831f06c2199482e800b080657641a384490266487209fc01f01ce174c09d803723a221ec3eb87e910f245ac44287ff2552045c5f0836d06ea0a0c490828f17be1bcc144884f039204fc8b7844d0d1e1a5c102815394ae0d8428a86650266002c1d895d9072a112209fc01f0e1e039c2e9813b006e474443d87d70fd221e48b592a9022e2f841b68375051e2f7c16489210de60a0c14488810eaa213c1e884350e5e1acc266850f103a0c7c1b0905d08060d1c09983b1072a0e0caec853c826724841418289075604bc1c185f50abe2f5a08bd27507fe5244114872b2b8503ae2b2933b27565364b3c8471130e045c30740e781ce249412c85ab0b4e2cb4642800081cf474443d87d700225a54051893b01d60c8200fc01f0276039c2e985d102665a545974133803e16ac09d40e7803e04ec2e985d12ce9007e00f85d10266096449280e68267004400f85d10266028cb4a8bb48267007c2e891d1276a1f5c357839124ca059c5f5892901cf321401f401f806e474443c916b276a1f5c0e486af0ba61cf49d18ba100c6002c2a7813f02a61bcc099839124ca49c4144816704921ae485c801f17de16bc398868f0d9a1b4c16d815905e238dc444817f01cd04ce0998bb482a704fc031800b276a50144f3854f27ea2e848e88879235632140008133029f3144aac806c826710ac099413f80c6002c9da813f280a2e849fa91d110f246ac4f38c85188200040a5d559187104fe9fa800b23a221e48d589e7190a2f7c000955917ad04ee09d806b802210940c191d110f245ac43d884f027e052c1428153274613cc0358ad508e2183c2f8814e82c721ec3eb863c82a71fa4000955b0b520e44597881b2b2d052e00884250306474443d884f0296183c2f88ad52746051c279814faca20a34b9f870b0aca3ada0a5c01108e2109403581478002051cb99406b80d6468c37485cb2709051e8e8887922d600042d48145967a)) (q (ReplayFast.packedGroup 6 0x220440a80630016000c00880410096047c23884c3092e00ec1c48ec105e63a62025c04100a6005c4538035256e261c01380030022100c9b98e991c0e0b04396832d287e09f42b98ed51215010601a92b7004e014c03180710e5a0104198803b08065cec9b940418016146c1c4403b8022000c00b811f006a009c3b2801f014a13ec03b4035802e229c02991d1110220541e8806300160c4c00f85332606006423884fd098e010401a8ec11cde0b7c177803b1cee3a3c12f8333082500d6031800b002e229c981801908e214cc8e88881102a1d9426383130bfa01e401a804a80f3018c00b88a700064c0c00c8765003e13dc03bd4450041012e2a78017114e000c02980632606006402591790eca13dca2280010e1e02f48ae88bb0066046408d890d0cf63be46eb843c80831d940318053003e012c00b88a7260600648bc84fd0626004438790f51d3201041648b2b20c2027c015404b802e229c02980632606006427e84710a664744440881500160c4c0bb8403149a131a00cc8a700c6002c02980030022578c2b88579023e1b942b484030c3e0624b344017914e009c3b2800300a6018c0058011003e005c00c85c1092202c4994804b0a0e14142bc851b0dca1bb422c851f0e5a0474b34845305be0bbc58c8ba30aa21d6c2f5840d01c901d6af18a31256e18d45374035803e000c523402780a600d438580270922000c008807700ea1804891407580a6000c031922f004e124423e8987006a0b2403b807900ea1cac732876523a221ec3f480110ae645743c18569287e0bbc180833d09fa020ca318427266e371424293050185020e0058003003e09e4406816f042a1d342f48b1880f3268c419857280ef014c917849e80eb014c917802709221cac732806300e900d601384910e563994917876500a6018c01a8075893e021a01ac06300a62dac00583130e1e01dc2018075006a227203bc06300062dac248800b0626007c38780770cf64bf49d18b1904aa1d3203bc00b0006004419490f51c5613f49988ec10bfa59c482c8ef880eb014c031800b02ee100c86a84fd1489009e3958e65245e1d9402980bd004e018c005870f0ae215e49b986e50dda22ecaff84591f2a19ea013c053017a48bc395806305921804453857126e6573c9bb89a301620bbc19e4003800611f40318053004e1b94371881300ea01dc45796210d5e46f400f86a72046171c0318053002200ac8a582df012501d6001802700ea4e8c03bc6e300c6014c38586e513b6000438786a70cf6007cb10847d102612448e888792356002c2b99061226e04b451783eb222e3e1c073812b0afa50045d291df1a3101d601386e5000601d40f6857280eb108c39586e5237a014c38586e300ee42e4237807480ef014c38586e30196054203ac4230e561244353806300221c3c85c85ed0cf6038c27b917900f20be2013c0030922014c01386e90dda15a42b7962111ca0b040418075019603ac27b84fd00ee15142a886850d161cacb5480cd077e52140f940eb8ade01d402982c10dd258842b4849101d603342f481fb071607d2066c6e9048a0332075c6e92c4215a4029872b2e8617bc066c16f049a03949bf852a81974e8ca1880978a9e0922041c06300a6009c376800309221ba4b10856911ca0b042b2847d01061abc068809380c61a9c00f800b0b8e408c8a590f3226a41f417482ef05e641348618e29068221dc25e8ebf09fa4512041c02700c61a9c00f80530dda000c24886e92c4215a447282c108fa159404183f120464c04b414083804e018c353801f0aca1c3c33d85c72046452a013c05304de009c211805d2b6e26ba02ec423274602644d7402780a609bc00184910d4e00446e489af0d4e47444408755003e025c013809313f2251495b8f510a66482c8ad8e710d7629da001c00300c615c42b280010d4e007c8e8887922d621ec3f480e70b4e161409d8d48800703340018693293a578c1be854511da0b1a001d2a100c6014c00580eb00ba1cf42a7963124de4e8c62b925b009207c40f7918b000620442bb82bf217200b416083a30dca0a9a02ec6a7003e032c04186a7003e2fb4008805d1779020e35380630016007c02991d110f2004408b8c4f00da33a4a00812d275615dc00080830dca1bb4a908d4e822f474444287ff277e10ac031805323a222043aa948d0d1e1a9c00f83bb178a3462084c5650001017602e8bdc8197306c35380ca81d71a9c8e888810eaa007cb1389f9128a4fd4299915b14ed033613f80cd0dca1bb42b280010d4e018c005801f00a6474443c91ab10f61f5c07392651a0251b4aac82c91a31039e35391d110f245ac008801f189e31a49308c3e819b004435380cd003a018c005801f2542578c13f805323a221e48d5887b0fae401c59d8577130e09c409686ef076a1c2c6348c832ab22ad400040cdabc651842cc40cb8022007c2178d51283e346a055c73d24d101768e8887b0fae21e48b587e9022d0026059917708460022023c6012c42031c06b830b079900de3da800a806b4bf433d401f808e5d640238037003e018c8e8887b0fae213c05e80350b820174096813907621b741c684150066110445d875f0aa501762e080bd247100d602383a901ce02ac031860b0e1e00d406080cb019a033c86e96212676158c2ba8251285e19ec374800108c6) (q (ReplayFast.packedGroup 6 0x1264005414f893a002a0a5c4b90015051e29a800a825314ec00541178976002a07cc4bd0015039e25f800a80e701cc005409b88e6002a04ac4750015017e250800a808b161c8fd40018b4a000201fc4f3000100d6277800080570114005401f8e120c7200bc45f07c1002600b88d90012007c0514009807e005c46c80f90012003a00fc4d5001d005e007801f010600ac3478017000602cc279941d2aa611c429986b310ca218c42787e922d6183c33580928057003c211801f01f211fa00fc0f9003e003cb8f89ae803f000400b8003003e049c01585b9015d00aea2f88dd1f1a003a00fc68f007e028c00080f90d521aac05786fd0b721cc40078891112a23b44168755259e06943598e2d0a661394aa940178532003a009c2c914ae19941f8400f80c6002c00990dd0022051c00793730516097400085a90136007c01581290d4e000c02f8017002602f401a806f0129017e2d480190dfa039c0bb81170ba651fc21b8891112a1fa43aa931f206a0c040d680e9280e1ad429d8535067e14543dc844f0069003e0088013022e0224007800100be052a007d6b321ba2ad43b884f32e6e3fbc248802d2e0a003c1af414b802216a400c801f002e00ac1c884372049017e04480112d66018c009870b0592052c15180010d1e16a400c801f005600d4094855d072210ac37e873329ee017ca77414b8c022ad424887a6828f004c045811680df0a141e2868f28aa0c048aa81c310921f12009c11700de004c64e93a280df018c00581270d4e000c0a3828b000216a40374147813616a414580008027045c14580010b52004c0a393a30135051e00085a900c6002c09386a7000601be094806e80ab398c093400f80aa003c01941178516045a0a2c0a10b6a01b20a0c4d92e8e002a07bc3290015035600880d481c303dc051400380060382074c00301d104fe00184608277000caba40898006022209cc003087504d60018a728257000c316412980063eba093c003039d004e0018012823b000caa34119800649da08bc00324d503e6001898a81d7000c4c240e780062452072c0031299038e0018a08819b000c6cf40cb8006331a058c0031a0d02be0018c6e814b000c67740a18006353204fc0031ab1026e0018bae812b000c59c409380063152041c003188901e60018cae80ef000c610407580063062038c00317e5014e0018be28097000c69140418006327a01dc00313c100d60018b7c8057000c5b640278006302a010c0031781007e0018b4c8033000c5c9401796b6000e0138021134a000c010802700a6005c00880350806006402582f505f61b1cb1c4019806a005c0018751003200840298403004e007ca18803b26e60974380903d00563a6201dc035003200ec001801f121e27e41198a5a8033000c02980350806018c013801908fa12440209191031a195c2b986e52c46187a020c003004200d40138063002e006424891a70a36014c201800b0082012c17a86c91139012e01380410cbe014c01a80630032124423e91d111022054005801f058201d49a6404180a61c0401a40198042014c201802700c600640208b6b0592197c17d404180a6100c031803dacd2002a00cc00300c6005c3a8807d0a36006201dc0030042014c20180630016009c00b90031faa197c5b58ff9007604d44e386bb0d921d4417090051fda397401e905c807700847ea80032006018c00580270d5e005c01d8e370ea20b841788040807700847ea9003004e1abc35d86c909fa40147f681411cb900d6001801f006a2c6412a803b1ffd010672e8fed03fa417201dc003006a095400f8b1900c60044b5980270076012c02095de8097000c01a8255003e2c6480e8003007600d412a801f1632018c00582f308a500ee001803504aa007c58c8063001600ec27b804b105e01c4179874c80e3000c12a901c8097000c12a8041004d00ee001803504aa007c58c80270076010632f901c8077000c248803504aa007c58c80170076010407c91791cce000c01080531fb6009c35780170022109439686cb0d7e0be4a3d8ff320420d6cafe88768083000c031800b002e140c15d875101924b94540403b800600d412a801f1632018c0058027002e0044179842525fa0aec06483ca8043008401ac011002e009c00183c08043007c353827f0006474443d8035025a476c01040358fae007c01386af000600441da82651691009e35391d110f245ac43d87e90006004400f80270002421c2d495d502762d9a013c01f23a222143ff80170022009c0b18c4f177a54942174027803e47444408755002e2f746748d1b291a0eec34797371a3100962d08000802f018c0018053002e0a7c013803500161c3c01290f505d60b544d18573233220cc5b590610a9e2272012c0170006014c013829d05220f4400882d105c60ba4173802520fe416444b81d522b9009600b80630016000c01382e705d238ac0088f89004a055408180af266100d600f8003163209547ff82e92039009e0018053002e0a7c1488403003e4dcc04a933b121e274c0948fb6802f00d495b805300c6007c01d809b0a36009c00b840326e61c0481e825d00570bc4205402780a60f44031800b113a20246f382df05de37c40508dfa802f00d495b8017004e1d94029800300c6004400f808701f617bc58c8127005500ee01a801723a2) (ReplayFast.packedGroup 6 0x2c12015c6630005009e33a80028027096405196f7171d003e001873b000e107c0048ef30bd60f7c0078173028a088c0098579023e15c4096805700a21b948d2872505de0cdc180802b2386289c20280268057030c19785a908562a3a009c0030e76001c00485eb1de6107c1ef800f028a11c427e848f0026226c2b7816d090a198c010c003285238f471c808e8027000c0048ef309ee1cec2f5841f07be50c4007817301ae53ac009919b27d9004e0018573083e04b40048ef309fa1cec2f583df001e05cc111814500264694392866305de50a419b83010042470c013c4791ef651d470f4021a0720cba009c00304461c24009871d00333be481c9116802747b481c90ce801f042445f8000801300ac85f932c800f3eac001c6a7000500168c581548007003c0028003002606ac00380090022024c05780830dfa03ac04593a3024e17cc04b90b90b5e512439a8367112602ac428862e8013004c0c240078026001c00c8034800f001c004401981aa004e0318013003223440138035004212c402d88c52b8900d60ce81a30a6209ea013c0190026009c0d186a304f5009e031801911a203440098021800a046200cc01300c6001405991770a361cfcad881190345004e00c803b004200d4013811106ce1bf421580050006004c04580ab024e1a3c2f9895d0e65004e00c803b004200d401381110dfa0394215839100061f94044806300ee0dd41b680410506004ca778733280e08ac44881470f721ea2009c68f0d220154093803f0026409409c4041aa6a060c7a340358856000c1428a1d1d5649941b881a50fb61f54420916b006a01d404580cc80770084029803b0032000c037804a807700eca18873d0efd00ee39e80210752014c09f8063000a146c871904905d24d0a010c003004200ec26a84710166108c025805d061a0fec2ca80e906ce034a01dc063016202cc28d8423000a5274b01803f0b965022010caff003301b405280190042177404880890fc2122c03c80bd00b9008600c80a5072201b40718005000601c43f2828501120ebc3ed87d510821f7c8d5848b017601e40849007004211c42bb813d006a203c2604035813e000a010c0a51dca01c200cc0a5072201b40028003014216d400c8071050a0ebc3ed87d50b4e21048d581090db6537200cc0a5003245dc0a4873e800b003c0108005006a00ec57f806300da028402f85a70359006604888910392047400c83ad24ce028201dc035001e00142118021092e018c04880b30bba2bfc3f0808901c601b4245805f00f200ec0934035808200d4058812700c6017a020c00f014a00142118021023a10fc02080470286025409d94c104fe018204ac00f0bba0012023c411026a1eea01ac00f006a09fc00280632c3245dc05e805d0e7d00ee4d7870b005a18141d185cf05de0fea01ac003001e008400280b30076108c4628047064e00d447692cf13ae4c444b181211f8604b41da87db1082185c23885050ae21a341f7403584b2169c0d440058042125c0018005012a02c4031805f024e00d43748109025250144484035801e02540108003000a0a1406587e5025602c4031805f024e00ec24b9007298e04344498129006904ae0528041026a22da01ac70b14021bbc23e8035192504a605280b1050a16e445094c10d1e2dd4020410d812a018c058805f0c02049a065c003001e00840028285012a029403180b100be049c01d82590276530402085a702122bd204ac0210006001414292650fae1fe43ea916b0fb62104031809508563aaca9281a500ea0334842809f92fa049a04ac00500c60084001828524ca1f548b587db0eaa2104033806d00be053c0a881271d9e052c04a86110bee032c04f86b30d321adc347805506e6004c272803f023a06bc09440cb81164bfc35080cb06b60fc203ac6fd0e6a16bc2dc8132800b003c01081c9000604ac0388053004e001403a87e50112018c08886fd00ce053c0a8810d0e6a1ccc2d785b90b7e0d1409981a51d561dec31b8283051203b40c34111a89204442d785b9034a04ca086c89111321f5c3f487ff24ca49c49828a5d2b020a0c021812f067e07fc236400580ce001453e9693043e25d411680ed11221f5c3f4926524e22974021810d00c604dc0a787811d0100860d88011001200820d8c01100060c4c0d880af0106018c075805f0116049a0d8c0af0146169c031805f035b06a409341ab8022024c2158082835323140d1c109007e2eb40cec03f02a90156347869100a90516a398172819701e40a2947e803301b406584290031046608c86532269005e07c80e71e463cc400b8f1a830f04bc224405ba316023427f401fa7ce0b5400f805b108a016c8b2818708fa4fbc4c34187a7ce0b5420391650e121bbc95c83f70ade458c11081a30e563de4ab94185802200220a9d1cb194d04a637e85b9238e38b2075c8d900c600840498371085603ac22594b3296a1fe43fe87f70d1e054c34c869701d204a442787e90bbe45ac1808287050219ac20c81af0136183a0c1c30101d105ce0b985ea80df0f140378691024d05cea75933c827309fc4e0813882e306e4430416d8af217bc2f5917920be37120b5c4fd03e505a627b8bac82cf16d4218880a82c74804929855882b304b40354155821201ea0a9c8d90d1e1a44093803f1cc5002e24d800a82a3)))) (q (q (ReplayFast.packedGroup 6 0x10c001801d00ae013405e81110e5654ec12b8051237a4a8403d90ed00ee0b8477b884a80f713f47bc407781f2381a028d53b0286095a026c00324a6010c00e805700ea11e48674043803a015c01ec075001f2dac871400b84ea164c7e340038006007402b8075021a003c7a084b3048e092c00e8057021a460c87990e3007a002c32b80e88017019c02b80751eca083c2bf80df0016010a01ec01d00ae04348c190f3232200f432b84f721d605542c981c11f6d010e7b28177033e3c3c17582e10216563481e905d0f0e097c0218382801f000c0bb801d00ae01d48768007031a064417882eb05c2429c78780f109663d948768075021a0ae487192e32d52143486785190692423a003ce0701ce03e486c92e521c5000e0038075003a015c259802d021a00440268255217e028407581112e86265499e8003020203ec035800f059e266417a404d800e013405080eb2e864cf4765806a809b004402680bd2c5601a2026c00700ea007402b84b3021a013400180c1135d013681595392b6a29ac09980470cfa57fc2bc4047803602542dc84f4808b480499f4007803a015c08680111e82028404486e5008a15cc58f8006808b007402b810d1e8202848bb8009000d007608680b3008a54ec00e80631e81007605980452a7601d400e80f7096603ec33e8140803b01d405980af008a54eca9c825501ae3ecc08684a30e560074b69955301ae390c01482d305b21f22022c08b0dca02cc03a810d008a018c07b91bd2225011604586e529cd00c6b1f95950ab2147c03d402f8166035c03a836b113e169c0d3401d803a00bc04586e30dca035c03a810d06b20d8c022401d805e035c059802d00ea04340088031278a53c40809745256254e40238029096612d4042801d05f5011e0088ef700a205d2018c0d7005a0044018862108420044016802f01161b9402682ab04d60116a7382fc806300bc04586e529ce0bfa017c0b32a7601d4ada80d7021a45fc008802d09463ecca9c808b04aa129c07d933f14d600c417b82cf04e61b94057872b0e86021c017825b0ae500c600e83f9096a00a2017c0b92b32434a016c0550802022a014c43f0051006e8888e1501f2441a00cc01901fe03f4001808f004e1b52001c01b003203fc00180d50192068a014c36b193613d433991508037032400c80ff000603540628113006212b4063802d005e006c179819502de04ac06b82dd0d5a037200dc02f019200c400c80ff01e6140c00180d5018a044c256802d0ae61b94022801b04e61a04a20802902de035c06e40298e02063c06e401b803600c40648029005a110425680c700ed011600c82f3005f006c014802d019200c400c80ff01e6140c220800301aa031408984ad018e011401785732d22011c03bc12b2095011e97c80c50b3a00c406484ad003203cc001802d04e61a04065923d02ea38f404083e51e1a38e45494045803600a401684410192031408980c70162022c356904b012609cc0ba80dc805f006400d8029005a03cc2208003018a03f400880c7008a4be4023872d0112024401782e1074d011e062802d008a03cc39581f7010223da00cc0470006031400c87010269006607a804701ee004497c8003018a00b4014816f0aa201a400c4047808e006c0188029130e024c02e82c125f20fca023c0c50006009c09a802d02ea00440638445019200c407a84af0152029c47b806b1b8a044c81c803507ca011c03b40a98aa20352053c0a9018a000c0138135005a05d4064803101ea12bc053812f020e0bbc265412f89ee04ba053c0a9014e140a09ac0831e09029e062959502aa0114053831a825f03140638445019200c407a84af008215c409a810881eb032401884ad025502568a280479c5203e489a4003820603ec01880c9095a02b409580f7004e040407a89b9008e029404a812f058214a400182f4825f03ec080940322ae285a023c103006203242568011018a04bc02380eb049e4cf447b806a808f03ec05e9201018a0494064953904aa020c0cf80bd008e16a42d3878507ca2e3a097c031019212b407d8103025603dc01380bd025e26e4126813701121b8c343413785d20b7ca1f85732c361cb2097d201018a0494095810301f602b408080c922ae09b417a809f01064f7c2b78109267a03ac09781358b4e0ee2097d54b07ca599a095c091005651e2094c52d003f12d497694608007007c001409d813a000a093d727000504861ab8002823f1bac001406980d2000a08ecb29000504665d8800282232d44001410d911e000a00ac015000503aeb74800281d35b1400140e5a5c2000a071c9e30005035e9f3800281ab3bcc00140d390ba000a068cef10005033636280028197410400140bda852000a05dd1b1000502ce8ca80028163461400140af8e52000a055c7210005029638f800281431cec001409f8e3a000a04bc71b0005025638c800281271c2400140918e0e000a047c7390005022e393800281131c940014083881e000a03ccf2d1c4a4444ad18f8080ef2c2ca2f80de80eb4b640014005a68a0012038ca27000501be27b815480c33e2410c933c80bb101400140578cf2000a02ac66f0005014e8bc80ff208d0146016862105c9012e6368c5302ce30c2023c003268e1c943728024806b16e401a4041a202441c08b8e148077077c12a40358b66) (q (ReplayFast.packedGroup 6 0x23c1e886250d1e00740938027090a1b34367807d0702011c02291510e5e07149e3845b1df100960118011003a1214031843107a21a44012804b18da028c0ae805f02e220a42d787fb089a08a4017402580460044031843107a21894347808f024e009c3678377008a07148a889ad043a42d405185b30265008e01180250ab64d64238948310aa1f748ea91b6804b17cc1c786fb29be48543ea88cc80470f4434886250d1e00943538d51011e009c36786cd003a0e04023804515e2010c315806501c601f40d0913b0e5e071422d844700463df203ec521105e12bc235868480871a9c012868f0d223544013801d15e2023c3678045008e0e0402186cd13f21a6c34e86fb204e37dc03e872f2106232c47382231fca06647aa407d87a21954833812d08b6111c2314065803a2bc46a8838f07a2056c6a4806d246a40b2012c6a7086201f41c786910d1e00948ce87e300fe1fec68d844b011e009c9a4402588620e3c34d869d0df6189c01287eb0fd246a43f187f9273611349398080804b1bec34e869b00fa01943138083003a0214061931f004a0c54a2640858df61a7434d807d00ca189c0418431071e1a44347807b1bbe009468d8d01011e009c9a48130804b16bc218838f24c627b40d287f910e2561c2ad802481070e3c1d78123116e53048dc87d5040a0dbc92b8835022a15ec1f18237095616449318d00810310c41c787eb0fe21fa48d4879111321fe48db810f1bbe113405b844a80ff1f843f187d70fd21fec108407d8d221a3c03e86a71aa203945f6407d8d1e1a4403f838f0d361a4434e86fb0d1e02043538431003a0394555894100f90206218801d01021d94557894900f9020600e843114e22c8403ec07d27e501fe03f8c090eca365a03fc6a701ca301203ec7590fc622643fd8735089a057c225407b871e224444988990fae1f8c3ff83b1127a4e6a03bc05700c2006a001c37b000501d60c5800280d30b740014067832e000a030c2f300050176052800280b3027c001404f812e000a026c2ef0005011e1768002808b0b5c001404385c6000a01fc2e9000500260c980028003016400880010006064c0ef8ffc800315bc004803f0001002600180392322002407b80a503261cb40f6825500c203aa004c003002215bc0c9810309ee4a941318001087a029439681ed00121092005c00b225100f616f8002807300ac01c403b81224c2201cc00300ba024405580a1003a095401d814d007100ee04880ab01420074022953b2a7200c42bc857329b2047403184ad009213f40234039814254eca9c8031045204b42d380a309ba09641dc80e10faa502c2c5916b02a500c6035803b026500b63b78046803b020c00140198142095402491910f7d003e02e8002801b0acc1a288b0800f17cc0038283051203b4006828508620e3c37f800f00ca0f7445887e10d2221c41bc87d30bae1624412400f81da001c102838f060602fc11f87a50bae2244449823d0fae1f8cb47400d840a0e3c37f851d0b6e3dfc44888930fae21c43f191b7273605e424687a32d19001e2f98431071e1bfca608ddf07b2218441d920905060a14144889100ca0acc10080ed0fae46dc939848d0f461f441ae823d06f214dca2f400380c6000c088810d000e43b49f7801100d258fc049937300320b041d1855907e6036c2214003801a001c8768075021a01b4001963f2b2a003c01c8d4a801f001c876810d000658fc006806d00ea48a4007805f0d22007401680ff0ab2149489c401d821a001c876801d0007000c05080890dca1b8c017800721da01d408688bf077900b6006806d001e001c001802d00ea3c148f68af315e2017c2f986910d4a1aca006c43f00190076b1f8124801b003400e402f814217aa00ec0032a9d003600390ed020a043400682f105b202cc069853f2cba147c00e810d0166001c876808b0dca00c4b1f80752452195c0ba802e803b45e43e6400d800e43b40828003021a003404580b30dca58fcb2e80311e0a209c8f6803521f100361b3800721da043416d801d12361424001800721da0434b1f8f05104e47b403a92291b9e003c8678f6520ba11a4106800d069a0d7411c92ba803b001c03a800f000602842f585af25320e748f690cf1eca41741ea945f15a5003e00390ed021a00f40b1801d00ea2dac3bc800f19b500f600e8075021a004405080890dca00f46448cdb071e15cc0c091d6807b001c87680752452043401e800f801e331201ec0a101121b942b9812d003a0434008803d00be5424636401d800e43b403a810d1aaa48a4036800f80be438a003c0b5000601d400795111ffe03bc0038533021a438c033850d00ee43d4178804f05d60b84853903d0572417412f89b9010e05dc32b801d25c65aa4867954f211e080c7f1401d81b214c4929817521e6433c7b2857f02c9003e003807521b2052c87184b3149614bc929957c800f001c03a807f21b2052c007400781ae01d403f801d05c241740328093000e40cc03e82eb05e204341e8800317ea3ffc07780430a1a429c81e834108261ec497b809908820d7474c820509f60ef4879404381de019408883d1214640ec1a084130f624bdc74a84fb21be142c1ae8205040243947b08653031201aa00ec01d00ee2fd48714007822201fc03a801100d2033c2b18006803b43640738e068007) (ReplayFast.packedGroup 5 0x4c2f0853300722dac23c806b0af215cc27b80230015005e00e9038802700e400383b916d611e464d839f0032179cba18037002601ac2bc933d019200d400e84f5087e40e4012807902c2005a009c03916d6018400080ac800f10fc00f8063002600e406f80210d4e001a010c03b0bc2008403585790ae613dc011910d222a164c7de4023842656ea010c03916d60004021401380c610fc0138023002600bc00680330041008e35380bb004e018c00f843f01be48a4003800d0043010c0239116801b10fc00a80210af1001e008806d04b23304051974f1b1a1bfc0118c8f27a653bc7a3800d11322c6c00340278022007c06a8cc10146004c35380bb1b1a037c2f98217023e300a009c01f00da330437f80630022028c12c80191b2200a4013801300f61ccc347811922ee36349558c0280533644660806d01be54bc00e807b1609007e0318029087e007c88b40458a4605a200fc43f00b2007c2b885790dda4bcc021401f80b2007c21f84c9003a3fa4068918107c9007e21f801f008a445c0238021805e15cc273806b09a20044238803300320074015805502da121427e81f30041011e2688011087e04b403a80032386007402a804d007e0cbc242830109fa391c19b809c808b10fc00f802f006600642bc85710dca02ac02b804380060102019c01909925184090401f807217841cf83e50a42007a014c43f005200cc01dc0390032179c0948077006f00e400c85e7025200540a08063000100ce014843f00720e7c019806316d60f9400d93cd006b019c33e4033807215c42bc810900a2194c00f83e4805303543c680d5087e0ea401980290b724452014c0d5026601ac0d2812d005100ce32985af07521bf439a88910fae056426e401980c60062014d3d501c10066050808f003a0064024803300a600a2019c01d0032012428d402980320074034800f1fd20174050804f011e050433e80c701924f34770803b00510066021800f003a3fa400c805d0142229c02280332b8a001498392531df2508c01a8469223100ce02180450922023c05093ef114e00dc02e804f28f200cc8ae86012a790116050808f00b602b2021c00f006e00747f4801900ba0284027808f02c60234a3c804300823be481c4043811e02849f788a72c7e565402e849109ee00cc8ae8155023610f201bc00f003a3fa400c805d0142023c07b81632c7e5654453803709ee3be40aa91170b4e11a200cc05d0142023c01c801d02f6006407b4027886202ec00e8b0b004e00ac553898d255609fc9ae8b06804f01c458285ab22ee2a4a012c05f1c3d008e008802500461a443478c53019a0094011869118a6))) (q (ReplayFast.packedGroup 3 0x1bb408480610ca6000c27a85b11c5244940738117228a4bcc89a4003a7aa4bcc0204001800e0ee400080d5005e00cc004800d00ea000c005801389ea0074015804d007a40e464d847904d200948088f7b115241ca005c0070772000406a8009001a000c03a802f0066006405586e5012211e480a8ef920721f9496287850eda3acc0e68fc88013001c1dc800101aa006402b80ab002a1b9403a857109a63be400b400180c6001c1dc8019001202ac00a86e5000215c2004c0130072001c5b5847919360e7c27a800b000600240009039007a00fc02a802500e648d47bd911d209241cc1ea8157013611da005c0070772) (q (ReplayFast.packedGroup 2 0x445c23c91368007000c00080070b4e00042e9843f02120014030801b008a01ba003c003000e01ac002807500c2004a003c061000213d42d885d30ca6000c80d80071e5e0164008843f1c5205fc81c819b14be04947e780d9039600b40b58784800f01d40308f851c5205f400b400380b200042e9843f0ae2) (ReplayFast.packedGroup 1 0x1e00042e98003003a54eca9c85a70061000e0318019000602ac0488b6b087e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36874 : (runProg 6 (evenMask 217) (s36874,get4 s36874 0) p36874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h63 h64 h84 h93 h96 h102 h106 h107 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36874 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7450 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),(R Z4458 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1424,(R Z5277 u107 107),Z1424,Z1424⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6840 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u84 Z184 84),Z3862,(R (R Z7629 u44 44) u108 108),(R u84 Z184 84)⟩,⟨Z871,Z4702,Z871,Z871⟩,⟨(R u106 Z1746 106),Z5401,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2761 117),Z6975,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4086 u107 107),(R (R Z7772 u44 44) u108 108),(R u71 Z368 71)⟩,⟨Z1023,Z4847,Z1023,Z1023⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5553 u93 93) u107 107),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3032 57),(R (R Z7114 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4303,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1215 84),Z4994,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2210 u44 44),Z5705,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3415,(R (R Z7283 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R Z7488 u52 52),(R u65 Z25 65)⟩,⟨(R u71 Z748 71),Z4504,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1545 126),Z5310,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6867 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3923 u96 96),Z7672,(R Z270 u38 38)⟩,⟨(R u84 Z904 84),(R Z4770 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1773,(R Z5431 u96 96),Z1773,Z1773⟩,⟨(R u117 Z2852 117),Z7003,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4197 u93 93),(R (R Z7808 u44 44) u108 108),(R u65 Z424 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4891,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z5579 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7153,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z597 u108 108),Z4338,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 Z1271 121),Z5037,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5817,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3469,Z7336,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7532,(R u1 Z41 1)⟩,⟨Z784,Z4621,Z784,Z784⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5335 u93 93),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2652,(R (R Z6897 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),(R Z3995 u93 93),(R (R Z7723 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u84 Z945 84),Z4793,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5474 u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2913,(R (R (R Z7032 u44 44) u52 52) u108 108),Z2913,Z2913⟩⟩,⟨⟨Z478,Z4229,(R (R Z7837 u44 44) u108 108),Z478⟩,⟨(R u7 Z1135 7),Z4940,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u38 38),(R Z5626 u96 96),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3317,Z7195,Z3317,Z3317⟩⟩,⟨⟨Z647,(R (R Z4386 u93 93) u107 107),Z647,Z647⟩,⟨Z1326,Z5206,Z1326,Z1326⟩,⟨Z2423,Z6725,Z2423,Z2423⟩,⟨Z3527,Z7370,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),Z4662,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5360,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2700,Z6939,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z336 7),Z4027,(R Z7749 u28 28),(R u7 Z336 7)⟩,⟨(R u84 Z1006 84),(R Z4820 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1869 u108 108),(R (R Z5509 u93 93) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7075,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z514,(R Z4264 u96 96),Z514,Z514⟩,⟨(R u71 Z1172 71),(R (R Z4970 u93 93) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R Z5675 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3353,(R Z7250 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z680,(R Z4416 u93 93),Z680,Z680⟩,⟨Z1372,(R Z5232 u93 93),Z1372,Z1372⟩,⟨Z2489,(R (R Z6789 u44 44) u108 108),Z2489,Z2489⟩,⟨Z3574,(R (R Z7419 u44 44) u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,Z7455,(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R Z4464 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1434 84),(R Z5282 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6845 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z194,Z3868,(R Z7641 u52 52),Z194⟩,⟨Z884,Z4735,Z884,Z884⟩,⟨(R u106 Z1752 106),Z5409,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6982 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z387,Z4092,Z7779,Z387⟩,⟨(R Z1049 u53 53),(R Z4871 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1977,(R Z5559 u93 93),Z1977,Z1977⟩,⟨(R u121 Z3048 121),(R (R Z7124 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z574,Z4307,Z574,Z574⟩,⟨(R u84 Z1227 84),Z4999,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2296 46),(R Z5793 u107 107),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3425,(R (R Z7289 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7502 u28 28),(R u65 Z29 65)⟩,⟨Z758,(R Z4591 u107 107),Z758,Z758⟩,⟨Z1554,(R Z5318 u107 107),Z1554,Z1554⟩,⟨Z2629,(R (R Z6878 u44 44) u108 108),Z2629,Z2629⟩⟩,⟨⟨(R u102 Z288 102),Z3955,(R Z7694 u28 28),(R u102 Z288 102)⟩,⟨Z909,Z4776,Z909,Z909⟩,⟨Z1790,(R Z5437 u96 96),Z1790,Z1790⟩,⟨(R u117 Z2863 117),(R Z7007 u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4204 u96 96),(R (R Z7819 u44 44) u108 108),(R u65 Z431 65)⟩,⟨Z1107,Z4921,Z1107,Z1107⟩,⟨(R u71 Z2018 71),(R Z5591 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7159 u44 44) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z605,Z4346,Z605,Z605⟩,⟨Z1288,Z5044,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5823,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3491,Z7346,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R (R Z7548 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z795,Z4630,Z795,Z795⟩,⟨Z1614,(R (R Z5343 u96 96) u107 107),Z1614,Z1614⟩,⟨Z2661,Z6911,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),Z4001,(R Z7734 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z952 84),(R Z4799 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1845,Z5481,Z1845,Z1845⟩,⟨Z2923,(R Z7036 u52 52),Z2923,Z2923⟩⟩,⟨⟨Z483,Z4241,(R (R Z7845 u44 44) u108 108),Z483⟩,⟨(R u7 Z1143 7),Z4946,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2067 102),(R Z5632 u96 96),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3321,(R (R Z7211 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z652,(R Z4393 u93 93),Z652,Z652⟩,⟨(R Z1337 u122 122),Z5214,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2449 u107 107),Z6749,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3533,(R Z7381 u52 52),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,Z7605,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z827 1),Z4667,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),(R Z5384 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2704,(R Z6949 u28 28),Z2704,Z2704⟩⟩,⟨⟨(R u7 Z340 7),Z4039,(R Z7753 u28 28),(R u7 Z340 7)⟩,⟨(R u84 Z1011 84),(R Z4826 u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1897 u53 53),(R (R Z5515 u93 93) u96 96),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2961 121),Z7081,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z522,(R Z4279 u107 107),Z522,Z522⟩,⟨Z1184,(R Z4974 u93 93),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5681,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3373,(R (R Z7255 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨Z686,(R (R Z4435 u96 96) u107 107),Z686,Z686⟩,⟨Z1376,(R Z5239 u96 96),Z1376,Z1376⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6804 u52 52),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3591,(R (R Z7430 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3653,(R (R Z7470 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z4482,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1443 u96 96),Z5287,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6849,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R Z7649 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),Z4739,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5419 u93 93),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z2830 63),Z6989,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4103,(R (R Z7787 u44 44) u108 108),(R u1 Z398 1)⟩,⟨(R Z1070 u93 93),Z4877,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),(R Z5566 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7138,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z583,(R Z4318 u96 96),Z583,Z583⟩,⟨(R u57 Z1242 57),(R Z5024 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2308,(R Z5799 u107 107),Z2308,Z2308⟩,⟨Z3437,Z7300,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R Z7512 u28 28),(R u65 Z33 65)⟩,⟨Z771,(R Z4600 u107 107),Z771,Z771⟩,⟨(R u63 Z1560 63),Z5324,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2635 u52 52),Z6884,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u102 Z292 102),Z3976,(R Z7703 u52 52),(R u102 Z292 102)⟩,⟨Z932,Z4782,Z932,Z932⟩,⟨(R Z1815 u107 107),(R Z5445 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2888,Z7019,Z2888,Z2888⟩⟩,⟨⟨Z446,(R Z4218 u107 107),(R (R Z7823 u44 44) u108 108),Z446⟩,⟨Z1116,Z4925,Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z5596 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7168 u44 44) u52 52) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,Z4359,Z620,Z620⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5193,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z5835,Z2402,Z2402⟩,⟨Z3501,(R Z7353 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z7571,(R u65 Z66 65)⟩,⟨(R Z805 u96 96),Z4642,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5347 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6923,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),(R Z4014 u107 107),(R Z7738 u28 28),(R u71 Z327 71)⟩,⟨(R u84 Z998 84),Z4806,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1856,Z5486,Z1856,Z1856⟩,⟨(R Z2927 u118 118),(R (R Z7049 u44 44) u108 108),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z487,Z4247,(R Z7852 u52 52),Z487⟩,⟨(R u7 Z1149 7),(R Z4953 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2071 102),(R Z5640 u96 96),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3326,(R (R Z7223 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z657,(R Z4399 u93 93),Z657,Z657⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6760 u44 44) u108 108),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3547,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z7613,Z141⟩,⟨(R u65 Z847 65),Z4681,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5390,Z1712,Z1712⟩,⟨(R u84 Z2708 84),(R Z6957 u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z344 7),Z4058,(R (R Z7761 u28 28) u52 52),(R u7 Z344 7)⟩,⟨(R u84 Z1015 84),(R Z4832 u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5523 u93 93) u107 107),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z3018,Z7096,Z3018,Z3018⟩⟩,⟨⟨(R Z543 u107 107),Z4285,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1197,(R (R Z4982 u96 96) u107 107),Z1197,Z1197⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5687,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3382,(R Z7263 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z695,(R Z4442 u96 96),Z695,Z695⟩,⟨Z1388,(R Z5244 u96 96),Z1388,Z1388⟩,⟨Z2507,Z6813,Z2507,Z2507⟩,⟨Z3596,(R (R Z7440 u44 44) u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7481 u52 52),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),Z4492,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5296,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2596,(R Z6854 u52 52),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,Z7655,(R u71 (R u65 Z233 65) 71)⟩,⟨Z897,Z4745,Z897,Z897⟩,⟨Z1767,(R Z5425 u93 93),Z1767,Z1767⟩,⟨(R u63 Z2834 63),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4115,(R Z7794 u52 52),(R u65 Z415 65)⟩,⟨Z1082,Z4883,Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5572 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3102,Z7146,Z3102,Z3102⟩⟩,⟨⟨Z593,Z4322,Z593,Z593⟩,⟨(R u57 Z1253 57),Z5031,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2334,(R Z5805 u107 107),Z2334,Z2334⟩,⟨Z3447,Z7325,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3747,(R Z7520 u52 52),(R u1 Z37 1)⟩,⟨Z778,(R Z4610 u107 107),Z778,Z778⟩,⟨(R u63 Z1571 63),(R (R Z5331 u93 93) u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2645,Z6892,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z308 7),Z3988,Z7713,(R u7 Z308 7)⟩,⟨(R Z941 u20 20),Z4787,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1819,Z5449,Z1819,Z1819⟩,⟨Z2909,Z7024,Z2909,Z2909⟩⟩,⟨⟨(R u106 Z470 106),Z4224,(R (R Z7829 u44 44) u108 108),(R u106 Z470 106)⟩,⟨(R Z1126 u118 118),Z4935,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2047,(R (R Z5620 u96 96) u107 107),Z2047,Z2047⟩,⟨(R u126 Z3301 126),Z7181,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z629,(R (R Z4372 u93 93) u96 96),Z629,Z629⟩,⟨Z1317,Z5200,Z1317,Z1317⟩,⟨(R u63 Z2413 63),Z5855,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3519,(R Z7359 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R Z7590 u28 28),(R u65 Z70 65)⟩,⟨(R Z809 u96 96),Z4651,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1672 1),Z5355,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2696 84),Z6929,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4022,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R u84 Z1002 84),(R Z4814 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1865 u108 108),Z5497,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2941 57),Z7059,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z499,(R Z4259 u93 93),Z499,Z499⟩,⟨(R u71 Z1165 71),Z4963,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2081,(R Z5650 u96 96),Z2081,Z2081⟩,⟨Z3339,Z7241,Z3339,Z3339⟩⟩,⟨⟨(R u46 Z667 46),(R Z4411 u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1363 u28 28),(R Z5227 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2463,Z6780,Z2463,Z2463⟩,⟨Z3566,(R (R Z7407 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,(R (R Z7619 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R u65 Z854 65),Z4686,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1740 106),Z5395,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u84 Z2712 84),Z6968,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4065 u93 93),(R (R Z7766 u28 28) u52 52),(R u71 Z364 71)⟩,⟨(R u84 Z1019 84),Z4841,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1954 102),(R Z5527 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3022 57),(R (R Z7103 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,Z4291,Z547,Z547⟩,⟨(R Z1205 u20 20),(R Z4986 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5693,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3388,Z7273,Z3388,Z3388⟩⟩,⟨⟨(R Z703 u110 110),(R Z4448 u96 96),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1392,Z5252,Z1392,Z1392⟩,⟨(R u121 Z2535 121),(R (R Z6825 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z7446 u28 28),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R (R Z7451 u28 28) u52 52),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),(R Z4459 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1428 84),(R Z5278 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2547 121),(R Z6841 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u84 Z186 84),Z3863,(R Z7630 u52 52),(R u84 Z186 84)⟩,⟨Z873,Z4703,Z873,Z873⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5403,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u117 Z2764 117),Z6976,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4087 u107 107),(R Z7774 u52 52),(R u71 Z369 71)⟩,⟨Z1025,(R Z4868 u107 107),Z1025,Z1025⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R Z5554 u93 93) u107 107),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u57 Z3033 57),Z7120,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4304,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1220 84),Z4995,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2212 u44 44),(R Z5789 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3417,(R Z7285 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3697,Z7494,(R u65 Z26 65)⟩,⟨(R u71 Z749 71),Z4506,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1546 126),(R Z5313 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z6870 u44 44) u108 108),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R Z271 u38 38),Z3927,(R Z7690 u28 28),(R Z271 u38 38)⟩,⟨(R u84 Z905 84),(R Z4771 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1779,(R (R Z5434 u96 96) u107 107),Z1779,Z1779⟩,⟨(R u117 Z2854 117),Z7004,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4199 u93 93),(R Z7810 u52 52),(R u65 Z427 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4892,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z5584 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3119 u122 122),(R (R Z7154 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z598 u108 108),Z4341,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u121 Z1276 121),Z5039,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5818,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3471,Z7337,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R (R Z7535 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z785,Z4623,Z785,Z785⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5337 u93 93),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2656,Z6900,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),(R Z3996 u93 93),(R (R Z7727 u44 44) u108 108),(R u71 Z319 71)⟩,⟨(R u84 Z947 84),Z4794,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5476 u107 107),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2914,(R (R Z7033 u44 44) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u106 Z479 106),Z4231,(R (R (R Z7838 u44 44) u52 52) u108 108),(R u106 Z479 106)⟩,⟨(R u7 Z1137 7),(R Z4943 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2057 102),(R Z5627 u96 96),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3318,(R (R Z7198 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4387 u93 93) u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1328,(R Z5208 u93 93),Z1328,Z1328⟩,⟨Z2429,(R (R Z6727 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3528,Z7377,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R (R Z7601 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z819 1),Z4663,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),Z5361,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2701 84),Z6940,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z337 7),Z4030,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u7 Z337 7)⟩,⟨(R u84 Z1007 84),(R Z4821 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1870 u108 108),(R (R (R Z5512 u93 93) u96 96) u107 107),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2955 121),Z7076,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z515,Z4266,Z515,Z515⟩,⟨(R u71 Z1174 71),(R Z4971 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2105 u42 42),(R Z5677 u107 107),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3355,(R Z7252 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z681,(R Z4422 u96 96),Z681,Z681⟩,⟨Z1373,(R Z5233 u93 93),Z1373,Z1373⟩,⟨Z2490,Z6790,Z2490,Z2490⟩,⟨Z3575,Z7420,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R (R Z7457 u44 44) u108 108),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),(R Z4477 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1435 84),(R Z5283 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2560,(R (R Z6846 u28 28) u52 52),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R Z7645 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z885 u20 20),Z4736,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 Z1753 106),Z5410,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6983,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4094,(R Z7780 u52 52),(R u1 Z389 1)⟩,⟨(R u117 Z1053 117),(R Z4873 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1981 7),(R Z5560 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),Z7127,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z575,Z4308,Z575,Z575⟩,⟨(R Z1232 u96 96),Z5000,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u46 Z2299 46),(R Z5794 u107 107),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3427,(R Z7290 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7503,(R u65 Z30 65)⟩,⟨Z764,(R Z4594 u107 107),Z764,Z764⟩,⟨(R u63 Z1557 63),Z5319,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2632,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u102 Z289 102),Z3963,(R (R Z7695 u28 28) u52 52),(R u102 Z289 102)⟩,⟨Z915,Z4778,Z915,Z915⟩,⟨Z1791,(R Z5438 u96 96),Z1791,Z1791⟩,⟨(R u117 Z2864 117),(R (R Z7012 u44 44) u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z436,Z4205,Z7820,Z436⟩,⟨Z1108,Z4922,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5592 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3203 126),Z7162,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z609,Z4347,Z609,Z609⟩,⟨Z1296,Z5045,Z1296,Z1296⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5825,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3495,(R (R Z7349 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R (R Z7557 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z797,Z4631,Z797,Z797⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5344 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2662,(R (R Z6913 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z324 71),Z4002,(R Z7735 u28 28),(R u71 Z324 71)⟩,⟨Z958,(R Z4800 u96 96),Z958,Z958⟩,⟨Z1847,Z5482,Z1847,Z1847⟩,⟨Z2924,Z7040,Z2924,Z2924⟩⟩,⟨⟨(R u106 Z484 106),Z4243,(R (R (R Z7849 u44 44) u52 52) u108 108),(R u106 Z484 106)⟩,⟨(R u7 Z1145 7),Z4949,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2068 102),(R Z5633 u96 96),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3322,(R Z7213 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z653,(R Z4394 u93 93),Z653,Z653⟩,⟨(R Z1338 u122 122),Z5215,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6751,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3534,(R (R Z7388 u44 44) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z7607,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z840 65),Z4674,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5385 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u84 Z2705 84),Z6950,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4041,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R u84 Z1012 84),(R (R Z4829 u96 96) u107 107),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1899 102),(R (R Z5516 u93 93) u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2962 121),Z7086,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z525,Z4282,Z525,Z525⟩,⟨Z1186,(R Z4976 u93 93),Z1186,Z1186⟩,⟨(R u121 Z2126 121),Z5682,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,Z7258,Z3375,Z3375⟩⟩,⟨⟨Z689,(R (R Z4436 u96 96) u107 107),Z689,Z689⟩,⟨Z1377,(R Z5240 u96 96),Z1377,Z1377⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6808 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3593,Z7431,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,Z7471,(R u1 Z18 1)⟩,⟨(R u71 Z733 71),Z4485,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1461,Z5289,Z1461,Z1461⟩,⟨(R (R Z2584 u52 52) u58 58),Z6851,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R (R Z7650 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z892 84),(R Z4742 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1757 102),(R (R Z5422 u93 93) u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2831,(R Z6990 u52 52),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z401 1),Z4104,Z7788,(R u1 Z401 1)⟩,⟨Z1076,Z4878,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5567 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7139,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z584,(R Z4319 u96 96),Z584,Z584⟩,⟨(R u57 Z1244 57),(R Z5027 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2310,(R Z5800 u107 107),Z2310,Z2310⟩,⟨Z3443,Z7301,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7513,(R u65 Z34 65)⟩,⟨Z774,(R Z4602 u107 107),Z774,Z774⟩,⟨(R u63 Z1562 63),Z5325,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2637 u52 52),Z6886,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u102 Z293 102),Z3983,Z7705,(R u102 Z293 102)⟩,⟨Z935,Z4784,Z935,Z935⟩,⟨(R Z1816 u107 107),Z5446,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7020 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z452,(R Z4219 u107 107),(R Z7825 u52 52),Z452⟩,⟨Z1119,Z4929,Z1119,Z1119⟩,⟨Z2030,(R (R Z5617 u96 96) u107 107),Z2030,Z2030⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7176,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,Z4362,Z621,Z621⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5194 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u63 Z2404 63),Z5840,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3503,(R Z7355 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R Z7576 u52 52),(R u65 Z67 65)⟩,⟨Z806,Z4643,Z806,Z806⟩,⟨(R u1 Z1663 1),(R Z5349 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2693,Z6925,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z328 71),Z4018,(R (R Z7739 u28 28) u52 52),(R u71 Z328 71)⟩,⟨(R u84 Z999 84),Z4808,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1857,Z5489,Z1857,Z1857⟩,⟨(R Z2928 u118 118),(R Z7051 u52 52),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z493,Z4254,Z493,Z493⟩,⟨(R u71 Z1158 71),Z4954,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2072 102),(R Z5641 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3333,Z7224,Z3333,Z3333⟩⟩,⟨⟨(R u46 Z659 46),(R Z4400 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1355,(R (R Z5222 u93 93) u96 96),Z1355,Z1355⟩,⟨Z2454,(R Z6762 u52 52),Z2454,Z2454⟩,⟨Z3550,Z7396,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z156,Z3837,(R (R Z7614 u44 44) u108 108),Z156⟩,⟨(R u65 Z849 65),Z4682,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,Z5391,Z1715,Z1715⟩,⟨Z2709,Z6959,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z361 71),Z4059,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 Z361 71)⟩,⟨(R u84 Z1016 84),(R Z4833 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5524 u93 93),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7099,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z544 u107 107),Z4286,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1198,(R Z4983 u96 96),Z1198,Z1198⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5688,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3384,Z7265,Z3384,Z3384⟩⟩,⟨⟨(R Z700 u110 110),(R Z4443 u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1389,(R Z5245 u96 96),Z1389,Z1389⟩,⟨(R u57 Z2509 57),(R (R Z6814 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7442 u52 52),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R (R Z7483 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),Z4494,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5300,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2602,(R (R Z6859 u44 44) u108 108),Z2602,Z2602⟩⟩,⟨⟨Z247,Z3895,Z7657,Z247⟩,⟨(R u84 Z901 84),Z4746,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1768,(R Z5426 u93 93),Z1768,Z1768⟩,⟨(R u63 Z2842 63),(R Z6998 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4116,(R Z7796 u52 52),(R u65 Z418 65)⟩,⟨Z1088,Z4884,Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5574 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3104,(R (R Z7148 u44 44) u108 108),Z3104,Z3104⟩⟩,⟨⟨(R Z594 u108 108),Z4323,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u57 Z1254 57),Z5033,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2336,(R Z5808 u107 107),Z2336,Z2336⟩,⟨Z3452,(R (R Z7328 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R Z7524 u28 28),(R u1 Z38 1)⟩,⟨Z779,(R Z4611 u107 107),Z779,Z779⟩,⟨Z1574,(R Z5332 u93 93),Z1574,Z1574⟩,⟨Z2646,Z6893,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z309 7),Z3990,(R (R Z7714 u44 44) u108 108),(R u7 Z309 7)⟩,⟨(R Z942 u20 20),(R Z4790 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z5451,Z1822,Z1822⟩,⟨Z2910,(R (R Z7027 u44 44) u108 108),Z2910,Z2910⟩⟩,⟨⟨Z472,Z4225,(R Z7830 u52 52),Z472⟩,⟨(R Z1127 u118 118),Z4937,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2049,(R (R Z5622 u96 96) u107 107),Z2049,Z2049⟩,⟨(R u126 Z3302 126),(R (R Z7184 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z632,(R Z4373 u93 93),Z632,Z632⟩,⟨Z1320,Z5201,Z1320,Z1320⟩,⟨(R u63 Z2415 63),Z5860,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3521,Z7364,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R Z7592 u28 28),(R u65 Z71 65)⟩,⟨(R Z810 u96 96),Z4652,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u1 Z1674 1),Z5356,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2697,Z6931,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z332 71),Z4023,(R (R Z7746 u28 28) u52 52),(R u71 Z332 71)⟩,⟨(R u84 Z1003 84),(R (R Z4817 u93 93) u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1866 u108 108),Z5500,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2945 57),Z7061,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z500,(R Z4260 u93 93),Z500,Z500⟩,⟨(R u71 Z1167 71),Z4964,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5672 u107 107),Z2083,Z2083⟩,⟨Z3341,(R (R Z7244 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u46 Z670 46),(R Z4412 u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1364 u28 28),(R Z5228 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2469 46),(R Z6783 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3568,(R Z7409 u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3859,(R (R Z7623 u44 44) u108 108),(R u84 Z179 84)⟩,⟨(R u65 Z856 65),Z4687,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,Z5397,Z1741,Z1741⟩,⟨Z2713,(R Z6969 u52 52),Z2713,Z2713⟩⟩,⟨⟨(R u71 Z365 71),(R Z4067 u93 93),(R (R Z7768 u28 28) u52 52),(R u71 Z365 71)⟩,⟨(R u84 Z1020 84),Z4843,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1957 102),(R Z5529 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7104,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z548,Z4294,Z548,Z548⟩,⟨(R Z1207 u20 20),(R Z4988 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2202,Z5695,Z2202,Z2202⟩,⟨Z3390,(R (R Z7274 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z704 u110 110),(R Z4449 u96 96),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1393,Z5253,Z1393,Z1393⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6835 u44 44) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3616,(R Z7447 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R Z7452 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R Z4462 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1429 84),(R Z5279 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2548 121),(R Z6843 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u84 Z187 84),Z3864,(R Z7633 u28 28),(R u84 Z187 84)⟩,⟨Z882,Z4722,Z882,Z882⟩,⟨(R u102 Z1750 102),Z5405,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6979,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4089,Z7777,(R u71 Z370 71)⟩,⟨Z1044,(R Z4869 u107 107),Z1044,Z1044⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z5556 u93 93) u107 107),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z3034 57),Z7121,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4305,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1221 84),Z4996,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2213 u44 44),(R Z5790 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3422,(R (R Z7287 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3701,(R (R Z7497 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u71 Z751 71),Z4508,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5314 u96 96),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨Z2613,(R (R Z6874 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u102 Z286 102),(R Z3939 u107 107),(R Z7691 u28 28),(R u102 Z286 102)⟩,⟨(R u84 Z906 84),Z4772,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1782,(R Z5435 u96 96),Z1782,Z1782⟩,⟨(R u117 Z2855 117),(R (R Z7005 u44 44) u108 108),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4200 u93 93),(R (R Z7812 u44 44) u108 108),(R u65 Z428 65)⟩,⟨Z1104,Z4896,Z1104,Z1104⟩,⟨(R u71 Z2013 71),(R (R Z5589 u96 96) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7156 u52 52),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z599,Z4342,Z599,Z599⟩,⟨(R u121 Z1277 121),Z5040,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5820,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3472,(R (R Z7339 u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R Z7537 u52 52),(R u1 Z44 1)⟩,⟨Z788,Z4624,Z788,Z788⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5338 u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2657,Z6908,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),(R Z3998 u96 96),(R (R (R Z7728 u44 44) u52 52) u108 108),(R u71 Z320 71)⟩,⟨(R u84 Z948 84),Z4796,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5478 u107 107),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2921,(R Z7034 u52 52),Z2921,Z2921⟩⟩,⟨⟨(R u106 Z481 106),Z4232,(R (R Z7843 u44 44) u108 108),(R u106 Z481 106)⟩,⟨(R u7 Z1139 7),Z4944,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2058 102),(R Z5629 u96 96),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3319,(R Z7200 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R Z650 u93 93),(R Z4391 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1331,(R Z5209 u96 96),Z1331,Z1331⟩,⟨Z2431,(R (R Z6744 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3530,Z7378,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,Z7602,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),Z4665,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5382 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2702 84),(R (R Z6942 u44 44) u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z338 7),Z4031,(R Z7751 u28 28),(R u7 Z338 7)⟩,⟨(R u84 Z1008 84),(R Z4823 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R (R Z5513 u93 93) u96 96),Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R (R Z7078 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,Z4268,Z518,Z518⟩,⟨(R u71 Z1175 71),(R Z4972 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5678 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3357,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z683,(R Z4423 u96 96),Z683,Z683⟩,⟨Z1374,(R Z5235 u96 96),Z1374,Z1374⟩,⟨Z2500,(R Z6791 u52 52),Z2500,Z2500⟩,⟨Z3579,(R Z7421 u52 52),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7459 u52 52),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),(R Z4478 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1436,Z5285,Z1436,Z1436⟩,⟨Z2570,(R Z6847 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R Z7646 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z887 u20 20),(R Z4737 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1754,Z5415,Z1754,Z1754⟩,⟨(R (R u117 Z2771 117) u125 125),Z6985,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4096,(R (R Z7783 u44 44) u108 108),(R u1 Z392 1)⟩,⟨(R u117 Z1056 117),(R Z4874 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1984 7),(R Z5563 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7128 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z577,(R Z4314 u93 93),Z577,Z577⟩,⟨Z1235,(R Z5021 u107 107),Z1235,Z1235⟩,⟨(R u46 Z2302 46),(R Z5796 u107 107),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3428,Z7294,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7505,(R u65 Z31 65)⟩,⟨Z768,(R Z4595 u107 107),Z768,Z768⟩,⟨Z1558,Z5320,Z1558,Z1558⟩,⟨Z2633,(R (R Z6880 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨Z290,Z3967,Z7699,Z290⟩,⟨Z917,Z4779,Z917,Z917⟩,⟨(R Z1813 u107 107),(R Z5440 u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2876 u127 127),Z7016,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z440,Z4206,(R Z7821 u52 52),Z440⟩,⟨Z1110,(R Z4923 u93 93),Z1110,Z1110⟩,⟨(R u71 Z2021 71),(R Z5593 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z7163 u44 44) u108 108),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z615,Z4351,Z615,Z615⟩,⟨(R (R Z1309 u28 28) u30 30),Z5049,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5826,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3498,Z7350,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R (R Z7561 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z799,Z4632,Z799,Z799⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5345 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2663,Z6916,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z325 71),Z4003,(R Z7736 u28 28),(R u71 Z325 71)⟩,⟨Z961,Z4801,Z961,Z961⟩,⟨Z1850,Z5483,Z1850,Z1850⟩,⟨(R Z2925 u118 118),Z7046,(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨(R u106 Z485 106),Z4245,(R (R Z7850 u44 44) u108 108),(R u106 Z485 106)⟩,⟨(R u7 Z1146 7),Z4950,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2069 102),(R Z5636 u96 96),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3323,(R Z7217 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z654,(R Z4395 u93 93),Z654,Z654⟩,⟨(R Z1339 u122 122),Z5216,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2451 u127 127),(R Z6754 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,Z7389,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,(R (R Z7608 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),Z4675,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5387 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2706,Z6952,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z342 7),Z4042,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u7 Z342 7)⟩,⟨(R u84 Z1013 84),(R Z4830 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z5518 u93 93) u96 96),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z2963 121),Z7088,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,Z4283,Z540,Z540⟩,⟨Z1191,(R Z4977 u93 93),Z1191,Z1191⟩,⟨(R u121 Z2128 121),Z5684,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,(R (R Z7261 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z690,(R Z4438 u96 96),Z690,Z690⟩,⟨Z1384,(R Z5241 u96 96),Z1384,Z1384⟩,⟨(R Z2504 u110 110),Z6810,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3594,(R Z7434 u28 28),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R Z7472 u52 52),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z4486,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5290,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6852 u44 44) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,Z7653,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z894 84),Z4743,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1758 106),(R Z5423 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2832,(R Z6994 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z402 1),Z4113,(R (R Z7791 u44 44) u108 108),(R u1 Z402 1)⟩,⟨Z1077,Z4880,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5569 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7141 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z586,(R Z4320 u96 96),Z586,Z586⟩,⟨(R u57 Z1245 57),Z5029,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2321 u61 61),(R Z5802 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3445,Z7313,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3742,Z7515,Z35⟩,⟨Z775,(R Z4603 u107 107),Z775,Z775⟩,⟨(R u63 Z1563 63),(R (R Z5327 u93 93) u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2640,Z6888,Z2640,Z2640⟩⟩,⟨⟨Z294,Z3984,(R (R Z7708 u44 44) u108 108),Z294⟩,⟨(R Z938 u20 20),(R Z4785 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1817 u107 107),Z5447,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7021,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z454,Z4221,(R (R Z7827 u44 44) u108 108),Z454⟩,⟨(R Z1124 u118 118),Z4930,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2036,(R (R Z5618 u96 96) u107 107),Z2036,Z2036⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7178 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4370 u93 93) u96 96),Z625,Z625⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5195 u96 96),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2407 63),Z5841,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3505,(R Z7356 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,Z7581,(R u65 Z68 65)⟩,⟨(R Z807 u96 96),Z4644,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u1 Z1666 1),(R Z5350 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2694,Z6926,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z329 71),Z4019,(R Z7741 u28 28),(R u71 Z329 71)⟩,⟨(R u84 Z1000 84),Z4811,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1860,Z5492,Z1860,Z1860⟩,⟨(R Z2930 u118 118),Z7052,(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨Z496,Z4255,Z496,Z496⟩,⟨(R u71 Z1161 71),Z4958,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2073,(R Z5644 u96 96),Z2073,Z2073⟩,⟨Z3335,(R Z7225 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z663,(R Z4402 u93 93),Z663,Z663⟩,⟨Z1358,(R Z5223 u93 93),Z1358,Z1358⟩,⟨(R u46 Z2456 46),(R Z6769 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3563,(R Z7401 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z159,Z3841,(R Z7616 u52 52),Z159⟩,⟨(R u65 Z851 65),Z4683,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1728,Z5392,Z1728,Z1728⟩,⟨(R u84 Z2710 84),Z6964,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z362 71),Z4060,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u71 Z362 71)⟩,⟨(R u84 Z1017 84),(R Z4835 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1914 117),(R Z5525 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3020 57),Z7100,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4287,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1202,(R Z4984 u96 96),Z1202,Z1202⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5690,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3385,(R (R Z7268 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z701 u110 110),(R Z4446 u96 96),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1390,(R Z5249 u107 107),Z1390,Z1390⟩,⟨(R u57 Z2515 57),Z6815,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,(R Z7444 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u65 Z23 65)⟩,⟨(R u71 Z745 71),Z4495,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1473 u61 61),Z5301,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6861 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z268,Z3907,(R Z7658 u52 52),Z268⟩,⟨(R u84 Z902 84),Z4749,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1770,(R Z5428 u93 93),Z1770,Z1770⟩,⟨(R u63 Z2843 63),(R (R Z6999 u28 28) u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4191,(R (R Z7799 u44 44) u108 108),(R u65 Z421 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4887,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5575 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3106,Z7151,Z3106,Z3106⟩⟩,⟨⟨(R Z595 u108 108),(R Z4334 u107 107),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1265 121),Z5034,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2339,(R Z5809 u107 107),Z2339,Z2339⟩,⟨Z3454,(R Z7333 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z780,(R Z4614 u107 107),Z780,Z780⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5333 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2647,Z6894,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z314 7),Z3991,(R Z7716 u52 52),(R u7 Z314 7)⟩,⟨Z943,Z4791,Z943,Z943⟩,⟨Z1825,Z5452,Z1825,Z1825⟩,⟨Z2911,Z7028,Z2911,Z2911⟩⟩,⟨⟨(R u106 Z473 106),Z4226,Z7831,(R u106 Z473 106)⟩,⟨(R Z1128 u118 118),(R Z4938 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2052 u38 38),(R (R Z5623 u96 96) u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3304 126),Z7185,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z638,(R Z4374 u93 93),Z638,Z638⟩,⟨Z1322,Z5202,Z1322,Z1322⟩,⟨(R u63 Z2418 63),Z5866,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3522,(R (R Z7366 u44 44) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z87,Z3789,(R (R (R Z7593 u28 28) u44 44) u108 108),Z87⟩,⟨Z811,Z4654,Z811,Z811⟩,⟨(R u1 Z1675 1),Z5357,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2698,(R Z6936 u28 28),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z333 71),Z4024,(R Z7747 u28 28),(R u71 Z333 71)⟩,⟨(R u84 Z1004 84),(R Z4818 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1867,Z5501,Z1867,Z1867⟩,⟨(R u57 Z2946 57),Z7071,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,(R Z4262 u96 96),Z503,Z503⟩,⟨(R u71 Z1169 71),(R (R Z4966 u93 93) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5673 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,(R Z7246 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R Z673 u30 30),(R Z4414 u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1365 u28 28),(R Z5229 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6786,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3570,(R Z7413 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3860,(R (R Z7627 u44 44) u108 108),(R u84 Z181 84)⟩,⟨Z859,Z4698,Z859,Z859⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5398,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u117 Z2757 117),(R Z6972 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4070 u96 96),Z7769,(R u71 Z366 71)⟩,⟨(R u84 Z1021 84),Z4844,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1963 102),(R Z5530 u93 93),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7106,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z551,Z4295,Z551,Z551⟩,⟨(R u84 Z1209 84),(R Z4989 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2204,Z5696,Z2204,Z2204⟩,⟨Z3412,(R Z7276 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z705,(R Z4450 u96 96),Z705,Z705⟩,⟨(R u84 Z1422 84),Z5255,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2541 121),(R Z6837 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,(R Z7448 u28 28),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z7454,(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R Z4463 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1430,(R Z5280 u107 107),Z1430,Z1430⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z189,Z3866,Z7634,Z189⟩,⟨Z883,Z4723,Z883,Z883⟩,⟨(R u102 Z1751 102),Z5406,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6980 u52 52),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z386,Z4091,(R (R Z7778 u44 44) u108 108),Z386⟩,⟨(R Z1046 u53 53),(R Z4870 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R Z5557 u93 93) u107 107),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u121 Z3046 121),Z7122,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z573,Z4306,Z573,Z573⟩,⟨Z1224,Z4997,Z1224,Z1224⟩,⟨Z2295,(R Z5791 u107 107),Z2295,Z2295⟩,⟨Z3424,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7499 u52 52),(R u65 Z28 65)⟩,⟨Z754,(R Z4590 u107 107),Z754,Z754⟩,⟨Z1553,Z5315,Z1553,Z1553⟩,⟨Z2626,(R Z6876 u52 52),Z2626,Z2626⟩⟩,⟨⟨Z287,Z3947,(R (R (R Z7693 u28 28) u44 44) u108 108),Z287⟩,⟨Z907,(R Z4775 u107 107),Z907,Z907⟩,⟨Z1788,(R Z5436 u96 96),Z1788,Z1788⟩,⟨Z2858,Z7006,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z430 65),(R Z4203 u96 96),(R (R (R Z7813 u44 44) u52 52) u108 108),(R u65 Z430 65)⟩,⟨Z1105,Z4901,Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z5590 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7157,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z602,Z4343,Z602,Z602⟩,⟨(R Z1282 u93 93),Z5042,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5821,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3489,(R Z7343 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R (R Z7542 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z791,Z4628,Z791,Z791⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5340 u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2660,Z6910,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z321 71),(R Z3999 u96 96),(R (R Z7729 u44 44) u108 108),(R u71 Z321 71)⟩,⟨(R u84 Z950 84),Z4797,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5479 u107 107),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2922,Z7035,Z2922,Z2922⟩⟩,⟨⟨(R u106 Z482 106),Z4235,(R (R (R Z7844 u44 44) u52 52) u108 108),(R u106 Z482 106)⟩,⟨(R u7 Z1141 7),Z4945,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2059 102),(R Z5630 u96 96),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3320,Z7208,Z3320,Z3320⟩⟩,⟨⟨(R Z651 u93 93),(R Z4392 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1336 u122 122),Z5210,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6746 u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3531,(R (R Z7379 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R Z7603 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z825 1),Z4666,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),(R Z5383 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2703,(R Z6944 u52 52),Z2703,Z2703⟩⟩,⟨⟨(R u7 Z339 7),Z4038,(R (R Z7752 u28 28) u52 52),(R u7 Z339 7)⟩,⟨(R u84 Z1010 84),(R Z4824 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5514 u93 93) u96 96),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2957 121),(R Z7080 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R Z4278 u107 107),Z519,Z519⟩,⟨Z1182,(R Z4973 u93 93),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5680,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3372,(R Z7254 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z684,(R (R Z4434 u96 96) u107 107),Z684,Z684⟩,⟨Z1375,(R (R Z5238 u96 96) u107 107),Z1375,Z1375⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6802 u44 44) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3589,Z7425,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R (R Z7464 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),(R Z4479 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1440 84),Z5286,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6848,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z888 u20 20),(R Z4738 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5418 u93 93) u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2825,(R (R Z6988 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z396 1),Z4100,Z7784,(R u1 Z396 1)⟩,⟨(R u117 Z1062 117),Z4876,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1986 7),(R Z5564 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z580,(R Z4315 u93 93),Z580,Z580⟩,⟨(R u57 Z1239 57),(R Z5022 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2304 46),(R Z5797 u107 107),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3430,Z7298,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7510 u52 52),(R u65 Z32 65)⟩,⟨Z770,(R Z4598 u107 107),Z770,Z770⟩,⟨Z1559,Z5321,Z1559,Z1559⟩,⟨(R Z2634 u52 52),(R Z6883 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u102 Z291 102),Z3974,(R (R Z7701 u44 44) u108 108),(R u102 Z291 102)⟩,⟨Z928,Z4781,Z928,Z928⟩,⟨Z1814,(R Z5441 u96 96),Z1814,Z1814⟩,⟨Z2878,(R (R Z7018 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z443,Z4207,Z7822,Z443⟩,⟨Z1113,(R Z4924 u96 96),Z1113,Z1113⟩,⟨(R u71 Z2022 71),(R Z5595 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z3231 63),(R (R Z7167 u44 44) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z618,Z4358,Z618,Z618⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5054,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z5830,Z2401,Z2401⟩,⟨Z3500,(R Z7351 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R (R (R Z7562 u44 44) u52 52) u108 108),(R u65 Z65 65)⟩,⟨Z802,Z4639,Z802,Z802⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5346 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2664,Z6920,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z326 71),Z4004,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 Z326 71)⟩,⟨Z969,Z4805,Z969,Z969⟩,⟨Z1851,Z5485,Z1851,Z1851⟩,⟨(R Z2926 u118 118),Z7047,(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨(R u106 Z486 106),Z4246,(R (R (R Z7851 u44 44) u52 52) u108 108),(R u106 Z486 106)⟩,⟨(R u7 Z1148 7),(R Z4952 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2070 102),(R Z5638 u96 96),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3325,Z7220,Z3325,Z3325⟩⟩,⟨⟨(R u46 Z656 46),(R Z4396 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1340 u122 122),Z5217,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6757,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3546,(R (R Z7392 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,Z7612,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z845 65),Z4676,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5388 u107 107),Z1706,Z1706⟩,⟨(R u84 Z2707 84),(R (R Z6955 u44 44) u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z343 7),Z4055,(R Z7760 u28 28),(R u7 Z343 7)⟩,⟨(R u84 Z1014 84),(R Z4831 u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z1902 102),(R (R Z5519 u93 93) u96 96),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7091 u44 44) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z541 u107 107),Z4284,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1196,(R Z4979 u96 96),Z1196,Z1196⟩,⟨(R u106 Z2171 106),Z5685,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3378,Z7262,Z3378,Z3378⟩⟩,⟨⟨Z692,(R Z4439 u96 96),Z692,Z692⟩,⟨Z1387,(R Z5242 u96 96),Z1387,Z1387⟩,⟨(R (R Z2506 u108 108) u110 110),Z6811,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3595,Z7437,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,(R (R Z7479 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u71 Z739 71),Z4490,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5293,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6853,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,Z7654,(R u71 (R u65 Z232 65) 71)⟩,⟨Z895,Z4744,Z895,Z895⟩,⟨Z1765,(R Z5424 u93 93),Z1765,Z1765⟩,⟨(R u63 Z2833 63),(R Z6995 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4114,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u1 Z405 1)⟩,⟨Z1079,Z4881,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5570 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7143 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z589,Z4321,Z589,Z589⟩,⟨(R u57 Z1248 57),Z5030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,(R Z5804 u107 107),Z2332,Z2332⟩,⟨Z3446,Z7320,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3743,(R (R Z7518 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z777,(R Z4604 u107 107),Z777,Z777⟩,⟨(R u63 Z1566 63),(R Z5328 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2644,Z6890,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z302 7),Z3986,Z7712,(R u7 Z302 7)⟩,⟨(R Z940 u20 20),(R Z4786 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7023 u44 44) u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4223,(R (R (R Z7828 u44 44) u52 52) u108 108),(R Z462 u42 42)⟩,⟨(R Z1125 u118 118),Z4934,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2038,(R (R Z5619 u96 96) u107 107),Z2038,Z2038⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7179,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4371 u93 93) u96 96),Z626,Z626⟩,⟨Z1315,Z5196,Z1315,Z1315⟩,⟨(R u63 Z2409 63),Z5850,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3506,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R (R Z7584 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R Z808 u96 96),Z4650,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1668 1),(R Z5354 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2695,(R (R Z6928 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z330 71),Z4020,(R Z7743 u28 28),(R u71 Z330 71)⟩,⟨(R u84 Z1001 84),(R (R Z4813 u93 93) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1863,Z5496,Z1863,Z1863⟩,⟨(R u57 Z2939 57),Z7057,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z497,(R Z4257 u93 93),Z497,Z497⟩,⟨(R u71 Z1163 71),Z4960,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2075,(R Z5645 u96 96),Z2075,Z2075⟩,⟨Z3337,(R (R Z7234 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u46 Z665 46),(R Z4403 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1361,(R (R Z5226 u93 93) u107 107),Z1361,Z1361⟩,⟨(R u46 Z2458 46),(R (R Z6775 u44 44) u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3564,Z7404,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,Z7617,(R Z162 u20 20)⟩,⟨(R u65 Z853 65),Z4684,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5394,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u84 Z2711 84),(R (R Z6967 u44 44) u108 108),(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u71 Z363 71),Z4062,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u71 Z363 71)⟩,⟨(R u84 Z1018 84),(R Z4836 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1951 102),(R Z5526 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3021 57),Z7101,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z546,Z4288,Z546,Z546⟩,⟨(R Z1203 u20 20),(R Z4985 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5691,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3386,(R Z7270 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R Z702 u110 110),(R Z4447 u96 96),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1391,Z5251,Z1391,Z1391⟩,⟨(R u57 Z2516 57),(R Z6816 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3614,(R Z7445 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R (R Z7485 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u71 Z746 71),Z4502,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1544 126),Z5305,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z6865 u44 44) u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3919 u93 93),(R Z7671 u52 52),(R Z269 u38 38)⟩,⟨(R u84 Z903 84),Z4769,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1771,(R Z5429 u93 93),Z1771,Z1771⟩,⟨(R Z2848 u53 53),Z7002,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4195,(R Z7801 u52 52),(R u65 Z422 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4889,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5578 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,Z7152,Z3115,Z3115⟩⟩,⟨⟨(R Z596 u108 108),(R Z4335 u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u121 Z1270 121),Z5036,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5814 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3456,Z7334,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R Z7528 u28 28),(R u1 Z40 1)⟩,⟨Z783,(R Z4615 u107 107),Z783,Z783⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5334 u93 93),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2651,Z6895,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),(R Z3994 u93 93),(R (R Z7719 u44 44) u108 108),(R u7 Z317 7)⟩,⟨(R u84 Z944 84),Z4792,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1831,(R Z5473 u107 107),Z1831,Z1831⟩,⟨Z2912,(R (R Z7031 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z476 106),Z4227,(R Z7832 u52 52),(R u106 Z476 106)⟩,⟨(R u7 Z1132 7),(R Z4939 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u38 38),(R Z5625 u96 96),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7192 u28 28),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4375 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1325,Z5203,Z1325,Z1325⟩,⟨(R u63 Z2420 63),Z6714,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3524,Z7367,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7594 u28 28),Z88⟩,⟨(R u1 Z814 1),Z4655,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5358,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u84 Z2699 84),Z6937,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z335 7),Z4026,(R Z7748 u28 28),(R u7 Z335 7)⟩,⟨(R u84 Z1005 84),(R Z4819 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1868 u108 108),Z5506,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2947 57),Z7073,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,(R Z4263 u96 96),Z512,Z512⟩,⟨(R u71 Z1171 71),(R Z4967 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R Z5674 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3352,(R Z7248 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z679,(R Z4415 u93 93),Z679,Z679⟩,⟨Z1369,(R Z5230 u93 93),Z1369,Z1369⟩,⟨Z2488,Z6787,Z2488,Z2488⟩,⟨Z3572,Z7416,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3861,(R (R (R Z7628 u44 44) u52 52) u108 108),(R u84 Z183 84)⟩,⟨Z864,Z4699,Z864,Z864⟩,⟨(R u102 Z1744 102),Z5400,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u117 Z2758 117),Z6973,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4071 u96 96),Z7771,(R u71 Z367 71)⟩,⟨(R u84 Z1022 84),Z4846,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z5552 u93 93) u107 107),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7110,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z557,Z4302,Z557,Z557⟩,⟨Z1212,(R Z4993 u107 107),Z1212,Z1212⟩,⟨Z2207,Z5699,Z2207,Z2207⟩,⟨Z3413,(R (R Z7279 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),(R Z4451 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1423,Z5256,Z1423,Z1423⟩,⟨(R u121 Z2542 121),(R Z6839 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36874 ok36874)
