import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s28857 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981883685014552600) (lf 155653) (lf 155653)) (node (lf 12416589961) (lf 918834387058524214) (lf 12416589961) (lf 12416589961)) (node (lf 186922681647172) (lf 118759604977676) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227941) (lf 127558248497246) (lf 3227941) (lf 3227941))) (node (node (lf 1433745) (lf 125356406440036) (lf 1433745) (lf 1433745)) (node (lf 1499317) (lf 8412724216084984234060) (lf 1499317) (lf 1499317)) (node (lf 123710025195679) (lf 999917874599149590) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506533) (lf 127558248759390) (lf 3506533) (lf 3506533))) (node (node (lf 153933305790472) (lf 918834391085056054) (lf 153933305790472) (lf 153933305790472)) (node (lf 1613893) (lf 9371981940512506298464) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 1044946174962384928) (lf 136904835916005) (lf 136904835916005)) (lf 117658214260822)) (node (node (lf 88521357631641) (lf 954875283268862028) (lf 88521357631641) (lf 88521357631641)) (node (lf 42336231399437) (lf 882806691161735176) (lf 42336231399437) (lf 42336231399437)) (node (lf 3080313) (lf 7231979454286396899370) (lf 3080313) (lf 3080313)) (lf 1144026463994478603))) (node (node (node (lf 4630585349) (lf 1116994972370796568) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 8486529194683838267446) (lf 129204361732267) (lf 129204361732267)) (node (lf 122060287959190) (lf 999917873928060940) (lf 122060287959190) (lf 122060287959190)) (node (lf 3408183) (lf 7674755366246876266558) (lf 3408183) (lf 3408183))) (node (node (lf 5435957261) (lf 125356809093220) (lf 5435957261) (lf 5435957261)) (node (lf 12819308727) (lf 8486466160781729382484) (lf 12819308727) (lf 12819308727)) (node (lf 1843297) (lf 909828290133966874) (lf 1843297) (lf 1843297)) (lf 3506545)) (node (node (lf 14564139161) (lf 112161729675340) (lf 14564139161) (lf 14564139161)) (node (lf 125358554316997) (lf 9372063010803357253738) (lf 125358554316997) (lf 125358554316997)) (node (lf 130857655943338) (lf 7231979450987862016036) (lf 130857655943338) (lf 130857655943338)) (lf 116560312827915)) (node (node (lf 11208532131) (lf 1117009267901005908) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 7305793433487435923464) (lf 1695823) (lf 1695823)) (node (lf 140203706269886) (lf 972881984928333872) (lf 140203706269886) (lf 140203706269886)) (lf 1053962166686400523))) (node (node (node (lf 9739988966106397196292) (lf 9150566928849641881624) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768634470540) (lf 1008922877246570580) (lf 96768634470540) (lf 96768634470540)) (node (lf 1117012018962530456) (lf 7453277321781414592534) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3162443) (lf 8191246189211708604484) (lf 3162443) (lf 3162443))) (node (node (lf 14027202705) (lf 117658214072406) (lf 14027202705) (lf 14027202705)) (node (lf 12819325083) (lf 1144030862041284692) (lf 12819325083) (lf 12819325083)) (node (lf 15101206689) (lf 999917874867585050) (lf 15101206689) (lf 15101206689)) (lf 3383707)) (node (node (lf 981886983952621706) (lf 119858311069786) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1035941177349128326) (lf 7453178234893030866952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773485263) (lf 7453250308979743342630) (lf 140203773485263) (lf 140203773485263)) (lf 136351522422795)) (node (node (lf 125906229502117) (lf 1144034164200161370) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040714443) (lf 8781559980984648679432) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 882809992917844030) (lf 3227913) (lf 3227913)) (lf 1144039658134208523))) (node (node (node (lf 1207006482650996746) (lf 100067102130230) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12819243183) (lf 1117015865373425760) (lf 12819243183) (lf 12819243183)) (node (lf 1826911) (lf 7674728322658879438870) (lf 1826911) (lf 1826911)) (node (lf 3440987) (lf 999917877820375110) (lf 3440987) (lf 3440987))) (node (node (lf 30238650343447) (lf 1144042958682570858) (lf 30238650343447) (lf 30238650343447)) (node (lf 1144019320927797406) (lf 8412724223781565628506) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 127558718357668) (lf 1071957877122252832) (lf 127558718357668) (lf 127558718357668)) (lf 98966248153112)) (node (node (lf 10805829787) (lf 1026920782679015478) (lf 10805829787) (lf 10805829787)) (node (lf 129206509478091) (lf 8191093033839028895752) (lf 129206509478091) (lf 129206509478091)) (node (lf 811091) (lf 7674728331454972461094) (lf 811091) (lf 811091)) (lf 125356808634379)) (node (node (lf 11879637157) (lf 1117021362528911466) (lf 11879637157) (lf 11879637157)) (node (lf 123709085573325) (lf 7674539165976971395084) (lf 123709085573325) (lf 123709085573325)) (node (lf 3277079) (lf 118760544862278) (lf 3277079) (lf 3277079)) (lf 85772108431384)))) (node (node (node (node (lf 548875) (lf 1053941279052611608) (lf 548875) (lf 548875)) (node (lf 828759099600830600) (lf 8486457137089800208438) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1761367) (lf 7453340366678639755276) (lf 1761367) (lf 1761367)) (node (lf 3227943) (lf 7453367415764194721854) (lf 3227943) (lf 3227943))) (node (node (lf 1695883) (lf 136351522717816) (lf 1695883) (lf 1695883)) (node (lf 1499299) (lf 1026932872743518284) (lf 1499299) (lf 1499299)) (node (lf 122610245099727) (lf 7453205266386399789082) (lf 122610245099727) (lf 122610245099727)) (lf 3457383)) (node (node (lf 10268893321) (lf 1026920782142144566) (lf 10268893321) (lf 10268893321)) (node (lf 5704884293) (lf 9372063005305799114848) (lf 5704884293) (lf 5704884293)) (node (lf 136355080093924) (lf 1044949473497317408) (lf 136355080093924) (lf 136355080093924)) (lf 12081004551)) (node (node (lf 123705863938201) (lf 1035940076561678412) (lf 123705863938201) (lf 123705863938201)) (node (lf 1495239061920104460) (lf 118759604944904) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136904835801273) (lf 7453376411968333201450) (lf 136904835801273) (lf 136904835801273)) (lf 1117009265149542484))) (node (node (node (lf 1105927) (lf 918817894384107544) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 8634112154473037873206) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709622509781) (lf 7453178242589612261398) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277119) (lf 972891881472655422) (lf 3277119) (lf 3277119))) (node (node (lf 3288604689) (lf 954875281658249292) (lf 3288604689) (lf 3288604689)) (node (lf 12819292311) (lf 8634085149367948017748) (lf 12819292311) (lf 12819292311)) (node (lf 1585320401457250336) (lf 7674701303260138422298) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3252619)) (node (node (lf 1269787) (lf 1053958872580833364) (lf 1269787) (lf 1269787)) (node (lf 6912860231) (lf 7453115184498247565320) (lf 6912860231) (lf 6912860231)) (node (lf 69826572574823) (lf 7674728330355460833316) (lf 69826572574823) (lf 69826572574823)) (lf 119858848161882)) (node (node (lf 1368227) (lf 1026938374865059926) (lf 1368227) (lf 1368227)) (node (lf 7449747535) (lf 8191237149027105013768) (lf 7449747535) (lf 7449747535)) (node (lf 17047683296) (lf 972885283463266352) (lf 17047683296) (lf 17047683296)) (lf 1035951068658057312))) (node (node (node (lf 106507) (lf 8486529178191163850776) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1117009268303659092) (lf 3288719403) (lf 3288719403)) (node (lf 52232909905995) (lf 891813891356016662) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490125) (lf 8191291225207982391364) (lf 3490125) (lf 3490125))) (node (node (lf 12147990681) (lf 1053965468576858208) (lf 12147990681) (lf 12147990681)) (node (lf 1564735) (lf 8412724221582542372950) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 7453232291282698944544) (lf 6778806339) (lf 6778806339)) (lf 3506559)) (node (node (lf 10805813389) (lf 1035953270164340836) (lf 10805813389) (lf 10805813389)) (node (lf 5436399685) (lf 7231844327605877866504) (lf 5436399685) (lf 5436399685)) (node (lf 1076488969238724782) (lf 882806693175001126) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 954863185621057590)) (node (node (lf 56628540203047) (lf 123157382824032) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 8781587002582412951560) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 999903583229689918) (lf 3178765) (lf 3178765)) (lf 128650377510923))) (node (node (node (lf 112711552868493) (lf 119858311430234) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 1117018064396681316) (lf 16040452267) (lf 16040452267)) (node (lf 53332690034719) (lf 7674737329858134196246) (lf 53332690034719) (lf 53332690034719)) (node (lf 3318163) (lf 972891882277961802) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279848181766) (lf 112162267037772) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 401441) (lf 8634103167064992415834) (lf 401441) (lf 401441)) (node (lf 65427854647335) (lf 7305793446681575456800) (lf 65427854647335) (lf 65427854647335)) (lf 954846692946640920)) (node (node (lf 10671579287) (lf 1116992775226589238) (lf 10671579287) (lf 10671579287)) (node (lf 120410416439491) (lf 7453232278088559411208) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147479) (lf 972886382303821862) (lf 8121147479) (lf 8121147479)) (lf 12483166219)) (node (node (lf 12416589991) (lf 1144050656874578040) (lf 12416589991) (lf 12416589991)) (node (lf 114912791199888) (lf 828753600296828940) (lf 114912791199888) (lf 114912791199888)) (node (lf 3490073) (lf 936859785516154954) (lf 3490073) (lf 3490073)) (lf 954857689203769368)))) (node (node (node (node (lf 1335431) (lf 837769596450029592) (lf 1335431) (lf 1335431)) (node (lf 1044936280432230536) (lf 8265105215404137693238) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12618104422856248672326) (lf 7453376395475658784780) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195179) (lf 1044942878440718398) (lf 3195179) (lf 3195179))) (node (node (lf 1433759) (lf 963870386285101110) (lf 1433759) (lf 1433759)) (node (lf 1482917) (lf 9150621000632472748108) (lf 1482917) (lf 1482917)) (node (lf 140202699579599) (lf 7453232287984164061210) (lf 140202699579599) (lf 140202699579599)) (lf 3457387)) (node (node (lf 101715631349911) (lf 123157785968736) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042086981) (lf 1053967664647323748) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 7453232293481722200100) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 112161729863756)) (node (node (lf 1008894837821505688) (lf 1144026467618766924) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114912724082829) (lf 7231979435594699227144) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438225983) (lf 1044946175633473578) (lf 69826438225983) (lf 69826438225983)) (lf 1035945571099918422))) (node (node (node (lf 581639) (lf 8634031073187070640152) (lf 581639) (lf 581639)) (node (lf 8633913990596238000266) (lf 9371999931821271629878) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709622509721) (lf 972865490508840982) (lf 123709622509721) (lf 123709622509721)) (node (lf 3547567) (lf 999917877283504190) (lf 3547567) (lf 3547567))) (node (node (lf 10805715085) (lf 1008922875233304660) (lf 10805715085) (lf 10805715085)) (node (lf 12416639129) (lf 9150611997831264501844) (lf 12416639129) (lf 12416639129)) (node (lf 15101321433) (lf 1044942876024799258) (lf 15101321433) (lf 15101321433)) (lf 3449251)) (node (node (lf 10404368998033136959498) (lf 981902378054402134) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 56630687883331) (lf 7305586267904576503816) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438324327) (lf 8191246171619522560036) (lf 69826438324327) (lf 69826438324327)) (lf 126455917625355)) (node (node (lf 1315106069256880132) (lf 1117010367412633686) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7449731143) (lf 7674737322161552801800) (lf 7449731143) (lf 7449731143)) (node (lf 3293443) (lf 7674755358550294872112) (lf 3293443) (lf 3293443)) (lf 123152819290123))) (node (node (node (lf 1155211) (lf 9371972893730832941080) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 1026938375267713110) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224209946) (lf 999900282413105174) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424597) (lf 1044957172494745668) (lf 3424597) (lf 3424597))) (node (node (lf 12080873624) (lf 125354795466852) (lf 12080873624) (lf 12080873624)) (node (lf 140200551866543) (lf 1026938370301657174) (lf 140200551866543) (lf 140200551866543)) (node (lf 195719848542276) (lf 855785095008075808) (lf 195719848542276) (lf 195719848542276)) (lf 116557292929035)) (node (node (lf 2214846487) (lf 139649520484464) (lf 2214846487) (lf 2214846487)) (node (lf 180325276237892) (lf 972865489569316872) (lf 180325276237892) (lf 180325276237892)) (node (lf 62129856716849) (lf 118759605190694) (lf 62129856716849) (lf 62129856716849)) (lf 1035927978913873974)) (node (node (lf 10847144912193109417990) (lf 125356406079588) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7583965263) (lf 5682272791614206427148) (lf 7583965263) (lf 7583965263)) (node (lf 3326221) (lf 909834889216999492) (lf 3326221) (lf 3326221)) (lf 139647037456496))) (node (node (node (lf 918828891648401546) (lf 11544002672) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959783715651750) (lf 136351925076080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 69825364451407) (lf 7674755344256643710998) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440993) (lf 127557845991498) (lf 3440993) (lf 3440993))) (node (node (lf 118209782210711) (lf 123157383315552) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033730115) (lf 9371999951612480929882) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 7453376406470775062560) (lf 131407277777095) (lf 131407277777095)) (lf 1026904287253135384)) (node (node (lf 14966579351) (lf 119859251150938) (lf 14966579351) (lf 14966579351)) (node (lf 8043708269824413548682) (lf 7453250292487068925960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800631) (lf 972891879862042662) (lf 8523800631) (lf 8523800631)) (lf 954875280248963148)) (node (node (lf 15637880999) (lf 1008908583326974006) (lf 15637880999) (lf 15637880999)) (node (lf 5839167571) (lf 7453250294686092181516) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 1071967774337515594) (lf 3277083) (lf 3277083)) (lf 1053936881006100504)))) (node (node (node (node (lf 1597603) (lf 954865385785163800) (lf 1597603) (lf 1597603)) (node (lf 10994736874783047434250) (lf 963870383332311094) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 122610110881943) (lf 8191264172823892541452) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178801) (lf 972886383914434622) (lf 3178801) (lf 3178801))) (node (node (lf 1187857) (lf 112162669559884) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 1144026463994773580) (lf 65424633159703) (lf 65424633159703)) (node (lf 9371954918371161194654) (lf 7453277323980437848090) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3408241)) (node (node (lf 12416458905) (lf 12483657840) (lf 12416458905) (lf 12416458905)) (node (lf 125908377247941) (lf 1117019159479058534) (lf 125908377247941) (lf 125908377247941)) (node (lf 15973834954) (lf 891813892295540772) (lf 15973834954) (lf 15973834954)) (lf 12483723275)) (node (node (lf 1335331) (lf 1026937275353432148) (lf 1335331) (lf 1335331)) (node (lf 936861435992506508) (lf 972881982243979272) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718431) (lf 909828291610361904) (lf 17114718431) (lf 17114718431)) (lf 1117010364392734806))) (node (node (node (lf 1630343) (lf 963853890657894424) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1053954475473846348) (lf 95119232770189) (lf 95119232770189)) (node (lf 136903762026649) (lf 7453232285785140805654) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260743) (lf 1071984267414585406) (lf 3260743) (lf 3260743))) (node (node (lf 11879456905) (lf 1144030864054665300) (lf 11879456905) (lf 11879456905)) (node (lf 16711622837) (lf 9371981933915436531796) (lf 16711622837) (lf 16711622837)) (node (lf 15101321377) (lf 8191264180520473935898) (lf 15101321377) (lf 15101321377)) (lf 3187075)) (node (node (lf 120409073901723) (lf 117659287814230) (lf 120409073901723) (lf 120409073901723)) (node (lf 127007486173379) (lf 8191029983444245594120) (lf 127007486173379) (lf 127007486173379)) (node (lf 110621361578709332299202606) (lf 8191291207615796346916) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 12080701552)) (node (node (lf 125905692565667) (lf 1035947773143072858) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 7674755336560062316552) (lf 14966989007) (lf 14966989007)) (node (lf 3514795) (lf 972891880533131312) (lf 3514795) (lf 3514795)) (lf 1035953267949748324))) (node (node (node (lf 1155085) (lf 9150638986443679940632) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1144031965579558998) (lf 7449468967) (lf 7449468967)) (node (lf 14899962010) (lf 7453340372176197894166) (lf 14899962010) (lf 14899962010)) (node (lf 3424599) (lf 972891882009526342) (lf 3424599) (lf 3424599))) (node (node (lf 116560313417880) (lf 126454307094630) (lf 116560313417880) (lf 116560313417880)) (node (lf 860289795624386718) (lf 9371999949413457674326) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15571132612) (lf 936849888300892192) (lf 15571132612) (lf 15571132612)) (lf 128651921014795)) (node (node (lf 4228112411) (lf 954863188640956470) (lf 4228112411) (lf 4228112411)) (node (lf 99739700883462732043010058) (lf 7305649318299359805448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792661942320) (lf 7231979452087373643814) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 112162669420620)) (node (node (lf 12282355879) (lf 126455917707366) (lf 12282355879) (lf 12282355879)) (node (lf 7584096337) (lf 7010456379322219577356) (lf 7584096337) (lf 7584096337)) (node (lf 3260687) (lf 127556503666756) (lf 3260687) (lf 3260687)) (lf 102265051611160))) (node (node (node (lf 81605370723245044590002182) (lf 116560313417812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369155862660497424) (lf 9150539935839179931724) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 105784551419033653416149022) (lf 8781559988681230073878) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375461) (lf 1071975472529522768) (lf 3375461) (lf 3375461))) (node (node (lf 963870386419851398) (lf 12081004656) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13356277955) (lf 8486529217773582450784) (lf 13356277955) (lf 13356277955)) (node (lf 130857454854342) (lf 1044943975939096608) (lf 130857454854342) (lf 130857454854342)) (lf 12080873607)) (node (node (lf 2214797329) (lf 128655344173162) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 7674638242969750470664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2039929) (lf 1044957170481479718) (lf 2039929) (lf 2039929)) (lf 1026932874287022156)) (node (node (lf 15637815461) (lf 1116994974384062518) (lf 15637815461) (lf 15637815461)) (node (lf 6107586579) (lf 882806691430170636) (lf 6107586579) (lf 6107586579)) (node (lf 3244321) (lf 1071971072872398928) (lf 3244321) (lf 3244321)) (lf 102266662223896))))) (node (node (node (node (node (lf 286725) (lf 1008905282778824728) (lf 286725) (lf 286725)) (node (lf 15637881009) (lf 9150503894947532996662) (lf 15637881009) (lf 15637881009)) (node (lf 22817710148) (lf 127555697999884) (lf 22817710148) (lf 22817710148)) (node (lf 3309861) (lf 1071978769453793374) (lf 3309861) (lf 3309861))) (node (node (lf 1695889) (lf 126455918067814) (lf 1695889) (lf 1695889)) (node (lf 1532085) (lf 9150593979034708475980) (lf 1532085) (lf 1532085)) (node (lf 123710025162959) (lf 127557845565462) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359079) (lf 1071978771601277022) (lf 3359079) (lf 3359079))) (node (node (lf 1261025489527685128) (lf 954863188104085558) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 5167947843) (lf 1053965465624068192) (lf 5167947843) (lf 5167947843)) (node (lf 15638257893) (lf 8781559994178788212768) (lf 15638257893) (lf 15638257893)) (lf 123155772399712)) (node (node (lf 123705863954589) (lf 963882482523619404) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388872717) (lf 891813890416492552) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016089) (lf 7453340383171314171946) (lf 16712016089) (lf 16712016089)) (lf 1008922873824018516))) (node (node (node (lf 2483134469) (lf 1144016570135068696) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 8634103147273783115830) (lf 102815948431523) (lf 102815948431523)) (node (lf 118761685827734) (lf 127557845483532) (lf 118761685827734) (lf 118761685827734)) (node (lf 3424567) (lf 972888582937722942) (lf 3424567) (lf 3424567))) (node (node (lf 2214731785) (lf 128655343976554) (lf 2214731785) (lf 2214731785)) (node (lf 12416639143) (lf 8634040113371674230868) (lf 12416639143) (lf 12416639143)) (node (lf 53332689952801) (lf 936849887898239002) (lf 53332689952801) (lf 53332689952801)) (lf 3359091)) (node (node (lf 119307817394313) (lf 963886880033259604) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630279) (lf 1144050653250650224) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7453340379872779288612) (lf 1957999) (lf 1957999)) (lf 117659824472075)) (node (node (lf 11476967587) (lf 1144030865665278036) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 7453367386077380771848) (lf 5436465227) (lf 5436465227)) (node (lf 2089209) (lf 7305793455477668479024) (lf 2089209) (lf 2089209)) (lf 119854284357643))) (node (node (node (lf 10268844169) (lf 9371927857734559154200) (lf 10268844169) (lf 10268844169)) (node (lf 95119165653132) (lf 1026937275756085332) (lf 95119165653132) (lf 95119165653132)) (node (lf 1117015867454570648) (lf 972874286601994262) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3375437) (lf 1044943978355015748) (lf 3375437) (lf 3375437))) (node (node (lf 7674638256168252833928) (lf 1144034162589548634) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015911211163) (lf 8412697199984778100822) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976446263456) (lf 127557845598234) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408255)) (node (node (lf 10805813403) (lf 1144034163663290458) (lf 10805813403) (lf 10805813403)) (node (lf 1035945575395639430) (lf 7674539163777948139528) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773485231) (lf 828759099599880230) (lf 140203773485231) (lf 140203773485231)) (lf 136351522578552)) (node (node (lf 1026919682631049378) (lf 1026943872423198816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14966972615) (lf 972891877848776712) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 891817192172601406) (lf 3260681) (lf 3260681)) (lf 1144039659006836836))) (node (node (node (lf 1207006482449645572) (lf 12483657884) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040468655) (lf 1144037463137697888) (lf 16040468655) (lf 16040468655)) (node (lf 53332690034775) (lf 972885281718435862) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473755) (lf 127557845958726) (lf 3473755) (lf 3473755))) (node (node (lf 47832447000599) (lf 139648446742640) (lf 47832447000599) (lf 47832447000599)) (node (lf 516145) (lf 1008926170815397978) (lf 516145) (lf 516145)) (node (lf 1892455) (lf 7453340377673756033056) (lf 1892455) (lf 1892455)) (lf 98966248185880)) (node (node (lf 10805829783) (lf 1035927981933772854) (lf 10805829783) (lf 10805829783)) (node (lf 120410282221763) (lf 828753600028393480) (lf 120410282221763) (lf 120410282221763)) (node (lf 203417570787410) (lf 972885282792177702) (lf 203417570787410) (lf 203417570787410)) (lf 126456320278539)) (node (node (lf 12416508069) (lf 1144042960293183594) (lf 12416508069) (lf 12416508069)) (node (lf 123709085556881) (lf 8191048000041778364428) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293463) (lf 999907981276201030) (lf 3293463) (lf 3293463)) (lf 98967590469656)))) (node (node (node (node (lf 286739) (lf 98966247964696) (lf 286739) (lf 286739)) (node (lf 1044936280432230564) (lf 8634031089679745056822) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47834326425623) (lf 972881982512414732) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260711) (lf 7674728344649111994430) (lf 3260711) (lf 3260711))) (node (node (lf 1302663) (lf 139650057601150) (lf 1302663) (lf 1302663)) (node (lf 1532067) (lf 9150611993433217990732) (lf 1532067) (lf 1532067)) (node (lf 140202699612375) (lf 972865490777276442) (lf 140202699612375) (lf 140202699612375)) (lf 3359083)) (node (node (lf 12416393367) (lf 1053942379906416694) (lf 12416393367) (lf 12416393367)) (node (lf 6778626117) (lf 8634112179761805312100) (lf 6778626117) (lf 6778626117)) (node (lf 1925227) (lf 999917875270238240) (lf 1925227) (lf 1925227)) (lf 12081004679)) (node (node (lf 123705863938193) (lf 1053954475071193164) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495237412451287052) (lf 999900281473581064) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136904768684216) (lf 7674755355251759988778) (lf 136904768684216) (lf 136904768684216)) (lf 1144030862041055243))) (node (node (node (lf 73735) (lf 9150503878454858579992) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 1035927977370370102) (lf 129205167022243) (lf 129205167022243)) (node (lf 136903762043093) (lf 828750302432985110) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309887) (lf 8191291221909447508030) (lf 3309887) (lf 3309887))) (node (node (lf 5436088337) (lf 1035940074951065676) (lf 5436088337) (lf 5436088337)) (node (lf 12282290327) (lf 8486529211176512684116) (lf 12282290327) (lf 12282290327)) (node (lf 1585320401457250336) (lf 972881983451938842) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375481)) (node (node (lf 1270031589404983306) (lf 116559776186452) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 6912925767) (lf 7674476113383164837896) (lf 6912925767) (lf 6912925767)) (node (lf 62129856897103) (lf 972885282657959972) (lf 62129856897103) (lf 62129856897103)) (lf 123157383012448)) (node (node (lf 1400995) (lf 1035945574119817302) (lf 1400995) (lf 1400995)) (node (lf 5302214727) (lf 1044942874816839688) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 7453376415266868084784) (lf 3162371) (lf 3162371)) (lf 1053965467167572064))) (node (node (node (lf 221195) (lf 8634103130781108699160) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1144030866067931220) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 909828289865531414) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342673) (lf 1044949475913236548) (lf 3342673) (lf 3342673))) (node (node (lf 14295474329) (lf 123155772211296) (lf 14295474329) (lf 14295474329)) (node (lf 8523341879) (lf 1008923971792142422) (lf 8523341879) (lf 8523341879)) (node (lf 6778806307) (lf 7453250305681208459296) (lf 6778806307) (lf 6778806307)) (lf 83571943604235)) (node (node (lf 87971467575436) (lf 125355869208676) (lf 87971467575436) (lf 87971467575436)) (node (lf 4765294601) (lf 7305631303900850290696) (lf 4765294601) (lf 4765294601)) (node (lf 1144045712696787118) (lf 891813892429758502) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 963870384875814966)) (node (node (lf 10846928735012479320070) (lf 1117015864970772576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465229) (lf 999917873659625480) (lf 5436465229) (lf 5436465229)) (node (lf 3195149) (lf 127556101013566) (lf 3195149) (lf 3195149)) (lf 1117021359777448042))) (node (node (node (lf 112711552966797) (lf 125355869569124) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 1144039662160953444) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701911) (lf 972886381230080022) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342687) (lf 8191291228506517274698) (lf 3342687) (lf 3342687))) (node (node (lf 84023517546408279781031942) (lf 116560313548884) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926021586976) (lf 9371972930014716657754) (lf 175926021586976) (lf 175926021586976)) (node (lf 13208400242012121219142) (lf 7674728328156437577760) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 963853892201398296)) (node (node (lf 12819095707) (lf 1144014372990861366) (lf 12819095707) (lf 12819095707)) (node (lf 129206509461699) (lf 7674593206973476683784) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147447) (lf 972888581327110182) (lf 8121147447) (lf 8121147447)) (lf 136351925231736)) (node (node (lf 11879637129) (lf 918836590779400246) (lf 11879637129) (lf 11879637129)) (node (lf 1008921229322190992) (lf 7453232280287582666764) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162395) (lf 118760813297738) (lf 3162395) (lf 3162395)) (lf 963864888458526744)))) (node (node (node (node (lf 1597575) (lf 8264961083723387158552) (lf 1597575) (lf 1597575)) (node (lf 1044936280432214152) (lf 8412679167994082541622) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12618104422856248672278) (lf 972886380558991372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244331) (lf 8781532989073698357310) (lf 3244331) (lf 3244331))) (node (node (lf 1695903) (lf 1035927980323160118) (lf 1695903) (lf 1695903)) (node (lf 12416622757) (lf 1053954470507790412) (lf 12416622757) (lf 12416622757)) (node (lf 140202699579551) (lf 7453250302382673575962) (lf 140202699579551) (lf 140202699579551)) (lf 3285391)) (node (node (lf 101715094462601) (lf 125356809224292) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111747289283) (lf 9371999957110039068772) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545428901930) (lf 7453250307880231714852) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 117659288002646)) (node (node (lf 1008894837821505680) (lf 963886880570130516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112713566560397) (lf 7305766411889671651336) (lf 112713566560397) (lf 112713566560397)) (node (lf 1720444884563640414) (lf 8781559999676346351658) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1053959967663112203))) (node (node (node (lf 1122439) (lf 954846691403137048) (lf 1122439) (lf 1122439)) (node (lf 8633913991695749628042) (lf 954875283671515212) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136903762043033) (lf 7453223278585886048278) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162439) (lf 127557845893182) (lf 3162439) (lf 3162439))) (node (node (lf 11879456909) (lf 1026937273742819412) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 9371972926716181774420) (lf 16711622839) (lf 16711622839)) (node (lf 123710025179297) (lf 7453376403172240179226) (lf 123710025179297) (lf 123710025179297)) (lf 3473785)) (node (node (lf 102815008792731) (lf 1008923975818674262) (lf 102815008792731) (lf 102815008792731)) (node (lf 56630687948871) (lf 7453160220494521352200) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076833839) (lf 7674755351953225105444) (lf 61030076833839) (lf 61030076833839)) (lf 128654940913671)) (node (node (lf 160535408844804) (lf 1144031965176905814) (lf 160535408844804) (lf 160535408844804)) (node (lf 7449862223) (lf 972886380290555912) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 972888581998198832) (lf 3318163) (lf 3318163)) (lf 1117015861950873696))) (node (node (node (lf 1269899) (lf 8634112137980363456536) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 1053959973031985238) (lf 4228243499) (lf 4228243499)) (node (lf 1558295504352788506) (lf 127555698081814) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473749) (lf 1071984267817238596) (lf 3473749) (lf 3473749))) (node (node (lf 14228357272) (lf 1117018062383415396) (lf 14228357272) (lf 14228357272)) (node (lf 140200551866527) (lf 8634112172065223917654) (lf 140200551866527) (lf 140200551866527)) (node (lf 195719848542244) (lf 882806692772347936) (lf 195719848542244) (lf 195719848542244)) (lf 117656804573195)) (node (node (lf 4228128799) (lf 1144050656337707128) (lf 4228128799) (lf 4228128799)) (node (lf 180325276221448) (lf 8191075019440519381000) (lf 180325276221448) (lf 180325276221448)) (node (lf 202317723713616) (lf 999900283486847014) (lf 202317723713616) (lf 202317723713616)) (lf 1053942375476805643)) (node (node (lf 88859811120685952352403462) (lf 1117018063994028132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510223437) (lf 7453160222693544607756) (lf 6510223437) (lf 6510223437)) (node (lf 3162383) (lf 936856486981271620) (lf 3162383) (lf 3162383)) (lf 139646433361931))) (node (node (node (lf 253969) (lf 100067639001142) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1144050657277231224) (lf 1450033) (lf 1450033)) (node (lf 69825364451359) (lf 972888580253368342) (lf 69825364451359) (lf 69825364451359)) (node (lf 3473761) (lf 1071975472126869578) (lf 3473761) (lf 3473761))) (node (node (lf 819742003801809030) (lf 125356406571108) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 5033746499) (lf 1117012562409291866) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 7674737335355692335136) (lf 131407277777063) (lf 131407277777063)) (lf 83571944325144)) (node (node (lf 14966841503) (lf 123157786034272) (lf 14966841503) (lf 14966841503)) (node (lf 8634004080183119200394) (lf 7231916385199915925512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986798679) (lf 1044949473899970598) (lf 7986798679) (lf 7986798679)) (lf 963882479503720524)) (node (node (lf 15637733513) (lf 1026922981836488758) (lf 15637733513) (lf 15637733513)) (node (lf 6107603027) (lf 828759097855049740) (lf 6107603027) (lf 6107603027)) (node (lf 3293467) (lf 118761215950928) (lf 3293467) (lf 3293467)) (lf 94568201453592)))) (node (node (node (node (lf 106663500660870) (lf 963872585039921176) (lf 106663500660870) (lf 106663500660870)) (node (lf 1342130966160039946) (lf 9371909859828724056118) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 119311441649815) (lf 1044946173620207628) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211569) (lf 8191246185913173721150) (lf 3211569) (lf 3211569))) (node (node (lf 1140957193) (lf 116560716070996) (lf 1140957193) (lf 1140957193)) (node (lf 1396180759832092710) (lf 9372062994310682837068) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 9371954918371161129118) (lf 855785094605422618) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3441009)) (node (node (lf 14563942553) (lf 136351925502072) (lf 14563942553) (lf 14563942553)) (node (lf 116561924366530) (lf 1144040757645934694) (lf 116561924366530) (lf 116561924366530)) (node (lf 15973834922) (lf 909828290805055524) (lf 15973834922) (lf 15973834922)) (lf 112162266251275)) (node (node (lf 2617548835) (lf 1035944474608189524) (lf 2617548835) (lf 2617548835)) (node (lf 114362968260748) (lf 8191210127429340741640) (lf 114362968260748) (lf 114362968260748)) (node (lf 17114718399) (lf 936849889374634032) (lf 17114718399) (lf 17114718399)) (lf 1144031962157006934))) (node (node (node (lf 1122313) (lf 9371909843336049639448) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 112162669199436) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930329) (lf 972868789043773462) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293511) (lf 7453376426261984362564) (lf 3293511) (lf 3293511))) (node (node (lf 14026940553) (lf 1026938373254447190) (lf 14026940553) (lf 14026940553)) (node (lf 16711622809) (lf 1053958868554301524) (lf 16711622809) (lf 16711622809)) (node (lf 15101272273) (lf 1044946174559731738) (lf 15101272273) (lf 15101272273)) (lf 3219847)) (node (node (lf 837756402579759242) (lf 1144031964640034902) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 127008023044291) (lf 1044917586049024008) (lf 127008023044291) (lf 127008023044291)) (node (lf 140203773485287) (lf 999917875538673700) (lf 140203773485287) (lf 140203773485287)) (lf 12080513035)) (node (node (lf 12148121765) (lf 1053962171652587610) (lf 12148121765) (lf 12148121765)) (node (lf 16040730831) (lf 972888579313844232) (lf 16040730831) (lf 16040730831)) (node (lf 3383707) (lf 1044949474571059248) (lf 3383707) (lf 3383707)) (lf 1053967664244621323))) (node (node (node (lf 1206973497100812292) (lf 1116976278525575192) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449600047) (lf 1117012566838542426) (lf 7449600047) (lf 7449600047)) (node (lf 122060489179290) (lf 972881983183503382) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490135) (lf 8191291226307494019142) (lf 3490135) (lf 3490135))) (node (node (lf 1237015) (lf 1144040759659315302) (lf 1237015) (lf 1237015)) (node (lf 1144019321196298414) (lf 1117010363386036310) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15571132580) (lf 118759605141536) (lf 15571132580) (lf 15571132580)) (lf 9060614155)) (node (node (lf 4228112407) (lf 963870387895713846) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 7453223270889304653832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723467824) (lf 7453340380972290916390) (lf 202317723467824) (lf 202317723467824)) (lf 119859250413579)) (node (node (lf 15503581351) (lf 1117019163505655910) (lf 15503581351) (lf 15503581351)) (node (lf 6510223377) (lf 7231817308207136849932) (lf 6510223377) (lf 6510223377)) (node (lf 3293455) (lf 1071964475802632260) (lf 3293455) (lf 3293455)) (lf 1026906487148806168))) (node (node (node (lf 1187979) (lf 117659825045590) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 9371900864724097204300) (lf 11879702701) (lf 11879702701)) (node (lf 105785658228184424395685918) (lf 972891878788300822) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391845) (lf 1044957173300052048) (lf 3391845) (lf 3391845))) (node (node (lf 1253401) (lf 136351522848888) (lf 1253401) (lf 1253401)) (node (lf 13624713411) (lf 9371972933313251541088) (lf 13624713411) (lf 13624713411)) (node (lf 130857454854310) (lf 7674755349754201849888) (lf 130857454854310) (lf 130857454854310)) (lf 12080873483)) (node (node (lf 53328528744465) (lf 12483723376) (lf 53328528744465) (lf 53328528744465)) (node (lf 1679437) (lf 972874285662470152) (lf 1679437) (lf 1679437)) (node (lf 25233924214) (lf 7453277332776530870314) (lf 25233924214) (lf 25233924214)) (lf 1053954470104891403)) (node (node (lf 12416491657) (lf 7822338321638029361206) (lf 12416491657) (lf 12416491657)) (node (lf 1744981) (lf 891813890684928012) (lf 1744981) (lf 1744981)) (node (lf 3277089) (lf 122060287705182) (lf 3277089) (lf 3277089)) (lf 918833290231250968))))) (node (node (node (node (node (lf 155659) (lf 1026919681288339480) (lf 155659) (lf 155659)) (node (lf 15637815433) (lf 7896161326730020814902) (lf 15637815433) (lf 15637815433)) (node (lf 14564368581) (lf 1071957875780075532) (lf 14564368581) (lf 14564368581)) (node (lf 3162407) (lf 130857454469230) (lf 3162407) (lf 3162407))) (node (node (lf 1302667) (lf 128654941323370) (lf 1302667) (lf 1302667)) (node (lf 1482915) (lf 8486529206778466173004) (lf 1482915) (lf 1482915)) (node (lf 140202833862871) (lf 6272613645666841002010) (lf 140202833862871) (lf 140202833862871)) (node (lf 3408231) (lf 130857454731374) (lf 3408231) (lf 3408231))) (node (node (lf 153933775577096) (lf 963870387358842934) (lf 153933775577096) (lf 153933775577096)) (node (lf 6778560579) (lf 1117015860944175200) (lf 6778560579) (lf 6778560579)) (node (lf 16712016103) (lf 972891879459389472) (lf 16712016103) (lf 16712016103)) (lf 128653330300939)) (node (node (lf 123705863954585) (lf 981896881033134156) (lf 123705863954585) (lf 123705863954585)) (node (lf 1495239061920104516) (lf 909828288926007304) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712016057) (lf 1044939578563608618) (lf 16712016057) (lf 16712016057)) (lf 1026937272333533268))) (node (node (node (lf 4630618117) (lf 8265060162915189489688) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 1026920778115612726) (lf 129204227498147) (lf 129204227498147)) (node (lf 999917878962077846) (lf 5903651740395191353366) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3211583) (lf 8191264200311683235902) (lf 3211583) (lf 3211583))) (node (node (lf 3288473609) (lf 12483526768) (lf 3288473609) (lf 3288473609)) (node (lf 12416639127) (lf 963886876006727764) (lf 12416639127) (lf 12416639127)) (node (lf 193520556818512) (lf 118759605092378) (lf 193520556818512) (lf 193520556818512)) (lf 3391859)) (node (node (lf 119309428072601) (lf 1026937274816561236) (lf 119309428072601) (lf 119309428072601)) (node (lf 5302181955) (lf 828739306377019400) (lf 5302181955) (lf 5302181955)) (node (lf 62129856929895) (lf 972881984123027492) (lf 62129856929895) (lf 62129856929895)) (lf 119858848129114)) (node (node (lf 1351843) (lf 981902378591273046) (lf 1351843) (lf 1351843)) (node (lf 5436465223) (lf 7674728314962298044424) (lf 5436465223) (lf 5436465223)) (node (lf 2089185) (lf 7453367408067613327408) (lf 2089185) (lf 2089185)) (lf 1144034160575987723))) (node (node (node (lf 83572548509830) (lf 1008889886931681304) (lf 83572548509830) (lf 83572548509830)) (node (lf 96768634421388) (lf 1053958873520357460) (lf 96768634421388) (lf 96768634421388)) (node (lf 1117015867454554264) (lf 855785094336987158) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3391821) (lf 1044946177378304068) (lf 3391821) (lf 3391821))) (node (node (lf 1812127763) (lf 1026943870812586080) (lf 1812127763) (lf 1812127763)) (node (lf 12550758555) (lf 981902374027870294) (lf 12550758555) (lf 12550758555)) (node (lf 6913040483) (lf 7453223284083444187168) (lf 6913040483) (lf 6913040483)) (lf 3441023)) (node (node (lf 88521223397517) (lf 1026943871886327904) (lf 88521223397517) (lf 88521223397517)) (node (lf 1035945575865442438) (lf 1044919785072312328) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1144045712696983758) (lf 7453277330577507614758) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 139650057355275)) (node (node (lf 1368103) (lf 1035951071677956192) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 8191291192222633558024) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 909831590682116158) (lf 3293449) (lf 3293449)) (lf 126452897808486))) (node (node (node (lf 95118293082253) (lf 116559776546900) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 1053967669613379684) (lf 11745452199) (lf 11745452199)) (node (lf 53332690034767) (lf 1044942875756363798) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490139) (lf 1071975471858434118) (lf 3490139) (lf 3490139))) (node (node (lf 84022336846697872777953286) (lf 100067639132214) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516129) (lf 9150593986731289870426) (lf 516129) (lf 516129)) (node (lf 56631493189671) (lf 972881983854592032) (lf 56631493189671) (lf 56631493189671)) (lf 819738704125280280)) (node (node (lf 12819112095) (lf 1053942380443287606) (lf 12819112095) (lf 12819112095)) (node (lf 129206375243971) (lf 7231871349203642138632) (lf 129206375243971) (lf 129206375243971)) (node (lf 8523817079) (lf 7453376409769309945894) (lf 8523817079) (lf 8523817079)) (lf 128655343566859)) (node (node (lf 11208532105) (lf 136351522422896) (lf 11208532105) (lf 11208532105)) (node (lf 123159329751244) (lf 8781343810401557757964) (lf 123159329751244) (lf 123159329751244)) (node (lf 3326231) (lf 127556637884486) (lf 3326231) (lf 3326231)) (lf 102266125352984)))) (node (node (node (node (lf 548883) (lf 1116991673835913240) (lf 548883) (lf 548883)) (node (lf 1044931881714614408) (lf 954863184077553718) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 52232641372183) (lf 1044939576550342668) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 972885284402790462) (lf 3309863) (lf 3309863))) (node (node (lf 1433735) (lf 102266796474422) (lf 1433735) (lf 1433735)) (node (lf 102266796671138) (lf 9371972922318135263308) (lf 102266796671138) (lf 102266796671138)) (node (lf 122610245099679) (lf 7453223280784909303834) (lf 122610245099679) (lf 122610245099679)) (lf 3391851)) (node (node (lf 14563877015) (lf 116560716202068) (lf 14563877015) (lf 14563877015)) (node (lf 6778691653) (lf 1035953266137808996) (lf 6778691653) (lf 6778691653)) (node (lf 61030076604459) (lf 127557845647392) (lf 61030076604459) (lf 61030076604459)) (lf 12081004555)) (node (node (lf 725166411895472272) (lf 112162266546252) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1495239061920055308) (lf 127555697967112) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2089087) (lf 972888581595545642) (lf 2089087) (lf 2089087)) (lf 1008923973335646294))) (node (node (node (lf 188423) (lf 8412670144302153367576) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 9371981917422762115126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441764505) (lf 7010483406417541988374) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 1044949475510583358) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 112160655933516) (lf 5436219409) (lf 5436219409)) (node (lf 855785096552431766) (lf 8634103163766457532500) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 193520556703776) (lf 8191210137324945391642) (lf 193520556703776) (lf 193520556703776)) (lf 3408249)) (node (node (lf 10404368998033136959498) (lf 1117009267364134996) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 47834057990211) (lf 828744803935240200) (lf 47834057990211) (lf 47834057990211)) (node (lf 69826572574799) (lf 7674737337554715590692) (lf 69826572574799) (lf 69826572574799)) (lf 123157383045216)) (node (node (lf 1351717) (lf 1053959972629332054) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 8781532959386884407304) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 7674737344151785357360) (lf 3195139) (lf 3195139)) (lf 1053965465221333003))) (node (node (node (lf 352267) (lf 1026904285441196056) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 981902378993926230) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224275530) (lf 936849887629803542) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375445) (lf 999917877686157380) (lf 3375445) (lf 3375445))) (node (node (lf 14295670937) (lf 1035953269090599012) (lf 14295670937) (lf 14295670937)) (node (lf 8523341855) (lf 9150593984532266614870) (lf 8523341855) (lf 8523341855)) (node (lf 7181492323) (lf 7305703374689027883040) (lf 7181492323) (lf 7181492323)) (lf 10470088715)) (node (node (lf 1302559) (lf 1117018063457157220) (lf 1302559) (lf 1302559)) (node (lf 5436399625) (lf 7453205256490795139080) (lf 5436399625) (lf 5436399625)) (node (lf 1144045712428351662) (lf 909828290939273254) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1008906381149601846)) (node (node (lf 10847144907794593103878) (lf 1144037462735044704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750412365) (lf 127557845450760) (lf 53331750412365) (lf 53331750412365)) (node (lf 3244301) (lf 1071961177267748926) (lf 3244301) (lf 3244301)) (lf 1144042956669141003))) (node (node (node (lf 774704907479523466) (lf 126455381196902) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452263) (lf 1144040761672581222) (lf 16040452263) (lf 16040452263)) (node (lf 52232909938767) (lf 8191246163922941165590) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375457) (lf 1044949476315889738) (lf 3375457) (lf 3375457))) (node (node (lf 118208171548823) (lf 117659825176662) (lf 118208171548823) (lf 118208171548823)) (node (lf 1597507) (lf 8634112174264247173210) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 972885282389524512) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 981868290710913048)) (node (node (lf 14966579355) (lf 112162669756492) (lf 14966579355) (lf 14966579355)) (node (lf 129207314800843) (lf 972868788104249352) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523800679) (lf 8191264187117543702566) (lf 8523800679) (lf 8523800679)) (lf 139650460008459)) (node (node (lf 15637815463) (lf 954865387798429750) (lf 15637815463) (lf 15637815463)) (node (lf 123159329751184) (lf 1044926382410612748) (lf 123159329751184) (lf 123159329751184)) (node (lf 3195163) (lf 999910180299456586) (lf 3195163) (lf 3195163)) (lf 981879286968041496)))) (node (node (node (node (lf 1335435) (lf 819738702581776408) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8486466144289054965814) (lf 1400875) (lf 1400875)) (node (lf 12618104419007622332438) (lf 7674755338759085572108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260715) (lf 7453376422963449479230) (lf 3260715) (lf 3260715))) (node (node (lf 1695919) (lf 1053942378832674870) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 9371999943915899535436) (lf 1499191) (lf 1499191)) (node (lf 9371954918371161194702) (lf 7674611231267590848538) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3309935)) (node (node (lf 119307280507017) (lf 126456320852070) (lf 119307280507017) (lf 119307280507017)) (node (lf 125907840311491) (lf 1144039658134306916) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630361895557480490) (lf 7453277329477995986980) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 128654404042763)) (node (node (lf 1008894837821472912) (lf 981901279079645268) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724033677) (lf 7453340364479616499720) (lf 114912724033677) (lf 114912724033677)) (node (lf 1720444884563640382) (lf 999917875941326890) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 117656804786262))) (node (node (node (lf 1237127) (lf 8043744270026546003992) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 963882482926272588) (lf 97318390292645) (lf 97318390292645)) (node (lf 136904298930389) (lf 972867689532129302) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211591) (lf 1071975471321563198) (lf 3211591) (lf 3211591))) (node (node (lf 14026940557) (lf 1035944472997576788) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297241) (lf 8634112170965712289876) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321425) (lf 7674755346455666966554) (lf 15101321425) (lf 15101321425)) (lf 3506553)) (node (node (lf 120407194837147) (lf 1026938374328189014) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217821735768159698950) (lf 7674521149379438624776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324303) (lf 1044946175230820388) (lf 69826438324303) (lf 69826438324303)) (lf 128654940913675)) (node (node (lf 11611185315) (lf 1008926175378800730) (lf 11611185315) (lf 11611185315)) (node (lf 14027448523) (lf 8191246156226359771144) (lf 14027448523) (lf 14027448523)) (node (lf 3449251) (lf 8191264192615101841456) (lf 3449251) (lf 3449251)) (lf 1144037459715145824))) (node (node (node (lf 1400971) (lf 1035911484695953432) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 117660227338326) (lf 7449468971) (lf 7449468971)) (node (lf 122610245001371) (lf 1071957876451164182) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490133) (lf 7674755370644922777670) (lf 3490133) (lf 3490133))) (node (node (lf 14228553880) (lf 1144039660147687524) (lf 14228553880) (lf 14228553880)) (node (lf 140200551833775) (lf 9371981935014948159574) (lf 140200551833775) (lf 140200551833775)) (node (lf 195719848296484) (lf 891813892027105312) (lf 195719848296484) (lf 195719848296484)) (lf 119855827861515)) (node (node (lf 6375612447) (lf 102266796671030) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 1044923083607244808) (lf 1663051) (lf 1663051)) (node (lf 202317723713584) (lf 127555698212902) (lf 202317723713584) (lf 202317723713584)) (lf 100063074762763)) (node (node (lf 12282290339) (lf 1144039661758300260) (lf 12282290339) (lf 12282290339)) (node (lf 7583965261) (lf 972859992279531532) (lf 7583965261) (lf 7583965261)) (node (lf 3211535) (lf 118760410644548) (lf 3211535) (lf 3211535)) (lf 94568470216728))) (node (node (node (lf 385041) (lf 12483723420) (lf 385041) (lf 385041)) (node (lf 7583703087) (lf 8486457149184428113996) (lf 7583703087) (lf 7583703087)) (node (lf 69825364418639) (lf 8191264178321450680342) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490145) (lf 999917878491463760) (lf 3490145) (lf 3490145))) (node (node (lf 963857191877664902) (lf 126455918198886) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 5570617411) (lf 1144034160576168026) (lf 5570617411) (lf 5570617411)) (node (lf 128108608413863) (lf 972886381901168672) (lf 128108608413863) (lf 128108608413863)) (lf 1116976279532273688)) (node (node (lf 8191210140627843104918) (lf 125356809289828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8634058124478226456714) (lf 7305703361494888349704) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986798647) (lf 999917875672891430) (lf 7986798647) (lf 7986798647)) (lf 981896874993221643)) (node (node (lf 12416589989) (lf 1035930181091246134) (lf 12416589989) (lf 12416589989)) (node (lf 5704933395) (lf 7453277316283856453644) (lf 5704933395) (lf 5704933395)) (node (lf 3178785) (lf 999913478834339920) (lf 3178785) (lf 3178785)) (lf 1144008873553674264)))) (node (node (node (node (lf 872488965) (lf 1026922979823222808) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 8486511180285328752694) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 122609976533143) (lf 8781559983183671934988) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244337) (lf 1044943977952362558) (lf 3244337) (lf 3244337))) (node (node (lf 2214731789) (lf 117660227698774) (lf 2214731789) (lf 2214731789)) (node (lf 1396180759832092694) (lf 8043744303011894837332) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 9371954918370892693662) (lf 882806692369694746) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3457393)) (node (node (lf 12416393353) (lf 139650460385406) (lf 12416393353) (lf 12416393353)) (node (lf 125358017388738) (lf 9372063008604333998182) (lf 125358017388738) (lf 125358017388738)) (node (lf 130857655943338) (lf 936849888569327652) (lf 130857655943338) (lf 130857655943338)) (lf 112162266767436)) (node (node (lf 2885984291) (lf 1053958873117704276) (lf 2885984291) (lf 2885984291)) (node (lf 112713499443340) (lf 1044939576281907208) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114587327) (lf 118759605272624) (lf 17114587327) (lf 17114587327)) (lf 1144031961552699403))) (node (node (node (lf 1677795333) (lf 8265123213309972791320) (lf 1677795333) (lf 1677795333)) (node (lf 792728653582860428) (lf 1117004870257147980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1117015867454570708) (lf 1044926383081701398) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3342663) (lf 7674737355146901635140) (lf 3342663) (lf 3342663))) (node (node (lf 11879587985) (lf 1035945572509204566) (lf 11879587985) (lf 11879587985)) (node (lf 1116994424628740248) (lf 9371999948313946046548) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123709622460577) (lf 972891879056736282) (lf 123709622460577) (lf 123709622460577)) (lf 3416479)) (node (node (lf 981871590655615114) (lf 1026940573351444570) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 127008023109831) (lf 828747002958528520) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411994831) (lf 127557845680164) (lf 131407411994831) (lf 131407411994831)) (lf 12080734320)) (node (node (lf 15369347237) (lf 119858847940698) (lf 15369347237) (lf 15369347237)) (node (lf 13893198023) (lf 8191264170624869285896) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 999917876343980080) (lf 3178761) (lf 3178761)) (lf 125351842578443))) (node (node (node (lf 9887797105876965343236) (lf 1143997876692451352) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702699) (lf 1026943872825852000) (lf 11879702699) (lf 11879702699)) (node (lf 14698496154) (lf 7305793441184017317910) (lf 14698496154) (lf 14698496154)) (node (lf 3359067) (lf 1044949476047454278) (lf 3359067) (lf 3359067))) (node (node (lf 30238247673875) (lf 128653330350186) (lf 30238247673875) (lf 30238247673875)) (node (lf 1144019321196298398) (lf 1144031961552912470) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 127558718357668) (lf 999900283084193824) (lf 127558718357668) (lf 127558718357668)) (lf 136348502523915)) (node (node (lf 6375596055) (lf 981884786405228598) (lf 6375596055) (lf 6375596055)) (node (lf 113813212455107) (lf 7674584199774221926408) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 972881984257245222) (lf 974947) (lf 974947)) (lf 119859250815066)) (node (node (lf 15503646887) (lf 1144040761269928038) (lf 15503646887) (lf 15503646887)) (node (lf 7583965201) (lf 7305604284502109274124) (lf 7583965201) (lf 7583965201)) (node (lf 3162391) (lf 909835988728627270) (lf 3162391) (lf 3162391)) (lf 1035913686403563544))) (node (node (node (lf 1187975) (lf 119858848301146) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 8412679180088710447180) (lf 11879686289) (lf 11879686289)) (node (lf 123710025195735) (lf 8191291199919214952470) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424613) (lf 8781650092559614853200) (lf 3424613) (lf 3424613))) (node (node (lf 18143619768329) (lf 139650057732222) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 8634112177562782056544) (lf 13624729795) (lf 13624729795)) (node (lf 127558852591782) (lf 972888580924456992) (lf 127558852591782) (lf 127558852591782)) (lf 12080873611)) (node (node (lf 6509830169) (lf 136351925567608) (lf 6509830169) (lf 6509830169)) (node (lf 44535388921925) (lf 8191147077034557440008) (lf 44535388921925) (lf 44535388921925)) (node (lf 25233924214) (lf 909828291207708714) (lf 25233924214) (lf 25233924214)) (lf 112159246647372)) (node (node (lf 15637880997) (lf 8486421108292781178934) (lf 15637880997) (lf 15637880997)) (node (lf 186922681647172) (lf 909828289194442764) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178789) (lf 15571026104) (lf 3178789) (lf 3178789)) (lf 954862087250280472))))) (node (node (node (node (node (lf 286731) (lf 1035926880543096856) (lf 286731) (lf 286731)) (node (lf 15637880969) (lf 8043735279319965663286) (lf 15637880969) (lf 15637880969)) (node (lf 14497259716) (lf 7231979437793722482700) (lf 14497259716) (lf 14497259716)) (node (lf 3211559) (lf 7305793463174249873470) (lf 3211559) (lf 3211559))) (node (node (lf 1433739) (lf 12080873584) (lf 1433739) (lf 1433739)) (node (lf 1532087) (lf 8634103159368411021388) (lf 1532087) (lf 1532087)) (node (lf 123710025162911) (lf 7010483408616565243930) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424615) (lf 1071984269562069086) (lf 3424615) (lf 3424615))) (node (node (lf 10805780631) (lf 981884785868357686) (lf 10805780631) (lf 10805780631)) (node (lf 55530505150531) (lf 1144037459111051360) (lf 55530505150531) (lf 55530505150531)) (node (lf 16712016101) (lf 8191291205416773091360) (lf 16712016101) (lf 16712016101)) (lf 10470088816)) (node (node (lf 88521223381137) (lf 1008918478797406284) (lf 88521223381137) (lf 88521223381137)) (node (lf 12248998395249496195084) (lf 936849886690279432) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16711884985) (lf 7453367404769078444074) (lf 16711884985) (lf 16711884985)) (lf 116557293158484))) (node (node (node (lf 4630814725) (lf 8412634115505134338072) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 9371972910223507357750) (lf 129205167038635) (lf 129205167038635)) (node (lf 122060220711062) (lf 7010456384819777716246) (lf 122060220711062) (lf 122060220711062)) (node (lf 3244351) (lf 1044946176975650878) (lf 3244351) (lf 3244351))) (node (node (lf 5435957257) (lf 136351925371000) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 8486484175180238897236) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520556818464) (lf 7453340374375221149722) (lf 193520556818464) (lf 193520556818464)) (lf 3424627)) (node (node (lf 7969822190145161576584) (lf 1035944474071318612) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6912794691) (lf 7305541231908302716936) (lf 6912794691) (lf 6912794691)) (node (lf 69826572574827) (lf 1044939578160955428) (lf 69826572574827) (lf 69826572574827)) (lf 119858847760395)) (node (node (lf 11476983971) (lf 1008923976355545174) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 972885280778911752) (lf 6376005711) (lf 6376005711)) (node (lf 2040033) (lf 7674728336952530599984) (lf 2040033) (lf 2040033)) (lf 1026943869403299936))) (node (node (node (lf 1138699) (lf 9371954879332323426328) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 116560715710548) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 882806692101259286) (lf 1794139) (lf 1794139)) (node (lf 3457357) (lf 972891881875308612) (lf 3457357) (lf 3457357))) (node (node (lf 5570224147) (lf 1035951070067343456) (lf 5570224147) (lf 5570224147)) (node (lf 104466155389082) (lf 9150566962934502342742) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181475939) (lf 828753601639006240) (lf 7181475939) (lf 7181475939)) (lf 3473791)) (node (node (lf 10537361549) (lf 123156845953120) (lf 10537361549) (lf 10537361549)) (node (lf 8486466157489704943750) (lf 828750301493461000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1144045712696983726) (lf 855785095410728998) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 918834384642424843)) (node (node (lf 56628540137507) (lf 1053965470187470944) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040845519) (lf 1044949471886704648) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 118760007991358) (lf 3326217) (lf 3326217)) (lf 1144040758250029158))) (node (node (node (lf 112710479126669) (lf 117659288174678) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 125356808732772) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701915) (lf 7453376400973216923670) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162463) (lf 1044957172628963398) (lf 3162463) (lf 3162463))) (node (node (lf 84023517438318590189256710) (lf 12483723436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228259873) (lf 8486529214475047567450) (lf 4228259873) (lf 4228259873)) (node (lf 61029808136231) (lf 1044939577892519968) (lf 61029808136231) (lf 61029808136231)) (lf 102264783069208)) (node (node (lf 14966595743) (lf 100067638640694) (lf 14966595743) (lf 14966595743)) (node (lf 129207314784459) (lf 7305658325498614562824) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147495) (lf 7674737338654227218470) (lf 8121147495) (lf 8121147495)) (lf 128655343837290)) (node (node (lf 15637733541) (lf 139650057355376) (lf 15637733541) (lf 15637733541)) (node (lf 1008921229322190992) (lf 7453205258689818394636) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3424537) (lf 1071965575314260038) (lf 3424537) (lf 3424537)) (lf 918828892184739864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144013271600185368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936279761125512) (lf 9371900852629469298742) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 65426780905495) (lf 972885281047347212) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162411) (lf 8191237178713918963774) (lf 3162411) (lf 3162411))) (node (node (lf 1695879) (lf 954863187030343734) (lf 1695879) (lf 1695879)) (node (lf 1515701) (lf 8634112166567665778764) (lf 1515701) (lf 1515701)) (node (lf 140202699612319) (lf 828753601236353050) (lf 140202699612319) (lf 140202699612319)) (lf 3441003)) (node (node (lf 88520954929289) (lf 117660227829846) (lf 88520954929289) (lf 88520954929289)) (node (lf 6778560517) (lf 9371981942711529554020) (lf 6778560517) (lf 6778560517)) (node (lf 1630363545429098570) (lf 828753601907441700) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 12081004683)) (node (node (lf 8264866511433774596240) (lf 1117004869854494796) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 114912724082885) (lf 1071957875511640072) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826975227999) (lf 8191264189316566958122) (lf 69826975227999) (lf 69826975227999)) (lf 1026938372113596502))) (node (node (node (lf 319495) (lf 8486457120597125791768) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 1053942375879884854) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 136904298930391) (lf 7453205264187376533526) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522881) (lf 8781587032269226901566) (lf 3522881) (lf 3522881))) (node (node (lf 9731940489) (lf 1144026466008154188) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 1026937270790029396) (lf 12416639157) (lf 12416639157)) (node (lf 123710025179345) (lf 7674728324857902694426) (lf 123710025179345) (lf 123710025179345)) (lf 3424633)) (node (node (lf 1270064574955216906) (lf 1144030865128407124) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 56630151012419) (lf 7231799291609604079624) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826572574767) (lf 972886382169604132) (lf 69826572574767) (lf 69826572574767)) (lf 125356405981195)) (node (node (lf 160531180961796) (lf 117659824685142) (lf 160531180961796) (lf 160531180961796)) (node (lf 6375989319) (lf 7453376393276635529224) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 972886382974910512) (lf 3227907) (lf 3227907)) (lf 123154362925152))) (node (node (node (lf 614411) (lf 9150611964845915668504) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 1008923976758198358) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275482) (lf 118759605059606) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391829) (lf 127557845942340) (lf 3391829) (lf 3391829))) (node (node (lf 14295670941) (lf 1053967667600113764) (lf 14295670941) (lf 14295670941)) (node (lf 11732696719070564040734) (lf 8634103164865969160278) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1876069) (lf 7453277327278972731424) (lf 1876069) (lf 1876069)) (lf 112159246352395)) (node (node (lf 2214846491) (lf 1144039661221429348) (lf 2214846491) (lf 2214846491)) (node (lf 5436383241) (lf 7674566185375712411656) (lf 5436383241) (lf 5436383241)) (node (lf 9372022478413690945710) (lf 936849888703545382) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1008906378532012043)) (node (node (lf 10847144912192639614982) (lf 1053967669210726500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843434573) (lf 1044957168468213768) (lf 62127843434573) (lf 62127843434573)) (node (lf 3293453) (lf 891820490707484740) (lf 3293453) (lf 3293453)) (lf 136348502524016))) (node (node (node (lf 918820095555379338) (lf 128654404452458) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16040583343) (lf 128655343616106) (lf 16040583343) (lf 16040583343)) (node (lf 69825364451415) (lf 1044943975268007958) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408225) (lf 999917878088810570) (lf 3408225) (lf 3408225))) (node (node (lf 118209782161559) (lf 119858848432218) (lf 118209782161559) (lf 118209782161559)) (node (lf 4765294659) (lf 1053962167089184858) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 1044942876427452448) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1008889888475185176)) (node (node (lf 12819095703) (lf 116560716267604) (lf 12819095703) (lf 12819095703)) (node (lf 129207314768067) (lf 8191102041038283653128) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800663) (lf 1044946175365038118) (lf 8523800663) (lf 8523800663)) (lf 139650460115070)) (node (node (lf 12416508041) (lf 963872587053187126) (lf 12416508041) (lf 12416508041)) (node (lf 123159329734800) (lf 828755799320117260) (lf 123159329734800) (lf 123159329734800)) (node (lf 3244315) (lf 127556906319946) (lf 3244315) (lf 3244315)) (lf 1026915283241828376)))) (node (node (node (node (lf 1597579) (lf 9150404799263056248856) (lf 1597579) (lf 1597579)) (node (lf 1342097980609806346) (lf 8634040096878999814198) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 122610110881991) (lf 972888579582279692) (lf 122610110881991) (lf 122610110881991)) (node (lf 3309867) (lf 7674737351848366751806) (lf 3309867) (lf 3309867))) (node (node (lf 7600842271574581133446) (lf 100066028027958) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 1117004865827897420) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265145767599913156766) (lf 8191120065332397817882) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375473)) (node (node (lf 10805780617) (lf 128655344107626) (lf 10805780617) (lf 10805780617)) (node (lf 125908377182403) (lf 9150639029324633423974) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411765419) (lf 882806693040783396) (lf 131407411765419) (lf 131407411765419)) (lf 100067638165515)) (node (node (lf 1008894837687255184) (lf 1008922876843917396) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 114362968260804) (lf 7674701293364533772296) (lf 114362968260804) (lf 114362968260804)) (node (lf 1720444884563509310) (lf 891813893100847152) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 117655261069323))) (node (node (node (lf 1368199) (lf 8265105198911463276568) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1035940076964331596) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709622493337) (lf 828753600967917590) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227975) (lf 1044957172092092478) (lf 3227975) (lf 3227975))) (node (node (lf 10805715081) (lf 116558702444628) (lf 10805715081) (lf 10805715081)) (node (lf 12416622745) (lf 1035944470044786772) (lf 12416622745) (lf 12416622745)) (node (lf 123710025113761) (lf 972888580521803802) (lf 123710025113761) (lf 123710025113761)) (lf 3539321)) (node (node (lf 120409073885339) (lf 1035945573582946390) (lf 120409073885339) (lf 120409073885339)) (node (lf 118211393151171) (lf 972859992011096072) (lf 118211393151171) (lf 118211393151171)) (node (lf 110620845065368920025317422) (lf 972891879727824932) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 128654941184106)) (node (node (lf 15369281699) (lf 1026940573888315482) (lf 15369281699) (lf 15369281699)) (node (lf 14027448519) (lf 1044943974328483848) (lf 14027448519) (lf 14027448519)) (node (lf 3482023) (lf 1044946176036126768) (lf 3482023) (lf 3482023)) (lf 1144037459110920203))) (node (node (node (lf 1663115) (lf 9371981900930087698456) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1117010367815286870) (lf 4228243495) (lf 4228243495)) (node (lf 14899962058) (lf 7305766419586253045782) (lf 14899962058) (lf 14899962058)) (node (lf 3359063) (lf 8191264204709729747014) (lf 3359063) (lf 3359063))) (node (node (lf 14228553884) (lf 1053968767111741542) (lf 14228553884) (lf 14228553884)) (node (lf 140200551833759) (lf 1053959968065929302) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474179749) (lf 909828290536620064) (lf 128108474179749) (lf 128108474179749)) (lf 123154362793995)) (node (node (lf 2080595991) (lf 918834391621926966) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 7231862342004387381256) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792661942320) (lf 1071957877524906022) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 112162668904459)) (node (node (lf 15503515811) (lf 1053968768722354278) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192781) (lf 6272586616372495335436) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244303) (lf 999906881764573252) (lf 3244303) (lf 3244303)) (lf 98966516727832))) (node (node (node (lf 647179) (lf 112162266906700) (lf 647179) (lf 647179)) (node (lf 7583703057) (lf 954875278705459276) (lf 7583703057) (lf 7583703057)) (node (lf 69825364418591) (lf 1044946174291296278) (lf 69825364418591) (lf 69825364418591)) (node (lf 3514795) (lf 127557846040656) (lf 3514795) (lf 3514795))) (node (node (lf 963870386017198214) (lf 128654941454442) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 6644359235) (lf 9372063002007264231514) (lf 6644359235) (lf 6644359235)) (node (lf 131407143297191) (lf 8191246169420499304480) (lf 131407143297191) (lf 131407143297191)) (lf 1143997877296545816)) (node (node (lf 1318945) (lf 126456320917606) (lf 1318945) (lf 1318945)) (node (lf 8634058123378647646346) (lf 7453277314084833198088) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986667575) (lf 127557845696550) (lf 7986667575) (lf 7986667575)) (lf 1008918475777507404)) (node (node (lf 11879620745) (lf 102266796113974) (lf 11879620745) (lf 11879620745)) (node (lf 6107619411) (lf 7674638245168773726220) (lf 6107619411) (lf 6107619411)) (node (lf 3211553) (lf 127557308973136) (lf 3211553) (lf 3211553)) (lf 819754098428919832)))) (node (node (node (node (lf 2483101701) (lf 1053944577587494936) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 1008906379606097974) (lf 102816082665643) (lf 102816082665643)) (node (lf 122060287959238) (lf 1044949472155140108) (lf 122060287959238) (lf 122060287959238)) (node (lf 3359031) (lf 8781541996272953114686) (lf 3359031) (lf 3359031))) (node (node (lf 3288473613) (lf 123157785837664) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503480342) (lf 8412679184486756958292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9371950412022486253726) (lf 891813891624452122) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3482023)) (node (node (lf 14563877001) (lf 1008918478260535372) (lf 14563877001) (lf 14563877001)) (node (lf 125358554259650) (lf 1117021358502314090) (lf 125358554259650) (lf 125358554259650)) (node (lf 15772237994) (lf 118759605174308) (lf 15772237994) (lf 15772237994)) (lf 116560312827911)) (node (node (lf 2886000675) (lf 116560313057364) (lf 2886000675) (lf 2886000675)) (node (lf 114362968211596) (lf 8781505937789120135176) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773386943) (lf 7453340386469849055280) (lf 140203773386943) (lf 140203773386943)) (lf 1026940568519524363))) (node (node (node (lf 1677860873) (lf 8412697165899917639704) (lf 1677860873) (lf 1677860873)) (node (lf 96768634470564) (lf 963886880972783700) (lf 96768634470564) (lf 96768634470564)) (node (lf 1008925627905638552) (lf 7453250300183650320406) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3457353) (lf 972886384317087812) (lf 3457353) (lf 3457353))) (node (node (lf 14027071633) (lf 1053959971018719318) (lf 14027071633) (lf 14027071633)) (node (lf 12819325099) (lf 1117009263874408532) (lf 12819325099) (lf 12819325099)) (node (lf 15101272225) (lf 1044949473094664218) (lf 15101272225) (lf 15101272225)) (lf 3359103)) (node (node (lf 981886983818403978) (lf 1053962171115716698) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 963883583311200390) (lf 7305604282303086018568) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411994799) (lf 828755801064947750) (lf 131407411994799) (lf 131407411994799)) (lf 136351522545784)) (node (node (lf 15369412773) (lf 1117012566435889242) (lf 15369412773) (lf 15369412773)) (node (lf 14966972619) (lf 1044946173351772168) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 127557845778480) (lf 3211529) (lf 3211529)) (lf 1117018061242564708))) (node (node (node (lf 9887797105876965343236) (lf 12081004700) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702695) (lf 1053965470590124128) (lf 11879702695) (lf 11879702695)) (node (lf 122060489179290) (lf 7453367393773962166294) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391835) (lf 8781587036667273412678) (lf 3391835) (lf 3391835))) (node (node (lf 47830433718291) (lf 1117021360918298730) (lf 47830433718291) (lf 47830433718291)) (node (lf 1144019321196232862) (lf 9372062999808240975958) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369535652) (lf 127555698163744) (lf 15369535652) (lf 15369535652)) (lf 139647037456395)) (node (node (lf 6375858207) (lf 1008906384169500726) (lf 6375858207) (lf 6375858207)) (node (lf 120410416455883) (lf 972867688592605192) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 1044939578295173158) (lf 974931) (lf 974931)) (lf 123157785698400)) (node (node (lf 8486322024707295297670) (lf 128654940962922) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553901350691461298487312) (lf 7453178237092054122508) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227927) (lf 936857586492899398) (lf 3227927) (lf 3227927)) (lf 1053928084913078296))) (node (node (node (lf 1302673) (lf 123157383184480) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 981896876469731404) (lf 97318457409680) (lf 97318457409680)) (node (lf 140202833862875) (lf 1044949472826228758) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457381) (lf 1071984268622544976) (lf 3457381) (lf 3457381))) (node (node (lf 153933775577110) (lf 102266796605494) (lf 153933775577110) (lf 153933775577110)) (node (lf 111063963566275) (lf 1035951067114553440) (lf 111063963566275) (lf 111063963566275)) (node (lf 130857387475110) (lf 8191264183819008819232) (lf 130857387475110) (lf 130857387475110)) (lf 12483526795)) (node (node (lf 10625756950164884619280) (lf 139650460450942) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921869) (lf 855785093397463048) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 127555698245674) (lf 25233924214) (lf 25233924214)) (lf 112157702848523)) (node (node (lf 15637717129) (lf 8633995060882726027318) (lf 15637717129) (lf 15637717129)) (node (lf 22817710162) (lf 936849886958714892) (lf 22817710162) (lf 22817710162)) (node (lf 3195173) (lf 130856380727406) (lf 3195173) (lf 3195173)) (lf 963869286505037848))))))
set_option maxRecDepth 524288 in
private def p28857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30fc5b88bf11e0e029466585c501f636341928167096617ac0ca8eb5092e02fc6c484091b160e947c4432582b202946c68f071996007425f8d8f04ae00bc0ac804b064a3e241d083a71b163ede05f83ec864b11b47c043039ab6367c6538d83172a3164604802f0496012c0cf80a502ae031400e82191e5a184c308861709c61aa435d86690b5e175430d85cf001e01e413c805f06060c94704c3d11c1238547538e20825b3edc0968fb599222f7c649802f04ae01247a8412d9f6e012c0ac8fb502b2012c12b812d1af631040cf80c51ed304c4325821c8bd700bc1d083c3078e07446c484e71b250f2e12b849b092a0e842048f88825b3ee412b802f02b2012c1738fbb018a3da45b88bf1199602942e2801d02ce03ec6c684b3032a02fc0968d8b0bda17ac35d86b90baa172403c83cb00b93ef622e849a9ed3095c017815900963da27ddc257005e012c7a88c3e9f73116c12089069f6f3edc648829718513ede02581591f623ed66a28d411872093406281311f67086c325c64b0be13ec60258257052e31045998c3f17a602940cf8faf803a3d6c10e462b8cd218aa7b4cefb02623da43064fad9a9a3eae14b8c4a9f5311ac4984fa78d7217aa7d2c049013e008c02d4fa382c6025a2a7c2690a9d3e8607d8044839b00bc0e64f9f806601127cec0ad074e01e27ccc0331f313e6e0fd823e8bb3176403c4113822601127ccc43100893dd60178f749f2f03041db80969efb003c7be85cc9f2b066c0e54f938966108a342c6a50d0907460e880789f23094477d4f8f80aa097404b437580ae0dd278fc0791e3e039a7c6c0b31f190de602b83789f1b00dc12f80969f1305640258f889f170a5c2e24f89818a0a5c7a14f87843a002c0954f7f9efe0de27c2c01d00bd3e0e7a286129f033cc402d4f7f8026025a7bec6a90b5d3dee202810d08893de601580fd01cd174e2e980789dfb3bf40e64f779eee01e2352c6bd0d4a158a795c40506353c76015801f00813c1e07e80a30496171601585c50cd218340e5800b00063c1a2e2c02b0b8a178c79541d19e3a07427bbc5d90c531a4c3144f75818a055c026829702563d8c7b9cf210bdd3c3600780791e1a16b27b8c6690c2d3dbe04a83ec9edb00d40b8841901e93dae0d182408c7b18b431e4f698cd217ca798cf3100f13d9e2ea80789ecb3d142e64f63818a03927b0c3f708c6113a7afc26105bd3d7657383571509085e02682168c971a4c30a45d18c9618b42e84f5b80b63d6630b86690b9d3bd61f98ef48b7316e432a4f5787de129a7aac6c30cbf1af432f46af8d621aba7a9c5db00f1193e35e864e9ea3067c79dcf3b1df53c6e2b7846b0b2d3bb60588f1a8d7f1b0435f8eec9e9f0eec04b4f4d878e126a153c03502de0a9c0794f4b843201e478686108c1f1ae43074f4980f23c7477d4f478d5218222fcc5f91e8b1aa42e04f43805a01e478f80ea9e8302fc25e81949e7f0bec1cf4f278c223c9c13c45cb8d76172a77ccef904f13cf674886789e5b0134017819f1e5a3cee10c86071e731aec3084f1d9e3a182279bc02f1e593cd60a78f3380f20174798c5d30d721722797c09f04f101b6028806c8baf175c03c46378d5218da796c19f03993cae020800101c93ca62e58f278d76186a792c057076a025a791cf1f00f13c8635485de9e3f177c78ec6a90bad3c6e028814900d9177635c85dc9e3300b400f80a301fa1a7602080790d3a16f278bc6930be13c0e78186049e2b055c0724f138d721812788c6bb0bd918ce35c86329e1f01e42f68f0d8d761752785c5f502fd3c262f086930c153c1e07280411e0b1774781c6b90b7916ce2d9860c9e033b142134eff8d861a3635e868c9dfb183403c85b30bb53bee0cf81ca9df301e430c869d8d72174a2dbc5b70d393bde05780448283014c0a04e958842108c1e1849885bb159474a42db85ba024416d4ecd87b23b3277ac3ff1de719542bf85b98b721ad22ddc5bb0d7d3bc6033839e9ddf159c2bd4eed8aca165a2ddc5bb0d5615fa775c57306561042774c17305be3b9e04a849c9dcb15942bf4ee3834a006a770c5710b2d187e360861e9cbf129432786bd0cdd1a9e294832b1cbd0a76071829c8cbb1a9c2b146518d6219422f4c5b90bd1188e360865c8b6b16d4311829c9dbf104476ec64d0caf1b0432b4edb858e0a2c1174ed98aee104e07184129daf09941174ed586320e5a769c367072d3b462c985531d9f1afc36086969d9b15ec765c4a507df1abc358867087cb0f9404183ee853715c4165829a9d930fc41fe4eb587863ad2763c29101a13aae17e8eaa9d6b105c75a4ec580ae0ef417e83789d870f0c0b8841d092d3b0601980b7022e011275fc6930bc13af6044808f00353aee01c83bd067d3ae605b8163021e063275bc3c7012d3ad60b384969d67119c2544123816e00cc09180448ccf046c22241978d72199a0c8c19700fe0642758c4b71d5f0ee41f64ead84c61532755c057077a0dc2754c3b907da01fc24d44e1837e1382753c3b7093300e417c8340892b126404984949d4b0edc1f64ea38772126a750c0330176011274fc3b7067d3a760d3822c9d3715f42698e998d5a19ee35e867a9d2f13dc7454e958afa1654749c6ab1d231b0435f4e8f8ad215fa746c56b0afd3a2e0d3826503bd3a2623183f708992a0e1ea83d91505) (ReplayFast.packedGroup 6 0x27c6a08c9103f634440ce85e0864b356c6a08d45065a32441928c390be632441928c3902c6044e0a4811288e3057c23845e184a61782354c0491e651a8e0178efc83a300bc0e8469f813a3cd234ac1511e31063e129818e8d2700e47cb469182a23de2345c1511e0d1a260248f848d0f0944796404180560102095c04b0255072e01781ca80c701240314131809604c202dc04900b50d6e027835a866b00c419a41cf805e073a075c02d01d5039e01680e681d300b407440e5805a03921acc04f06b10176024805c80c30124030467d87ae0e1210ec04d04391976358865c8cef1ac434346598d6219622f3c6b10bcd1916358867c8c831af432245af8d5216ba300c6a90c01174e35c85d28b571ae42d546318d721902317c6310c5d19d633b86748ccb19dc332465b8cee196a32ac6770ca9192633b86488d071a7c348467f8d3e1a22323c69f0c8d18fe34f863e8cd71a7c33f45638d82158a334c6c10d1518b636086828c3318b433546038cd21a522ffc6690c0517ee34985fa8b5b1aec2d645b18d7617fa2b1c6a30ac5003e2d8800e8b5f16bc00745ad8b5a003a2d5c5ab001d185e0178f908c2303140168f148bdf015476b45ed89663ad22f1c0391d3d175605d8ea486ef02fc758437180ae0dc2038c05100e10dce01b8e96868b015c1b9434380ae0dda0efc03703bd08ce02a8232845b0154116422f80aa08ba1a0c0551d3908c602a8230867f00e41a040f9806a03e2037c05100dd03de01a80f681eb00d407a413d80a604f209dc053027504fe029813e854f00e41a1421980720d12088c039067d03ce08582a680f30bf475d405f806e3a2a022c05f008a356c6cf860519c6329c0a78d83009601e40858dc480f302a401a80f301ee05c4712819f049600bc10c86110d76175403c83af1c46106c70a4045808a017c2f18c9916ee35146bd804b02b200ac12b819f043a184435d85d51b32044466780a300f2042c01a80f301ee05c46da83af1b56106c6d94111806a058c08880f28bc7017c2f685e30bde04446be460d83fa36422f6c04500be18342f6810d021637aa2f6c6170bda067c017804d049a00d40ac821d0c221aec2ea80f301ee05c430c80a500f20b9c67f83af19e2186e20d8cfc8c330b9c5a64617809a093401a8b69192202940ac80f301ee05c46b686170d76184410d46178056175403c83af1aca106c6b5460d80be181608385ee8be704446a645ef82c6177e01a80f2822702c40c6404580be011464c8d451af6095c0cf811317ea176c667809d0bc1176e01a8163021e03ca089c1131b31011602f85db0bbe01142f1c2e71995177e02285df0bc617b61738c888bc7067c12682e717ce027c2f0c04d043a185c33485cf031e000402d45df82260b9c66b4113815e00d4089418f809a05640c745db808a0cb61738cc8825b01342fd85f70d261aec30a85ed1f0d011601a810f016e011202fc12d00be356c6cf8ca71b063164125804b033e3b0467180a90bb6302410c86170cd2173c02d80230659176e6538ec119c603140ab804b015e02a40198fa1033e092c017803304323cb4309861109c61aa435d85df0baa039c03c840906660e847ce432d9a4607ec6e2405f80be32646a28d7b1882012c0ac80c504ae067c0c7c5e10439017e126818f1eee17bc6498c3f17e2012c0ac80c5052e017c68981fb1af9017e04f802f0066066c01181cb0c1a181433486b90bb616c42e785e30c3201e4007805f01d609e4176832d079e10246c48e9f1b1517be2f78c4b040e31da2f7c297033e0134017824d1e75178630b86690be604aa0c7c033015e063c2f78c93187e3e8414b85c10bc21a4c305824d1afa00bc0fd8f951a2518260cf85f1809a00bc79d45ef833e0134126821d0c261aa4304802f049a3bec7d682971f1205240578f9b00d917060ac802f052e3d8a0c7cc91031e03ec0e9c0331ded063e6a08c39018a00b40ac804d049a04ac2f785f10d521a4c2ef86151ec608747d6819d03f63442096c12d03a6356c6cf8ca71b062e5462c802f0496012c0cf81570b8203ec07e8ce31c4602c40c745c182ae02940cf804b049600bc796821909c6184c30886a90d7617042ea861b008201e413c8021065238227cec3451c29063e0a4818f1c4a086430886bb0baa3e7471084bd03213da60258f6883a7074c6a28f779a8232441928c388c57163424a421b809a086a192c0c502b201341268325025511c67ad8f4301d611c42f1862b059d3d6e237846d1eee0b3a192c04d1f65074e096802f04ae074c7d68297185231045998c3f009605640cf821d0c221aec2ea832518ea3d6c7c4c2e7185d3d6e05881671ea3052408c818c864b029403c83a11f3a31c405a82e7185e31cc181c4bd07d904be025812e83a7095c01781d3192601347a841d384ae00bc0258f5102b2095c6bd8c3f16e23c1c0528ccb0b8a03ec6c68149097e06420c7c1670966063a096c303025a074c6a28d4116d22fac126804d0649074e14b8fb1185104b61818fb5060604b402581d31a8a35045b48beb049a0c96052801d1eb6086a0e9c159009600bc12b832516ee35ec6208bf5033e031404d801d043a184c30886a90d7616bc2ef86090baa003c07581d300f20cbe176832f0812138c1d085eb9b560d1e01c8346864b095c017804b1ea2095c0ac804b088e)) (q (ReplayFast.packedGroup 6 0x3ec07e8deb189605bc2ef80f51eda0a5420d8ded0d0f185c7048ddc8a57053c3588c4b02de02a40cf804d049600bc10e8e970d0e184c79c8f471ece185c2958295198917e62fc817e8d63036c0a786bb01b632ea308c2f9082e18361e181108be302bc01083319f3e0cbe08f8dea8043011401083311a8a32646bd8bf5009617c4667814f013a18345bb86b1003a03cc1978c408c1b2fd46a28251199e02746b281fb1a2917c66bd819f04a22fd47608b770bd7007404d8d1086630ba410d824b00420cc46498bdf033e027c2f58f27168117ae0fd85ab9aca3232198c21b004201140078bf119960cc45b885ab01f605946c68f411b160d3c1a68d871b120be4202839b063516ae1988b71013e092c2d580f3187d16ae00e80410b7a0594025802f02ae18442e982950b56362c05f81190d7206522d5c3a9074e364c7458d8e8663081c6c8421b8be23502010c04517460cc46a28c991af62ddc10d8ccf0d6217ac6d886b10146053c02580210c1a012c197c0c5065d0086128819f005e00846d2821d0d0e3ce42718f671d4e0ca46d5432f84a2067c01780410b7a177478985d30b56039c1978f368d6303f430645eb8146053c2f5860d81e631022f5c0c5009617ac00f8d1503fa36da2f5c251033e00bc02085bd0bba3c4c2e985ab01ce3cdc1d083a505da102427185ea88db02c43584331974601142368d4119262dc4125804b014a03cc61f8157018a086c665860d01fa00bc0cd8f1d003e1a542de85bf0b5a0e842ee8f1305da039c0e684090662138c1a38d8888db1fc42f88ba3008a30542368b4101e630a407e81510d7511b63f88c150be2011423680f318be03f46398c770b12067c124821d0d0e184c27186010a12133c0fe8c33003e06c262fc0f3029e1aee05480b5033e00bc124804d043a1a1c3098f3909c63d147908f6700820e84000802106520fa41ca8c5f1c761aec3484db585f20c6a699c019063932ee0a780a9033e00bc124804d043a1a1c74f86131e72138c6388f211ece031434883a10652102410c8e548fe32e8c0228c151a662d040798c2901fa1fc464681fd197534ce60a85f1008a11b40a780a9033e00bc6da80f31a6603f474f8c709a67067c01781fd0fe2053c0548d331d3f0924026821d1d2e3ce41e88f669b6b053c0cf824901e63cd463b4c15808a003c10d8c88974704740e94b5b8ba63c2a24bc26f0a9911b600785f1008a11b405780f3166603140a78efc88db3a7c2368121177511b602285f1001e3a7c054814f033e00bc124804d17763d2c24b8bb901e62ccc0628ba316b60a4c25d8f05052a185c303860b1e223afc09880eb088e11b42048bbd0b3a12525d1c3a1033e00bc124804d0d0e087474b84e30c2614ac5e0826f0a9a167c5de83af175e3a9c5d1833f004e0bb42d7449780a2067c0178249009a3d2c1d083a7074a0ea45de8baf178205cc01c8db4822712bc20b845d092d003e2f8819f0492003c0528113182a3c645f34c158226003c2f88045182a02fc052819f04923d646f48bfd043a3a5c7b885cf07aa1a227acc0a5049203cc79685c90be6067c5e98f3b82ae3cd6062864a9e67010400e8bfc9e5b067c6b5c60f04393056089800f014a17c40cf8249008a305407d811917fa00746b54c15814a067c1248f2717fa05940cf802f009a03cc0ca8bd302ae305c25e84b3182a3c1c60c4f27814a092478cc04d1f5d38262d98e089e2b033c2224f07874e3d2a782c58705793bf60cf8efc8227044c2f8804519ae067c0798c2f018a055c77ec2490c9704ac325821c9a0733ec1d483a71a06167c67f41138226011277dc1a503853bde1e284988227044c08c8ed7823637aa3f8c0a5049235b2089c16502250cce0a4818c801f17c41248045001e1fc476b8be7169a027c1994ed79dae027c5948bfd040e306a76bc165033e00bc124804d1dae1a1c10e8e970c263ce47a381cb052a181459981571ece14ac6488bc09daf03ec75dc0b71f3d1fc600780fb0fe2074c5a64eb5874a33c2758c0fb1be11fc60228165001e03ec089400f801e027c3f88be71d822ca274fc11d1f3d3a7626081929be313040ca4cc5992237c2007c5f104921fc40078be7169a0cce6b28cc4801f067c0178249009a3b045948687043a138c3098f711e423d1c0e582950c0a2ccc0ab80c501ce3d4c204833307422ebc1a382ed05f2003c0128ba28fe3011474f8b4d1d623a7428f87f09d63047466b4e9f82ca02c40a4818d022e04645c24e9784923c9c10e4cc59d2e331274ec23f1d2f07ec66b4e8b8b3e09bc1704e09875e3d4a6dac26f012d332626b831e8be317c41748cc89b67135c6cfc2f9063d35b60ce801f1ad708747c180409acb008c0ce8d1180b63d6410e45f18be235345f58d651a2207f46b74d658492008c0ce821d0c26356e30081ae8c23010478286108be317c46a64c9184de166c17045f1808a086e0b2811902250116022821b0be235ec6cf819f04a60cb261cc675094917c62f882e31b052da605f83e68d731ae46c646c1833606ba35ec09f0496008c0cd81cb0c0e172c02d46bb88120862306c60d1a251ae625984bd1b1e0e9c6c546b189820fb22f8c21b0496011414a8608865b0a542f8432584a6182210dcd5b1a823514129832517d6027c10d8f710b9e35341968b690be7007402d432d97d6) (ReplayFast.packedGroup 6 0xcc60798f6d1bd50c960c78251033e1ae42958261064a03f46258cc50b3e0a84170432587421ae46178d03172a031467e84170662127a0c7c251033e00bc0268ba308e2063c0b88ccb033e00bc07d8075064a0a5407b83cd083616ac1d383af1ca916ae73583a51cad0f3673483a71cdd063e2388093174609440cf802f083a05d403a821d0c263d1c0c780fd18e631c41d28c67082e09441e68f36831f067c61780c5031d11c607d84710bbe03d414a83251c42388c20d834d1c2911c65d18251033e00bc026841d00ea16ac64980c501fa0a5c7b4847119fd16ae0cf841d174600bc03a82e5033e094410e86150c520e8467d8c2f074a031414b8cf11ed233f41678417088e163424f441d99c603f462c43cd89c60862198c4471ed10c0e67d83a719fd04b63588251000603ec007812d079a32d419880bd01260c0c65b43cd84a203ec1e68ca702ca0cc21e6c25101f60f34198c33119410f360b38cb9074e0f340b18c28879b0944017804d02b60a5c7a44331817a06340a481f50b562f7a096c00f017a000c07d8331025a05946f8412d801e000c3588331025a10740a6816302ce3714128819f005e01347d68ded079a312a20ec0bd033e03ec0c681491b8a17845fe412d84a203ec20e81630c96388c25e8191029204b2325c20318ee067c128821d0c263d1c61f441d817a3ac2198c00f00061ac405e80fb066209840b2864a866303ec198841d029a058c0b38c331b89107607d8dc5033e00bc0ac8075031e03146f48b4118960e9c07a841d1bd90cc6128819f005e0134198814d02c6059c6198ccb9c423c1c7124c3384a2067c0178075043a184c7a38c3f19250cc605e8251031a05240968251033e063c10e80c50c263d1c1988bd31aca07d46194cc598e20ea463c43cd818a0f32096c1f50259324e63883a718e930fe14b86168bb7003c662800f0bb6000a5b8c0fb1f3d2d066e28de91bba0e9403a45db81f617aa2e0c0c5052e0f362388f68865f08045a0412d981235946914075809a094c7a54003801e1ac4001809900ea0cbc649812d16e2028c053809b1996362c5f88eed029208ec74e8d1302ca058c0cd8d83187e0a5c2e08f09039504b6007812d065f000c03a80990d62067c19780a3014e026c1e68c89196a2f7c0a484c1043a3a740c8861302ca058c08c8f470bb6329a1e6c003065e026c05180750d62333c5f38d0118122ff407983cd17a534060cf821d0c263c847a385c106622f4a667c003065e028c04c800f1a0230540b28149199e3b5c0c64d0180060cbc05380a30d6201d40078d01182b305466b4d01833e052410e86131e423d1c30b82950c0a34046888d159f5a3712688c11909820642680ce210b8231c260ac2031a012ebe1db833e865f003c5d780030d62003c1978c148c9706542d285f0865f0cbc5c280f3166603140cf807300ea192a667c1651ea10cbe100832f0bd530563588003001e3054662cb8504062efa60ac2011b8a067c03a821d0c263d1c04c8617182a3eaa196c32d0c093266231817e8007000c6be80030d76003a646c19b1e3a3c0c0e546bb84063642096c2011af9000e358800f025a000c35d8c9904a2323264cc2511e5a16f478e8c9899770e9c2e94c8d9e5a16f479946bb991a3c7464c86bb1a3532660fa82031a69323664c85bc896f12dc0ca4003825a000c0078c8d0d6132661288f2c991b3284128819f191a35ac2de4c8d9e3a07d46464c41821603425e0c1710bbd0cc630b82950c09000e00786b1025a000c1988dc4977b098c13f433180060cc41288d6c866307d4691412d8d62003c0968baf066202e405e8b4d177a053c128819f1e690cc619883cd177b2ccc0798b84972b3ad467d433184020cc235cc14f02ae30ba295c251033e01340178f4a879b09440cf8f3a825b1ac4128819f009a00bc007852b017202cc05e80c116822e545a68b2917462ee4096864b043a1ae40bf80011e7217247b383cd00b914ae007852b175f2d041008ca08a571ac40cf800f0a562ebc2f08b94975f09446b281f70402346a2edcfad0c2d14ae3588251033e0134017800f0a562e8c2ed8b9516522d347ba8051025a0874599817f0c2a3ce401a84a11e2e3d9c09783a1088e11945de81711d86025c5d7826307622f022edc6b1001e32647ba8c150402312a295c6b10a562e545948f751666058c199c107066514ae3588251033e31046048f75043a2f4c30985db1e8e14aa620c149188132661008dc498bf00d47d14c418d62003c128819f043a184c7908eb9040237142e08c4a982b04247cf4ba382b2053c6714b778136007402047f1817a13041f340038d7216f402080010006063a35cc2531f4e183c35c800b04391aee13080b3047609fa35cc15902551ac60078d4d040635ba2f8c2df050e0b8210dc173043517ae05c8f9e8043147c2a5400f8042003c6cc452b852a185a1e7c5cb0bed003e010800f1af9086e1378eb6808b0f0c20e8218801f0084650852b01f6086c0cf824b008a08747b885cf013e01340178021001e053c7a985eb00c22e147508de9079e3a5a295c0211942086c0cf824b008a08747b885cf0c2a17ec04f804d005e0084007814f02fe3d4c2f5806109420e841bd83cd170a37a405d83e6808b0084650802117fa003c0a780a9009a086c125802f004201142f88b850a56))) (q (q (ReplayFast.packedGroup 6 0x10cc21c85a31f123e1c3c887490ea11e462d18f871f12022c0478433093a02347ca82e11b921f1c2ba832b0f211f1e16587c68f23022c047849d006e1e6c3c68791094a19b4748859309ce35e27cac0391bc53e4661c85968dc3168c3708f890dca1bbc2d186f705963b8461ccc390d913e26046808b006e00d4156828705bd1b8615c86e09f0700e401a803318922e0c07e8cd48e9b070426f474b806a00cc6268b8701fa33623a4c74d0e963e0c3a44f87807200dc27e4f859d861ac27c1c3f11dd6129432b866c9ef3023c7bbc07d07d93dd628b84f8800f092c0034f7184961a8a7b4c41b022a03d27b1c19b1eb309640e64f55880e03527a8cebd067d3d261e2833e9e8b14f427c4f3f87263cee17d83709e730bb4177837107262e9279ac157018a03aa799c02d02ba3d4a036c0b1028a01b2796c07d00f63c9e17d801a9e47041c07a4f1f8b3e0b9c5cb4f1986be0c92785c1410295198e34186629e0f1ab433d84d09e0b0c34781c4c709a13bf618584d09daf119c76b85610abe143c77f85929daf119c63b8e9e9d870c345a64eb98d32156a75bc36707392e565ca84d89d6b0d841cd4eb1873e12ec2034c298a4e131c614850e9d3f119c2264e9d8a4a13342874e9780d6090274ac2730aa939be5b18d490696352a72bc6450d35395602880550382090a71dc1bb047938262318e089c4b015c028839a9c430f542a94e1580ae014c22d4e0981c63142701ce910b2937c602b80550a3d37b632a83fc9bd7014402a82408a7314e43018f529b8b131c2694db78ad63bd26d8c3570a1d0ffe1f983fe853b15dc14e4dab80a20154121445f80ae014c245845e9b5306ec12145b58b6a1b126d2c6551b331ad47464d9387da0e6a6c7c05700a611726c6c05100a606240a546ff8dfe18146c5c05100a6052a6c4c5271c05361e233875c9b0703bc74a84069afb197c33784a69af712cc24e4d6f84ae057c2eb4cfd9cde128c67e4d6d8ada16526b5c165012d359605e8d4582ce025a6a0cdd5069e37ca69ac3c50431348e12e82351a37068c11646bf8d7e1aaa689c4d51a233a642be4ce3806a338a3bcc309061a1de2681c5a505c134062aa8cff8b6e1aca67dc6ad19e3193c1ff444f9eaa113a671c0390849335e00e837f00b90d662258358999f168c1704ccb89ee077a095c157018a04aa662cf6500b532e60fe8bc6996f015413380969967146c7624ca7805a3c7a10ec249033a0872650c16901f1324e20b8c8987860862617c3bd185d31e60a88f2301d131de33286c90cc61a0c293850f0aba164a63ac429063531ce748859298e313142694c6787e20ffa62cc4a7189719d43644c3f85963b82619c5270b291d8e1e3854c8e631d8c1418730985f0bf419f4c2989a219143474c15817e06525fbc39107c92e8e05a8070972b0bec18d4b7186ce01ca5a6c64f0cf613442b083fc87170c441c54b4181de109a334c6690a252cce18c84de8a27149c28946bb86ce115a334c6690c851ae6327846b0d6319bc252468781de10b42104685826e1162228c46708a1192e13382de8c771ab42bf463587b212b2315c17d095918a61e484a48c37013c02685128c2f062c0c180968c2b089c28d46098c8e198a2f0c04f009216aa2edc04f009a127a2e0c6af0d1d16ae1eb83888a571984357857e893f131c28a445387e6114a003c02f0c7618dc2d985d7000e0732238c2f902210f3e34284ec879b0dd479f83788797172c31a4331814e026c0528bf6865f027c1c080250d510cb61a58da8864b122422b430382d204ea0cfc05b079e05fa072c10b0bbd01d60ad829701c901ce23e8456801f05840a1813a8007003c00186bb1af9000e0018075007e01ca079c163032901ce03980750006003c0798b8500ea02645b8800281e708040bc8b4c80e701cc079412d82ca0652039c6b104a2067c007832f065a01d403986b104a2067c7608f351665044e1e282fe81e73b045c240758d6209440cf802f009a000c07d85db025a01d464480fd194232dc61480f31eda329c65c8153022632cc1d78f4a831f030413f411388360a9407b4075825a176c3588251005e013400180fb001e063c03a8113079a03cc0b785df01ea37b466b8deb052a106c0aa8686822703ec19883b902e61ae460a80fd18e614ac1e5859f18f20ec40898c6680eb003c00186b10bb604b418180fb031e0c940ba807508e2024c04880c1097605f4163827f07d6227c20ec06b029501d65d18251033e00bc6718cff00ea0ebc10e8cf10c263d1c30b82950c3603da192c0fb083a177c14a8324883b2e8c0608251033e00bc20e8075043a0e847b885cf093e03f463a83b3075e31e463382630d2601441f48bd306f61a2224fc251033e00bc0268c2f0b8233fa181c12d1746003c00186b10bb6063c06083b9060605c420e849f01fa31cc25783ec893f067c128821d0c2a18a43098f21185e031414b80eb1ed233f41678409088e12bc315430381f60c0c7b684719bd6080c738432584a21822181cba3083a0c9418143cb895e0ee47de4303833e094410e86150c5230bc06282971ed233f41678447095e16341e5418f831e0c0c0b783cd982a0c9607e8c4b040631da181c18f04a2067c017804d064a0c0c0798ded19ae37a40aa8f0686071ae418180fd192614aa181c3030a550c960c780fb064a) (ReplayFast.packedGroup 6 0xade15c8039006611140908b831f420ada381c7870d96038438186ef011e022c03e8039006a0fb45a1834f18ba03f40ca8ce89687022c03e8039006a31a407e819519e51e1e3c386cb01c20ae401c8033170604843778b43007200cc5db803716ce00d45988b830f661b5c047807d07da1ebc2848bb107ba0f4427181fd040616045ac8b750d6a066c7b885e902a204125a1c03900662e0c5db81fd09bd1e1e20386cb81c21b5c0458039006a00cc3658787080a179c7318bb31bc2398463581fd014e34bc1018daf04962cac67a8f9702a21a2c34a8f8b052a0ea470c8e8b1cc92cae045807d0e0d1e1e15c808f011a00e4009831f0f0e37847308e630a06080c3d78daf0aa239942cc854c8f0f004c18f86d7007200dc01a8033005231bc21e866717063e0c6a58c490812335405381511bca1df468c8f1d0b7a140c2ee87af0f5203a41e88d788d970ae47bc86ca8e07032c38146cb8072377c6378e588bcf00e401b8d6885ef1ab4327840285eb140c18f429989ce09642eb8637066a003417b82f51e860a642b1c57b0957158c35540e189421b2c070808f00fa00e401984ab07da2ec2255c4ab0d9603842f386cd811e01f401983ed19722d722f3c08f00fa00cc36580e109cb0fb45c344ab8d960ae407084e5095619c42f381050d5e00cc3c385810dea048436647878d960384047807d00661b961f68bc28d9b046c5a345ad806e00cc5b68b6318de2d92272c08f00fa1b2c1f680e100662f0c01980e1178a2e1c15c8c6f02422e941778027178e1394274c3b104062de21d8c03500662cd40a8803716d6066c05483b101b91396019804900962cac5a181470d99037612580291ece3d4c7b885ad0b6613a427280c70396158c06e86ab0af61bd21d8c03700662dac1258035166a023c045802900ee0ec419483ab179207345dc86070b5a03145a184551e3e126a365c0e1057200dc01a87871f561b9463781211f6a3b2c1a58fb901463de46b08c61033603f478e86cb0b7a080c7898da704961a5419481cc8d3f012c34f4fb9857231bc047807d07da04960928cea9d970484047807d00723b2c1f6812519e53b2e15c808f00fa00e401a83ed18d203f476586f49f6b1e1c7d580e11f6a0d2c0fe808f00fa00e41f68d2c9f6b1b9415c878718de03847da878703fa3eaa7dac08f00fa0fb469446e581c23b2c3724cdd84ae3e2a646c2031b711b967d5878701c20ae4047807d006e33741f68d7103fa34dc00f819b040636e4052824b1f6a1bd40208c8d056216f43728f1303993ed601a8c7b011601f407d80fd032a34127d5c78701c23ecc047807d1f553ece15c808f00fa31bc7d9834b07da392a7d9c039011e01f41f68e5c9f630fb472c4fab87da39da092c08b00fa0492765cecb0b011a7600e869c8f0f03843c38fab02363baa7d5c0e1011e01f47d54eeb857200e422284051dd51e1e15c80350f0e03ec7c1834b1f5a11142028faf988e03f46694fad989e03f466d478781c2023c03e87871f570fb46f9478781c20ae4047807d00723eac3c38445080a0fb47334fab857210f4202803901c23bae7bc8e679bbe33261a58dd28f0f038401b8013085a0adc1a58f791a9e33646e98df701460c7c3be84cf1cce34723bec0131991001e003800906690ade01c8f791bbd038615c8039006e00cc00983db056e03845c18d4b1f4237846f28405088a0c7c07d84cf09ae1ce67338d1881c3022c03e80e10e0f04640ca40e19dd61ce47d581211f3a0f641e982b700720d3c71f877d0026038418f80cb0e0d0386047808b093a00e401b83190b321e1c27f80e09f573bac39c83d90572110c7cb86f29dd71ce41a782b7057200e401a8eeb01f63e8c7cb8c6f18ba03f46744fa3811601f40ca4f9586ce1462775c3d91dd61bca63cc29704ae31e2775c121199d399e00f8f1d033616fc2d881b08e730adc01980391766048415c8039056e00cc5d9844507b21c1c0678738964b01ac1cf42b787b20ae41a487cf0b021ab432782b708061e1a15bc34d00660adc5928b88856f0f6473382b70e71399e1ec834d1f2a0ae43e785810d6a17a40be810496af142410181fd09c62dcc5ab8c7383363dc2637c12118dd1e46046808b052a0b843c84125824a0652637c40508892c961a4834d006610145c046cf8066012402786cf164a0e4c5c246e19f422e0a15ccc730b0631cc3708eeb1cce10ac045807d01f6065463780d505723c360198b8c9ccf022c370808f1cce168c24e4c6f807200d41a68c6f01fa33e2775c6e11cce31cc047808b0b4612742198f948f8b131426840e18f8a1e541f88eeb1dba319a06ec0e101ba3c327d0c34d069e373a733c0390066399c1a68bce98e71b846398f9d807200cc7cdcbcb069a39827cbc039006a0d3463580fd19e93e5637783d90de535e678e85bd0392174a372c08b007200d463d8e59052e139c7148e8b1cf11b8637286e118e5333e01c803508451b9637080371aea00d46408f891af20234045807d1f2a065468580fd05661b9414b8ccf1c613e5615d8d789f1300cc5e54d798dc231cc6fd4cdd811e01f41f68e7498e7023c0458039006a168c211849c8f8f03f466e46e18dc2161c07d808f011601f40ca83ed0e951e4601a803316720a5c5cd47499af2399c2738e868dc3160c37082bb0e911d46639866c8e93)) (q (ReplayFast.packedGroup 6 0x1184671832d1b7e1b3426080fd1a190cb607085c5056e102c2fc834b0dda10340ae834b08c2338c047807d00520fa41bd86bf065a0294366803d01fa07f46768d2b08da03ac60746ed88c2338c047807d006e00d461d8d631aee103437645c5807200dc6b48039006a31ac15b80390b8a36ba376c6bf07d117162058f790072171407e84c119e91716125840b014a03840ae8f790b8a3e2c14a80391c321b96046808b1a051b361d7802902ba10343698001814a092c2e98ca70b7a000402045f9811e01f41f6840b007217e4070440b80662e247bc82b701c2118401c803500662dec5d98b37075e0574206840b19c600cc3ca86d3006e2db401a8b3700722ecc01484c10b0a16945a887990f3609dc17386cb85320b7235fc1fd072a091438942b781c200cc15b8b890762023c03e803907da17e66f083b108c2338c01a8033189e103426081271f5a1baa1d8c039076237841a68df2856f17e415b460b824a102a2fcc08f00fa00d410183ed07d207d4260837b0c16102c2d683951a1a320c69e85f91845182e01c8e628bf3028c07e801f1e3a3d9402e45ad8696393a272c46119c600d40198b5117862cdc251840d0f190ade1398203081617e4092c34d1ced038609280e109ca0ada128c2511e6d139601c84e50b5a37842fcc0391cc6080c6d745ad869a16b425a8e77191a37ca2d6cdfb1d02080c6de44e5811e01f401b803500520294272834d069616b42fc8dfb1c9a39d46408e8103fa13041f48d3b1a160dec1ca801f02a203ac61045f98b4a02340458035097212d46828c7b0d160a5414b82e11c5116b66ba84b51ae1139601c8de10bce139401c8d2f03fa398a272c5ad0b4e169401c84e50bf2092c34582e70d2a1b7436f8ee51d263b822d6c039006a31aa272c4e50b5a00e42fcce61097233d22d6c5a5011a022c01c803505ce16b417082950d1631aa2d6ce17096a386a272c5a70b4a00e47ce83a907a212e43e887cf19ea12ce17382dc856f0384092803900660adc5d983b100663e245e18bcd074a07f45af803700662db40cd8bcd006a2cdc046808b005216942d384b904062d445bd81510156092c1738b9905c20a540e58f470bae1b7436f86db0aa20b72207c6bf1dc90ec60198b88856f049407084b51f1103ae125819b0d52017419485cd1e8e0732070c125097603840928037006a00cc01482b707622f145c58bcf16de2ce41a483a5024216245d4840503fa11045b084090b4a12fc0cd879116a60544055820316fa092c0e5860b1e8e3afc2eb800501d50ec6258812485eb1de43b8830b0f090ade0708125007200cc2588bb481c304940708039006e00d415b834f06960bd42148437086a12ec72d8d6718d212cc67980a301fa054437a86eb0ad215ec3558e910cae10441fb86ed08fe1bdc66e859685eb0d2c1a78301097600e401a8e671cb631a409084b301aa33cc14980a301fa054417a8d2c856f049407084b1056d0c3e009831f099e028c01c8037069a37946a5877d0e710bde051803518c234a40a882f485df33a41a68cea856f00e417784bf09760ada177c2ef007200d405182f71c82378c63684050242054406a829305ea34c217bc2ef069a12ec05180351c9231f473d840502a21df469c82f58bf23c72177c039006a12fc25d84b1056e03f4636834d18f90ade683834d19ed049607082b90f660adc17b82ef0f520cac2b3878d0af61ab4327830f069a0d2c0928eeb085a0bd2092c03518de04843778f7918c203f4092430f856e0ae417b808f00fa00cc20780e105721ecc17787a905ee159c2bd86b50bd20adc36b830f18de0484377810507620d2419382b900661b340138f7909ca2f12274c0a901b913960198f7909d10ec615c87b30f52159c2bd86ab1d2200cc2d68ba909ce2eb41018b730762164c3da43b18b3e0b9c5c8430f81c20ae43d982ef0f520bdc2b3857b0d5a193c15b80331ef22e1c1a48b81080a0bd6201878285df0bdc15b80e105721ecc36b808f00fa00e401b8035006600a417a82ef060231bc20285ad17162cb421e8667088a10245a380fb07da1ebc27f8b8707ba148c1d28c7916fe0b742cf87b485df038415b82f705ea023c03e803305de2e041a484e485df038415b82f70d960bd415c87b30dae00d401981210dde0bbc2d68b2f1ef22e941d287af07ba160435a85e9020a05442818b5685df0bdc15c8121088600e401a842701c21bbc15b86cb05ea1ecc2c086b50bd2041428187b30f5e160435985b7011e01f41f682ef06921b5c01987a7061e07f42ad83b116b91b2e17a82b9011e01f4019840f881e2eac1a483ed178d103e0198c6f17190bd6047807d069a0bd47d983ed1bed0bd6009840f080a0bd2207c34b069a023c03e8039006a0fb47338c6102421bbc07e8fb885ef0adc07082b90f6600e401b82f7069a1b2c3d48ccf0f1a15a42bd86b30b6e13fc29185530f5d102e0198bcc85ef0bdc15b80e105721ecc047808b006a00cc5e58b37080e1b2c3d48ccf0f1a1274205840f0af60c0401c80370d5a1acc31f835309fe14ec3d787ab0d4a0f54263877706321e9a365c32b199e1e3217bc2b7011e01f401986cb05ee2e9c1a486e485ef038415c87b30f060c0417b46cb81c20ae43d982b706961e0c17bc2f70b010ade047807d007200cc3658703056e2ecc71f834f1f61) (ReplayFast.packedGroup 6 0x8bc00c83448bcf0f1c2f2c269012d178e1eb84a48b8b013c3c98e890f4116e663385b91d1d14ae2958e888b7717042bf45b38ab633fc2c04547891611622a2c5730ad215bc58e4007869a001a092cbcd024a398a199c01d066513a678480e889cb02bc03744b3844a090a23cc16d027500f62b2803c88170be42f143f589e23d221d7c1a70bdd0cce04d8cc500810cc60b180b106650c9e1df845509350bde1b2851885eb0bec1408f5485df0a9407242b782de0b82157c1a103bd0a662a280950a8d05e6113823e81d7159c2628f070af903862738f58814f0fcc1fe403d8b76164a01bc455027900d6024804f17d500a62c083f301d5003633a84ac800f390c1a78e5c8003023c03e800707da00040068039006600a45c18b8106922e1a014c00d000200a400380a701c2118401c8035024216241774029807200cc5db8bab06922f1a003c001001a029c01c8033000e00a425f8b4a805300cc01484bf169100a625d8349006612fc5a740078002003405380390066001c5c18b81069212ec5c34007806e000400680a7007200cc0038bb7005212ec0198039164e2e845d8838303fa0e7c10182450e2100a60198039006a2cc40fe820316b22dd40cd824b05ce2e4c3728295055e072c19386071e22051c0958b3e800f0384053800d000212ec014840d000d00a601a8033165e0d2459a400781c200a40068001014e00dc25d81210852035414984df0b0e0ebc0aa8007007a0bd2003c03317562e941018509015605e45b984e3000d00f60708461001a000405380370976048421480d50526137c0698587075e0554047808d00fa00cc1cf803d072e2c940a3827f08b205e45d28f3916ba2de40cd802709d105e61a480ab16ae2eaa014c00d014e00dc25d85a50b0e1e6c3cc85650afe1acc2db80290e022c9438940298f2a1b4c07083af02aa029c014877302420f54375855302f20a620e3ccff0aa500de000800d014e00e401b803316ce2d941a484bb16d500060538039006e00040e3834f056e359c25d8f78856f029c15b84bb05ed0c9e06b843701a10bde0478f77056f071c1a78001014e03842308039006a377c6348e5d024205742c482031b5a0adc177c42708850ade12580a5006a00e4634808d011612fc67980fd0d1616947c5829505c2385a0e3c001001a029c07080391b9e071c15b82ef097e33a2177c0391b9e390c2c48e3d024200d462e80fd0dea169410186f70de6368c2a884b2856f00e471e8121006a31747d182ef094603f437741c79ef200340008039006a317405384bd19d203f41e48dcf0242390c1a885890c7e1bd406ec6b30b01000600680a7007200d41a5834d01ba0adc0008e6705ee311a000c2b701ba00fc07d834d069603841d7800d014e00dc01a832718c23584725815d081a16240e386d303fa080c0004327814e12ec15bc0dd01f60d341a5800d006a0adc07e8f7918c10ade045807d1ef2065467540dd869a0d2c070800d014e023c03e8039056e037473383ed006e3524206815d075e00a425e832719a610c421d80a30f2a1b4c36687990532160467f855881bb029c090800d06960d3407080a7056e103423080dd0dd50c9e375815d094210bc21486f50dd21604356864f08020fd41f980e708f218642f242b7811e01f401a82b718c100066948da70336000217bc0fd097a334a0e3c34d0696003401a8c61006e35846e98409014e128421480d301aa0a4c694819b038e33ac07e82f6838f03841a6834b001a00d4630815d014e374c2c480371ac20ebc0a18149040632bc1988da70096000600083271ee1037601c840a807b1694026804f0dba1b6c36886df0b02159477a86ad0daa1a345b885130db1000612580a5005200042eb80fb007a18dc06e83350016071c7a1446d8336072a006c00d014e101409080e108c200e42c38441081700d421343b18a5213aa196c5b90b010c3e29482cb1ad90036053808f00fa003415bc4bb07d9003605384050066029c0708037006a00a415b83af065a2e1c6268d4f02ba10346fb877d061e34743a58cd9003e028c02085bd0c6617740748691000a00346bc8334865b038415b83af00260c6c1bd8033014e118401c8037006a0d347868b63165a1b3c187815d081a2d1c05584a3065a160c2d283b1084e11021d8c02901f610c463c87990d961e6a196c033061e2d1c01a8b2d081a0574009831b06f61b3c1d78033006a2cb401b8b630052160c22287b301f60a6463c8b8f05ba2dfc2cd87b4856f029c01c8ddf1bca0adc187c11b097e160c22242b7806600e45c18f83061e3352075c5b907f9029e070846119c600dc01a8033056e03ac1d880a7065a0ebc3058b7b17862cdc5b680ad0496103436981fd1e662d7c2d9819b03960a5414b8b990dca022c03e870709c90cb601c80331765029e1d8832d0072398c2f38461006a39646d78c6b014e0e9c125815d03fa34bc00f840b165633d425186d70d29102e045807d007200a42618119031a052460980491f010cb61d8846119c600dc01a83af024a0d346b88c7b1b7207f40ae840d014a1b3469b86d301f600f40cd8f71064e161406e40eb856e0384047807d006a00a420585f91ef217141a586ed065a310c6318c83014a07f42608c3507d230c400f837b072a05540758bd4865b038415b840b0bf23de42e2834b0dda)))) (q (q (q (ReplayFast.packedGroup 6 0xd7e00c831a865b122c342401391f61bac2d480130802151c39f835f06020c54392832c86bf16a400984010a8e17bc3e7835e96fb136418a8d6e88031cfc09b840106020c543758725065a23ea392c3f30e4a35ba375c5ef11d5100609b85ef09b2140c47d835f91d623dc4778b7d11e90cb619684008027004c09b868506be167416380550dd611721afc0130d0a04dc63b849d06be117263bc08519d12dd61df849c8027004c18a873f168700046b7473f80a2015c03d80891b251cf6266852517d50b4673b8d0d09463a020a2c0bf1de1004e2d485ef087a004c0a280d4802701f400941458bde0a1c39e801709b2137c0fe81ff05a21cfc0938eed030e05146d1839e8e7f328407c80911db50b4600b82d105a603e409381431dda0e741cf835d16851cf65ba80511add05161ce8397028a0fb404a8eda8e5715942b585671459023e07a82ac8027023c009872987da0e5a38ec1b709bd17be0678ce306321cfc1f283171a620d0c63b842b0bde35bc395873d0e6e1c7439483d906ae39a263bc73f0b46338c18c873f07ca34c424a8c77199e36941ec84051ce91cfe0678ce3062e0c64065872b1af235bc1438db90e7d1cae396872b1add34c6342813708ba0efc6984d3793c6119c4dd4ce399c6168c69b4dbf9d3a258a6decf6108c62d7a69bc0cf19c634dc342848b18dd34de1438d3711e223ec6dcc8f911ca15ac2bd86b30d6a16dc33a88e91b5f0f5c2ad82e9095936b626685250a21358e2b5856912b534de671828718de34dc0658ed5073a019c1f6809309220edc63e4d3798de338c14388f1019635e47628d6308c223ec14388f91a6e23926b1c4271ac6177c04882d31db534764d789bd101638244b34d0789fa13e40ed854a999f36946838d1d1d8a333a68ec98d137a277c1ab8d1c99c7338c2d44da59b4a270423189b29a0f26bc4c689bd13be279c4ec84631a0d369e2938e7d1b4b11ac23389a4838f0f540e34da386ba0fb263bc9b5134e261c4e389cd13920d5c63b4b539dca2d4a6c1c2c700aa35ba6bdc05300aa0b1a6bcc07b010a06546c54d7199ca38a42518e309adf0a2c00d422f9db60b1c040822f032a052a6b4cec506ea359e5b3842698df31bc2034d638266051c2ef8f0107392dd65ba839c9ac30e7469dc0b507d91bae09b83630b3a0a2c3758eda9a730bfc00d4d378ad63b32698c3191a5f0bec1a24d2d86ae1a22695c46316be3a2261cc56f1872164a694c5010b1534761e98e6a9a23077428184fa9a0f0d5c6094d039a023b9267dc42b080d33ce294855299db13f427d8ceb878a0442674c09102e63b6a667c501199d338e26c8cdd8b06101a63bc3f708de31dc2264ccf8f5613f41e0826d0a952de61fb8b78999710cc662c5050b1532e6283858a995f0cac1d84ca785f60d0a646c143027931f62ef84269587119c5614c7985963c6a637c0cb08852b362378467159931ae1e984a4959311bc5644c69880e318e17d831c98c306dc26d4c5d898e19ec77e4c4d815231ca5dcc53117723bfc6b64c479a223c0a609cbb91dfe304a618c30d1e0a37b43404c2187e60fc456347838f0610cc20f4c138a6215b42c94c0f86222d325d6cbad0d012fae195857f0d6619fc2754bd5898a159c74d4bcb8ace258a3bcc6750cb619542b783f108d61de25e4cc2f083d2f16077842097731334298850e976302d40374bad8caa100a5d4c1ad047d1f463e889e2974b0bf41de834497430bec36b4b7d87e6158a5bdc3b507d92de6237844c96eb0de41da839e96e7024c1704b6f80ae3c9c2034ac388d62b0a5b6c68f0c8a3c0a5b5c239046e08225b3c0930bbd2d962bc85a8965f02440498b2e96c305ac16f4b5f8cbe1ac25aec5a713c12d661f98b5799f61602573c53115cd2d4e77789dc969f04a40a54b39964a09cc1e485b28027004c59c4b4b87922c925a4c571059616525a1c14b01aa02fc59fc181012d15762ae857a9673023c1bc4b3586022c922b1c4cd0ace158a598c6550d012cbe119801906f116ee2b385bb1d391b763c986dd0d892cb6218841e965714a416e4b2782d204f23e8c2cb12c91f3e28184d88f6b0f042a547b38d1e1abc2c047af8d5a16023d5c50109f11ea628084d88f4f1a343cdc6990aa51e662c48b468f2b0f642a947938ada14a42c9478d8f1a2aea3c8c211046a083a3c6c52915691e1e293853115fd1e162938531156d1e0e21382870bbd1df61f98e9e8ef30ff4208834909491dde5a686ac8ee7119c20747719d2230fa3a5cd4117111ce631184528e273bcc201471181f2049a383c4c71d351c0e008808d04651c066d28c668def02440ca43ef895a0fbc2c046f58a4a2ae2379c32b09d51bbe293803c8ddb0c3476446eb811a006a36dce910db51ba628184da8dcb149c16e46df8a26149c34186c70b291b763578ee48db714a46b646d982c2025a36bc1bd09bd1b560de84da8da71704289426582fa1f5a0d3c1a704ca08ca368c27d04891b3e4ec853113cd1b36134854a8d973b94746896a833f02740cf43b18ada0ec2360c02f1add1afe2168d828d2b094c16740078792001a345c02300b916b62d68e628d13149c76b4637803e1b02319c1671af50c9e0b68326806f05b401b416382c63c8a30cc26d1995182e0b98e8a8bf3026c34445ef8856333a1a0c265068108be03880810106) (ReplayFast.packedGroup 6 0x1c426388ef11ca0fcc255407180e2004c23f808c8ba3038c627426184c20b822cec5270dca0b8c681441387ee104a240c4650b3901c600985a5050e04dc342845d090212e402b814b1a620204038459d850623ea046c287002604dc342845d0902015c698808d1da911fe23f86848b271494379453588fa1a121efc5d107bd11a633d879a88cb169c009444f8ade11bc1fb844f0b2508be2d28013845e004c29a444985961fba117ccb9045e1ac2123ce491ad108be1178951048e16741438283089223bc47e88e505961dca224c3fb098e0a1c14188ef0e1a1c244728d7d1d1a15ac0be86ad0d6a1adc34686a50cea18bc25384ad08c211a423284490a1e148c2d082c919020baa2cec22f0b3a091e1418dc9048d08be141828712a208bc3858da511dd1c2e117859d92a20a1c1418c58845f31dc1418247026e1a1422e80cb091e363c38588350b3a08ba701c52707b23b426e4c0cb1af20a1c1458685026e1174196848d1a620234040801b032a0d8c6dbc0710295369e18084069afb35f44754da591da239423183f71d1a1aac32b8ed91afb032c3f14c599b4a23aa484c9090af524d674689098d5a19ec7824247826e091c1438c770d0a11746c7848d1a62023404080d51daa2e94038814b02363b6a123c24718b2004c4928013050e242474686ad0c9e24d41ff893c926b0cb46338934848f316400982471299316662c832d1b260a0c4a888ef11ee0fcc6be828711c912ae2b584aa9b4b23bc6db88e481ff160435a85e901fd366631885c881bb19ac06e493f927e16026c4c4610a4616826bec56b098e12ae2558e8c990302b42a8824f1df131661418d9312a223dc1438d63098e23944768e8d07e212aa4a8c283048e23ea49fce991b8924ee18580ea906b04dc3faced508b91fce70186968fdf15bc1fb846f089e165a3c3c0571efd19163c38d99160d091e1238cb887f30fe435246138c8a19c2244cc590b2d091e123828311f10ae60be84a6848f091c2d18283127e184c47b42478026091c47982470026168c24480cf127a2494064894f08ce24ec3f74247848e23e42d18489048e25444a084670192033c3f9893b1255091e14188f70fea24fc23382b90506091c293870f1d1620d4475493f85061224477493b82fa129c33789318c9e0ffa41acecb19f51fd62d187f5019223f23fac5a311fa168c067892f1d86396c3fa47ed8576162a123c247025212243f680c9106a23e40648d8911de24c44764835906a1fb61238129091224ec6c487ed127225043f98c811ec11fb66c487ed12621fac0be893f0d9219d41ec8eb2927f30fc1438904926315bc7b086650d9230fc2c98527050e242a3f6cd890fda24c449f817d0ade149c3a8c751094d3476233846b158924ee12381290b46122449d89430fea3d842318c8182fa35f2123cc81048e032473e4c818b4612241238d1d190136262338fa89a3b0a1c0648da511ee131c47788e511da15c461f83f70d4a1b0a640c247106b032476b4535850623ca1d7c46708d620d2123ceeb05060a1c12382cb11c9091e24485a3050636947758d79050e03dc24a88f7075e34746408e31198234c4016812b02ae09bc0258081012a091c78b8e83032a0fb429a8d0b1cea02ac2ec43af8b46122414188f71dd60a1c07b8d790516004c0e183af1a3b23dc24a809100fe024c1f6854b11f20f646d343af9b4a125469880811f3e34741638dc9075e09746c44d1d84d609bc1308d1d1b1316241064d1d9b123472775c2831daf168c47e4511898e1442244c5a3026e3b5c63b8d8f0d0a1234244845d174a0d14141828705f634c467d808101aa01c4219814b1db7041c2114ed7826e363c342846108ba0ae476a4c77826e1a1422e8c7716e93b561b18d6e9d970c4c6b74e9f9cae156a749c3d91f093a2e1ec8ec30f35198e331850e9cfb004c4794e6b826e1172733c17d0fdd39863f780e31269397e1ea83849b270a0c4754cb9850623c239ec5690e791ac614188f68bdf020c24e40138d620a0c0098d930506004c35885a3002604dc2f7868518ee11745d283bf093a03542198423021632e2375c3d70c5500361ec800c8d631ac42d182830dd5396e3378e4d82fa18d2350c6a109490fae04983ea96bf2d7c2264e49877e0dd2721c3b506e939062938d028d631ac42d44b7d86020e5a358c507050623c4358828311de23f423382b916f91ac6358828311d11ac62f782830d611ae635c8ec88d6323c447786b111d5198618483d31cbe029a328c6610ca2029a350c6750d4138f61fb84631db138262938b489bdb0acc2c54db9856a162a6d1c3571d3918b631686969b3314945804d938d0a118415c850716fb1cfc5be40138bde1bac09b801311e216a42a388eb0d0a118447c88e907ae1294476866f19e30fc46784d378a4e15c42c94d3185c23b6a679c3bf068933a61848ec8999f33cc67f8eee8e4b0f2423084a48c2723f469688e88b5f075c27e4217833a16bc30982168dd7004c2f782870e4a1bac4c789a1137e338c4f046eb802617bc14387250dd623bc47483f30612333c05383570caa36644b246b187e60c241e98ccf014e0d5c3278d370d611c964c3895f1396265c39289b499c70fcc6714ccf86120f4c6674ce386120f4c1ab8ccf87fa0e14650c6470ca51c96184856b1de6029a200c309014d)) (q (ReplayFast.packedGroup 6 0x92477c45d9898a176281fc0c11d5d3f7e7ef8cdaa07b14942a9503b86020d547d450398a3608fc2918e94a06f05cc24e5035844e147a646c3670a3d01f603e8145017e3c9c1cd416182c23232819c1bd0dd135ae1d3815f0ba5208e1378d6a902320441658822997702ac65d5031853215341e0851e88f7128c23d502f871e0fa2816c4f10932137c284502b85f20fd27a7c0c11e9d072e14b81ca9e9f098c7a74f93835608ca126c3a305e20d6a0a9c153049a174a005c00b039534be1c78d2e9ee702b42a882789e6b3e4c2134bc39e6a3dcc0954ba797862e9c1a68e4697870d241a58bc2a0530b2c4f95027859627d27a4cf491239340e157821294e7340c5394a279d1a289a277c4c509dd3ebe078842089ef13dc69a444d87ee113264ccfaf1701039e0ab8ebf1e2e17ec0738c99026140960c284c2a0470afc28f49f1859627c2810c49b1f0e025a5d5c34d06922eaa80fc43b0866125280ec019063d406e043807b041e406c1084da983ba08423b3c3d709591d7602880551b511d6618c8f8a8cc71d743ac83570ecd11361ab866308993e1e0448f86a02f021c042805500a60a1c80b501b837609fa290c05700aa14823b5c2830ed53346010851c988b334407e8c44a03335e4068501785c20b1a80ac07b1f3d403e0428057201d404e18e8406a023101418f500f80a63ef2806c1dd09f9402e6178baf073540260e982448e07090c12287031f1d30a61cf839b06020d54614500786260d8c1ce5005844e05e4801c243200302cc0374fff83722cca7fec1bd16653fee0dd823e9ecb0c4478145f99eca17e27facff513413fe61b085189fef13fc2844ff58622263a7f9c39300dd0e461c880b5076a0fa2421c39500dd0ebe1d78843108d144613985109fe3105c03c447988ba11e422b49519c962544723463b969a18ea7f7c53b09f13fb618c84069d3f3a7c26a4011803200540088d6e9fd703bc2114edf9d920fc476f4fe9878e3f82303c6070b6206ba5d1c39117453f9e294856d1da13e8e02a82691f4532b60a7815502a632b27f2c26904653f8e1db821899ff13f42a645ff99fe156a2e7c5ff0b9d3f86137854a9fbf2e2407e8c4e865300c419485d29fbb005c18e4fdb835608b2613c153184d3f6603f809307d134be1da8d2e9faf01340258bd69fab00641464fd39a960a5c6e14fd1918e05f43ee4fcf90061ffc235880e81e702dc0794ea382e23a8a7e6c50109b53f2e03f8f9e868f0ef417e83469f93074c1044fc7821603da7e2c0ef024d3f0e0df84da9f830cec27e4e5787aa0c2c2ecc5531cae134223ac4750bb13efe33f86c68f4f0dbc22b4511898e19ac341851109a5143e3d3850e9f77122c22b4ca18cfa32847644fb989ce3792114c229043e004a366c5170d993ed66a882971b8d16d62b785b51e35314615882ac8393072427647c798a21f1c5c54fb38a2e0d127d8c3f108213eb61a58e4a9f5706b46384cff99fe15f25c1cb6309ce2e0a288c511035a085411f469582b21a527d4c06b07391a2e04f868a9f4702fc7a74f9d8102020c2a54f978122024c2a54f8b80a2015c1ce45ad8b5a2f327c4c4231e1210827c3c05300ae02147de8e149f0b0c6426c4f83862e13627c0c17305bd0c9622b845d064a05b404b4f7f8002006a572c0cb1af12b360dc84da8def020437b4ac7959a2b1c57247f580a60504045801a8a8b15143fa4f79932e029c4da46518ca21df27accf5902953dde23e845897730d5c5dc4f7186320e7a7acc05300353d4e0b28edb03293c9e02b8f269e930b2c47f4f438772127279cc25d04c6146a1f5c07f07d53cde0b480f49e4705a42ef4f1f8c461142786c26704652dd65ba845c9e130f0c19f4f0786c60e5a780c36f0a313bfe6e38ef59bf616446ff4cf399e61172779c13508b13bb67c38d6e9dd70be476c4edb810201fc16f4ed9850a006a76bc28900351c3e387851a9d9705f4759c3d309592b1e2358ac69d3337cc6f08e7d869a2e2201ec4610079396e035839a9b9303bc1564da597120ccc6004b41888a2d0421e4d93859627ba6bec189098520f66e38d9d05ce336a1d7c3af107a11bc41b4843908635a6231883a9a630a0406a4d03859627e265cc13508b93206078842695330f4c54c4c778106024c0ca4c5982ce127259fc187167d2e860b282de958b046c0a5470f8a3e0f040de870e92a316246e9477387a61dca330c4670cc120d630b809700ca3c2a3fac56715a91c3e26d823f0a063ab22bfc2270a3615fc09b8459058e17c6137859f02e617c22bfc70f0afd1fbe1e9898c8ee70c24723470f844e1bce03581bd04851a9603282408aff089c28f851b07822e841b844818a4e3b42232cd0305c60b72117c2cb05b901c62408071045e119414380cb080e1c3c352831d05f215fc365c4231782107a352c0011d9508be1178071002610a41438465090215fc00982870d961aac74886ad000210a437988f71ac6131c352877307ee26bc4d98e0912b51dce4de89c11c122572379c1370de515fe6b1857f0ee623da3cdc4c71df91dce356867b098e3bf4474470b842a1c2a232c48108ca23ea385c3550a291c26040807f05c11bce6c787f48dcb0be415346b1898e143a255cf9f042112060678070882711bc209447f8e5615ea046c3f307e22b12038c28311ee364c14382830902) (ReplayFast.packedGroup 6 0x271e28386d4937705f444f425384ae094c69f45598ab223224d6c4e50411267602f81df04da146a4c5d02914d525e60d581a71fca13ea421c56b0aca286a404cac715ed072e12b81ca8fa30d8c23c44ef8ace13ba25bc167096d01c62678070849b0df41264783818241b23bbc2bb19951cde08f8f9e8e6b01447c640f3821e03ca399c42d1fd51b361e086cc8a8b15e42a246e182923cfa353c0491fad1a8e0b481408ce7141c7e1463d816a210a31dc0571da917d617e87828bcb15a45f544138ade104a2a2c5650a89102e03c840b0735171e28c851f078a179203acd030421010631e85c70081002e7908f47001601d2070c19b0c0e038212cc19b01c23d1c30e82590bea3dcc6ce439385f60e4c18e45f5869a2e241028dfc8b670ed4817453982be164429c4597974e2c6471f455d8dc2377a2acc17d0fbd0fbe188863a859b31ac33786710cf61abc2ae8efc80c301844ef40df85d20fba030c0df00c20b344ce855907e20fcc4d689bb0b52122c2fa455981be27841668b57133914be3bb858088ef148c68842cd88ee0b34404452d974a115a23bc0df13c201844e3817d001b160400686b487bb0ba42ad416d84e60f242ad40df8b46037c4eb89df00c2271c1ec89e30a520f742a940df93be168c4bc888513c605b44ce852d13761a1423080df050e11da296c06111ee271c2338e930a5a273a0b6c061138e0f644f1852f00c2271c0b684a50ce619b42db8e910ab60b8c78d8cc5085626b2297c979110a01844e3846108ce1a144dd452d8b46278c4ef8061138e0f6481989d7053214a42b6852f0a5a26b423580df0a0e3a1a297c5870b0a3a12296c9df0b46278c29483dd0ab209cc28381bd1d0a39fc10984331d410f764f186971d220f746b644cb88d63e420b6c2b302d903fe07180fe88ef15c44b2440f9eae3a3a14dc1a31fc905ee76187ae82db278c03089c702da1184233907082db278c4b28c3f0d8a1b243578675081e202415d8e8d13c104c667886ac81bf277c14d8061138e11dc06f8ecd13c1037e03089c707b2202420480df026212741dc8c7702fa05b2098c061138e0f6403f81671d5e04c40b6cd090b123362098c06102fa271a06fc061138e0f644048409092a111c4f187330e6a132c24e807f029a059c0b8816d1f2e3abc6828c7b197a39e40bd80df026214b42978f0e899701844e383d9078e0f0c1dc86a713ae141473b447780c20a6c4e389e308ee1b243bc82cd133911de4f18061138e3c6c1eececf12f10a6e4d6829b139e0f744f089df00c23b344e343dd87ba11ce21985070fd90f764ef89e307ba275c3c986c90cea2024207c0610572271a1eec7370a020f7419d8eed12f10f7628084fd09f209b40e842cd8196221214dc9df0536275c4d68061138e0f6476689e1059a10ac252899d1d8619ba166c50500c2271c4f18ded0fa23e4214dc9e30f2613147f38fbf0d8619ec1a484d084ef2c84376406196ba01842d289e284eb34042be41d1878e152a030c97900c21184207858d1d9d01860e882e30b4e27844ef81d111ee16944f18061131609d481989cf0aca3b9416e86ad0aa219ec3208bb284eb277c59589d683a301844c585a713c2413c4ef40618b4a278c2d389e10aca277c39a83dd1cb2273c7728ccf0b661acc355827304ea09dc2db861f0aa614b40e8806105361a8c63984cb1d3501860e889d712ca077403041d18b4e27842d289e3059a11cc20784771359018647b837b0e661cd47b381d10b96165c442806100d609140fe8bec88e7169c4f085a513c60b342078979110a11cc29a89baa0e326ec2fac9790d0a22122cbcd4f08cb12ec6a843dd8792277c1ee85a713c216944f1856509421ccc39a8ee50d561adc748862f08ca14bc2a889791d9e165c175817702aa32ec44288f7098617d40bf8b2501f64192767c2870fa111964ef85a713c2169423289e2963f0d2458f4e598b4e27842d289e313be23dc81989d70a5211926adc3010805155e2ca8ecf0aad2ece1858efd071a344c2658fa5004617366ad85cc966314a42b687f296432cc426844dd836e137258fc4c509d52c665d98e58962f2c5c58c8531163d2c5e2938529162d2c7658e8b230a4a2c82622cc4516fd31566708c5501fa2e3a837c363062a0e7234ec0490056026c34e506d87760fb2303c19b0046181a246c48d1de541ae29d85189f7f13143c98fbf076111a629384691e0541a628f851920cf09a42a647f38fe6154a832c40501a93d2e0268f4aa0c710a423e8f7700e634bc21084c30c0a0a1c1815061817a065282fccc7186e03f45b1426b84d6077a36dc6db0cf141760d68bd485df101c18e82f9083e108c0b882eea0b7122c35d505988323cda7f4c30d061629da69cc4051a713bae0a8817e8b3f167c7f4403980723baa82bc01920ab136c18f42938526035279ecd371e7a3c0a1acc3ad06b1414e03d80850325414624184c3076e109279fc0b100dd2c26077842306763b5a3a8c4670ea129fe1ec83d314fd2a6e28f824307823cfa548cac71611280e5488a9b061e280a827c3d50b65413600c822d046209a417b504b823e3a82824c22704852ba61eb855295cf2bac5738ae8a08f0c442685045867613e26a2c057077e351257ac46315b92b8e5718d1d15e9410e0b68140a0830a1c0a04bb3974e0d3c5d94ef98092))) (q (q (ReplayFast.packedGroup 6 0x33c3c348bf931630cc53547878502182c14190331142228c3c3890911351e1e14188bf050203dc2bc828f0f0d22fe140860b0af61ab433d8283117e40cc450879b113122fe305857b0d56187c44a87df11c222fc165829ca11f076c13d8208a11b01a4368507da0fa3612845c1bb050a3ac40695089848a38ec1214eb19a062fcc71dc27b04651e1e14082db0eba033c6c2808b06261f442d48eb1080e01a425d84bf09620e5c0ba835d0f0e076c13d81bb0412074c7cf8e3b210f02047c9508586760bfa2e6c37b00d6308c01185cd00c5420e21484bb072e01e40035081861a0c2c519507f94960b2c4f6507d867613fa83dc0cd140941e619d86caa0ef37f47e3cfc7190524be1ae8d06925324a4839892e881f272440589af02fa129c20784610d0a26f20e8cf9703a231f283ac143098541ce293822ea0e3018470489dca0db2c445868b15209f14c4117503988fa40ba813c6cf00c12b4655785b915a1023604683fc9faf149c5874f4b8776152a648c16b19212b2616d819102e92b0e5618ac88a1b14347a54a6da04e29b25e5c56b179510962b38fd68607116422b8303174a1092817c48d18f940a6473807111e540860b9816f084914e600988e687670ecc29c4fd78ad215ac50a4fd3862e36127dfc42d1e4d3ee600989189f6b11841e48d7c9f67029c4de4faf86122a227d6c08103b612aa7d1c3171efd3e3e041827e9f1b09f402182129ee7146c28f854106e13d7627e82f919d93d660db8f7e9eaf3e748364f4f80de09027a2c31509b12ee62168fec8327020c049819295c33d74585484b8192218a41fc0cf10c5209e425883f10a22ee44134ac995922b82797c0f102e93ca603f8083093517be03f85ee9e4f101c1898f7e9e4b106c27e4f2184c613ea59acb3516993c6e3558e91187e11843424f118852101a787c47d084116d607185b496e32dc40304eed8a4e144229ec53d0a7e025a771c53d1e8a0ef428c4ba7974e146276cc27b1daf09f404b4ed5810209b47cf820c9da737946fb83491bb1063604180930319124624880969d9b3b34767cecf06fe0df45fc4ecf9ba20e0c5fe4ecd97fe37a41c08dd29d0f31a47354e8586ce39aa0b6c16d164939fe7ea831c9cf30d9c8354e5d82de109a2f5c5090bcf083c2f5820a800300042f346d980021b6258cc001163139660008ee293bf00044ef4b5d80022d722e3c0010b8d34e60008d389a8b00046a24b0980022c22728c0011e4939160008f4e904700044114e3f80024082713c0011f452cfe0008b3e864b00041924ddf80023c9a6cdc0011eb136160008ed89b07000476b4835800220d231dc0010c7535be0008d8296df00045b74d6d80023e3a6b2c0011ac932de0008cb68c2f000430b421b8002086a04bc001012d34067818dc5060206b4680440f88c6103a688c13b08b5342610a82731d2d34161808b4b0959340e03582428a2316dc28885549a032c947d48bf301822dea667cc0f0f5d32c67288e45089632c25cacf39016609fa3d3c5031729006e00087a70035333629d86149997064c3884c878626101a0e3c1c70af5164e266859298b707041224c579bc235442738dfe985b11ac6fd4277861a131413b42758ace149413a4bf380d609125efcfb5189d2f1e7e98c56889f113c62d4bb7844e0b1c143817319221852003c007178e3eb472e4bab83ce3fda593c5190a3e09a47ed4a3b84ce3e4a003c00717562eda421c3d307b228ea37ec0790a311be671c8e270a1a36120d0c1a109b51b6602986d8815b1be45ff80ad17e51be604f80a11b351abe03f85de8d37393c73183491ced189605686248d2b01240278bde834f14640d3462581563332305c5691085113e718840d1c3105660ac86950c4a3c4409741a7834e090215bc9e120d100de15b885f10ea185429d8036856f21d442f82270c2a0adc81a88870c1640c215bc53f006d04e681a83c10c2900de43a885f206a18541e085231106089c44386fd0df2113c44082b70aaa1a6434d867b0d5e31c40d6817920923ce475680b3050e025c43982d31dde0b1c4448139006d0ade43a885f206a1be41398179035a2f5444482b706de35ba305c85f10ea089c30a853b0a46222c143887316921b1c2db903910ea217c30a853b1116148c143887316921b14357857100ae217c37c857d13be22241b782b6889f217c43a81bd02f2412426f80b31fe50ade42f8875050e21cc30a8523206a089c01b82c70c1609bc2d1887d10e60d5444582b716921b0c32f85a710fe1df4744887910f610ac210403790fa0d540948037164e168c4458b49089e1b0c43d865f08421144217887e984f16942214c25844a146a0abcc2502ae05440ad8c86984b30940a78159185930966138c2498f7089c1204b038c8a2c0a274c3c11f65072e0ad829709d2072a2f3c0550bcd31ce53a830d1509284650e832b142131ae03f809307d92b265648afa8e4b3b4c39286ba8b833bbc2e08dac987b00b40178c3c806700cc00d4bed8a1237f25d9ce051f7235525d3c07909fd2d766b782da811704ec09f808b0fa23b6258ec0c107d909666ff8d1f1be6378412c8d50962f2c5c58e4b2b898a3bf2590c68b1e523cba58cc42d0e66006c17c840695ef0f041b84a1ba06627724f1c4871f5d278629f851893bf06d400d49d7810e0b7a4e7c2cb12a9) (ReplayFast.packedGroup 6 0x267c276899a905b03fc2bc82bd1d1a1ab4346867b0ad61bac2bc8441105a21bc54f482f9d1a1ab4346867b0ad61bac4cc47dd98ce2412383c707098e311c0d683010e15097e12f81de8a23230445e88bb0a4a14423edcaa51542170413a840f12451f562b587e10fba1f6c2e082750e0e1f5410a827317511fa641788330b8209d43f4840f842a09cc7fd41c98026245a080c4cd0a66072207fc40f119a219c07f84250af61acc33f810112b615cc4b348cf8d1a19ec4b08dc51e061e6c0d683010e16255a466c40f020203fc4b1440f82022334467840f01fe10942bd86b30cfe215a080c0cf0201233e207810101fe033c47a48cd881e040406788f690df03dc2e8440f90de15e407f84250af6040443380cf057a103c4d788ab10e1103e26686b50cea1acc33f85730bca25ec81385a5081d21c643889ae91571704684827490e313342bd86b30b6e19fc292903d09da13ac0e381ad037a0d246898a7c90df03fc2bc84250af61acc2db86ab0202033c15e8e9113b241c4437898907aa156c06f85a5138921be7fe8c2717d921b611f824500be3f22433c101019e018242bc8ed0ae623e2080c857020203fc212857b0d6621b4438867f0ae6219a42bc86f020315e442b82bd020203fc2128885110e06f42bd86b30cfe220c276c4cd0b82149413a821509da09cc11e81c51f91215e08088539caa3f4c3a644ef959a3dfa080c0ff115615e407f850902020af4212857b0d6619fc356867b110a37140d68853110626bc19584ef038a179a429c57b0d5a19ec78186b30b6e19fc51d8882820303fc2bc8509084a15ec359867f0d5a19ec080885710a606442218d0d115a156242bca251442288c2b98a1290a715e428484250af61acc2db867f0d5a19ec4298f030f360c044668857080d23365008a3b13f9214e5148a2f0b4a285c2628caf1461040607b80ff0af21424212857b0d6616dc33f86ad0cf604040c884431a1a320c2ac884b1e063f4451d87e102fa038c565410181fe10942bd86ad0cf622ac0808853115b369c78148538af2142407b8c83084a15ec46e8a3901c6214c6d380ea9157233c212857b0d6619fc45d88d10ae62332080c0ff0af21424212857b0d5a19ec4708f030602215c2bd86ad0cf61e6c08088ac90af06ec8468f9f210504062bd86ad0cf63c0c180879b0d6a17a435985b70cfe41cc51d8a3f0202169442b410181c6040401d9083115528fe2d28ad49477149458f903c91c310942bd86ab1d22235e46e88d7061e16944704a398d563a44569830f0b4a2b6229cc53910bd27be12f8f20937710a421045f3813617ca23dc3a708f512de05f84b68d2b012c34a42bf857e28ea49fca9b0a3501f6033807c813f027c77c4153878a40b2073c0c501cd02a60548152921f055465d447b82aa11ea2c9cd7b168515ce2b98592918b160435a86750d5a1a3433d80610dd62b4440288bf9c9a270a40dc415103603fc2bc8441057a37f4281856b0b021ab4346867b00c21bac44fc5a510311bae2638f031b8a1e6c4848301035a1c2c4c044c98992202c3fd8daf1005132607189af13061bac4d340ff882a358c2bc82bd01fe140c6fe84431f0a40cc26488bf11f2071c293861f8b4a23f207fc4c9082a03fc40d429d8b4a270a07fc5810d56187c44f8961100a26a407f82e50539227e2c086ad0d1a19ec2638f031b8a1e6c18081ad121e227c38588c4921f01c447348c5930622fc3fd80ff02fa261a385cd030e163ea244fc967113e255a45fc5a50f0d132620a8060860b0c1426484d0913f2ce45f9481b882a206c06c484b8fb605f4462426584ca21fa40dc4151036217a40ec88720e6222a40dc4150af240cc44285810d5a19ec4408f0310360c042218406903716043599033110e22042d28eed111520664ea896120e627423c3c98d12ae41cc4c84415882a1e1c141884a8f0f105481980c905060334451889b1142157e484855f1861105620a8283122e1e1c0d681bf127e244a3c3c4150506218c067890d050223fc2b5857b0d5a3b0c3748912882b105414190330b021ad433a878714ba20740be84ad20660f6453347878506160435a86750d5a19ec40c8787082a207c7818d012101206606787878506228c81988a1082a0a043ec89bb113e22342c0856b0d6a311c2f48675212110560818283082a0a0481985810d5a1aac748878714ca27cc533856b0b4a22fa3c3c2811d86291452385a51495105614084290d96101c3ae80388207243c84b878720660a041418c3313de15ec35a86750d56195c356864f02062974521881d13e6294476483f102fa038c20a83490959040e4f7857b0d6a19d42f486ad0cf6206c40f8f0319e2290440c89ed02fa038c256834f0205207e52f8a45103e333c5a6817d1a0a28e240dc67b14a6206c51f8a4f1e0605f46078301095a2d2c51a50978f0e40cc1408283186627bc2bd86ad11424256761889a9867033c554c88d113a1f644dd80fe90632aa45058c331061424e0be9091895a0d3c0824c3382fa03fa3c3c787121f0a0c140886313de033c2bd86ad121a33c44874acf8a063f0a4f7c5690ad627ba535c89907de226a3c3c5a505060a048198787211629aa525ca4b20e627b2535c60b0af61aac7488a6b159e22fc5684acfa102311a535c60b0af61ab43278a39148a3b0c6748ace8f0f)) (q (ReplayFast.packedGroup 6 0x245c29a83ff15e20c3c57644918ad615ec356864f0b9d07c60f881cd807e15ac2bd86ab1d221ab432780630af2158c0818415039a124413c81b2839b040c0dd84150ac6018c01f856b0af61aac74886ad0c9e07342d281b30b9a0fbc2dd8bf304e6173c2ff83c91669173e537853507fe2bba2e6cb1116160c3c58945bb95262a3c1878a9483672aec0d98ab4839b15ac2bd86b50cea1ab414181cc8ac7033c08141f1807e23da0e6c81f14c9040e01f806082030c34201403f8206040401f83fa82630f6448f41038ad615ec08181010d5a07343278415007e07c43a68415060216940989073080622e20f8c56b0af61acc2db86ad0c9e06fc0f882b99ab6137a0f8c8b7116a0a7445841cd8206214c080c03f10be15ac2bd86b30cfe00fc0818579037a40cc15e888309da221a01fc1030ad6018c2bd86ad0d6a193c33a803f082a040415c80cf082a07340f885350ac641cc49483ff1285158e49583ff12810ae60318103007e1054080856b0af61ad433a85a503e33ee400987e51c9a2442080c56b0af61acc2db86ad0c9e15e424880cf0ad6040483981f105710bae1ea838c85732ae445585251c4229ea080c0cf04f20ae201fc03f0202099215ccac1209e2ada132c8f920e623f2080c265007f15e415e856b0af61aac74886b30cfe040c0de9033007e15ac0808105a04e2d244f3410189da41c201fc579057a06f4819886d04e615ac2bd86b70c5e1ad433a86b30b6e19fc26785a5020a11146fe8d1f040a07b45c48d51003e066c0d885fd1e2615ac01f84ed1ec6155201fc02b0e76202c4e489d9007e05f415c810105d635ac25641058b4a35e42bc82bd206606f42bd86b30cfe04144bd84ed12ed13ae2d484918eba06fc06785a5088a137c6c2840f85f21b2a14ec3d9207909962d28538820b1b5c1458fa28207041420781050206018c1329029082a0a742b5857b0d6616dc33f86ad0c9e244c4a4894b065a1334292903d09d624f41a480a6881f099443543fb8506218a14ec949209e253a0e6c915209e2472082c0631d1a1acc2db8265053a1054082906d20e62c3c46a85250b7622ac1aa840f15d20d5c57d807315d5041614e841504ca040c1fd85790a1204142d284450322212c68641058b4a0a7420a85790a1206ec132810307f611145f681cd07ca12440828e7689233a3435a86750d5a1a342b1827305d23fec24882150ece36b457c45638ad612442ff827507ae2be2248c28314cd103e546904f15090a76132881913a23a3435a8675100a393414e4265926a040e1328103124a0994081886500e22432081c265020610542b5840f1d1a1acc33f85b71166311c45a8a3b116d103e0818265082a103c1418a42881f3a3435985b70cfe1ab4346867b0ad6311c383879b14ea28ec53b426582060994067833d85062282132c56b00c61054067857b0d5a19ec78183011e221ad433a85e90d6616dc33f826514763f4431a88c684cb232c84987e08263238c82788d88207040c814885e8207040c41788788207018c08188810ad615ec356867b0af20af47818dc5060206b478882650322337c098908d0a120cf47cf8b46867b0d2c1a78cd519b20cf41f641318cf61e6c43b410380c615ac2bd86b50cea040c44f8805117e2742082ca8907b22a02081c56b0af61ad433a86ad0d1a19ec781870706023c443cd898d130e0f643fd862b130d03fe249849080c7040c0318a1701fe16e45054103820a018c081828314a5040e07f8063020a040c212857b0d563a440988aa3156a20c455d85a503670c3c55e410580c2018e07f8063020a040c212857b0d5a193c20787dd0365103e0828103084a15ec356868d0c9e018c07f81b318ce28642078a148a23080c5f9440f84ea103c6d6410580c603fc2bc8441057a37f408285030a2224144b385810d6619fc2b989628a2315e42208dfd0a06109426785810d6619fc0de8511143213b450a45118af2110468f8dfd10da08140f68b891aa2007c0cd81b10bfa3c4c0e7846d099a14cc2f241b3940a282439e8a0c820b1604356867b01fe018c4ac8f0519e2284a052c05f0411018e0528063020606cc08244c987e2158a082ce8d0d6a17a435985b70cfe1ab4327856b18ce24e449b87eb099a09d4292903d05d213ac1a681048367029403181b30ad607c213ccd5b0e9907c63a683010e2506ce0318103014a3a34359867f0ad603fc2bc84410a1224240d981f11cc241da0f8c57917da142474686b3037607343ea851101c63f1a0d9c32103663ebc72741cd9a7a2fcc2e681e9033635da0d9c3211c9e0c24639857314f9018e07f80d901fe15e422082bd1bfa07342818e8d0d6619fc031885711e9018e07f857908820af46fe81cd0a06133c05281bd1a3e15e415e8e8d0d6a19d435985b70d5a193c22081f106f601ac600802300c6173c0d941f18af20af42b581f10b4a1e1c6748871135507c62bc82bd0882132407b8c4e839b03fc06c902901fe15ac2bc8441057a03646fe850910362312052c56b01fe15e4220882d02061f6c3f480e310de3f1c0fe8207040607c4052892b1066249a052cffb042a03dc61a8c4318762cdc0cd824b0c6e02942fe86011e2618740e685c104f120b607f80d901fe20b44754833899a14945f58922905b03fc2bc82bd088237f474686b30cfe15ac4168503037a) (ReplayFast.packedGroup 6 0x1ab434681c912ce255c4b18da312b90726039853506aa36fc4bd41058392041406f888f0b7222420e4c1cf020a037c6b1857d0d5a193c4ad8c6712b1070600f80df0392037c0d8810503e2258443988e5038215942d2896a83e325842c0855f0d5a31744fd41b18362037c00f81c98192071e141888c8363037c43980df0b021ab432781050af225544ac8c6707fe256c20a895c820b037c00f81c9019a21ca06fc0df020a06c414188a28363007c064810580c2037e08280df07f606c4082c01f019204142d280df04c9041600f81f101bf037c15c8279020a06c62b5857d0d563a4412a84ea820b007c06480df00d6007c08282b9177206c42468f191b1e071c8378303086211f46be83e31cb21c0a181c56b12f612444b941b18ad615f435686ab1d22193c0d885a50606268c704899e86070c0c70483ff13810c0e1ff89bc836315ac0d8856b0bd22d644de41b18362267a15cc303003e037c15c8875019a226c2b5890911410c0e141801f020a037c15c830310f20ae42b5890911010c0e2b582170602311c44042b98ad6070415c80c912e90ae606581c7019226645ac89b684f3395413a874c838315f40e086ac842f10b420341c78c7639aa0e0c68d0e0d037e2b5801f0382071c06680c901be21942be86ad126221a206fc10501be007c218807308fa2e9420f41c78382217c00f810501be07042d284310ad623f447c82170af90706082801f01be07040e380c90ad615f4356843105721aac748868d0b4a09e418188ae84f3382413c430391c6230c1ab90331d3a236a13cc2831149071e2b5857d0d563a4406f81c704ab221c7048254838f041406f81c10b4a15ac2be86ab1d22071c29a83f90ad615f43558e910d5a1a3413c8b491c1240cc813427993ce27041ab8e9d1435071e4bf8e0912f507062b5857d0d5a007c0e080cd038e09e433d8f050679071e00f80c9038315ac2be86ad01be041400f81c7060e007c08280df0ad615f435681c70b4a07042b5857d0d563a4418183f9932238244c643038ad615f43558e910d5a19ec7b283031c1227420e0c1c11301071e33d80cb038d0c1e43c88770ad615f4356867b1eca2202181c56b0afa1ab433d8f6513a90ae623e8283060509562d2888a842f1aac74886b30b6e149c69b8fb50aa507062b5857d0d5a1a3438f899912de131c6238e9b004e0c1c0e08217132907061968f1b1345037e0e080df07f614e20e0ce8d0d5a193c2b5801f01be0fe412a80cd0382127c26482b91151132606681c10ace0ae445b449f857222c212ac3f901be09521fcc0df0ad621fc43b8567110d085e1ab83f9042d037e00f80c90ad6037c4c384911319037e24f8e8d0d5a193c082856b0af2158c20a8401136a29fc06f89bc893f007c065856b0b99105619685a884ab007c19e856b019a0a0c5354105820a105426482830ad615f4356889b19e2227210bc5db0d62127c12a8216882b105408244c9803e0324082c4c90b76132408288f920e6187a082c561099213b42d290330ad615f43558e91020a22ac83844ed89da13242b5857d0d5a193c2d287870b9e41cc4d98ce91345173e4d78ce9133d132626484eb8ad613aa264c4c909da15842b585390b9e17a645585e88363265c0d880de8bd340cc24889c48b9f26bc2dc899e899314e42768561206615ac2e6857d0d5a193c2e78ce90991173e4d389830ace26ba2e6c9971302159c4cf44c99302260c264898889db007c27680cb0b77169440e456787ae037a2b1c97b12e6210c06f45618ac2158c2b5857d0d5a193c43c8c6710f5158e2b1856113521c044cc45638ac215ac2be86ad0d1a19ec37590288ac3158400f80cb11011586276801f086e15ac2be86ad0cf622b2276c01f0ad6032c275c88710fe12461ec80df81be17fa20ac0cd003d09e6141889a84eb0c546c242159eb21ba20f8c0c90a71073e064801e839b33cc22c41c98196007a0e3cf1106023c0c44041b38ac22d5a0d8c3d9132d05b619d8063888a1b2a01fcb251bbe396a00fc03f003e225401f801f0b021ab43278063082a28a40b6890b019e09e4505416d8ace28bc2c086b30b6e1ab433d8a2318e21f140d68301019e282c1f789ff1216040e0b68bf280c700fc4b2801f807e018c00f886080c700fc03184150376007c44988971dde14942e086b3042a16dc74a823e80c700fc439801f807e018c00f8415020606c42d2847f0d5a193c47f80cf0a6a240c1ff89068363007c0818415007e1694395828313ea27dc29288ab038e27aa081c03f020606c401f801f082a018c2bc84eb050627cc4f689f513ee333c45589ea8363033c00f4103802623fa00fc03f11ca15e415e803f0b021acc33f801f020606f481985a510da09cc4b3872b09da3904516401f807e16043568579057a06cc0e484cf037a40cc436844504e637f468f820503da2e246a8801f033606c42fe8f13039e09d44b341c98d1a19ec4b084c71e06371418081ad0e1625648238956836700fc2c086b50cea1acc2db8579057a040c0de90330dae21b418c8273036609d42ad8a1d07a627f20d9c81514023b2c50f4103807e25842c086ad098e233a01fc1b3007e15ac2bd86ab1d22040c20a88d711ba15ac2bd86b50cea1f7c72688c8836700fc2b5857b0d563a44356864f00c607340f88415019e07242d281b30922))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54e43181bb004e169c1428153105208cc0408091012a01bc381419d973e384c1a78e2e82a7063443181bb10520334013875d1b0a054c110832107ca06142c581130a320bf42cb84e5040a0912089c517022615320c2c2850376047c2c1825e82a714146628777023e0c84107881b00f20dcc28c4027831a033401380df11a6037c46f83f91135009e0c68863037616a40138dab1b0a0a1431782f702a61424834825f078e0f8408f81170985054e0c68863037603342d480271b56361439e82f70fd618bc045908d02a614f20abc6a10425054e16d8153030a05340dd8dab1b0a055c0848175096a0e6c11b8dcb09c60b6c2798d251c52388c6728d5d1b420e8c0278c4c82af061407d812702e240940ab8237072a13d417f415785b6302c1998b9882a70614258810d02e9009e431818d019a0b6c190873d004e037c18481530a122c5c14c8e5282a70a140dd80fb09c6159c690827b200208cc6038d81004606740d785fd0b623c4c2df825116ee35640f58b90804f063443181bb019a1cf419085a909420a1416d875d1b0a1f6409f815301f614247c6825f1a4e384403781170212009c6068ce702ae067a0a9c73d06420b6c0a98567848a13945d884f50f31054e0a9851905fa13fc0f684f882a7400413e88290e7a0c8425082db01f6159c29e82ff029a06140a98373041e047c7068c0b1a4a3394013819e9053400c11f473d931629cc0bd907e86131cf41848ab0814b1394052481da0d2024c1e38d108fe3037c4a647d9905236123b7cec5125d097e109825f041d1d7e1ec86b88ac3147c2b0851886130c241868a8a8e7b0c2c1868a788dcf137c6ef8b268d630d24708418d850606347cf81d30172218c0dd8244831b0a0c0c6875d10c506360c680d2886b333c44c435d898a420426841f194e62c5c6e6418d90c606ec1428f7f03e2101c64380390d9603dc1ae818d1e7e09143f8812503da0b6c5ef888c86bb07c420380390d9603dc7ef87d883e3218c142835d037610d40f8873d097e10d421480f705b61ac406f8a73188a1f62358c1bb211e10a407b8405050a3dfc16d8829027e12ec25882b902ea13d419c8ed687f738a45cc834d1c310d761ae807b05063e7c6c786ff011202140c8849b0dce1f1c3af8d870edd0d7606983fb03760a0c4338285106206447bf835d10f2321c40e86b1198a21b413d90010466090a358cc8707ca0a1439e90790d612076634847886bb0fec1428f7f03760a0c43382db080a16a4215835d05720bf423c8495103a0ebc4088e2b1c1e0d3c5cd481d8b5210ac0c880f70b0620721aec1bb10ce0d74435886c90f33f4c2034871a0fa07cc822486f8102077a435c21310d314142d44861812a3e3a1aec3e50a6a0d7458e48319062034a3edc7db173120c61fd8283050a3dfc41481bb10ce0b6c0c8886110ca03dc41848679f3e074c05c824490cb1b2c17e8337067641a2430c3fb05060a147bf8829027e06ec2d4842b0b0603dc24a85e715922184804821290c30a1413d827d03b6077a42bc28310a73614826882e908b020441646b181ee110c7ef8c870d6120c67ef8811106120ce048807f04fd20c624a83af1c61076e29e850503b613ea39ec5090e7a179a417c7eb1b091f463e88f871efd20b6116856490530dbc23c482582e6397231bc4950c6d207e2928fd690132dd422c4637901237ea192c48d0c6e0c9240ecb8d19be03f4629435d86ba0bfa404cac7152220242318ade90373dd417f4819955a0c24543439987323b3454048158c0a3cd23f5c3650a3d1fa61868dc089eb084c27a82088fcb3c2419f8b6708411f7e3ef84268fc30c8400347df821a107a296c4170a591f7676286ca8fb738a41a78e0c8fab112c5df47998f321bae375834b069e385a3ccce0b17220d3470347018e022cea3c3cf3b20d11dce1cb8c2f000d1cf612f82128e77033c190471f87ca01e41db839d00ce0fb2383ce4f1cee0d3c5e6470198fe0d3c63246eb97260d245cb46b79a36147a358c4950c6a0ebc73a46a189e6082231ac635108a0f54412463b80f234d428c463786d2025a2dcc5b916c518d61e983d9105118be02b83651b09187e1f6808907760bdc6c2461d8bd2137a300c079057117a66ef851e83b714f40ed851906d6025a2e7c6e5060d17361a68de08b772a0c54b8abf0ee62c122dccd4b069a353a2b3c6cd06ca400a2b2d0310a35158e03c84f10a311586134822c8abf34345e680fd1905157618a84de8a6b0edc58e44ed850609e462d823f210e01ba132c3d904c913ae1e1847083c7078c67644c99bee2e341a78dd8893f2b6c579846f1645124629387f28573157415c8cc9170d10561f28596860f2e346fb834d1bc90c0e181830684ab09546ea43f9861a2eb4782433d87a62a5a183cacb160e11bc57143039a3a2bd457142b99f420d245c042658d42156a12acb89069637820f8c4050e99073e5d687c4839b2d543cc8b5083933c440398f7708fa418c6979074838f073417d845c83832fcc681825d1f2506c67dd83631efd04165f98e97164a396c0d18dde81bf041406f8895003f007c06480df12ca041606f81b1038e04120d8c1cf020b037c47280df10e604140e081b1003e10c407d8d8d039201ac36b83151efe2b340dc8bf3040608146d241c9838206c42d2903301be06c4082872b0afa) (ReplayFast.packedGroup 6 0x411419d90791f8209b40e881c51f8606720e2c01710ae0d9425d8e5a833b41e419d80cf09761f842588f990d5e109a039cd8f00e611f46c282fd165a40ba06dc027019210540a985a70a06009c06780db1b0a148400f87cb0f120fe43df40db882a054c2d38503004e033c14282db002e0cec83c84ff10e22eac0e28815093e0bdc758801f14e6254c06d8427188a1184257881710b2216c42786eb1e79036e17b801f14e6254c16d80db1e462f040a584e105fe0e540ce81db0b1e29cc3f8892d13f23b0c310829e89c30bec5d18798893f0c8415c84af1fb231f220ac50302a6009c278847f082a40e423e8b2c882b032400b80cf0d96105424f84b1084d127e79186050bbe052c0488f9700d63f6c417447f850a361402886ff1e6a366a20ac321002e0bfc1e083750a7e185c25d84b1084e3c8c0a5840383a60ae21ccc13706de11720a9c28302a50d7604a8b728463015c02a82db0f9629cc37c4153804e054c23f419d9c3e38bc1a68b9e830b31dc319415382a6061417b8027003208c40ce835d05b617a46e6413f827e1e143c6435d804e054c0c282f700323d24118c1bb1d6106760a98869208a061401382f7003e0b6c0ce8a730192110c719419d89da073c17c871f072d06161cc818505f206742708027019e073c00c815308060d742b382db0462384471c86f910320c343c6813e880706140e781530a310e660c282f9004e033c0e7815305b60cec1f28519003e100c21e8414833b009c0a98185039e0be4067849f05b6146427c86730b620d742fe81cf019206ec433867307ca033c3ed83e5192610fc22b841b033a2b9c32683ff0ca616dc3508827188a0524766839915120a7454346a195c22c2c5878b0d0d122be2326caab156614a455745fd804e061417c80cf02a6073c24f851909f219cc2d880c90376219c1ae83e505b606743f48a45027e149c52345b1804e054c0c281cf05f2033c24f85190b62009c0a984f90ce63d2416d80cf1226420470645b1804e054c0c281cf019e127c28c85b08bd3246448b85251229127e17c82db067614141f2843d0a32007c20aca730b7638a20c2c2db004e105400f81530bd206140678673019229cc58b849e830b009c39d81848bd313b42d44185830a0bfa2d8c58309f3007c16d8a73162e033c064849f888a38d20c2c153093e13b401382fb0032061427c856783760324279c86704bd06161f282fb05b613cc0c2441582a614641f28415004e0bec00384f90376032443344f987ca0b6c7a48e1d0d6238b220ac153093e13b417d8019004e13cc20a81ff01923e7c433884486bb262c83f8a6d061a2eb41ae44f38b06127a276c50509f1127e17d837302a6009c24f80cf07ca14243f0869b023e111224fc2fb09f20f9406784ff019207cc222859682a7009c0a9847f9b0a09e60648d7882a7054c01383c504f211fc14c854b09e2098c0648fac88ff073c1e290690807033c19d8cc5019210fa13cc15305f209e41b9c1bf09bd09e601380c904f2054c00c86190522179a13cc15309e214220e7c05705fa36120a9c02702a6073c2d482790532141466280cf1a0e025406481d1087d09e63398279019e0c7c181c0190ac206ec01f878317e509e67c58fa910a5073e0a980571b0a0d941b182990b5214143b74153804e03240e7867302a6009c39d8d7905fe3612128c081010615320e7c027019209440dd81cf004e219c067841506020b6c1f2832107f640cc0894251804e073c067815307ca09447cf807b01023e741428d85045a17a417f425185b6165c1fd832106be29cc0df86e701bd073e78a8026835f07941834153804e03240a981bb078206bc756886c835f054c02b8d8507ca06ec43381af05f6141400341af82a6009c02b8d8505f606ec067844510ce10520c6cd9314b1054e02b8d8502a60bec16d83e5030b165c34d8ec10605054e02b8d8502a606141e0849d092a0dbc7cb4185804e015c6c280cf0782018c0c2854d053202441b78f4c830b015c6c283c10a0a341c1b78f4d1e520a444198f9f02ad054e01380cf087e009c2138f230c0a177c03f8db6827f2b0437a8abc80df07fc6fe40278506063443181bb019a009c36a90331caa1d3433982791052361418082fb05f2017c0c2851920d2054c29183bb0106024c1e3813f00de1f7c12280f9040a044c16d81db035e100c329864d0caa16dc74886b508fe127c7108a02835f06bc64d8bc71a2a112c553832b153906be83d8a0708de283a0c2c1bb04f220a41428e3b09d9054e40e8518822729cc83f872b0e25009e0c688630376033414280270b4e054c84687d10eba361408981af030a162c3ae81cf05b6094408b8303840a20f2128c2511996024c635821907f5094612887df08463a8c1fd4251807230bc19b8728839f262c83f83f9114506164318027035e06140c641af8226063443181530eba361414281bb004e169c3e8813f05b6141466289790236047c086901f047e090c10781750e6a0ce427c8f57060d044e0c6886302a61d746c282850376009c2d387d1027e033484682db0c5e1fac30f82f70442148c0d7811320d2017c1808d9f078e1f7c12881cf1b8d094608f820904e6073c16d81db060609442aa90950d31094656188d483b72e6c70d834d1c55073e4c5907f039e29b20d7ccc503b6046c086901f02e9)) (q (ReplayFast.packedGroup 6 0x123c2c785790a82137c6f885a9084a16c40df851a8b6337c41128fa28b1f137c18085410ad6009c2c784790af9150e2bc84df1be2150c2d444b1891e007c0138df109be12c42d881cf0b760c5c47385e984563dfa2ddc4df0b6215ac2a0857d0602009c23c45b189be37c4013858f062e2d0c473458f8962137c6f8854386be0322258c54116c911e6356864f1ef212c423c84f88a83123c00f8543091e16942bf856b0af61aac748802712f61ba42a04543891e150c00f4567937a0ffc4cf4543804e150c473855d89be0c5c6f88b428a87150c26f83010ad615ec356864f004e23bc05388ea8a87123c6f880270a42239a2a0c97f061e25da290c137073216945ae8d6e89f33ecc4cf44798d6616dc356864108f112c64c080a71309123e06f84df091e0c541fe8df10962122c270c227127d12c664682251efd127e2fc8b76892706341958a6c891f037c1fe90050917009c43a447f94663b2451a423189be0d7c1188543045a187223cc67d15d209e61aa827887fb009c42f4391a0a21e1a1b9c2250e1d0c0e29e84b084f3148c28c42318a36146411680951e7507a607a8c151fbd076e112893e837f034c11f80b3048506ee4208357105505b61b0809681a7150c2a080968193006c2cc84b0818b3eec24580c481430d5c287408d979a0ccc611403387ca37ca013c28301420a040648027011a00cc069849f0ed605b46c2408d811a02862d181be811b06fc01381db08f200cc06980a104f2361400c808d037640cc11881c103d108c629d84b083b7076c064c0c90141076e0df828101a611e401380330ed636140ed891b2066422c1188a6883b7009c0198acf0a760bdc0ed4231949228f41888c2107fa3b744108a5714b6298471e89f8804f0a0401385a30461009e141802685db019c1ce4027804e06fe1408230819b0d8c22e84571972051c7a1839a804f034c0508027019a0234064908a819b028401385a5011a09e40dd80cd1a05034e06780a080c7025c07f82d71e5d009e141802680732d845d0814a804f0a3c01381bf06060a040dd80c90eba168c0df828f019e11e417680d306e600e403143038b4602320edc32107ca11140ed42ed851e009c181847905da00cc0f4c5a303d10c0e23c81bf051e00cc33980c9088629c41f28a831be50bb606781bf850606fa13ac1e5055906fe14781bf004f0a04013426d905a02543c3420b9d560ae20f4c321087a0f940ed41cf9ee60bec28f41bf8b460282069c281050a14240e840c5974a40ba052c2251051028601988a6811b246c019c28101be08c4019906b011a073c7f7408d837e0a0406f8231006614ec3ae808d03da41f45d3408d837e06ec14080df00661ba43ae8231051e14ec835824507220e4c6c282fd09fe07cc15c408b85ee3dfa039c1e9048900ce0df828101be1d7411881bb0af20234039908d0b4a0a3c1418285006603246c2862f105e022c176805f014a08dc34a850904be042408f861f187a34f46bb8cc31846320c73b819b0046028402d80c51ef90296147808d0af214240524033837e06ec147828500e60a0406f875d041609b413a825f006620bc0698365062608dc1ce426d837e06ec147828110d9082e0df828101be08c42d281bb0eba01ac6819049019b08947bf82f706ca0c0a052c1bf050206ec105805f1ff501ce0df828100e606ec14780c9050a09d40e84073814a06fc0dd828f050a023414080df0eba08c42bc80cd04da36141fc8ed9092603b4210811f00e509b60df8281051e029413d828503be06fc0dd808d0af217aa066c283011a11fc066826c88ff11e41408283155111e6140849e814b0a3c0df8281037609140528ffa884b123c7794275811a09d21fcc36b0a82146213ac5790a1102360df875d06e609d40df828101be0dcc1fc83010eba08c414782831fa60a144ce8ddf0a32148c2a0847f019213841398ed908f2023424987de811b10942bd86ad0d66193c2db808c89c306ec4d68c5a88ff06fc14080df04620dcc0dd828f050a377c28c85410a461d747e9828307f20c042bc886d01a609cc76c85a500c610942bd86ad0d66193c2db8cb9011b15540468a46837f0a0423f80df1be20dcc13a828308fe06fc06f83730462218c067835f0c3a377c11685430a3112c628d80551e023dfa22fc0bb041106c622f81b0895f0f1c834447f850620fc23f449f8b4a08c223fc283122605ec48644418d6a19d4765443593e2298a20ac30102050a46060815282eb05d414843f9985e3bdc28c4309973a38441a78e2c853f02540ef42919db20832136c89b086a2282118c28f004d07c617d851883b716ec1848e4682a73ce413f411393c21ada06dcb7b073901ce284825e804f0a0c0a985a701b601cc14c8027003e0b6c0f84073804e032414881530b4e009c067807301b637c46c2828505b6076c26f86e7088218ec18082fb0a3241a443383bb02260fea0edc0db050a074406d850880e7009c14880c9004e054c03985a701b637c46c2828503a2142426f855d05f21e1c43284b11acd074612f819d8bce21bc7cf40db8506009c06480db033a054c2d38027019e11046fe41c5902238ca0cec0270192009c282850301b6033c16d84410e7a371a06dc283004e0324013815301b60a142d3819d1b0a11fc03d8f9f20361864290801f04610676013815301b6) (ReplayFast.packedGroup 6 0x37b406680d083d707ac0f29008819b3dfc01f8c6b1e82033236ac1ed03ce2fcc06846b787ca419426446b188862fb2098c13107a60f544a3413182622482357c28711cd1a8624a83e50c6a0ebc6fa454d8776153233ec6e520ca3a62339ce67128900ce18f80328ca707841204651877e126a066c06b019a41040a5457b807215ea326c1ff09bd18ce2148fec868f32241a384568c5f0d1c7f186e5072d18b637284d88c43129462587928c3f1de436446198a021ea426d81dd09fa0be47ac4601862a360a2fec529162517e61b784af0035179e5928e5b06020d5432845cf88d240ec28745b18616148206dc0db07c915ee0ee8cc50a0a0ab480684fb08363e5c07a4567804e035229fc0f102ce109a288c28908863c9a0b8cf3702e2202201cc50503ba13ec29f828709fa0f14013807901a22c9c01085e70f2208e47cf803900fe023a27ac6db0f8912161b28fa887e30fc461843f587ea0a7221bc07908160e721fac62d0ae50d4e1ec834188d63f9a19ec25117790cce1f2831f0a1239ea18fca83067a2c12115c4391989076e21c8dec833f146c28f83c11045055e112801a8227077421880ef1b920a1c21089e3090a275c584408d86260d941cb408b8116037c01b811302ae0234643819f09822c9472d805706ce076c7bf419f990e362c7bf89df029b0894681408d804e037c6f880d502ae00dc089806b0116128406f837b01f606240a5822b07920f841f185a50c3212d42c085670d66050431f814d033e0474288808c833f300466d819f066600941a9422b964a396c01f836703b5055e01b811300d6009c0458157086e12ec3174157806e044c04580df099e01ac25d81568227044c2fc8c8701be37c45a1826c82af0e6c1cf8365063d044e06f8579006e022c30f84cf0b9e009c15e81131d0a12ec31781d3172a17f4832822a8227022c2fc842901be15e430f84cf0b9e009c15e811301be15e4045861f099e009c15e83c907c6054c1a085231f3e055a1a0c5b10af61acc2db855312f5055e013851b068218841044113804e18bc0e98b9507ea0e4c08981570a310fd630083968457009c1cb82b906ca0fd465984f50456070a2e7c027057a133c5f686330852009c15e8509097618bc0e985cf0ee518ce01382bd099e142425d862f03a61dcc6cf83068c5f41941cf45fd804e2e542fe82128c43068c0e1461f806e032c2fcc0270bf112be25785188117009c045461d86ca3dfa2fecb950386075c108408b8bfa00dc30f8d7901be15e42d4808b099e15e401b80df0bfa187c6bc82bd0a1218840d681b50c3a2f544bb461d844e1872310cd0300be179a30fc5fd01be00dc2c086b30b6e23c447388f91af20f642a98523045118763f58f7e8c3331ec82481f503f207dc2f545fd8af216a401b80cb01be00dc2bc84cf0e7e17e42fe808b8a76309404545fd8a12023408f8bed03f608045f9408d80d603ec1bd808d024217aa2fcc5810d5a3b0c475451183fa14422f5cb8d093e300a2f2c1a3041116ee1b083bb072d16c62b589548b1f3e5c72287b51cb508a617b85e90a3505b629e851b0a3208a40b6456786ce3e542b3853d20d1159e1b3813508b515760698ff883b706d40ed4037804e00da2a2ce1d09ce357a164c22705d61fac4ef403781be00dc164885f10ea3334175905d11050b2601b80df059221d2175c22720921fac0288b428593222c42f82270fd6151416e82c905d60b1a2a2c54110bd150e26285e48a83148c30a44cb86ce40d223fcf950d76148c01e4479804e00dc00f8880806f00dc0138876806f009c01b888501ba1e6a226c46f08990c9629d81dd174d0a5e00b8324839310a40e4400b852e002a1d9c2631da90e460138efa86e3096c1d9401b9c2a006a15bc095056d0d7e2b784ca8017095c00542eb80a62d0a07fd03502720dc200fc6e9003d03266ef8456803f007c23c82eb0192137c57282308193137c23c854101920e44175801f004e15e41af82870a864224032831b05f211fc222843d16820ac407f82d503b2372223fc31b05f20c042c086ad0c9e0f9469882b11fd637cc4bd83d508fd150606482eb084b009c29c40c9803e37c426f823109be0d7c1c882eb0192137c1808027084903266f880c887232d94175c5a5003e0e44175858f050e15042a1c01500a24222175c4df08f2009c1c8855d0b1e150c2d8830106be422402c85450afa1ab432785670c820bac23f45b189be0d7c6ef845d028e42222c7c0270a86239a2aec01f08f2009c26f80d5031203bc21890510932108a2a1c287003d0e4600f83911be2150611884de8723009c06a85a508f2137c00f81890722032c01383010b021ab432786b30b6e1904143897b08fe148671082791cbd0e4607784311e1e0e42258c6bf01a111e600f802706e70a1c43a4231862e360a0dfcf7f0676109a0b8c17108b1007e247801f046206fc013855d12a908c6247801f004e137c180823106e6109623c858086e708c42a1426d804e239a118c4df037e009c1b9842512f608c42d281db20661cac2be86b30b6e377c28c85231c42255a118c42506e6137c374823106be09b2212c1bf091e009c2bf88e486e7123c6f880270a4210942d283730519109624785a509be0d7c3748df10a4220b404a8ddf056d06fe247801f096237c426f858f037e076c7d141bf8962))) (q (q (ReplayFast.packedGroup 6 0x39ba04cc4471e7500c66a88d5500620a6c6a78083013240ac0f384f11a92102420d841704c630bc61b8d53017202bc05b8d4d1d9e00d40168d4317d2331c27785c90c62065c487824d08f60924285858d0a9e34fa04cc0310536353c0418d57075202a46a9821d1a92126417c847109c6106c61b802d02ba0d145b180991a8602cc05e8be9198e417c02484a3013e351c12d86b6813f01fc040807b1686360c16c409980fe020403d809917d202c45a18d83198e0b641738d4681330a6c6a78d570aa2093c6a9815d005a0ea404c80491e660dc43018d470a6e142c15f809f1a7d0d1614d8d4f0752026405c80af1a862fa412780491e62152210ec0a91aa60a6c6a783a901320d3c5b180b9015e02dc6a18be9198e15441c184ef09460f7a054c29b1a9e0ea4018809900fe18447f88d491a9a0d3c027837d16c6048c05c80af1ed2331c6a18be9186e13bc127802d02a23cc2018c29b1a9e02642dc8d4b017202bc05b8031074a0d246a18be9198e35246aa80490a9217242e580a91aae093c7b3890f029e05446a98c8f186e045482c40a98172350c018829b1a9e0e9405b8cc7015e2fa402485490b9202a46a386310c1e0d141bf8d53043a3534179835b0a16167a10ec0b91a8602dc66380af17d201240548d4705f6127c69f821d09cd0dfe05b8cc702aa121210ec0230c1e012414d8d4f0106092410e869f121e142c6478d5308aa0de21a2c29b1a9e020c1bd837f1a9a0bec2748345063a34fc28584d7043a343a2a4c4ef06f60dfc6a682fb1e5513be34584e783fe343a242c29b1a9e0e9401884851a9a02bc5f48049016e331c05c8d4303fe343c27385c91f49139e04c80a90ba6351c1248d3f093f145c15f4485815e2fa402480b7198e02e46a1829b1a9e0e94018809906fe0bcc0ff8d0f00461a2c2e486a90c6202a4124835b1a8e34fc28582be853702d405d8be916c60a6c05d80bf1aa2417c03f80fb01ea106c222ce6f080a159a1dec0fb1eda417a14dcb770b7e172c05d8b63016a17cc5f4426396c6353c2dc834f093235220f4c5df20bd062e263806b18520f242e7418986023ea20c3c2991c09060e09b86da830306f400f415782ae08fa0a2c14504c6163a0a2cbf305363a5a093c027111104663798119083a0514029806b024e0ebc18a906f1f520b145978140824f046420e814500a62fcc59984db0302137c18a82051efe088c093418197e6097408c841d028a04dc7c9412782821a8c03f8093165e009c1018e5b0dd6035425d8126823304640a2c1451be20ebc0a68f7e828b0c542424119828a046c0c3806b02320e6c59283151c4a0ebc681818117e635b41de83c103d213ba08cc18b023206f42838dab09dd04660a28119022e060a08cc1190289060e0a281890e7e062c0c3806b088a060c30080da888b05140c4873f09dd0f360de90888307037c0a281890e7e062c0c080fb00d60dec1d78d0317e6097434981ed20661af47138183171e127c60241839706127c0c1418b862a1b5a0c1cbfb09ce2fa20a2c14503060064260803e8307051426081bd00d60e6c0a28e2503060ef41e0818b1f3e2fcc25f812503d3080c0f682588307062c0c183cd09721a141d78702828b1cfc63b86f90dea168c0a2837903d2032422284ef164a01ac26b8bf304f6080c0f690330a92402c12c414580d6006418a803f028a036a37ac5a90a0e3d1437a46f99cb602fc37546f58e7e141c27746eb87da396a373cf391e9d1b6e5db86848dab0d5481a44818ae2119c24046bd804e276a2d9c38f0b6634cc79646b781462d6a358ca730116262a29ecdf10a791a861d383ad1cd919f62358c388c6f009c0304359803a026c1ac438185e20e041acc3591b3201722e6c80702fa271224ac447092916b6219858a89c315fc11384df09c23234802457b885633ec18b87e50d95078e28081e28ab30a1c06f45118dfa1eaa236c40d190508ae15d822a87d72b9482943af83723dfa1a3c24b08d90ce620d80f685832e1415bcb8b08962cf2155c707175e16b20f5c51f056e346a0f4c06b20de3ffc7bf41e789e234d20eac2c1028105c642382cb102503361108242819331dc7db408f8432020c7cf4039819a00cc2bc84431aa200e45c4808f0d620c942c086ad0cf6032406a844318de14441f2831d1be60be42e640c99712064466d855910963c0c6e28301035a09546a085350411023e0198579088603346a880390512034406a8287088631bc28880c9063a0be40ea40399bfa0a540e9820503fe30046ce86bd1a3d00ce01c85a3088600cc28880d48073033401c808f198a0a2431b80d1050e0354064c0c918dd023e01c80cd0512035420380d11e4e0a1c064808f03a63b047cf814b00fe0502064c17101923ba4156408f87ca19f201cc0cd0886023c01c857b0a0a13f427d8ced06723f82047c0cd011e3e7c040807f050e079a047c0cd088607a4832808f0b060844107827d0476036c769408f8512070c1048833011e0a1c7af41e984320a1c04a809303cf0b7c04741d5892a37ec74c83af07d607a2066c1dd0d621abc2d181eb03ba1ac40ea8ded019a1ada0eac0d503ba03340f981ed03ce03441f281d51efe0aac1a382450bf2051c0e382b88557077435880cd03e607b40f386a10daa337483282ab1fbd1b563708244819b077435881d50daa) (ReplayFast.packedGroup 6 0x932050c1e9100a026e050809a8153168c04dc0a91016203c04d81b910060f640dd88070a0a08543ff8fcf043a15bc40282091c063b4403085231dc613b417b8110842b026c0dd88070a0a202c0dc880307b202a440786e3049220147c182148377202c0dc880307b2026c054880f09c606ec2158249100a08b62838ded0af506ee407880b0372200c1ec83410ffd06e62d3809b901a026c40281b9013606ec40240a9849e201404d880d0ffa08b43fd831110160c841ea80a907ca2542054c0a9049f08b40f4c7fb1016093c0f487e2849f40cc3f1422d849a1ff40dc8805045a202c4078e8b1d26148c293846700c23e54400424d901a026c40281b983721f5a104c8030ff6026c406858d07a6202c1248fcf04120b8c13240a98152201210ec5a7101609343fd880307a61ffc10e867d0a46149c2888060849b14043ff8f8509b21ff418085a71006168c405875f101d092612688010b4e200c2338fe7100e133c215824905de3312126c42b099e03441248e870ff1092621586e3190e2d0c3fc420986be1ffa054c09b0b4e2032050c09b0b46203204dc80b013615e406f808b0ff6028440787e301521fe2050c80d014224ec40340a1901a028440087f90fae1f8c143818301bd02862d2880307ae203405082090ff218543f140a18a4614ec03084c7014108b62d38802841316943d780610d1a14e43eb867b1b8a06b47818301098e1c2c18587fa81532034054854105b907a6403820903d208762d1880e84130dec406893b030220120f4c0a907aa0dec59888070a0a40cc402830b08d201842d383e51c9634cc3fc81e79bbe40d20ddc01f037a1f8a0dcc1190fc5065e0dd8858831729cc6e3417f9f7e03420b7c527031505a6013896682bf009c4ad415d8c3e31e20acc119030104be4bd80e791f2039c0978061029f06f4270412f8a161562095d03503720dbc7bf40e793a2039c4d780c7133e3a3c356864f0dd9039e4e880e71392031c4cf830d0b021ab433d864f181e3c1427c8b711319039e07389d1094215e409585a9018e267c667898d13b23bbc356864f20b613e418088f9025e221a073c0c7133e27446678581131a1ab4327812b029e0c0427c8e7901cd053e09580c7133e27442c086b50cea1ab43278ccf131a0c3439284f8825f0ffc0358eb7137904ae063899f13a21604356868d0cf6333c4c68061098e371478181ad0602221c38588f881cf11fc4f340c7910e039c4c680c71392032c40584410b01031e2d280c713ce259c06f88f912f61504117411b8a46146a073c0e713a2031c04540e781ce221a074c3e31de1039e08c88f8818f0a1c4bd40b3828e0342054c2cb0fee026e14387f880bb009c4cb404185863c3201dc44706f100d60af869c803b00746a84031a0663c2200ec0351a9e00c400e873716c60d3c6a4840501ad00d625d8034803b354400e8d4900ba04ba00ec03508ca007405485b8803b00745f4814900a200d401882f900762d8c39b84c31f3e3c2406582151b3d00ee00e8be90292331c0a38c8f029e00d4250803b1a9e02ac0bf85fb1aaa35442028db302b9007601a805900823524054801d191e014c02e85b905f235442028d8506364194218840a80bb119401a401d803a01645a7401d815201046a480350286323c00e8c3702c601742dc841b1aa1007600e805d897a354200ec0b31a9e2d8c00e809b0b92335c02e8d4d06f616e417d8d5118ea01e2059cfa7025502a601887371aa10106020809b013a2d8c7608cc6808300d40188d51015230dc39b80250602128401d803116c60d3c6a784bd198e010477540a99aa200941808035094200ec018810d1eda354c39b8b63069e353c25e8cc702aa05fc020c5f70b960174737837b076e0fa201ac0311aa21cdc6a880351a9200c40598e6f1d4a353a01acd51015200d421e85831aa900d60738d4b0062354439b8b63006a0d341f28d4e806b354420480e71a9602a45b1811b1a9e35542c18f7b186e00d43338cc6806b2d8c01d839517d20e3c6a683ab05e6026c01a837b00820cd45bb81510b7a0ca42ee86310d2203a41ad80c70aea133429983ce80832d8c04d801d0076010208dc0e7069a352a073c0a905f20c6c39f80a905f236147bf80d51aa20564647803b0062184439b810d0236354c5b18c37198e028c07381a502bb170c051803b1e3a343a0acc0a91b3e014c17c831b01ae051c10a900a81af009c06b40a99aa210146a480a9025f353c059c0310e6e02ca054cd510062412c2028ea51cdd00ee6a8803b198e02a46a780fb01b312f406440a981f603646a4812f010a354405482f91b0a4192054c0a9079216e2097cd51025e00ec66380fb097e4182097c0d91a920f2407d803109563e7c2dc82091b6610146a840d9815202ce1a78b62807700ec5b180a981f600c47cf409f804e036201dc03b02ee35441de8d5320be028c07d809f17d202a414090651a92007401d8e6f083601e479b8d4d0702323a054c03b02ee354482f80fb0672111204fc03b02ee35441de905f014600ac07d809f01520ce42dc8e6f072a3f62054c169191e05bc6a3809100a2354c0aa8295050e0a241408d8301e2035422c8405015234fc12980b3149a112c6a682fd1cdd02ce0258f5b009604bc0ac8f1708e902a65b5822c813f417c07d81e901ea0a0420d80d5080a)) (q (ReplayFast.packedGroup 6 0x9c4291837d12f906fe296800680c700b40b282891b163dfc0ba816b050e00047c986a502ca05d4000802d00de3c4408982811b160a240df80b31efe3e7c0b582871f263a5c1f285a900c60cdc00341bf850e0a246c58f7f062205ae14381f503c208ec13d827d02960a5c0b586a3055905d61438165000207040378f1105120a040168d8b1efe101c08983e5037e074c05984c9000e0a9415182a1082e0cdc0ba41bf850e0a24844416585020342089c11300de085a089c281051201bc089802d01a23d546c5841b082e06fc284411382ca044c10181fd05460a241438001047e3f947fb41658e6601bc016828905023e2c7bf80d105fe10741b18340822701bc78883e502260a2414380010a12077427f8fe50e6601bc01682811eaa03446c5814b1a720d041e0848d1db208f40ff82b8822701bc78883e50e66100a037c113051201bc0288f7f06260be439981d304620a0483282ef0469044e144806f00a23dfc17c873303a60c4c11882810852107c06882ef090601941f48e9880df00b41438281000201bc21489e303923c2c06882b1022612c2037c405051205947bf82f908460a94000828700de1ccc0fc823504423e7a11ac3e51d3107e6202828902ca3dfc17c8423054a01bc1f2873304fa3e7c74c416582ca0a24202806f1fb90596144828700020f32037c73f1e4d00b614482870502000401684291e22072426084b9083e1a1c21082f901a20a941988d83007e42246f581f9061d00b601683eb1b0500b61448017163200b41438001032201bc0a48235012203c40b28f930ca60ab211ac19520c20886040831080df0a2400b8b1903220a1c000806e805b0a24143800107d63dfc58c802d032201be84481c10dc100b6016801700de0c4c118840505dd01be143800f08ba0a2400b8b1903220524150800105fe101c67d85ed03ea09047f28328805b0a2400b8b1903f60a8415182a51bbe0bf421384b704410006013828906e2000402b8ddf1efe3c4417e836b005a08d47608b6900de0ae211ac02d0512000401380571efe0bf439980d106de0d040a582390a3608d415485f1084d08d601680010512015c7bf82fd06de0d04013873301a2052c11c851b00ca377c67d8f11046a03c406985a8846b00b4000828900ae3dfc17e836f0682009c39980d102960dc46ef8f1106d601941f381d3046a0a8c15c423583a60886156806f83fa001a016c027051200046ef80571efe0bf439980d119f60dbc1a0836b1e220dc4433806f0a36088411a82a5084e00b411b8d65029500b60168244846b08d4122806507ce0ae211ac237029614fc830406f80ae145c11f82431e7200b6370806500c616a2000c02705120dc414385190a3e01541108f7f005a08c420282f91fd60bbc20f842301a20f1c078800100ca09d436885190a3e000411a806e84eb11f441a406f878e166414383e51f7a003c03780c2805b0a2428f805516320a2428f80551efe0bfc19b833b1e221464291802706e20a1c7aa8cfb082e106c1f290670b361b5c284802d10ce1324151820d04e625f42c086b30b6e15544bd402d846a08e4284827509920c2438082a3005a056c1be831f0666392c6b98c1f1cda36ec350824b065d0df62c086b30b6e03743ca80c684eb07ec13a437186b6147c02a8f7f1f7e03441898fa886b7015c30e43458a362bdc28f4341850e410c6408140867340647bf43298b4216a218dcd971b860b9c66a43119f260902187c0570cc637ba179c0811edd049609286e50e0d0a9e29286ce853f0a9c10c8019053d0b8e01381d485bb137c0fe84d883d30f640f442d98a36159412886e68587371403042bf804e266a15ec64515f90a6e3f585931922146a019c5791bda0acc283803284cb009c15e426399f608c42bd42158b4e0852129c5690a55075609789e482d705ac0ea41eb8a0e31846f889c709b613640f582fb1efd093e50e82cb160109362668db0830316dc32385b081bb06044e2824d00c2272412788f101ba094a126c8f10302271412988f11392093c4c383d5061609341318e9f035a412410e426391e209cc63d8972849b093c4c3830b13920f540c089c500b209344e585a920d616041aa86ad0c820e1a126c24f130e0c2c26785a3049a273412783e51392261c1ea88f112be15c416587f30a46185428c82db18c6382a12dce0916921504030424f849a093c4e1825b0116272a12dc5a3139a2724478872d10fe25cc08c89c302de0b240304253a066270a127c181138a40cc478418189c606044e6824f13962d4c3558e9104a6257c5a48523043a23c430a80de849f06044e689c9049e0c3c4af8253850e0872127c181139a2724129824f1385094e4e388f0849f131429486c30d8a1b1c33d86770b6e1f141d883490aa509361438972830327244b988f10302270c1298987049e23c417581ad18e219ac3598eef0499094e26283d506162cac72b86810cf6148c29286490d3201842ad822704e6147463d835500b20e1a0c0c253130e0604126425391e21cb4164824f8b4615644e5424d8b46272a0c0c8f106f606020c3c5a3030d03764c3824d0a4e27342d184c7130e272c06e8efc849b131c72b42498f8a19e4748830e843b009c4b942158b4610d2104ccf919de0d2c5aa41e98a4e19f20ddc0d30c2906e6599801e8153009c050c0a10152) (ReplayFast.packedGroup 6 0x4c403b8135012e00244bf40978b46011c0278049009a0d9c7ca839b17e209a41dd854d044a025c06a801b0eee17ba004c0050b4604c4023804f009205143b2814d001230720a6c00506c6011c4ef81c080ef012c024804d0d2a2f5c1b386cd17ca25fc3b280098a4e1da2002c5a302620874002814b0ed21d5c34a804b009205e41eb836d16d22f82002c04f043a00240988049026a01345f8864b181200140078be6800b0874173817702620024002819f032d0026193814d03b100160278049009a2fc422b8bfd17ea06ac100825d165208cc027804917ce011c0268bf1044a00147bf90850bf100162048009000a01dc023804f00923dfc25782f909c6304419a86391d7e1a445e98419182d067e0cf85ef029b04c4023845706de053400d419f808e04c409a819f1efe05ac1128c251e7214f42b2419f826a006418185f88303052c22c81671011055e01387188263168c0984147844e0b1c16981ba826301ac09881570302051c10e804f0092084c32182208303012c02787b70f4a1e040fa85e1018a190c39c878a828f051c098815700ca01ac0c0828301b90606023804b009a060481a822717ee146c64a82c7033e086c64284a3192d060602781f90eea1a243bd41578096013c3d887d30f461da422884670cca1b2461f82870ea904c60a3806b046208d4098877f0fa60f4c0ab82cb0eaa05ce143876882af08d4032804b009e013465a8c95195208e411b826702ae1a141df81731c7d055e0c08f8102ad04c6035813100d608ec1eb87568477012c6518585197d08d65fb845c8263060c3428461050e0a0c3a2804f009a04c43bd87470ae20b2c36f41318bc204c432187710ea508c6027804d0f621edc10e81830f5a149c28982870d061d3c3638b48844316ac3ab42138eb6188c025804f08a21db20fcc04b009e01242d581310c863c7c3d041f58096013c02487d30f4a1e742d586091ec1079e0f3804f009216ac09886430c4617120f3c04b0f461d54224879683b304f409b81808393013c02687ad0f621edc28986830d8e382410e82870e9d065e09e81818ed205e63b281310ed904f6027877f0f021dec3448775026e1d5a098c04f0092013433485aa81d7009c3a0409d899e15e401b8023026204f40cb8c6f060203ac0bc83d30b021ab435a86410cea0e142568355013a033c06585cc82f3133c2bc80df027a008c01b808b032e31bc69981e7043904f609880df004e1604359818111f104c601b8023011604f4480891f0ad615f435a867501961f9c098862a827b00dc011808b01be133c2bc819718de34cc0f380370af2008c04584cf032e037c6378d331bbe14642918a350a8628dc04ec0df0af241ac2d44023804605ec02e402382f6008a02dc96d11d2060c4c24023811605e4166830b07a61604075813d0d5a1acc35a84090cf6190431f8675060a13541c2838d06a23acc1d6809d0046016c1e5833483171b547444179804e260209ec0270116037c01b80dd027a05e44b689830306261436a825282f3358c2be86ab1d22037c667899312de256463c89a3199a037c2bc8bcb03aa0f5c66785ff133609cc5ea81ad02f225ba09ec8eb199e23a2085c5531b121292052c35b072d021e0e1821280ab015402b808701123342018c0c108523c440cb8fed062e00c46f883af014a3dfa018c429000200c408584c30c0a1082085c0310002018c21481971fda3c440e480df062e03045d88fd9137604f42ef810b03ea07646b7818a83eb40cc7534031832e000403184291fda3c440e483170182121c25a813d0062037c0fa81d91ade229a0fac0df00a213945ae8d6f14e60fea0ecc35d0e12408465b8261048106c617c831c832f0004060802702c9030606280cb00c6000406780c1080e06c40cb81d902b21ac473f41d985b609946e3419784ca065a0d8c0c1080e032c0318001202e103c5a1419785b6062a093c127168503fe03580db1649030621480c1018b33ec065800108561b2c17c80cf0b4e35e419c8b431cb206ac6818e7f1f9a098a060c0630b5102ce06080da80c7018c0d880cb0b4a03146bc800101fe065c01380b3037f0ce40a6ce590965018e0d880cb0b4a03146bc800101fe065c0138547067239640a68062836303fc2454197804e3f5207fc0c5044e169407f82eb0fd606940bac73f1efd03fe0628175065a16941f285a3199a15fc28480010196099407f903505f63aac7694175818a40140ba842d1d8d05d60629005034a05d45b78fba82eb031411381cf080d049e17d9034818b168c016c00101be000409380cb005a031419681c1034a06c2016c127019616940008265005a31dc0648175063e091c6f48197080e374c0b086e11d820bc46518bff1d9a2e1c15c8359082e37d20cbc4051be505d6035839b164a0c4c1bc402d824e00b40ba85a518d60f9420e8e97058a05020bac1270b4a00b41f2903f0a6a0304035841f080a036a016c127019616940008175063e091c013826519b200b40be89ca82eb032c000806b07362c9420287dc82d73dac1224165911200dc4404113802a0ce2037c02713a5018e1128344805b3eec0cb8de8800301bc36b800100de33ea000c06f042e00b40b282890502362c7bf817502d6018c0408f9f0226076410882a1012a02440378f11080e0a1c00083ed007e06fc0a0814b0472)))) (q (q (q (ReplayFast.packedGroup 6 0x12b433688ef1d22096c4b84059804e01640ab895c80b3009c477802712e2009c4de80410b46011c1658571029e26140b785a7044e03741eb8615206a148c1aa8b490aae1b0c1398641048201641c4416f804e053c4c289bd0082168c0238061098e149c72b414f8516053c01389bd0082168c023816f00c20d6c81a4179808e0b2c2da89a4809b149c03040418082053c0268159009a01040bc85810d5a1a3433d814f004e01840cb89b7035a131c781879b06021c2c4c24197858626da0bcc04102f2009c026818b12ba08bc291861512e1062e013815682f3009c02388ef004e053c032897082af0a1c4b8414f804e21f20a3c295006e009c440407182de01c2081c1030a62149458a41339616207c58641038bfa2c42004c467001102ce02a857f016503ae03b80dc81cf3d6459940a5838e31ba011c0a50046009c2ac8874814b15e401180a50046009c43a8023004e053c42f40a5804e0dcc0b24023804603ac06f81030b4a15e439f80a502f2136c37480e681a7034c28b82ec81cf142426f83150b26166c11440a5804603ac06f81470b4a040c0998027034a070c073815707f20c547db80a482af008c08181a501d6169409980270386053639f8f5881cf1cfc0a5806702ae0fb47bf83150149008e07581030266037c0138023034a039c6ef85190a4623e42c086b30b6e388447440e781d6037c0bc85a5004e040c01183e509b2053428181fd0572160461786b30d6a408c2db867501ba039c03b810a82ef0e645a1402381d6169401181030266009c00f88f2828f040c07580df02ee051c07580df020604dc2d2817907ca062c26c814d03fa0b14105851e83170b140e7417981d616940118103026605e20a3c10301d61694011813301be009c0a388f282ef0b1414d414780a6007c26f829b062a17a2099c0df00cb014463d827d00ca40d402b814680cb014463d827d00a604ca028c05100ca051c099c1330375040e13681590b4a03ac011802712e903ae1438027020603ac013896f0206009c0bb81ad0b021acc2db897511ce25ec20a852e82ef1604356867b12ea06cc2694103804e25b401385a50316037408185810d6a19d435985b7004e25ec1eb85e30ece2ba4085846102ee148c16a82d70a36346c0d1823900363c2a0c5c027003e062a0c0c02712d9040e08181590301040e0138181050e040c4bd418b92ea25bc667896c8303169421241038b021acc2db896f12ea333c2978301030206b4081896c83031604356867b058505e601388f282e739c4740844b1985058627e8db509b1055e049855c829b193426c4145889e04d42a28e38827b31dc62f40fd976a31b407e8cf682730214044849c826b009c4d54131857212ec12a40eb81d6239a095c2fd1fd5001600286c0818b00142eb409784de153203bc3d90fdd013e1ae9036809b009c477404b8b4e0372024c5a3008f009c4e04041804e26fa004c9310bce19bc3144005800a1ebc02080270e1a055c00486ab1d22197c0268027008e037437d80c103061c8c0c58726808f013411380050af200c42d287230e8a15a406282cb050e1c5a01fc3610b761462004c009007e197c0238049004e025a024c04d0996055a023c0270e350026024803f009e012c32f800908a60dec023804d000a007c23c879f03061d82023c0270cbe0134023872f012e04ac38c40498c820124004404d809a001431b87b30bb5013602687bb00ee1c540138119110901de002804d0f76007c0de8714809b00143d98131000a037c0268731026a01dc30d84770f8104d6002817301bd0136027804d027104c609a81310e620104356868d0c820014026813d0b821c542d287ad0bc21c1408c877a827b013c02687c90273133428a413582621cc4002804d0f7617043de4131804e1cbc00280df050e04c428189788263001406f8047009e013409882a30dd2140c7ac84fd05fa3642098c04d0a0635fa075c11910e9012602780490715025e025804f012d031608d85948167089c16482d8812f1c84229872680ef0014027804d0da63b92020c581000900fe013870c800b001401386fa8013009c390400581d6169c013870d02ae001409880090b46010403b8651007d01de2d1804100960124026807f012604cc5eb822706f20bec07f403f8262001400485a30082012c024804d007e2f5c5f1841d044e087c3668ec517ca2f7414382e10c0a2f642138bd10b2210343ce403f802204c40028009007e168c020838f01660b1474b40418232013c024804d1f520e6c5f88695060240d4111821f00823d2c6048c1d1d5230642c887cd0f822db42ed40098012013c0248131009a2fc4162869480130014098804b00923aac00482271c92390c653834306ea024c14385f500ee2f745ed834917c101de2d180c48013002400281310d4e04cc04b80770b4639241a185f50189025e024804d056a2fba03bc04718f6089c30a86a7078201da004c0090262013c0248bfd0b0a306a004c0050262002404b80930b460efc09c83430bea0a1c0a580c5800a072409e81e703e9025e023837518f6089c353807782663b62004c04b009201340b08c7717ae089c1ba40058262001409b80770b46002203bc027008e04dc34a814b009601340248bd70446087c06a8b3f06d23af2004c0c50301001600280cf0e31001601380050b46) (ReplayFast.packedGroup 6 0xd5432c8287009a15dc2088323006e0c6417f8158806f006c0ea80310b4a03741ec8051005a018c23184a50cde19ec1fb8b5f06aa18dc006802303123c0a018c0510c6e006c0ea8059006e03741eb803100820d5c02a802d1a56018a02ac0590c6e0104671803c8063006c018832d004500c602a8063006e0374018800d00b20754032803d019a3282032c03700a20294011405580b2014431b835506ae0574020403180de01640ea80510c6e00c401e803701ba338c020805502c23a7202ac0510c6e075401b80dd0d1a1a6414e40378b4a006a018c01b03aa014431b802d0b4a018c1fa80dc8037075402a801b006e00c4006805500a218dc038802280370164028801b02c900c60ea903300aa022c01b80b301a618dc266852900b200c4031844d00820194363879308c2115c1aa83d50a1d019633f8572806318dc069852900b2046c0208065013a0374018803c8237034c08d816186aa057673580228237304c230868500450276266856d049a0fcc32e868e80cb008c0328637023201641eb8661007a0304031867d04f234aa032cd2d00b20194045c11900450196032803d08ce3a4c006406587b207a4031800109020132028c02300ca1b5402840658116019401b408b8d86089c08d8b4902c10146045815d008219ec32f8051006e2de403180c1007a114c3be812901ba0b2404e40518afe003466680511f56034a0b2c0371c421a5c7488b4900aa0586143804c82bb060c097415996661d641d7406980d20a2c0ac406986c6401c189845700d23abc78341599b1e3dfa0abc46d1cc5053e013808c828f33542c48cf482673f5419f4131804e0152097c027004504861908dd4820700640bf40a5826e0292073c6850081037e165835e80df40cc069400d801a01ba069c00d0d7903360068ff4811b003447d408b801a1d0a031c00d13610166006898e80ab00344be404d801a25a201ec00d134100de00689e880470034444401b801a27a402681d4801b006c013800d1102217c01188748053040c099401f8182239a00dc01b006e009c00f81590d5d007e006801b006e009c14389748037006c013800d1102006c0138875003e008e143808c803f0ff400dc02300360164013815911f9006e013805902b223ac02c80230036010400f805500520c043e7871d007e0d6c834401f804e05640208ee50d5a23a4327840080370164013812f0036118436e86ef00c2007c291802700b205647ca85190f4e23d200fc059007a006e013801b00c20564013850b0d5e037a00dc01b036e1aec00f4059801a009c4ba8023001a0a1c02c4055804e04bc2ce8060801b003403182870b021acc2db86ad0c82009c02a830b0a4225ea031c5810d5a19ec01380550f36018202ac0d300a90036267800c80ab060404580550b021ab433d8027058606b4346806101ce131c78183010e160dca02ac02700aa0dcc045405581160a1c2bc82e301ce01ac04582890b021acc2db86ad0cf60dec267857900aa008c03185a5064a2b9479384430a12048408f80fb0bd50156073806b0af201542d48131035a2fcc06682730aaa156c29183c91f2a0bdc75a86170fea052a098c06b09aa0c041ad839c823b115c020410b88b20102074c0270d5d039e01388e701a7133c143800c818f33f4734409d976e089c81a82c71d560a1c4128b2d18f9014602890488137375c6e8844b1939012e08e80d4806f00dc013800d009606f442f408d837a00da02dc437076e34ea025c0cb001a037c6f8805b006e009c2bc826500960f9404684d90b0207fc35986b5057216dc33a81a5051a05dc0ea80dd01d63aac2d490230215023626b8c61062e37c47bf404b801a037c6f8804b062e3dfc006803709ae3182025c00d1e22037c26c804b0af2099401b81ff0261016e0068f8501be016c28183190eb200fc073808d06ca0bdc3f58c6b01a641a202dc3191f0a18cc06580e905ba3e7c098804b8ac618ea01bc0df00960104006801f09be0c040dc80370232009c01488ea8097003400f803702323a141b38c8d0356158201bc48f001b009c01b800d009600dc06f800d01363b943558e9100b62d242918c250c2a0a3204dc00d011600dc011809b02f6283a04dc0230ad626441f789a280b705ec4ac404b91ca15ac04588e907de23aa01bc00d006e032c006808b018e23a4063800d0096027477286ab0cae022c01b80df0182255c04d89830826016a063c00d0096027477286ad0d6616dc320830b01be1484063404b8096003204ec00d0116160435686b30c8216dc06f89910b62031a025c5a5013900360138961029e051c02581570182032c4a2894b0ce600320abc14f028e15e4013804b019603dc132844313521744050414f8b4a016601388f3004e2204013896100960304305802701be016401382cb13a901662be86ab1d2225d44d4818313aa01042378ee08097009c2bc802301be26640b288f312ea060c025804112621ab2025cee5144d01260d0899c808f05841f28db5035d010601380470092055c0208059136e14043f640479372012c0ae80468097053c4d28041137a0d4c025415d8b460102024c157029e2694020818b12ba10ec21c80dd132a057402441578082012c0a7818b12ba028402085a302f1053e0208049008201644db8473008202842d380dd02fa26f41ec818b12ba)) (q (ReplayFast.packedGroup 6 0x32946278bdf1785003e2b381590146009c0078d790065003e03280fd1ea631640528199043202bc00780b70b2e017c6ef811c815f3d4c62c86f70db2042c7cf805f87f6017c01d818c80cb02940cc821901fa05640518c5900c90266384812c80cb039c07e901700223c9c0a1840701323b0403240a581463eda03fc11b02fd019e00981f11efd014616d80a4807f00fc2cb869b0226081c14582db00a201646ea405585320d240ae8e6480a3386471483491c19012e01e800f004e010c06a4015801e00f4013804b02fd003e01e802701fa015402880cb002a000401e80bb001e028c01380330032020c088807f01ea02e424e870901ce019c80981051e92113c6b88932814b0514536818d02ae1d22033c11b18c1014600a8019168600f4007802700fe0144057814b00ab010c068403f8226407201ec011007e00f4007807f00aa07040584055807e03f401e8edb001e01fc07a80fd00aa029201ec019007e00f4155800120ae06dc80e403f807e015600c80151b0500fe0418019007a0cfc08d803f063a07242cb403f80fe003c08d803f000202c401380a301a2019c0078083003200f419f80550186080c74c40b182de1c4202ac11b010602d201fc083003200f419f901d0b2e035c051803e807b02cc00a808300fe020400c80fd02fe028c14481a90356069467684fd09f60a145a1802109b605dc000854b0162108402a803d07ca03ac0e140b180fe039202fcf9b1ce900ee231846f026d003e07e80bf016e0064041816b000204442cb81c7024a046c18e80b104a2028c0c4839b18b20a2405b80bd01061c24007805f0bc9003e00c851b0b2600ec007810a82d702fc05b80bd0106006400a8113203a165c19f80b303ae08344ef8390807f06ec089803f016b0fb405a8b1d031205ac1c881a9038906ee089803f203a006405183ed163a02ec15581d7033208340dd82928227046c0db8112807f00fc0e4c0a307c900fe1da83e1203a00fc7d48424838f02cc2d741c587da2c7422f41c39c8e0b6c7148059a0fe0c344c5400d80b200320e0cdb90019061e0c3800c806700cc00641bb8fda00320dcc1eb001906d60f1800c836708ac00641ad8c3200320d1c4ed001906864e3800c833f37b40064199998a00320cbc4330019062e217800c8313161400641838a0200320c0c589001905fe2c5800c82f7161c0064179887200320bbc2f919d6000482a416f857600320b3c027014603720b2c30d09e9058641c81351fce20ea0aec029061a04fa0acc0a30321053e2c1800c828f00346f985831bed050606a80011f9603d209ec3d9153103b60498083012a0ee4076413b801a08242c48147039a0d2c6694097800213ac04b4137804e2732098c0010dca101a02dc2b30019010602d8040825f118423380e6825715b42b78134811b023424a804c8237141c0064113a0ae1372083c3d90c41040e2308467084e30bc08e40fd8b460032076ce51023901a66b083e4800701a4658834f0005026e6ed8df90692379a02dc05b0135034e7578c890571013601b804c819f009c4ec40cd801a14047ae87a8818303046b48846818311bc06040c78286064202dc2c10696016a060c467106d02ce282800c814b157c0e240a38b4e003204ec32b08de03f2006c00d029d025e03c811c801b0034098409181ea1f1a046cd4501170244773406f80f201141cb406580ca0186160834d00b7378c64f844b1bb9016615a85a701f62e3402c8de5069600b46ec83e506f60e542f54059856a16b40ed85a7008a37dc1a78dd908e21b9404486191b3d011602d83e4805b01645c6402b89f60f1427e401f9b820d2c6e1401b96fe006c1a7834d0126370424c8dc28037177c6224003997e39ec2258e6c800300040978003019e007a001c06f0003006c215800100061b2c67d81b10b4610ac64384070002000c3658027003600ac21085df01a20214048807f012603047bf827f1f3e12641c881d70a0a0832015c42b190e169c203800100061b2c00d83c31e12403c282802b01823dfc1c881d7035613ec1d980210a960c9c1c9803d0296059c02a402b8006009c06840038b4e08ac03085a30196009c2158001011600b410b8f890e7e3104076810702123c9c2c58199036a06ac8468243047e06a47f9863d1db209841d085930276013404680452056025c001802b197a32ac6458cc109460852001c003018e1914739402b8056112c6858e831c6236546ba8cad0146095c2864097856e2eea046c42b1d31022e1f2801b08560aec67d81b10846042474c406181960ff200dc01b08e610ac116401b88e610ac0008d290a0241e42d384db051e044c72c4001804e022c2158001011a0acc66285a30d7e03446bc828700360a646ff8061054e23d200dc42b0002360c00d8b26811b169c045c001011901c60948dbd006d01be006814e80cb01946f4400d804e0032034cbcf0faa2d12032cdf50896328a031c70906ba0fb202cc34d1bed0156223849a80a3111c0a0404188b60102026c45d008100f61b38040806f04dc02040318dee04f2016c0170205008e2cd8096803704ac17a400d8046006c01885a5005a01a401e80510c6e0464196800d07e2018a016c023008200b401e83f30062014431b811918620032016c01b0062169406e805103aa00b403183f708c60f642528b5f0ce2) (ReplayFast.packedGroup 6 0x28c63582f300c615347a1801f18aa1644048402981fa00a201bc13707ca04f40a3402980520024051800f004e27544b58037014205e40cb89a304ee26ca01bc4c5026e009c0be8037136600044d189e7061a0f6426886130c5500de07d84090656038c6248c2b18ee0862014c009004e03f44ee4011801e00040cb809e8013059c07e80a3004e00d4014873f07b2002442f887510e6222c1648571110a0b2c24840098166028c0b3802907b2051c63580350e7e009c00880b301fa028c0b3802907b2051c0318027001225fc4e78dca8013003c01a814700760bcc39f80fd004e0b247a5803700e200f40d98197132600244d9403d801e009c06a9065000201bc0d1403b80d62b14064841c8053028c0b3803501fa009c443816912f6279c2b882cb00520f240978f908053009c47c888700d600a40074035804e0f9403b814680530e7c72d82fb20210046473853900220a440b680bb010d008e007817907ca18d40a34013802604da00fc01f16fd004e15e85291605003e00780fd0026051c0518c6b007a3d0c0cc8fe3004e008c6f08dfb00522c6c1958adc805311ac4d74023801e004c0a38199007a3f8c0518aff00522b2a007c0fd0026051c0518c6b007a3d0c03f8199001e009c01a8023026a336c6fd803b08d6037201dc041161d008e0098147033200f47f18023005200ea011c013028e028c0cc800f0a5237fc0118783107900ee07e8027136500d601a80a30026051c1f2873f00760a24793403b804e00ec0098147033200f47f18de10656264a01dc0fd0026051c0518c6b007a3d0c0cc8135007601746168ab8807700f40cc81350146004c0a383e50e7e03f46358f431e4e012c1f680ed007637ea01ec0a3004e037401e800103320afc02a803d006a028c03f81990026051c0078cdb02fa010402f884880830c345a682e91d7100f600080a301fa010409b806500b200f45604065806a028c07e8041026e01fc0098147001e336c0be885100bf3f1407785d50845016602080270146004c07e805f00b204dc3e286810cf619d434c83dd0951017e07e804100fe009c00081990026051c23080590bb21f1429186810caa37542d9811d014e146409f405980020c344d140418332004c02a80a3004e010406e405581460004013899f01ba00f603f8199006a028c0098147001e009c66d817d00aa00f46ea8423061a03bc426405580023a9c21180ef01a90106310846108ce2f2408e403d876e30bc034403581fa028c009814700c6003c66d82e51b8d00a61958de08027009c05180dd01fa009c1ec89e707b2004c01482cb02d100c612783d916360b2c51540298146009c0cc8019002601fc0cc80fd0062371c16d835d092e00d46179023005237fa01ac0fd0332004c1ae8497006a315a018c03101fa0004051803d00260f240cc8dc706ba00d424b8c57185e12641cb8fe91ba900f61ec813702ca017201ac1a904d500ce04587628063003c0cc80310dca004c1e480fd1bc239f46fe820503fe07cc68f8259003a066c1288f9f01f600cc24b883c806703f404983c706ba03e46fd8dc7189e10340e5403180260f24007819901fa375466d83491bc2086464483c506ba37ec2618eff094604da009c035006206640098033008601fc07e8dd5069237840988219185e0f1404480930b8e05746ff4035833e0664009803303e60074017803103fe081403f82950792003c07e86e519b602ac01a83a51b3a347c12c824b068e0a647a38607018a30040aa8393095e37ea01ac0ab005e0a546cb8d1904960d1c7a3860717f60e4c6ee83a3018a05440848c488067015473e86e51bc100c600980a30332009c0198089202a00f2009c001004e03540518001033201fc1e48027051203bc2118f5105fa367c1cb80ea801f01fc07e817f001e02540188013014600d402c8041011a004c143817f0026003c05180fd012a00d402c8041028e0ddc1dd83b500be0e5463b8ba1178a058c62881ed034d017e07480128083064c041805501fe051c1bb83b5076e036c036804080b303f40bf800f012a004c0518035006201fc1f283210e9501566ea834f171100d60f980f300bd004e0078095033203f401a830100260a642a685bb00ca051a009c0350602003c051819301fa0d74018807f033201541da83e51f52004c1da85188027057400980591c69015601a800f01fa00c403f8199028e01945be8c2f06c20152032c0a3004e03aa01ac00f014631dc07d80fd06ba00c404a807f033237546e3901d03be007412b806500fa043c5c48035028e023673e8d9f1bc100d6018807f0642003c1d08377072a37ec01a8c0080fb1024018817f189e072c0cd8d1f1b66108a032c0fd001e0d746e38095033201fc018901d03be007412b802f014631dc07d81930742024c04186e501f237846278bdf0926056c0058a110c4e031404682cf07b63bd42a68146807f378c6f385911b8500c600780a318ee032c0c9401981ba0f644ec400f814a003c0cc8147022e00f2007c17f0332003c00080a31f6e06446bc8147003200c40f9803d97120d3c1a68dd509323782018c6f701fa017c0798031007a00fa02fc2ad050e2e8201fc19100fe03cc0188b8900fa0d3c0904019801e028c7db86f701fa066400084090032077c302805e8033006419f803e80bf03f404c81910286))) (q (q (ReplayFast.packedGroup 6 0x6600080090016003407b8003002603f405181250792018c63583e51e86321c155838f0abe04740b98e33018204a40b88dbd02c1000e00980a300160004001800d01923b0409240058026000426d8f83036a001200bc1ef0009004e0c4800480230804002400f83f60012001c0b30006002e0bd8004800700140b78027014606446bc800b0292003c0df800f0ace028c0c880c701fa31dc0008c59001640cc0138d790012321c00181271cfd003e05181910ace031c0a480fd18ee000462c8d790dee002c2a58d07001e0be4001400f800a13ec4ef80728007007c34d82fd1d82000c085400d82de0012005c0050146002c0b780c88017009c73b80a311f20f64478400980b60012003c0050b2e0604003400581fa028c0028009001600340058009000a07740598da9041e27bc00782ad050e13ec27e802b1db60b7c6918bbd0042021417e89de801f001400481dd01660044154800e80230014013808501e206b401c400f800a003c1568f2501e90036059800c80170024007811f0016001401390150ace000401c400b800a003c0c186e909b207940668197003640543004009801e00240008027032e0352004c005001e0024005814f0019002e01680098016051c00484cf000a009c144801100720064029801700ae40547a88060801700242678005004e0f9439f80388013003c0058013087e00241ec814707ca046c7c24009801e10fc009801d0016008c0128b1b006e05f4195862f0632335475d8008804b0074012832b019d009600e801308d6003c21f800b000a00941f28147050e210a012c025001d008e007843f00260074005885510ba008c195846b004b18bc18c8de30bde1cdc0694013801600a400580130236061a00ec00b003a009c4d3401d804e26cc09a800f025600740be802500520a6456b85310ea2338452a8191030a039a014c005050e06e2012c00f07b214a40a380d905e61534670401d826a20e41ec8529028e0bcc2a6811b1c09002e00586f1000a009c01c400b800a009c00587c30071002e0058005004e0a2400880190072005c03d8085202a1e3c7a880f5032a027200cc005004e042c02980388023001401381390071002e00280270f7200e2002c00f029e001400780110836062c005801918d60c1a00cc005001e00440cb85de8023003c002810d01ee0012005c005001e045401381408013003c15c80c90275001601780090236028c00283e51e8a0532002c009014600442048005001601e401780cd09ee14640de84248017002408d8005005e004420481af01990016004802f0022046c051800f004a03ec01481f703ca048c00c800b05e6051c019801d00620e9c0024019881218b2005c0250052010c0078009005e048c0f281f701f606f4008811b0146007401a814700620e9c019800580320cac6e58c490c4a002c00240198146009c00c4033805e00a40f280a30012046c07e802706ba125c5d98018806300442048009023603f40518031009e3802018c009005e00a40f280110812046c07e80a3007600cc5d980311b9500ee004811b1c0100d607e802718d639442a685190a7100a6004811b006a0c1c004802f037a046c0518028804b002401781bd0236028c0128035060e00a61798028806b002401781bd0022102408d829f0432218410840258022102400780a3087e002408d80fd011e3e7c0e980bb04a21c242f78f71028e00dc012803e805f002408d86e918c2097c0ce800902361ba4630825f005b047c0074029831e01d200dc7cf0002011a008c0090236136400784050022002408d84d90dd206dc05180471e8a05d2008c009002204d401781bd004e23d2008c0110052002408d80fd0146003c0138001032e044c01b8f45003600bc01a803b04d607841578593012a1bdc1798133005a0c6a01dc0fd04220cf4430833f176500d607e81d31f3e07948058251176500be004811b0002044c007819703a1006e004811b037a13ca008c0090146003c0138029032e00bc00888f900360372017c009023603f42948e05030e09440d0804902a612aa014c0090146009c4d388ed10f6006e08c80348013003c0138009005200bc0cb801b007604d44d789a9061a09240af403b814600a400d8009001e00bc0cb812b004e0374235803b06a60cac76f8fb1061a196c51286c918f100ee01d8b0d14420f6406f403b804e0c3400c86b8803700a400d80a300ba0024007802f032e009c4c982bf06a6267a017c0270142028c01380dd007600a4017801b001205f408184a70cde193c01e810714120404510403d941a0404512403b805e00a400485710596059c0be8103091100be051801b087e003a00dc01b001e05e4054401b801e05e400080090146009c00d8c77043200bc8328ec1057100be0078179003f028c064401b801e006c82580010012003c0bc801b011e051c00f8de5004b003c1a484051bb1007e0a380010012003c0bc801b011e074c014858d03e608140ff801d015a007c0128001001e05e404781d3005e2fe468b80e10e6e094404d402f880a003a012c00f080a373a00fc02f0692312466a8bfb1b2e34640a88383004a092c59083d10d51006e013800f02f20004014858d0012419464c801f028e0ae41a78c93043234d45c58b8f06ba164400d401f8002003c0048fe3004e05e483280290b1a) (ReplayFast.packedGroup 3 0x33fc27e80510016004c00680031f3e005480a800f0022074c12280270146019c068400380020024005800d01ee000c0098019000a006c00e855f003e001c05186350046318c0104023803e001c0008027001203f4051800b009e12541fd881101a2318c026401f8002002400580f7014601e400f8635004213ac203402181fa028c0058001023a030473a401f8006004c005855e803b006c00480010016003407b8003002603f40518c87003a007c23880970c1a0d742af82d1018205c471b401f81461cfc0058c870032004c2d78f7e803b028c005806f0b2d006e00c80010026028c02285af01460f9439f800b1e4d)) (q (ReplayFast.packedGroup 1 0x3400180011d42001a000c00d0006074c000800b026210dc00281b1080d001e001800d002e0004004800b01ee004c07e80a30d363e7c04080830bde) (ReplayFast.packedGroup 0 0x6802701aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28857 : (runProg 6 (evenMask 217) (s28857,get4 s28857 0) p28857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h66 h74 h84 h89 h96 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u73 := (R u89 (R u74 (R u65 Z421 65) 74) 89)
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s28857 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4791 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1013 84),(R Z5461 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R Z6997 u28 28) u44 44),(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R (R Z2160 u10 10) u44 44) u58 58)⟩,⟨Z3491,(R (R Z7766 u28 28) u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4946 u14 14) u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5732,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨Z2431,(R Z7287 u44 44),Z2431,Z2431⟩,⟨Z3782,(R (R Z7849 u44 44) u52 52),Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z5211 u22 22),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1712,Z5846,Z1712,Z1712⟩,⟨Z2694,(R Z7477 u52 52),Z2694,Z2694⟩,(R Z4086 u14 14)⟩,⟨⟨Z785,(R Z5363 u26 26),Z785,Z785⟩,⟨Z1931,(R Z6840 u28 28),Z1931,Z1931⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7652,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4551⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4824 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,Z5494,Z1053,Z1053⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7031 u44 44),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3574,Z7782,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4973 u14 14) u29 29),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u89 Z1368 89),Z5756,(R u89 Z1368 89),(R u89 Z1368 89)⟩,⟨Z2454,(R Z7356 u28 28),Z2454,Z2454⟩,Z3831⟩,⟨⟨(R u74 Z588 74),(R (R Z5265 u22 22) u120 120),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R Z1764 u66 66) u100 100),Z5871,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R Z2771 u113 113) u125 125),Z7531,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,(R Z4275 u26 26)⟩,⟨⟨(R u65 Z840 65),(R Z5380 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z6856,Z1977,Z1977⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7701 u44 44),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩,Z4635⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4881,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5544 u29 29),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2292 u100 100),Z7242,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3661,Z7800,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5026 u14 14) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u89 Z1485 89),(R Z5787 u120 120),(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨(R u128 Z2500 128),(R Z7392 u44 44),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3881⟩,⟨⟨(R Z651 u73 73),(R (R Z5289 u22 22) u120 120),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R Z1814 u100 100),Z6773,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2865,Z7572,Z2865,Z2865⟩,(R Z4307 u26 26)⟩,⟨⟨Z908,(R Z5396 u26 26),Z908,Z908⟩,⟨(R u71 Z2019 71),Z6873,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,(R Z7733 u28 28),Z3353,Z3353⟩,Z4691⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4922 u14 14) u22 22),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u71 Z1163 71),(R Z5570 u29 29),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2401,Z7267,Z2401,Z2401⟩,⟨Z3737,(R Z7827 u44 44),Z3737,Z3737⟩⟩,⟨⟨Z499,(R Z5053 u14 14),Z499,Z499⟩,⟨(R Z1604 u96 96),Z5817,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7452 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,(R Z3986 u26 26)⟩,⟨⟨(R u71 Z733 71),(R Z5321 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1900,Z6803,Z1900,Z1900⟩,⟨(R u57 Z2945 57),Z7607,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4399 u29 29)⟩,⟨⟨(R u84 Z997 84),(R Z5413 u26 26),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2058,Z6927,Z2058,Z2058⟩,⟨Z3427,(R (R Z7750 u28 28) u44 44),Z3427,Z3427⟩,(R (R Z4748 u14 14) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4795 u26 26),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1017 84),Z5468,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2189,Z7003,Z2189,Z2189⟩,⟨Z3501,Z7770,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4950 u14 14) u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u89 Z1276 89) 121),(R Z5740 u120 120),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2438,Z7301,Z2438,Z2438⟩,Z3789⟩,⟨⟨(R u74 Z574 74),(R Z5216 u22 22),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u36 Z1723 36),Z5852,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7481 u52 52),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R (R Z4189 u22 22) u26 26)⟩,⟨⟨Z797,(R Z5368 u26 26),Z797,Z797⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6844 u28 28) u44 44),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3117,Z7667,Z3117,Z3117⟩,Z4584⟩⟩,⟨⟨⟨Z88,(R Z4856 u120 120),Z88,Z88⟩,⟨Z1064,Z5499,Z1064,Z1064⟩,⟨Z2269,Z7182,Z2269,Z2269⟩,⟨Z3610,(R Z7787 u44 44),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z342 7),(R Z5002 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u89 Z1379 89),Z5770,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7365,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3854⟩,⟨⟨Z599,(R Z5273 u22 22),Z599,Z599⟩,⟨(R u36 Z1771 36),Z6725,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2830,Z7541,Z2830,Z2830⟩,(R Z4284 u26 26)⟩,⟨⟨(R u89 (R u65 Z851 65) 89),(R Z5384 u26 26),(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R u7 Z1987 7),Z6860,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u128 (R (R Z3315 u96 96) u120 120) 128),(R Z7708 u44 44),(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩,Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4889,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5549 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2306,(R Z7250 u28 28),Z2306,Z2306⟩,⟨Z3677,Z7809,Z3677,Z3677⟩⟩,⟨⟨(R u74 Z478 74),(R Z5038 u14 14),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1553,Z5796,Z1553,Z1553⟩,⟨(R u57 Z2515 57),Z7417,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3885⟩,⟨⟨(R u74 Z689 74),(R Z5298 u22 22),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u36 Z1819 36),Z6785,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2874 u120 120),(R Z7589 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4330⟩,⟨⟨Z935,(R (R Z5400 u26 26) u120 120),Z935,Z935⟩,⟨Z2030,Z6877,Z2030,Z2030⟩,⟨Z3372,(R Z7738 u28 28),Z3372,Z3372⟩,(R Z4711 u120 120)⟩⟩,⟨⟨⟨Z289,(R (R Z4929 u14 14) u22 22),Z289,Z289⟩,⟨(R u71 Z1171 71),(R Z5575 u29 29),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2405,Z7273,Z2405,Z2405⟩,⟨Z3756,(R Z7833 u44 44),Z3756,Z3756⟩⟩,⟨⟨Z518,(R (R Z5197 u22 22) u26 26),Z518,Z518⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5824,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2633,Z7461,Z2633,Z2633⟩,Z4010⟩,⟨⟨(R u71 Z742 71),(R Z5325 u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1908,Z6812,Z1908,Z1908⟩,⟨(R u57 Z3021 57),(R Z7614 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4411 u29 29) u120 120)⟩,⟨⟨(R u84 Z1001 84),(R Z5417 u26 26),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6961 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3437,(R Z7754 u28 28),Z3437,Z3437⟩,(R Z4774 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4799 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1021 84),Z5474,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2210 u44 44),Z7016,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3519,(R Z7774 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z330 71),(R Z4957 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u89 (R u74 Z1322 74) 89),Z5745,(R u89 (R u74 Z1322 74) 89),(R u89 (R u74 Z1322 74) 89)⟩,⟨Z2444,Z7326,Z2444,Z2444⟩,Z3806⟩,⟨⟨Z578,(R (R Z5228 u22 22) u29 29),Z578,Z578⟩,⟨Z1729,(R Z5857 u120 120),Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),Z7495,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4210 u22 22)⟩,⟨⟨(R Z807 u96 96),(R Z5372 u26 26),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1954,Z6848,Z1954,Z1954⟩,⟨Z3231,(R Z7676 u52 52),Z3231,Z3231⟩,Z4602⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,Z5505,Z1074,Z1074⟩,⟨Z2275,(R Z7198 u44 44),Z2275,Z2275⟩,⟨Z3620,(R Z7791 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z362 71),(R Z5014 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1428 84),Z5777,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u128 Z2486 128),(R Z7375 u52 52),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3861⟩,⟨⟨(R Z625 u29 29),(R Z5277 u22 22),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1779,Z6757,Z1779,Z1779⟩,⟨Z2836,Z7549,Z2836,Z2836⟩,(R Z4295 u26 26)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5388 u26 26),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u7 Z1996 7),Z6864,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3325,Z7718,Z3325,Z3325⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4893,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5553 u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7254 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3710,(R Z7815 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u74 (R (R Z487 u66 66) u73 73) 74),(R (R Z5044 u14 14) u120 120),(R u74 (R (R Z487 u66 66) u73 73) 74),(R u74 (R (R Z487 u66 66) u73 73) 74)⟩,⟨Z1594,(R Z5804 u120 120),Z1594,Z1594⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7444 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3935⟩,⟨⟨(R u7 Z710 7),(R (R Z5311 u22 22) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z6789 u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2888,(R (R Z7593 u28 28) u44 44),Z2888,Z2888⟩,Z4350⟩,⟨⟨(R Z942 u20 20),(R (R Z5405 u26 26) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z2036 36),Z6901,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3380,(R Z7742 u28 28),Z3380,Z3380⟩,(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R (R Z4934 u14 14) u22 22) u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1177,(R (R Z5584 u29 29) u120 120),Z1177,Z1177⟩,⟨Z2415,Z7278,Z2415,Z2415⟩,⟨Z3760,(R (R Z7838 u44 44) u52 52),Z3760,Z3760⟩⟩,⟨⟨Z538,(R (R Z5201 u22 22) u26 26),Z538,Z538⟩,⟨(R u1 Z1666 1),Z5834,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z7468,Z2645,Z2645⟩,Z4028⟩,⟨⟨(R u71 Z749 71),(R (R Z5332 u26 26) u29 29),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1919,Z6823,Z1919,Z1919⟩,⟨(R u57 Z3031 57),(R Z7623 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4514⟩,⟨⟨(R u84 Z1005 84),(R Z5424 u29 29),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u57 Z2086 57),Z6976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,(R Z7758 u28 28),Z3446,Z3446⟩,(R Z4780 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4816 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u22 22),(R Z5478 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2222,Z7024,Z2222,Z2222⟩,⟨Z3545,(R Z7778 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z334,(R (R Z4968 u14 14) u29 29),Z334,Z334⟩,⟨Z1361,(R Z5751 u120 120),Z1361,Z1361⟩,⟨Z2450,Z7347,Z2450,Z2450⟩,Z3827⟩,⟨⟨(R u74 Z584 74),(R (R (R Z5232 u22 22) u29 29) u120 120),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1755,(R Z5866 u120 120),Z1755,Z1755⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z7524 u28 28),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,(R (R Z4259 u26 26) u29 29)⟩,⟨⟨Z811,(R Z5376 u26 26),Z811,Z811⟩,⟨(R Z1973 u118 118),(R Z6852 u44 44),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u128 Z3245 128),(R Z7691 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩,Z4614⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4873 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5538 u29 29),Z1108,Z1108⟩,⟨Z2284,Z7221,Z2284,Z2284⟩,⟨Z3647,(R Z7796 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z366 71),(R Z5020 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1435 84),Z5782,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u128 Z2490 128),Z7385,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3866⟩,⟨⟨Z641,(R (R Z5282 u22 22) u120 120),Z641,Z641⟩,⟨Z1803,Z6761,Z1803,Z1803⟩,⟨Z2850,Z7558,Z2850,Z2850⟩,(R (R Z4302 u26 26) u120 120)⟩,⟨⟨Z897,(R Z5392 u26 26),Z897,Z897⟩,⟨(R u71 Z2012 71),Z6869,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3337,(R Z7723 u44 44),Z3337,Z3337⟩,Z4676⟩⟩,⟨⟨⟨Z247,Z4899,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5558 u29 29),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7259,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3719,(R Z7823 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R u74 (R Z492 u66 66) 74),(R (R Z5048 u14 14) u120 120),(R u74 (R Z492 u66 66) 74),(R u74 (R Z492 u66 66) 74)⟩,⟨(R Z1600 u96 96),Z5813,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),(R Z7448 u28 28),(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,Z3959⟩,⟨⟨(R u7 Z719 7),(R Z5317 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1893,Z6799,Z1893,Z1893⟩,⟨(R (R Z2903 u52 52) u64 64),Z7597,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4380 u29 29)⟩,⟨⟨(R u84 Z948 84),(R (R Z5409 u26 26) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z2047 36),Z6923,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3386,(R (R Z7746 u28 28) u52 52),Z3386,Z3386⟩,(R (R Z4737 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4942 u14 14) u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5715,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2423,Z7282,Z2423,Z2423⟩,⟨Z3775,(R Z7845 u44 44),Z3775,Z3775⟩⟩,⟨⟨(R Z545 u73 73),(R (R (R Z5205 u22 22) u26 26) u120 120),(R Z545 u73 73),(R Z545 u73 73)⟩,⟨(R u65 Z1689 65),Z5838,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2660 u113 113) u123 123),(R Z7472 u52 52),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,(R (R Z4058 u14 14) u26 26)⟩,⟨⟨(R u32 Z775 32),(R (R Z5336 u26 26) u29 29),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1923,Z6834,Z1923,Z1923⟩,⟨Z3071,(R Z7630 u52 52),Z3071,Z3071⟩,Z4530⟩,⟨⟨(R u84 Z1009 84),(R Z5429 u29 29),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u57 Z2102 57),(R Z6993 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3471,(R Z7762 u28 28),Z3471,Z3471⟩,(R (R Z4785 u26 26) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4792 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1014 84),Z5462,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R Z6999 u28 28) u52 52),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3495,(R Z7767 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4947 u14 14) u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5736,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨Z2432,(R (R Z7288 u44 44) u52 52),Z2432,Z2432⟩,⟨Z3784,(R Z7850 u44 44),Z3784,Z3784⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5212 u22 22),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u36 Z1713 36),(R Z5847 u120 120),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u84 Z2696 84),Z7478,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4094 u14 14)⟩,⟨⟨Z788,(R Z5364 u26 26),Z788,Z788⟩,⟨Z1937,(R Z6841 u28 28),Z1937,Z1937⟩,⟨(R u128 Z3114 128),Z7654,(R u128 Z3114 128),(R u128 Z3114 128)⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4825 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,Z5495,Z1054,Z1054⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R Z7032 u44 44) u52 52),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3575,(R Z7783 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4975 u14 14) u29 29),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u89 Z1369 89),Z5757,(R u89 Z1369 89),(R u89 Z1369 89)⟩,⟨Z2463,(R Z7357 u28 28),Z2463,Z2463⟩,Z3833⟩,⟨⟨Z590,(R Z5268 u22 22),Z590,Z590⟩,⟨Z1765,(R Z5872 u120 120),Z1765,Z1765⟩,⟨Z2825,Z7533,Z2825,Z2825⟩,(R Z4279 u26 26)⟩,⟨⟨(R u65 Z843 65),(R Z5381 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),Z6857,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7705,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩,(R Z4639 u120 120)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4882,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5545 u29 29),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2293 u100 100),(R Z7244 u44 44),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3671,(R Z7801 u52 52),Z3671,Z3671⟩⟩,⟨⟨Z386,(R Z5035 u14 14),Z386,Z386⟩,⟨Z1487,Z5790,Z1487,Z1487⟩,⟨(R Z2502 u110 110),(R (R Z7393 u44 44) u52 52),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3882⟩,⟨⟨(R u74 Z679 74),(R Z5291 u22 22),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1815 u100 100),Z6774,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2866,(R Z7578 u28 28),Z2866,Z2866⟩,(R Z4308 u26 26)⟩,⟨⟨(R Z915 u66 66),(R Z5397 u26 26),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u71 Z2021 71),(R Z6874 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,(R Z7734 u28 28),Z3355,Z3355⟩,Z4692⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z4923 u14 14) u22 22) u29 29),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u71 Z1165 71),(R Z5571 u29 29),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2402,(R Z7268 u44 44),Z2402,Z2402⟩,⟨Z3738,(R (R Z7828 u44 44) u52 52),Z3738,Z3738⟩⟩,⟨⟨Z503,(R (R Z5055 u14 14) u120 120),Z503,Z503⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5820 u120 120),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2613,Z7455,Z2613,Z2613⟩,(R Z3988 u26 26)⟩,⟨⟨(R u71 Z736 71),(R Z5322 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1902,(R Z6808 u28 28),Z1902,Z1902⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z7608 u44 44),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R Z4403 u29 29)⟩,⟨⟨(R u84 Z998 84),(R Z5414 u26 26),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2071,Z6929,Z2071,Z2071⟩,⟨Z3428,(R Z7751 u28 28),Z3428,Z3428⟩,(R (R Z4768 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4796 u26 26) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1018 84),Z5469,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2204,(R Z7005 u44 44),Z2204,Z2204⟩,⟨Z3503,Z7771,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4951 u14 14) u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5741,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨Z2439,(R Z7303 u44 44),Z2439,Z2439⟩,Z3801⟩,⟨⟨(R u74 Z575 74),(R Z5218 u22 22),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u36 Z1724 36),Z5853,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2719,(R Z7483 u44 44),Z2719,Z2719⟩,(R (R Z4190 u22 22) u26 26)⟩,⟨⟨Z799,(R Z5369 u26 26),Z799,Z799⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6845 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3121 u122 122) u123 123),Z7673,(R (R Z3121 u122 122) u123 123),(R (R Z3121 u122 122) u123 123)⟩,Z4587⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4857,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R Z5500 u120 120),Z1067,Z1067⟩,⟨Z2271,(R Z7192 u28 28),Z2271,Z2271⟩,⟨Z3611,Z7788,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z343 7),(R Z5007 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u89 Z1381 89),Z5774,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7366 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3858⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5274 u22 22) u120 120),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u36 Z1773 36),Z6726,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2831,(R Z7542 u44 44),Z2831,Z2831⟩,(R Z4286 u26 26)⟩,⟨⟨(R u89 (R u65 Z854 65) 89),(R Z5385 u26 26),(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R u7 Z1990 7),(R Z6861 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,Z7712,Z3317,Z3317⟩,Z4658⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4890,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5550 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,(R Z7251 u28 28),Z2310,Z2310⟩,⟨Z3696,(R Z7810 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u74 Z479 74),(R (R Z5039 u14 14) u120 120),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u32 Z1560 32),(R Z5799 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 Z2516 57),Z7428,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3895⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5300 u22 22) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u36 Z1822 36),Z6786,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2875 u120 120),(R Z7590 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩,Z4334⟩,⟨⟨(R Z938 u20 20),(R Z5401 u26 26),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z2031 36),(R Z6878 u44 44),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3373,(R (R Z7739 u28 28) u52 52),Z3373,Z3373⟩,Z4716⟩⟩,⟨⟨⟨Z293,(R (R Z4931 u14 14) u22 22),Z293,Z293⟩,⟨(R u71 Z1172 71),(R Z5576 u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2407,(R Z7274 u44 44),Z2407,Z2407⟩,⟨Z3757,Z7834,Z3757,Z3757⟩⟩,⟨⟨Z519,(R (R Z5198 u22 22) u26 26),Z519,Z519⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5827,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R Z2634 u52 52),Z7463,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4014⟩,⟨⟨(R u71 Z745 71),(R Z5326 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1909,Z6813,Z1909,Z1909⟩,⟨(R u57 Z3022 57),(R Z7619 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4416 u29 29)⟩,⟨⟨(R u84 Z1002 84),(R Z5420 u29 29),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2080 u120 120),Z6965,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3441,(R (R Z7755 u28 28) u44 44),Z3441,Z3441⟩,(R Z4775 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1022 84),Z5475,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2212 u44 44),(R Z7018 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3521,Z7775,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z331 71),(R Z4961 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u74 Z1328 74),(R Z5747 u120 120),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2446,Z7337,Z2446,Z2446⟩,Z3823⟩,⟨⟨Z580,(R (R Z5229 u22 22) u29 29),Z580,Z580⟩,⟨Z1743,Z5859,Z1743,Z1743⟩,⟨(R (R Z2743 u54 54) u61 61),Z7506,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4218 u22 22)⟩,⟨⟨(R Z808 u96 96),(R Z5373 u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1957,Z6849,Z1957,Z1957⟩,⟨(R (R Z3232 u61 61) u64 64),Z7677,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4607⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4865 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1075,(R Z5532 u29 29),Z1075,Z1075⟩,⟨Z2278,Z7209,Z2278,Z2278⟩,⟨Z3642,(R (R Z7792 u44 44) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z363 71),(R Z5015 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1429 84),Z5778,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2487,Z7377,Z2487,Z2487⟩,Z3862⟩,⟨⟨Z628,(R Z5278 u22 22),Z628,Z628⟩,⟨Z1782,Z6758,Z1782,Z1782⟩,⟨Z2838,Z7552,Z2838,Z2838⟩,(R Z4297 u26 26)⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z5389 u26 26),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨(R u7 Z1997 7),(R Z6865 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,(R Z7719 u44 44),Z3326,Z3326⟩,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4894,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5555 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7255 u28 28) u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3712,(R Z7817 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u74 (R (R Z488 u66 66) u73 73) 74),(R Z5045 u14 14),(R u74 (R (R Z488 u66 66) u73 73) 74),(R u74 (R (R Z488 u66 66) u73 73) 74)⟩,⟨Z1595,Z5807,Z1595,Z1595⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7445 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3939⟩,⟨⟨(R u7 Z713 7),(R Z5312 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6790,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7594 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4355⟩,⟨⟨Z943,(R Z5406 u26 26),Z943,Z943⟩,⟨(R u36 Z2041 36),Z6911,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3382,(R Z7743 u28 28),Z3382,Z3382⟩,(R Z4727 u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4937 u14 14) u26 26),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R Z5586 u29 29),Z1182,Z1182⟩,⟨Z2417,(R Z7279 u44 44),Z2417,Z2417⟩,⟨Z3761,(R Z7839 u44 44),Z3761,Z3761⟩⟩,⟨⟨(R Z540 u73 73),(R (R Z5202 u22 22) u26 26),(R Z540 u73 73),(R Z540 u73 73)⟩,⟨(R u1 Z1672 1),(R Z5835 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z7469,Z2646,Z2646⟩,(R Z4038 u120 120)⟩,⟨⟨(R u71 Z751 71),(R (R Z5333 u26 26) u29 29),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1920,Z6831,Z1920,Z1920⟩,⟨(R u57 Z3032 57),(R Z7625 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4518⟩,⟨⟨(R u84 Z1006 84),(R Z5425 u29 29),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u57 Z2089 57),(R Z6982 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3447,(R (R Z7759 u28 28) u44 44),Z3447,Z3447⟩,(R (R Z4781 u22 22) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4817 u29 29),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R (R Z1047 u22 22) u29 29),Z5480,(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2224,(R Z7025 u52 52),Z2224,Z2224⟩,⟨Z3546,Z7779,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4969 u14 14) u29 29),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5752,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2451,(R Z7353 u28 28),Z2451,Z2451⟩,Z3828⟩,⟨⟨(R u74 Z585 74),(R (R Z5233 u22 22) u29 29),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5867 u120 120),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R Z7525 u28 28),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,(R Z4271 u26 26)⟩,⟨⟨(R u1 Z814 1),(R Z5377 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6853,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 Z3246 128),(R Z7692 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩,Z4618⟩⟩,⟨⟨⟨Z141,Z4875,Z141,Z141⟩,⟨Z1114,(R (R Z5539 u29 29) u120 120),Z1114,Z1114⟩,⟨Z2287,(R Z7223 u44 44),Z2287,Z2287⟩,⟨Z3649,Z7797,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z367 71),(R Z5023 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1440 84),(R Z5783 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u128 Z2497 128),(R Z7386 u52 52),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3868⟩,⟨⟨(R Z646 u73 73),(R Z5284 u22 22),(R Z646 u73 73),(R Z646 u73 73)⟩,⟨Z1805,(R Z6762 u52 52),Z1805,Z1805⟩,⟨Z2862,(R Z7561 u44 44),Z2862,Z2862⟩,(R (R Z4303 u26 26) u120 120)⟩,⟨⟨(R u84 Z901 84),(R Z5393 u26 26),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2013 71),(R Z6870 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3341,(R Z7725 u52 52),Z3341,Z3341⟩,Z4679⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4901 u120 120),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1149 7),(R Z5564 u29 29),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7261 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3722,Z7824,Z3722,Z3722⟩⟩,⟨⟨Z493,(R Z5050 u14 14),Z493,Z493⟩,⟨(R Z1601 u96 96),(R Z5814 u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R Z7449 u28 28) u44 44),(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,(R Z3963 u120 120)⟩,⟨⟨(R u7 Z722 7),(R Z5318 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,Z6800,Z1894,Z1894⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7599,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4391 u29 29)⟩,⟨⟨(R u84 Z950 84),(R Z5410 u26 26),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z2048 36),Z6924,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3388,(R Z7747 u28 28),Z3388,Z3388⟩,(R Z4745 u14 14)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4943 u14 14) u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),Z5716,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2426,(R Z7283 u44 44),Z2426,Z2426⟩,⟨Z3776,(R Z7846 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z546,(R (R Z5206 u22 22) u26 26),Z546,Z546⟩,⟨(R u65 Z1692 65),Z5842,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7474,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,(R (R Z4059 u14 14) u26 26)⟩,⟨⟨Z776,(R (R (R Z5337 u26 26) u29 29) u120 120),Z776,Z776⟩,⟨Z1924,(R Z6835 u44 44),Z1924,Z1924⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7637,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4539⟩,⟨⟨(R u84 Z1010 84),Z5454,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2136,(R Z6994 u28 28),Z2136,Z2136⟩,⟨Z3472,(R (R Z7763 u28 28) u44 44),Z3472,Z3472⟩,(R Z4788 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4793 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1015 84),Z5464,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u74 Z2177 74),(R Z7000 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3498,(R (R Z7768 u28 28) u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4948 u14 14) u26 26),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5738,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨Z2433,Z7295,Z2433,Z2433⟩,⟨Z3786,(R (R Z7851 u44 44) u52 52),Z3786,Z3786⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z5213 u22 22),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u36 Z1715 36),(R Z5850 u120 120),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u84 Z2701 84),(R Z7479 u44 44),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4107 u14 14)⟩,⟨⟨Z791,(R Z5365 u26 26),Z791,Z791⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6842 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u128 Z3115 128),(R Z7658 u52 52),(R u128 Z3115 128),(R u128 Z3115 128)⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4852,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R Z5496 u120 120),Z1056,Z1056⟩,⟨(R Z2240 u123 123),Z7173,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3608,Z7784,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4976 u14 14) u29 29) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u89 Z1370 89),(R Z5758 u120 120),(R u89 Z1370 89),(R u89 Z1370 89)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7358 u28 28) u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3835⟩,⟨⟨Z591,(R Z5271 u22 22),Z591,Z591⟩,⟨(R u36 Z1766 36),(R Z6721 u28 28),(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2826,(R Z7535 u44 44),Z2826,Z2826⟩,(R Z4282 u26 26)⟩,⟨⟨(R u89 (R u65 Z845 65) 89),(R Z5382 u26 26),(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R u7 Z1984 7),Z6858,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7706,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩,Z4647⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4886 u120 120),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5547 u29 29),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2294 u100 100),(R Z7248 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3672,(R Z7806 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z398 1),(R Z5036 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u89 Z1490 89),(R Z5793 u120 120),(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R u57 Z2509 57),Z7405,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3883⟩,⟨⟨Z680,(R Z5292 u22 22),Z680,Z680⟩,⟨(R Z1816 u100 100),(R Z6777 u52 52),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2872 u120 120),Z7582,(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R Z4311 u26 26)⟩,⟨⟨Z917,(R Z5398 u26 26),Z917,Z917⟩,⟨(R u71 Z2022 71),Z6875,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,(R Z7735 u28 28),Z3357,Z3357⟩,(R Z4698 u120 120)⟩⟩,⟨⟨⟨Z287,(R (R Z4927 u14 14) u22 22),Z287,Z287⟩,⟨(R u71 Z1167 71),(R Z5573 u29 29),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2403,(R Z7270 u52 52),Z2403,Z2403⟩,⟨Z3739,(R Z7829 u44 44),Z3739,Z3739⟩⟩,⟨⟨Z514,(R (R Z5193 u22 22) u26 26),Z514,Z514⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5821,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2629,(R Z7457 u44 44),Z2629,Z2629⟩,Z3990⟩,⟨⟨(R u71 Z739 71),(R Z5323 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1903,Z6810,Z1903,Z1903⟩,⟨(R u57 Z3019 57),Z7612,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4407 u29 29)⟩,⟨⟨(R u84 Z999 84),(R (R Z5415 u26 26) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6931,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3430,(R (R Z7752 u28 28) u52 52),Z3430,Z3430⟩,(R (R Z4770 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4797 u26 26),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1019 84),(R Z5470 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2207,(R Z7007 u52 52),Z2207,Z2207⟩,⟨Z3505,(R Z7772 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4952 u14 14) u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u89 (R Z1282 u73 73) 89),Z5742,(R u89 (R Z1282 u73 73) 89),(R u89 (R Z1282 u73 73) 89)⟩,⟨Z2440,Z7314,Z2440,Z2440⟩,Z3803⟩,⟨⟨(R u74 Z576 74),(R (R Z5225 u22 22) u29 29),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u36 Z1726 36),(R Z5854 u120 120),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2735,(R (R Z7484 u44 44) u52 52),Z2735,Z2735⟩,(R (R Z4191 u22 22) u26 26)⟩,⟨⟨(R Z805 u96 96),(R (R Z5370 u26 26) u120 120),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6846 u28 28) u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3211,(R Z7674 u44 44),Z3211,Z3211⟩,Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,Z5502,Z1070,Z1070⟩,⟨Z2272,Z7193,Z2272,Z2272⟩,⟨Z3613,(R Z7789 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5009 u14 14) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1392 u123 123),Z5775,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7367,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3859⟩,⟨⟨(R Z621 u14 14),(R Z5275 u22 22),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1776,(R Z6754 u28 28),Z1776,Z1776⟩,⟨Z2833,Z7547,Z2833,Z2833⟩,(R Z4288 u26 26)⟩,⟨⟨Z864,(R Z5386 u26 26),Z864,Z864⟩,⟨(R u7 Z1992 7),Z6862,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,Z7713,Z3319,Z3319⟩,Z4659⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4891 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5551 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7252 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3707,(R Z7812 u44 44),Z3707,Z3707⟩⟩,⟨⟨(R u74 Z482 74),(R Z5042 u14 14),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u32 Z1563 32),Z5800,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u57 Z2518 57),Z7437,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z3899 u14 14)⟩,⟨⟨Z705,(R Z5301 u22 22),Z705,Z705⟩,⟨(R u36 Z1825 36),Z6787,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2876 u120 120),(R Z7591 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4342⟩,⟨⟨(R Z940 u20 20),(R Z5402 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2032,(R (R Z6879 u44 44) u52 52),Z2032,Z2032⟩,⟨Z3375,(R Z7740 u28 28),Z3375,Z3375⟩,Z4719⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4932 u14 14) u22 22),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u71 Z1174 71),(R Z5580 u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2412,Z7275,Z2412,Z2412⟩,⟨Z3758,(R Z7835 u52 52),Z3758,Z3758⟩⟩,⟨⟨Z526,(R (R Z5199 u22 22) u26 26),Z526,Z526⟩,⟨Z1659,Z5828,Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R Z7464 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4018⟩,⟨⟨(R u71 Z746 71),(R (R Z5329 u26 26) u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1911,(R Z6814 u44 44),Z1911,Z1911⟩,⟨(R u57 Z3029 57),Z7620,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4419 u29 29)⟩,⟨⟨(R u84 Z1003 84),(R Z5421 u29 29),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6969 u52 52),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3443,(R Z7756 u28 28),Z3443,Z3443⟩,(R Z4776 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4810 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5476,Z1023,Z1023⟩,⟨(R Z2213 u44 44),Z7022,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3522,Z7776,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z332 71),(R Z4962 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,Z5749,Z1341,Z1341⟩,⟨Z2448,Z7338,Z2448,Z2448⟩,Z3824⟩,⟨⟨Z581,(R (R Z5230 u22 22) u29 29),Z581,Z581⟩,⟨Z1744,(R Z5861 u120 120),Z1744,Z1744⟩,⟨(R (R Z2744 u54 54) u61 61),Z7516,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4239 u22 22)⟩,⟨⟨(R Z809 u96 96),(R Z5374 u26 26),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1963,Z6850,Z1963,Z1963⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7682 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5533 u29 29),Z1103,Z1103⟩,⟨Z2280,(R Z7211 u44 44),Z2280,Z2280⟩,⟨Z3644,(R Z7793 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z364 71),(R Z5016 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1430,Z5779,Z1430,Z1430⟩,⟨(R u128 Z2488 128),Z7383,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3863⟩,⟨⟨Z629,(R Z5279 u22 22),Z629,Z629⟩,⟨Z1791,Z6759,Z1791,Z1791⟩,⟨Z2839,(R Z7555 u52 52),Z2839,Z2839⟩,(R Z4299 u26 26)⟩,⟨⟨(R u84 Z891 84),(R Z5390 u26 26),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2007 71),Z6866,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3333,Z7720,Z3333,Z3333⟩,Z4670⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4895 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5556 u29 29) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2336,(R Z7256 u28 28),Z2336,Z2336⟩,⟨Z3713,Z7818,Z3713,Z3713⟩⟩,⟨⟨(R u74 (R (R Z490 u66 66) u73 73) 74),(R Z5046 u14 14),(R u74 (R (R Z490 u66 66) u73 73) 74),(R u74 (R (R Z490 u66 66) u73 73) 74)⟩,⟨Z1597,Z5810,Z1597,Z1597⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7446 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3943⟩,⟨⟨(R u7 Z714 7),(R (R Z5313 u26 26) u29 29),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,(R Z6791 u52 52),Z1871,Z1871⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7595 u28 28) u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4359 u120 120)⟩,⟨⟨(R u84 Z945 84),(R Z5407 u26 26),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z2042 36),(R Z6913 u44 44),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3384,(R (R Z7744 u28 28) u44 44),Z3384,Z3384⟩,(R (R Z4734 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z4938 u14 14) u26 26) u29 29),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u32 Z1191 32),Z5712,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2418,Z7280,Z2418,Z2418⟩,⟨Z3762,(R Z7843 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R Z541 u73 73),(R (R Z5203 u22 22) u26 26),(R Z541 u73 73),(R Z541 u73 73)⟩,⟨(R u1 Z1674 1),(R Z5836 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2649,(R Z7470 u44 44),Z2649,Z2649⟩,Z4042⟩,⟨⟨Z754,(R (R Z5334 u26 26) u29 29),Z754,Z754⟩,⟨Z1921,Z6832,Z1921,Z1921⟩,⟨(R u57 Z3033 57),(R Z7627 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4523⟩,⟨⟨(R u84 Z1007 84),(R Z5426 u29 29),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2093 57),Z6986,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3469,(R Z7760 u28 28),Z3469,Z3469⟩,(R Z4783 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4820 u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u29 29),Z5489,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2233,Z7026,Z2233,Z2233⟩,⟨Z3547,(R Z7780 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4970 u14 14) u29 29),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5753,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2452,(R Z7354 u28 28),Z2452,Z2452⟩,Z3829⟩,⟨⟨(R u74 Z586 74),(R (R Z5234 u22 22) u29 29),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R (R Z1761 u66 66) u100 100),Z5868,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7526 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4272 u26 26)⟩,⟨⟨(R u1 Z817 1),(R Z5378 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6854 u52 52),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u128 Z3247 128),(R (R Z7693 u28 28) u44 44),(R u128 Z3247 128),(R u128 Z3247 128)⟩,Z4619⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4876,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z1123 u94 94),(R Z5540 u29 29),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2289 u100 100),(R Z7225 u52 52),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3651,Z7798,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z368 71),(R Z5024 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1443 u96 96),Z5785,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2498,(R Z7388 u44 44),Z2498,Z2498⟩,Z3875⟩,⟨⟨(R Z647 u73 73),(R Z5286 u22 22),(R Z647 u73 73),(R Z647 u73 73)⟩,⟨Z1808,(R Z6769 u28 28),Z1808,Z1808⟩,⟨Z2863,(R (R Z7562 u44 44) u52 52),Z2863,Z2863⟩,(R (R Z4304 u26 26) u120 120)⟩,⟨⟨(R u84 Z903 84),(R (R Z5394 u26 26) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2016 71),Z6871,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,(R Z7727 u44 44),Z3351,Z3351⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4902 u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5566 u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7265,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3733,(R Z7825 u52 52),Z3733,Z3733⟩⟩,⟨⟨Z496,(R (R Z5051 u14 14) u120 120),Z496,Z496⟩,⟨(R Z1602 u96 96),(R Z5815 u120 120),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7450 u28 28),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3967⟩,⟨⟨(R u7 Z723 7),(R Z5319 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1898,Z6801,Z1898,Z1898⟩,⟨(R u57 Z2939 57),(R Z7601 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4392 u29 29)⟩,⟨⟨(R u84 Z952 84),(R Z5411 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z2049 36),Z6925,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3422,(R Z7748 u28 28),Z3422,Z3422⟩,(R Z4746 u14 14)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4944 u14 14) u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),Z5719,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2428,Z7284,Z2428,Z2428⟩,⟨Z3778,Z7847,Z3778,Z3778⟩⟩,⟨⟨Z551,(R (R Z5207 u22 22) u26 26),Z551,Z551⟩,⟨(R u65 Z1698 65),Z5843,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2663 u113 113) u123 123),(R Z7475 u44 44),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,(R (R Z4060 u14 14) u26 26)⟩,⟨⟨(R u32 Z777 32),(R (R Z5338 u26 26) u29 29),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1925,Z6836,Z1925,Z1925⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7646 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4542 u120 120)⟩,⟨⟨(R u84 Z1011 84),Z5459,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6995 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3488,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3488,Z3488⟩,(R Z4789 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4794 u26 26),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1016 84),Z5465,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z7001,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨Z3500,Z7769,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4949 u14 14) u26 26) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z5739,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2434,Z7298,Z2434,Z2434⟩,⟨Z3787,(R Z7852 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u74 Z573 74),(R Z5214 u22 22),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1718,(R Z5851 u120 120),Z1718,Z1718⟩,⟨(R u84 Z2707 84),Z7480,(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R (R Z4110 u14 14) u120 120)⟩,⟨⟨Z795,(R Z5366 u26 26),Z795,Z795⟩,⟨(R Z1947 u54 54),(R Z6843 u28 28),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u128 Z3116 128),Z7661,(R u128 Z3116 128),(R u128 Z3116 128)⟩,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4853,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1058,Z5498,Z1058,Z1058⟩,⟨(R (R Z2241 u105 105) u123 123),Z7179,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3609,(R Z7785 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4977 u14 14) u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,Z5763,Z1373,Z1373⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7364,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3837⟩,⟨⟨Z597,(R Z5272 u22 22),Z597,Z597⟩,⟨(R u36 Z1768 36),Z6724,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2827,(R Z7537 u52 52),Z2827,Z2827⟩,(R Z4283 u26 26)⟩,⟨⟨(R u65 Z849 65),(R Z5383 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),(R Z6859 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7707,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩,Z4650⟩⟩,⟨⟨⟨Z194,Z4888,Z194,Z194⟩,⟨Z1129,(R (R Z5548 u29 29) u120 120),Z1129,Z1129⟩,⟨Z2295,(R Z7249 u28 28),Z2295,Z2295⟩,⟨Z3675,(R Z7808 u44 44),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z402 1),(R Z5037 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5794,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7413 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3884⟩,⟨⟨(R u74 Z683 74),(R (R Z5295 u22 22) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1817,(R Z6783 u28 28),Z1817,Z1817⟩,⟨(R Z2873 u120 120),(R Z7588 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩,Z4327⟩,⟨⟨Z932,(R Z5399 u26 26),Z932,Z932⟩,⟨(R u71 Z2023 71),(R Z6876 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,(R (R Z7737 u28 28) u44 44),Z3359,Z3359⟩,Z4706⟩⟩,⟨⟨⟨Z288,(R (R Z4928 u14 14) u22 22),Z288,Z288⟩,⟨(R u71 Z1169 71),(R (R Z5574 u29 29) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2404,Z7272,Z2404,Z2404⟩,⟨Z3750,(R Z7830 u52 52),Z3750,Z3750⟩⟩,⟨⟨Z515,(R (R (R Z5194 u22 22) u26 26) u29 29),Z515,Z515⟩,⟨(R u32 Z1614 32),Z5823,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2632,(R Z7459 u52 52),Z2632,Z2632⟩,(R Z3996 u29 29)⟩,⟨⟨(R u71 Z740 71),(R (R Z5324 u26 26) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1905,Z6811,Z1905,Z1905⟩,⟨(R u57 Z3020 57),Z7613,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4408 u29 29)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5416 u26 26) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2078 u100 100),Z6940,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3434,(R Z7753 u28 28),Z3434,Z3434⟩,(R Z4773 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4798 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1020 84),Z5472,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2209,(R Z7012 u44 44),Z2209,Z2209⟩,⟨Z3517,Z7773,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z329 71),(R Z4956 u14 14),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u89 (R u74 Z1317 74) 89),Z5743,(R u89 (R u74 Z1317 74) 89),(R u89 (R u74 Z1317 74) 89)⟩,⟨Z2443,(R Z7322 u28 28),Z2443,Z2443⟩,Z3805⟩,⟨⟨Z577,(R (R Z5226 u22 22) u29 29),Z577,Z577⟩,⟨(R u36 Z1728 36),Z5856,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7491 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4192 u22 22) u26 26)⟩,⟨⟨Z806,(R Z5371 u26 26),Z806,Z806⟩,⟨Z1951,(R Z6847 u28 28),Z1951,Z1951⟩,⟨Z3228,Z7675,Z3228,Z3228⟩,Z4600⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R Z5503 u120 120),Z1072,Z1072⟩,⟨Z2274,Z7196,Z2274,Z2274⟩,⟨Z3619,Z7790,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z361 71),(R Z5011 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1422 84),(R Z5776 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2485,Z7372,Z2485,Z2485⟩,Z3860⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5276 u22 22),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1777,Z6756,Z1777,Z1777⟩,⟨Z2834,(R Z7548 u44 44),Z2834,Z2834⟩,(R Z4291 u26 26)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5387 u26 26) u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u7 Z1995 7),Z6863,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,(R Z7714 u44 44),Z3321,Z3321⟩,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4892,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5552 u29 29),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7253 u28 28) u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3708,(R (R Z7813 u44 44) u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u74 Z485 74),(R Z5043 u14 14),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1579 u29 29),Z5803,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2560,Z7438,Z2560,Z2560⟩,Z3931⟩,⟨⟨(R u7 Z707 7),(R Z5302 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1831 36),Z6788,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2877,(R Z7592 u28 28),Z2877,Z2877⟩,Z4343⟩,⟨⟨(R Z941 u20 20),(R Z5404 u26 26),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2033,(R Z6881 u52 52),Z2033,Z2033⟩,⟨Z3378,(R Z7741 u28 28),Z3378,Z3378⟩,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4933 u14 14) u22 22),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u71 Z1175 71),(R (R Z5581 u29 29) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2413,(R Z7276 u52 52),Z2413,Z2413⟩,⟨Z3759,(R Z7837 u44 44),Z3759,Z3759⟩⟩,⟨⟨Z529,(R (R Z5200 u22 22) u26 26),Z529,Z529⟩,⟨(R u1 Z1663 1),(R Z5832 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),(R Z7466 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4022⟩,⟨⟨(R u71 Z748 71),(R (R Z5330 u26 26) u29 29),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1914,Z6815,Z1914,Z1914⟩,⟨(R u57 Z3030 57),(R Z7621 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4420 u29 29)⟩,⟨⟨(R u84 Z1004 84),(R Z5422 u29 29),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6972 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3445,(R (R Z7757 u28 28) u52 52),Z3445,Z3445⟩,(R Z4778 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4811,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1044 u22 22) u29 29),Z5477,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2220,(R Z7023 u44 44),Z2220,Z2220⟩,⟨Z3524,Z7777,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4963 u14 14) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1358,(R Z5750 u120 120),Z1358,Z1358⟩,⟨Z2449,Z7340,Z2449,Z2449⟩,Z3826⟩,⟨⟨(R u74 Z583 74),(R (R Z5231 u22 22) u29 29),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1746,Z5864,Z1746,Z1746⟩,⟨Z2761,(R Z7523 u28 28),Z2761,Z2761⟩,(R Z4255 u26 26)⟩,⟨⟨(R Z810 u96 96),(R Z5375 u26 26),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6851,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7690 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4611 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4869,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5537 u29 29),Z1105,Z1105⟩,⟨Z2281,(R Z7217 u28 28),Z2281,Z2281⟩,⟨Z3645,(R Z7794 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5018 u14 14) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1434 84),(R Z5780 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2489,(R Z7384 u44 44),Z2489,Z2489⟩,Z3864⟩,⟨⟨Z635,(R Z5280 u22 22),Z635,Z635⟩,⟨Z1802,(R Z6760 u44 44),Z1802,Z1802⟩,⟨Z2848,(R Z7557 u44 44),Z2848,Z2848⟩,(R Z4300 u26 26)⟩,⟨⟨(R u84 Z894 84),(R Z5391 u26 26),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2010 71),(R Z6867 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3335,(R Z7721 u52 52),Z3335,Z3335⟩,Z4671⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4897,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5557 u29 29),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7258,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3716,Z7820,Z3716,Z3716⟩⟩,⟨⟨(R u74 (R (R Z491 u66 66) u73 73) 74),(R Z5047 u14 14),(R u74 (R (R Z491 u66 66) u73 73) 74),(R u74 (R (R Z491 u66 66) u73 73) 74)⟩,⟨Z1598,(R Z5811 u120 120),Z1598,Z1598⟩,⟨Z2602,(R Z7447 u28 28),Z2602,Z2602⟩,Z3947⟩,⟨⟨(R u7 Z716 7),(R Z5316 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,Z6798,Z1879,Z1879⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7596 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4379 u29 29)⟩,⟨⟨(R u84 Z947 84),(R Z5408 u26 26),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2044,Z6920,Z2044,Z2044⟩,⟨Z3385,(R Z7745 u28 28),Z3385,Z3385⟩,(R (R Z4735 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4941 u14 14) u26 26),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u32 Z1202 32),(R Z5714 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2420,(R Z7281 u52 52),Z2420,Z2420⟩,⟨Z3763,(R (R Z7844 u44 44) u52 52),Z3763,Z3763⟩⟩,⟨⟨(R Z543 u73 73),(R (R Z5204 u22 22) u26 26),(R Z543 u73 73),(R Z543 u73 73)⟩,⟨(R u1 Z1675 1),Z5837,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2658,Z7471,Z2658,Z2658⟩,Z4046⟩,⟨⟨Z758,(R (R Z5335 u26 26) u29 29),Z758,Z758⟩,⟨Z1922,Z6833,Z1922,Z1922⟩,⟨(R u57 Z3034 57),(R (R Z7628 u44 44) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4526⟩,⟨⟨(R u84 Z1008 84),(R (R Z5428 u29 29) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2095 57),Z6987,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3470,(R (R Z7761 u28 28) u52 52),Z3470,Z3470⟩,(R Z4784 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4822 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R Z5491 u120 120),Z1051,Z1051⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z7029 u52 52),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3572,Z7781,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4972 u14 14) u29 29),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1367 u25 25),Z5755,(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨Z2453,(R Z7355 u28 28),Z2453,Z2453⟩,Z3830⟩,⟨⟨(R u74 Z587 74),(R Z5261 u22 22),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z5869 u120 120),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z7527 u28 28) u44 44),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,(R Z4273 u26 26)⟩,⟨⟨(R u1 Z823 1),(R (R Z5379 u26 26) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6855,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3257,Z7699,Z3257,Z3257⟩,Z4627⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4877,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5542 u29 29),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2290 u100 100),Z7232,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3656,(R Z7799 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z369 71),(R Z5025 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u89 Z1484 89),(R Z5786 u120 120),(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R u128 Z2499 128),(R Z7390 u52 52),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3880⟩,⟨⟨(R Z650 u73 73),(R Z5288 u22 22),(R Z650 u73 73),(R Z650 u73 73)⟩,⟨(R Z1813 u100 100),Z6772,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2864,(R Z7568 u28 28),Z2864,Z2864⟩,(R Z4306 u26 26)⟩,⟨⟨(R u84 Z905 84),(R Z5395 u26 26),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2018 71),(R Z6872 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,(R (R Z7728 u44 44) u52 52),Z3352,Z3352⟩,Z4688⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R (R Z4921 u14 14) u22 22) u26 26),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1161 71),(R Z5568 u29 29),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7266,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3735,Z7826,Z3735,Z3735⟩⟩,⟨⟨Z497,(R Z5052 u14 14),Z497,Z497⟩,⟨(R Z1603 u96 96),Z5816,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R Z7451 u28 28) u52 52),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z3971⟩,⟨⟨(R u7 Z725 7),(R Z5320 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1899,(R Z6802 u44 44),Z1899,Z1899⟩,⟨(R u57 Z2940 57),(R Z7603 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4396 u29 29)⟩,⟨⟨Z969,(R (R Z5412 u26 26) u120 120),Z969,Z969⟩,⟨Z2054,Z6926,Z2054,Z2054⟩,⟨Z3425,(R Z7749 u28 28),Z3425,Z3425⟩,(R Z4747 u14 14)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4945 u14 14) u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5729 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2430,(R Z7285 u52 52),Z2430,Z2430⟩,⟨Z3780,(R Z7848 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z5208 u22 22) u29 29),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5844 u120 120),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7476,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,(R (R Z4068 u14 14) u29 29)⟩,⟨⟨(R Z780 u14 14),(R (R Z5339 u26 26) u29 29),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1928,(R Z6839 u28 28),Z1928,Z1928⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7650 u28 28) u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4543 u120 120)⟩,⟨⟨(R u84 Z1012 84),Z5460,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R Z6996 u28 28),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3489,(R (R Z7765 u28 28) u44 44),Z3489,Z3489⟩,(R Z4790 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28857 ok28857)
