import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s33937 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819749699509993516) (lf 7674593206973476683784) (lf 155653)) (node (lf 97318121808009) (lf 1035911484024848408) (lf 8191246189211708604484) (lf 97318121808009)) (node (lf 62127843418185) (lf 7084369478396991160372) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 1080987063388209224) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 42334217805837) (lf 981890281211904064) (lf 7453232280287582666764) (lf 42334217805837)) (node (lf 1080969475564830864) (lf 8265123215508996046876) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 122610110881943) (lf 8486511179185817124916) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326221) (lf 981902373625217110) (lf 3326221) (lf 3326221))) (node (node (lf 117110136283269) (lf 1035951068658057312) (lf 7305676347593705472022) (lf 117110136283269)) (node (lf 1564735) (lf 102265856704570) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 963870382929657910) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 1130534357481406472) (lf 3342667) (lf 3342667))) (node (node (lf 990878240020267148) (lf 810731502924365848) (lf 7305766428382346068006) (lf 990878240020267148)) (node (lf 48933703852103) (lf 6715425585324827770924) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941351) (lf 1035933474257174592) (lf 135805726941351) (lf 135805726941351)) (node (lf 702645113813434392) (lf 1130525563669954602) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1204363) (lf 98965375221812) (lf 7969849198544423469064) (lf 1204363)) (node (lf 10994736881380184383522) (lf 1035920283741765660) (lf 8560226107782356140102) (lf 10994736881380184383522)) (node (lf 1728595) (lf 864790089333997620) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8043744298613848326220) (lf 1859763) (lf 1859763))) (node (node (lf 113259362467974) (lf 123154362794056) (lf 7969669061156398088212) (lf 113259362467974)) (node (lf 3557187621) (lf 1080949680932519964) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603593) (lf 7822257256844736544822) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326235) (lf 1080981566769725526) (lf 3326235) (lf 3326235))) (node (node (lf 7896026202252887867526) (lf 126453166358630) (lf 7969876227838769135638) (lf 7896026202252887867526)) (node (lf 12953575601) (lf 123156577386568) (lf 12953575601) (lf 12953575601)) (node (lf 193520556818520) (lf 100064014663734) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277145) (lf 1130507970007253012) (lf 3277145) (lf 3277145))) (node (node (lf 1335331) (lf 7084387477402337886232) (lf 7674755353052736733222) (lf 1335331)) (node (lf 99135754527527676485877828) (lf 8486322023603420708908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621357445551784008) (lf 963875880085143616) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 1008889888475185176) (lf 1130531062570352702) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 4630814725) (lf 98965375664180) (lf 8191291192222633558024) (lf 4630814725)) (node (lf 97318390243469) (lf 810733701947621404) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1080962874132201524) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577798361) (lf 1080976068271964236) (lf 16577798361) (lf 16577798361))) (node (node (lf 10134659219) (lf 112159514984524) (lf 7231979442191768993812) (lf 10134659219)) (node (lf 34638307581975) (lf 98967321378868) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 864791191127326774) (lf 15101272277) (lf 15101272277)) (node (lf 3424565) (lf 123152416669792) (lf 3424565) (lf 3424565))) (node (node (lf 10268893321) (lf 819747501359153176) (lf 8781650060673777647638) (lf 10268893321)) (node (lf 1613893) (lf 1008922876038611028) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 981886979388538938) (lf 6913024067) (lf 6913024067)) (node (lf 3457381) (lf 1130512368456482842) (lf 3457381) (lf 3457381))) (node (node (lf 10773348923200854310916) (lf 1035911484024619032) (lf 7453367404769078444074) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 7896125292435443646508) (lf 44535388921925) (lf 44535388921925)) (node (lf 827469) (lf 1080969471202197568) (lf 827469) (lf 827469)) (node (lf 1008892087766876188) (lf 6124985639985762959368) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 145137145552900) (lf 1080963975456096310) (lf 7305577262904345001996) (lf 145137145552900)) (node (lf 1450033) (lf 1035913683047874588) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 8855392017465150701620) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 1008922871475208276) (lf 3195139) (lf 3195139))) (node (node (lf 83417800140907063963435012) (lf 1008923973335646294) (lf 8781695095570539806740) (lf 83417800140907063963435012)) (node (lf 1405158271735988248) (lf 963870387090407478) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 9224371956933029675210) (lf 8486421108292781178934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375425) (lf 131949851967594) (lf 3375425) (lf 3375425))) (node (node (lf 981870491076804746) (lf 7527046284777389129752) (lf 7305793448880598712356) (lf 981870491076804746)) (node (lf 56630687899719) (lf 119858042585178) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 981886980462428218) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391859) (lf 1130500274633703462) (lf 3391859) (lf 3391859))) (node (node (lf 6912663591) (lf 8043744270026546003992) (lf 7305793463174249873470) (lf 6912663591)) (node (lf 990906280989769868) (lf 8486466138791496826924) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131957436235982) (lf 963886874261880904) (lf 131957436235982) (lf 131957436235982)) (node (lf 11275427912) (lf 8191029983444245594120) (lf 11275427912) (lf 11275427912))))) (node (node (node (node (lf 548883) (lf 954857688331354156) (lf 8781397851398063046664) (lf 548883)) (node (lf 792726454291169416) (lf 1035911485635477528) (lf 8191291225207982391364) (lf 792726454291169416)) (node (lf 1513271052884082760) (lf 7896026217641687826484) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 974899) (lf 131948912345160) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 1035933476472012864) (lf 7453250294686092181516) (lf 112711552868493)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1035926877187637300) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227925) (lf 8486511197877514797142) (lf 3227925) (lf 3227925))) (node (node (lf 7822230218758660702340) (lf 123154631475296) (lf 7969786155846221561878) (lf 7822230218758660702340)) (node (lf 69823350956087) (lf 963875884648546368) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 981884781036519478) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342673) (lf 1130493675819008012) (lf 3342673) (lf 3342673))) (node (node (lf 12953297041) (lf 7084369463003828371480) (lf 8560145025396877279270) (lf 12953297041)) (node (lf 48933166964745) (lf 8264952087519248678956) (lf 48933166964745) (lf 48933166964745)) (node (lf 8781695141208057757862) (lf 918839883811356736) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 774702708119928856) (lf 1130512369932877872) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 1597587) (lf 963869285632622644) (lf 7674728314962298044424) (lf 1597587)) (node (lf 837764100167843978) (lf 774704904525938716) (lf 8781623065464292442182) (lf 837764100167843978)) (node (lf 6107619411) (lf 864790091213045812) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 963882477557563468) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 126452897726536) (lf 7969732111551181389844) (lf 14026940557)) (node (lf 99517816152213) (lf 918828893258481708) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106505241) (lf 837769592960401462) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490077) (lf 8855446081551400173658) (lf 3490077) (lf 3490077))) (node (node (lf 13745439023113) (lf 131950724497520) (lf 7674737329858134196246) (lf 13745439023113)) (node (lf 5033730115) (lf 131952670539848) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212121) (lf 1080963973644107830) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440987) (lf 1130496975025029142) (lf 3440987) (lf 3440987))) (node (node (lf 11476967587) (lf 7822284261949826400280) (lf 8781559997477323096102) (lf 11476967587)) (node (lf 58829979607107) (lf 837764095402262572) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175145129) (lf 8265123235300205346880) (lf 16175145129) (lf 16175145129)) (node (lf 83572212711448) (lf 1130525565549002822) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 13221568645) (lf 100064618414134) (lf 8560262102494514708488) (lf 13221568645)) (node (lf 95119165653132) (lf 819740898920677404) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531272257522401300) (lf 8043699249423435006004) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16510681304) (lf 1080976068272013388) (lf 16510681304) (lf 16510681304))) (node (node (lf 10403111059) (lf 963886877818667092) (lf 7674728321559367811092) (lf 10403111059)) (node (lf 135802505322663) (lf 981883686088294452) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008925627905638552) (lf 954863182198407222) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178809) (lf 1035951068054077536) (lf 3178809) (lf 3178809))) (node (node (lf 14563877013) (lf 918826693161484312) (lf 7453232287984164061210) (lf 14563877013)) (node (lf 55531042054213) (lf 1080980470076670036) (lf 55531042054213) (lf 55531042054213)) (node (lf 126459072495778) (lf 8043699252721969889338) (lf 126459072495778) (lf 126459072495778)) (node (lf 3424615) (lf 1130525562596212762) (lf 3424615) (lf 3424615))) (node (node (lf 99517413499043) (lf 8043699234030272217112) (lf 7969903260431649685546) (lf 99517413499043)) (node (lf 44535388872717) (lf 918828889097732140) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1035933475868033088) (lf 1957999) (lf 1957999)) (node (lf 85770967695388) (lf 7674512142180183867400) (lf 85770967695388) (lf 85770967695388)))) (node (node (node (lf 145140366901257) (lf 102263910105146) (lf 8191020978444014092300) (lf 145140366901257)) (node (lf 97318390276241) (lf 918820093004709916) (lf 97318390276241) (lf 97318390276241)) (node (lf 48934106488855) (lf 963869283015376948) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 116555346903124) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235091) (lf 1035945571099918422) (lf 6493992586751244533782) (lf 117108257235091)) (node (lf 1531963) (lf 1035927981128466486) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 7896161326730020814902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195205) (lf 1130488177992351752) (lf 3195205) (lf 3195205))) (node (node (lf 1286173) (lf 774702705905336344) (lf 7969885242734605287460) (lf 1286173)) (node (lf 1468229559387742274) (lf 123156577468512) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 108203214782563847118798886) (lf 8855446063959214129210) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539315) (lf 1130517866820010022) (lf 3539315) (lf 3539315))) (node (node (lf 127005875298467) (lf 8855401009271242670104) (lf 7674737351848366751806) (lf 127005875298467)) (node (lf 14027448519) (lf 1008900881645305900) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 116556688949320) (lf 62129856913489) (lf 62129856913489)) (node (lf 117659019599958) (lf 7674539163777948139528) (lf 117659019599958) (lf 117659019599958))))) (node (node (node (node (lf 1138821) (lf 1008900883859898412) (lf 7453250292487068925960) (lf 1138821)) (node (lf 1044931881915957384) (lf 810740302372831260) (lf 8781623064364780814404) (lf 1044931881915957384)) (node (lf 132506252353743) (lf 8486322028001467220020) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056439) (lf 131948912394312) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 105562176995392) (lf 7674728317161321299980) (lf 7526974222789667537028)) (node (lf 12148170915) (lf 85769021325340) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 1035926877456089140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 1035945568885309526) (lf 3211543) (lf 3211543))) (node (node (lf 47832447000599) (lf 131950455947364) (lf 7674701301061115166742) (lf 47832447000599)) (node (lf 105565935583414) (lf 1035933478686605376) (lf 105565935583414) (lf 105565935583414)) (node (lf 1008928926708973774) (lf 981884782781349942) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473749) (lf 1130507969470382092) (lf 3473749) (lf 3473749))) (node (node (lf 15100747921) (lf 7896026202248525037592) (lf 7674728331454972461094) (lf 15100747921)) (node (lf 44535120437257) (lf 810742499382820908) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 8043735284817523802176) (lf 1908841) (lf 1908841)) (node (lf 837753102634795032) (lf 1130525564072607792) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 872488965) (lf 98965375451188) (lf 8781532959386884407304) (lf 872488965)) (node (lf 26941055131661) (lf 7084360458003596869660) (lf 8781695125257353756746) (lf 26941055131661)) (node (lf 14295916691) (lf 864790092957876276) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 981896875664425036) (lf 7986798647) (lf 7986798647))) (node (node (lf 1450129) (lf 9060728904) (lf 7969741118750436147220) (lf 1450129)) (node (lf 12148048020) (lf 1008900885806055468) (lf 12148048020) (lf 12148048020)) (node (lf 53332287234073) (lf 864791188845625398) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309861) (lf 119855223963738) (lf 3309861) (lf 3309861))) (node (node (lf 48929945346057) (lf 8043483061248158040088) (lf 7674755344256643710998) (lf 48929945346057)) (node (lf 14161584323) (lf 981896880227827788) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 7822284280641524072506) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 1130517865746268182) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 8486367048604578218008) (lf 8191327237512327004198) (lf 12013854883)) (node (lf 113813212455107) (lf 8043645201829859950636) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164155175485482) (lf 8855419045659984740416) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 774704907143184412) (lf 6051162634893771505672) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 11074183301) (lf 981884783653765174) (lf 5534689831825006821388) (lf 11074183301)) (node (lf 516145) (lf 8486322014807327686684) (lf 516145) (lf 516145)) (node (lf 121510599237781) (lf 8855355988668131672116) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056413) (lf 8486466160781729382484) (lf 2056413) (lf 2056413))) (node (node (lf 7748434236364146507923) (lf 116557561495636) (lf 7674737328758622568468) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 98967321657396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558297154224275482) (lf 1035927976699035702) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309881) (lf 1080990361923141732) (lf 3309881) (lf 3309881))) (node (node (lf 1269787) (lf 1008898685709058072) (lf 8781415875692177211418) (lf 1269787)) (node (lf 117111747289221) (lf 117659019280470) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 954865382295502906) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391851) (lf 1130496975964553252) (lf 3391851) (lf 3391851))) (node (node (lf 6641602578041397330052) (lf 8855355973274968883224) (lf 7305793455477668479024) (lf 6641602578041397330052)) (node (lf 121509793849541) (lf 8043735273822407524396) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211047) (lf 954875276826345544) (lf 7584211047) (lf 7584211047)) (node (lf 98967321927732) (lf 6124994647185017716744) (lf 98967321927732) (lf 98967321927732)))) (node (node (node (lf 756683911430455428) (lf 102263910334522) (lf 6272568601973985820684) (lf 756683911430455428)) (node (lf 132503030833297) (lf 954848890023739420) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 963869284760207412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 8855473099850629562452) (lf 3227913) (lf 3227913))) (node (node (lf 99516339658901) (lf 117657073336406) (lf 7305658333195195957270) (lf 99516339658901)) (node (lf 1414162721943142426) (lf 864793394311331898) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853149) (lf 8486457137089800208438) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 1130500272620437512) (lf 3260743) (lf 3260743))) (node (node (lf 10537361557) (lf 810731500642664472) (lf 8191327236412815376420) (lf 10537361557)) (node (lf 1035941177349128326) (lf 11275157604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 102263037919290) (lf 128108608643271) (lf 128108608643271)) (node (lf 3219847) (lf 1130534359494672422) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981128999046) (lf 8486484142194890063896) (lf 8781541996272953114686) (lf 1035927981128999046)) (node (lf 14966972619) (lf 1080958476085919788) (lf 14966972619) (lf 14966972619)) (node (lf 7583965233) (lf 1035945568885194824) (lf 7583965233) (lf 7583965233)) (node (lf 11275427940) (lf 7674584199774221926408) (lf 11275427940) (lf 11275427940))))) (node (node (node (node (lf 1138823) (lf 94567329153068) (lf 7231979435594699227144) (lf 1138823)) (node (lf 7181017131) (lf 963862689703706652) (lf 8560199086184591867974) (lf 7181017131)) (node (lf 1008921229322190992) (lf 7822257255745224917044) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056419) (lf 8486457149184428113996) (lf 2056419) (lf 2056419))) (node (node (lf 1187975) (lf 116557292929096) (lf 7231799298206673846292) (lf 1187975)) (node (lf 12282388627) (lf 8855473069064303984668) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 98964503085108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 1035945569153761366) (lf 3326231) (lf 3326231))) (node (node (lf 1252047979033059346) (lf 126453166194790) (lf 8781505945485701529622) (lf 1252047979033059346)) (node (lf 12819316918) (lf 112161460944968) (lf 12819316918) (lf 12819316918)) (node (lf 122610177982670) (lf 1008906380545622070) (lf 122610177982670) (lf 122610177982670)) (node (lf 3408215) (lf 1130488178797658132) (lf 3408215) (lf 3408215))) (node (node (lf 123155772539024) (lf 8486322012608304431128) (lf 7674737338654227218470) (lf 123155772539024)) (node (lf 57730333810761) (lf 7896026213243641315372) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454227529) (lf 954868681233039424) (lf 62129454227529) (lf 62129454227529)) (node (lf 954846693215076376) (lf 1130514569895690302) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 1409392645) (lf 98965375500340) (lf 8560181037701221892104) (lf 1409392645)) (node (lf 3020201997) (lf 7896017197248293535772) (lf 8781650092559614853200) (lf 3020201997)) (node (lf 14698569923) (lf 1008905279020531764) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 1008918473831350348) (lf 2023607) (lf 2023607))) (node (node (lf 1543675923) (lf 963882479772155980) (lf 7674638249566820237332) (lf 1543675923)) (node (lf 4228309031) (lf 94569275310124) (lf 4228309031) (lf 4228309031)) (node (lf 14564384981) (lf 8043645207327418089526) (lf 14564384981) (lf 14564384981)) (node (lf 3244337) (lf 1080983764853407834) (lf 3244337) (lf 3244337))) (node (node (lf 5972893705) (lf 8855139800492854706200) (lf 8781587010278994346006) (lf 5972893705)) (node (lf 15235342531) (lf 112161461190732) (lf 15235342531) (lf 15235342531)) (node (lf 15101272273) (lf 864793389747929146) (lf 15101272273) (lf 15101272273)) (node (lf 3490145) (lf 1130494776270176282) (lf 3490145) (lf 3490145))) (node (node (lf 8338730055520019054755) (lf 954846689523990552) (lf 7305766430581369323562) (lf 8338730055520019054755)) (node (lf 981897982156300426) (lf 94564711465004) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 876589) (lf 8855446067257749012544) (lf 876589) (lf 876589)) (node (lf 954848891969896476) (lf 7231754255613330292744) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1237127) (lf 1035927978913873974) (lf 6272559594774731063308) (lf 1237127)) (node (lf 909355) (lf 8265006121918684200988) (lf 909355) (lf 909355)) (node (lf 990910679573217428) (lf 8265096207105371308084) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1720444884563640382) (lf 981901273710936148) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 46731190542357) (lf 116557293273172) (lf 8191291198819703324692) (lf 46731190542357)) (node (lf 4362526773) (lf 864791195288076342) (lf 4362526773) (lf 4362526773)) (node (lf 122610379350171) (lf 7896125297933001785398) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473723) (lf 131949851967588) (lf 3473723) (lf 3473723))) (node (node (lf 1270064576834265106) (lf 1080956279747117080) (lf 7231871364596804927524) (lf 1270064576834265106)) (node (lf 116561454579844) (lf 117659019493462) (lf 116561454579844) (lf 116561454579844)) (node (lf 61029942616135) (lf 8265105217603160948794) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178861) (lf 1130512369127571492) (lf 3178861) (lf 3178861))) (node (node (lf 810742502000967812) (lf 8486457120597125791768) (lf 8191246178216592326704) (lf 810742502000967812)) (node (lf 121510062301325) (lf 8855392013067104190508) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058063) (lf 1035940071326974024) (lf 132507192058063) (lf 132507192058063)) (node (lf 102265856811066) (lf 7305586267904576503816) (lf 102265856811066) (lf 102265856811066)))) (node (node (node (lf 1269899) (lf 105562176553024) (lf 7453160222693544607756) (lf 1269899)) (node (lf 864788446778294416) (lf 963856088875843612) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 103367511432038389123694614) (lf 981883681927544884) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178765) (lf 1080980467258097748) (lf 3178765) (lf 3178765))) (node (node (lf 117110136316053) (lf 119855828156506) (lf 8560036930209727168534) (lf 117110136316053)) (node (lf 1126004372998078618) (lf 1008908582387449914) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 8043744286519220420662) (lf 14832804045) (lf 14832804045)) (node (lf 3457353) (lf 1130514566271811592) (lf 3457353) (lf 3457353))) (node (node (lf 10537312397) (lf 8043591147639215128600) (lf 8781415882289246978086) (lf 10537312397)) (node (lf 44535120453701) (lf 126455112515686) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 1080966172667363386) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408255) (lf 1130512369530224682) (lf 3408255) (lf 3408255))) (node (node (lf 128104447402149) (lf 8486511163792654336024) (lf 8781623061066245931070) (lf 128104447402149)) (node (lf 16040845519) (lf 1080958476085968940) (lf 16040845519) (lf 16040845519)) (node (lf 132507191877809) (lf 1008926169741606984) (lf 132507191877809) (lf 132507191877809)) (node (lf 11275427946) (lf 7010510420318724866056) (lf 11275427946) (lf 11275427946)))))) (node (node (node (node (node (lf 286725) (lf 837764098019508268) (lf 7969741112153366380552) (lf 286725)) (node (lf 128104984289445) (lf 83569998069784) (lf 8560181070686570725444) (lf 128104984289445)) (node (lf 62128917192781) (lf 819754093060210740) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367650955440) (lf 123153758814280) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1206988891270258692) (lf 1008911878707740736) (lf 7969741114352389636108) (lf 1206988891270258692)) (node (lf 1466419) (lf 8486484144393913319452) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1008905279691817012) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522835) (lf 8855419057754612645974) (lf 3522835) (lf 3522835))) (node (node (lf 6641530511650192507012) (lf 123154631311456) (lf 7453250300183650320406) (lf 6641530511650192507012)) (node (lf 35738356244535) (lf 105564391145536) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 8855401025763917086774) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178833) (lf 1130484879725854732) (lf 3178833) (lf 3178833))) (node (node (lf 10537345169) (lf 8855247886883911794712) (lf 7453340380972290916390) (lf 10537345169)) (node (lf 57729796874311) (lf 810742495758942252) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 105560230395968) (lf 131407143297191) (lf 131407143297191)) (node (lf 702645114081869848) (lf 1130531061228175402) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1335435) (lf 954862086109429812) (lf 8781505937789120135176) (lf 1335435)) (node (lf 102815948431523) (lf 92369446584348) (lf 8781587036667273412678) (lf 102815948431523)) (node (lf 5839167571) (lf 7822284277342989189172) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 8265105227498765598796) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 123154631229512) (lf 8191029990041315360788) (lf 9731940489)) (node (lf 3557187605) (lf 810742502201393196) (lf 3557187605) (lf 3557187605)) (node (lf 48934106603545) (lf 7896044233139708969014) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375389) (lf 1008926170010091610) (lf 3375389) (lf 3375389))) (node (node (lf 963870386017198214) (lf 131950724382826) (lf 8191237156723686408214) (lf 963870386017198214)) (node (lf 12953567408) (lf 11275108424) (lf 12953567408) (lf 12953567408)) (node (lf 193520556818512) (lf 1035927976967716918) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342681) (lf 1130488178931875862) (lf 3342681) (lf 3342681))) (node (node (lf 2617548835) (lf 8264979098121896673304) (lf 7969903258232626429990) (lf 2617548835)) (node (lf 99135754527527676485861384) (lf 819749697295401004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175145191) (lf 8486466149786613104704) (lf 16175145191) (lf 16175145191)) (node (lf 83571944226840) (lf 1130534361105285182) (lf 83571944226840) (lf 83571944226840)))) (node (node (node (lf 9463472261) (lf 837769595577647158) (lf 8560226073697495678984) (lf 9463472261)) (node (lf 792728653582860428) (lf 8855247889082935050268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522516036) (lf 98964502806580) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16510681304) (lf 112158642569292) (lf 16510681304) (lf 16510681304))) (node (node (lf 10403094675) (lf 112159246762060) (lf 7969849205141493235732) (lf 10403094675)) (node (lf 105015642841255) (lf 918833291304992820) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493337) (lf 8855301946572114755638) (lf 123709622493337) (lf 123709622493337)) (node (lf 3473717) (lf 1080987063388242016) (lf 3473717) (lf 3473717))) (node (node (lf 14563877015) (lf 837761899868667928) (lf 8781695096670051434518) (lf 14563877015)) (node (lf 55531042021443) (lf 116559507652692) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024035) (lf 1008908577555415098) (lf 6913024035) (lf 6913024035)) (node (lf 3506533) (lf 1130514567479771162) (lf 3506533) (lf 3506533))) (node (node (lf 10773348927598900822020) (lf 83569997840408) (lf 7453376411968333201450) (lf 10773348927598900822020)) (node (lf 5436448843) (lf 8265060173910305767468) (lf 5436448843) (lf 5436448843)) (node (lf 827437) (lf 105561572802624) (lf 827437) (lf 827437)) (node (lf 85771235917852) (lf 7010429355525432049672) (lf 85771235917852) (lf 85771235917852)))) (node (node (node (lf 1188989885655097348) (lf 100064618856502) (lf 7453151215494289850380) (lf 1188989885655097348)) (node (lf 62126769446957) (lf 85769021095964) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106587159) (lf 954862085505450036) (lf 48934106587159) (lf 48934106587159)) (node (lf 3219847) (lf 1008922871877861460) (lf 3219847) (lf 3219847))) (node (node (lf 83418980840614172431630340) (lf 1008923973604081750) (lf 7010456384819777716246) (lf 83418980840614172431630340)) (node (lf 1405158271735988248) (lf 981884785599922230) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 9224371956933029675162) (lf 918834386655871030) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408193) (lf 1130480481410842632) (lf 3408193) (lf 3408193))) (node (node (lf 981886983818403978) (lf 8043555118842196099096) (lf 7969876235535350530084) (lf 981886983818403978)) (node (lf 1468220762355195970) (lf 119858042749018) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 61029808136231) (lf 981886981804605498) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 1130507971215212582) (lf 3424627) (lf 3424627))) (node (node (lf 1324114369164140578) (lf 8265105198911463276568) (lf 7674728344649111994430) (lf 1324114369164140578)) (node (lf 990904631520952460) (lf 981879283478380588) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040902862) (lf 116554944118856) (lf 16040902862) (lf 16040902862)) (node (lf 116559507939412) (lf 8559964864919107715080) (lf 116559507939412) (lf 116559507939412))))) (node (node (node (node (lf 548899) (lf 963864887317676076) (lf 6494019600652427411464) (lf 548899)) (node (lf 1044931881915957412) (lf 1080947480969691160) (lf 8560226106682844512324) (lf 1044931881915957412)) (node (lf 1513271053890756680) (lf 8043600170231632674868) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 811091) (lf 8456536136) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 1035933476740448320) (lf 7674611223571009454092) (lf 112711552835717)) (node (lf 3691405331) (lf 1008892085552283676) (lf 3691405331) (lf 3691405331)) (node (lf 135804653068487) (lf 98963160858676) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277077) (lf 1008923971389489238) (lf 3277077) (lf 3277077))) (node (node (lf 7822230220957683957892) (lf 126452897726564) (lf 7231979443291280621590) (lf 7822230220957683957892)) (node (lf 69823216705591) (lf 981890283158061120) (lf 69823216705591) (lf 69823216705591)) (node (lf 1576329145255452762) (lf 8486484158687564480566) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3375445) (lf 1130494775330652172) (lf 3375445) (lf 3375445))) (node (node (lf 15100780689) (lf 819738699897421848) (lf 8781505954281794551846) (lf 15100780689)) (node (lf 57729259986953) (lf 810742497637990444) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076843046387410583718) (lf 918839884214009920) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 810731504870522904) (lf 1130514568956166192) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1597603) (lf 981883684142137396) (lf 7969876220142187741192) (lf 1597603)) (node (lf 102266058326154) (lf 8486276978811053899804) (lf 8560289158177139441734) (lf 102266058326154)) (node (lf 14430150867) (lf 8486367063997741006900) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 8855401037858544992332) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187977) (lf 126453166161992) (lf 7010510426915794632724) (lf 1187977)) (node (lf 12148162724) (lf 954857690277511212) (lf 12148162724) (lf 12148162724)) (node (lf 53332287332425) (lf 8486340043499488362550) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 1035947767908565082) (lf 3522845) (lf 3522845))) (node (node (lf 1677910037) (lf 756690509505986584) (lf 7969885235038023893014) (lf 1677910037)) (node (lf 5033746499) (lf 11275321416) (lf 5033746499) (lf 5033746499)) (node (lf 15101321437) (lf 100064014712886) (lf 15101321437) (lf 15101321437)) (node (lf 3490139) (lf 1130500273559961622) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 8043645190834743672856) (lf 7969930279830390702118) (lf 12013838499)) (node (lf 1486237360156401730) (lf 837764095804915756) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 131957033582760) (lf 981890278594658368) (lf 131957033582760) (lf 131957033582760)) (node (lf 1080947482513244184) (lf 1130517869235929162) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 10000375941) (lf 918834388602028086) (lf 8781623031379431981064) (lf 10000375941)) (node (lf 96768634421388) (lf 7822239228152575868956) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311307530389) (lf 918833286741590068) (lf 119311307530389) (lf 119311307530389)) (node (lf 1900760) (lf 112158642618444) (lf 1900760) (lf 1900760))) (node (node (lf 14161207443) (lf 1008922873824018516) (lf 7969876226739257507860) (lf 14161207443)) (node (lf 135801968320663) (lf 1008905283852566580) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 981884780365283382) (lf 1794139) (lf 1794139)) (node (lf 3211577) (lf 1080987063388291168) (lf 3211577) (lf 3211577))) (node (node (lf 119307280490633) (lf 954855490180513816) (lf 8191102050933888303130) (lf 119307280490633)) (node (lf 55531042086981) (lf 116559507865684) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806341) (lf 8486421110491804434490) (lf 6778806341) (lf 6778806341)) (node (lf 3457383) (lf 1130531060154433562) (lf 3457383) (lf 3457383))) (node (node (lf 99517413531813) (lf 8265060162915189489688) (lf 8560199070791429079082) (lf 99517413531813)) (node (lf 114912724082885) (lf 8855355984270085161004) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929895) (lf 1080969471202246720) (lf 62129856929895) (lf 62129856929895)) (node (lf 85771236130844) (lf 7969660047360073564168) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 92919001325701) (lf 963872583899070522) (lf 8559955859918876213260) (lf 92919001325701)) (node (lf 132503030833321) (lf 8043735265026314502172) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641470535) (lf 8486466143189543338036) (lf 52232641470535) (lf 52232641470535)) (node (lf 3383707) (lf 1080980466318475348) (lf 3383707) (lf 3383707))) (node (node (lf 99516339626131) (lf 117657073172566) (lf 7305649325995941199894) (lf 99516339626131)) (node (lf 34638576050203) (lf 100066833285174) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 8043735279319965663286) (lf 15101305051) (lf 15101305051)) (node (lf 3162439) (lf 1130493675550572552) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 8855211858086892765208) (lf 8191246171619522560036) (lf 15944730714125)) (node (lf 127007486173379) (lf 1080987067146436704) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214755541699262988326) (lf 1035930175722520634) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3252619) (lf 1130522264866586662) (lf 3252619) (lf 3252619))) (node (node (lf 819747502366670982) (lf 963853891597418520) (lf 7969885257028256448574) (lf 819747502366670982)) (node (lf 14966989007) (lf 8855446056262632734764) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913457) (lf 981902372551442504) (lf 62129856913457) (lf 62129856913457)) (node (lf 119858042855514) (lf 6272631650169745866760) (lf 119858042855514) (lf 119858042855514))))) (node (node (node (node (lf 1204357) (lf 94567328940076) (lf 7674611221371986198536) (lf 1204357)) (node (lf 1044931881915941000) (lf 819747501627588636) (lf 8560289157077627813956) (lf 1044931881915941000)) (node (lf 132506252353741) (lf 819754095341912116) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 8456585288) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 105562445430848) (lf 7969876222341210996748) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 1080949679992897564) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 8855473082258443518004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 117654858530902) (lf 3227927) (lf 3227927))) (node (node (lf 1252030384833749010) (lf 131950724382820) (lf 7969849206241004863510) (lf 1252030384833749010)) (node (lf 105565935583414) (lf 105564391424064) (lf 105565935583414) (lf 105565935583414)) (node (lf 123160269373654) (lf 1008906378800791606) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490133) (lf 1130514566540247052) (lf 3490133) (lf 3490133))) (node (node (lf 15101075609) (lf 8043600154838469885976) (lf 7969876236634862157862) (lf 15101075609)) (node (lf 57730333745221) (lf 819749695013699628) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243941) (lf 8265096213702441074752) (lf 62129454243941) (lf 62129454243941)) (node (lf 83571943997464) (lf 1130531061630828592) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 1409359877) (lf 1035926879402246196) (lf 7674737322161552801800) (lf 1409359877)) (node (lf 24741897609229) (lf 810733699665920028) (lf 8191327260602071187536) (lf 24741897609229)) (node (lf 14698602707) (lf 918833285130944564) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 981896876067078220) (lf 7986667575) (lf 7986667575))) (node (node (lf 1712273) (lf 9329164360) (lf 7453250299084138692628) (lf 1712273)) (node (lf 1499191) (lf 94569275097132) (lf 1499191) (lf 1499191)) (node (lf 103971162662587912732344344) (lf 7527136373262611120182) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162407) (lf 1035947768177016922) (lf 3162407) (lf 3162407))) (node (node (lf 5972893719) (lf 702645111464624152) (lf 7969930271034297679894) (lf 5972893719)) (node (lf 15235326147) (lf 1008918477992099916) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961617) (lf 7896071256936496496698) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375457) (lf 1130522263792844822) (lf 3375457) (lf 3375457))) (node (node (lf 15235080355) (lf 8855301930079440338968) (lf 8560289140584953397286) (lf 15235080355)) (node (lf 120410416455883) (lf 864785693166534700) (lf 120410416455883) (lf 120410416455883)) (node (lf 925803) (lf 981890280339488832) (lf 925803) (lf 925803)) (node (lf 810733703893778460) (lf 6124949611188743929864) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 13221666949) (lf 1008906381149601846) (lf 5682263784414951669772) (lf 13221666949)) (node (lf 909361) (lf 8855256896282189807644) (lf 909361) (lf 909361)) (node (lf 119311307415701) (lf 918833288486420532) (lf 119311307415701) (lf 119311307415701)) (node (lf 2048220) (lf 963886875604074580) (lf 2048220) (lf 2048220))) (node (node (lf 1220629) (lf 1035944471588290644) (lf 7969885233938512265236) (lf 1220629)) (node (lf 1107986125593821334) (lf 1080962877890625588) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224209946) (lf 100062672257078) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359035) (lf 126452293746788) (lf 3359035) (lf 3359035))) (node (node (lf 50031738724379) (lf 92369178099736) (lf 7305766421785276301338) (lf 50031738724379)) (node (lf 116561924366530) (lf 1035945573314510934) (lf 116561924366530) (lf 116561924366530)) (node (lf 6778560549) (lf 954865382698156090) (lf 6778560549) (lf 6778560549)) (node (lf 3441003) (lf 1130500274499485732) (lf 3441003) (lf 3441003))) (node (node (lf 810742502202319010) (lf 7896161310237346398232) (lf 7969876242132420296752) (lf 810742502202319010)) (node (lf 121509793849485) (lf 954857685714108460) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751535) (lf 963882476215304264) (lf 8523751535) (lf 8523751535)) (node (lf 100066833522742) (lf 6493929528659879837704) (lf 100066833522742) (lf 100066833522742)))) (node (node (node (lf 756688309476966532) (lf 1035930178205564986) (lf 6493929530858903093260) (lf 756688309476966532)) (node (lf 106114751733905) (lf 8855392004271011168284) (lf 106114751733905) (lf 106114751733905)) (node (lf 103367511432038939215151126) (lf 8265123228703135580212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 1035944470984310868) (lf 3260681) (lf 3260681))) (node (node (lf 117108525703317) (lf 1008926172627337306) (lf 7453232285785140805654) (lf 117108525703317)) (node (lf 105015911276715) (lf 102265856262202) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 954863183674900534) (lf 15101305045) (lf 15101305045)) (node (lf 3293511) (lf 1130507969201946632) (lf 3293511) (lf 3293511))) (node (node (lf 10537361549) (lf 7527082313574408159256) (lf 7010528451209908797478) (lf 10537361549)) (node (lf 1035945575395639430) (lf 131952670539876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608643239) (lf 1035930175990972474) (lf 128108608643239) (lf 128108608643239)) (node (lf 3416479) (lf 1130500274902138922) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981061849222) (lf 8855419023669752184856) (lf 7969903271426765963326) (lf 1035927981061849222)) (node (lf 16040714443) (lf 94566456524844) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 117654858416200) (lf 62129454063665) (lf 62129454063665)) (node (lf 126455112589414) (lf 7969732104954111623176) (lf 126455112589414) (lf 126455112589414))))) (node (node (node (node (lf 1204359) (lf 819754097556504628) (lf 7305766411889671651336) (lf 1204359)) (node (lf 58827831877675) (lf 981877088213221404) (lf 8781560015069509140550) (lf 58827831877675)) (node (lf 1080978823360118928) (lf 8264979113515059462196) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056403) (lf 954875278302806092) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 117656804573256) (lf 7305586274501646270484) (lf 1695889)) (node (lf 12550824099) (lf 1035913684658733084) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 1080962875072053300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162395) (lf 8855473100950141190230) (lf 3162395) (lf 3162395))) (node (node (lf 118209782161559) (lf 1080990363466727526) (lf 7305793441184017317910) (lf 118209782161559)) (node (lf 1581121) (lf 116559507521608) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1035927976699265078) (lf 1843297) (lf 1843297)) (node (lf 3424599) (lf 1130493676355878932) (lf 3424599) (lf 3424599))) (node (node (lf 123158188490904) (lf 819738702179123224) (lf 7969885243834116915238) (lf 123158188490904)) (node (lf 48933703852041) (lf 8043600165833586163756) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282160193960349040712) (lf 8855392024062220468288) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 963853892201398296) (lf 1130517868430622782) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 2483134469) (lf 1080962875676033076) (lf 8781541966586139164680) (lf 2483134469)) (node (lf 97318390292645) (lf 8043591149838238384156) (lf 8781650096957661364312) (lf 97318390292645)) (node (lf 14698569875) (lf 98962757976116) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 8855446073854818779212) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 981896878281670732) (lf 7969786154746709934100) (lf 1812111379)) (node (lf 4228309015) (lf 819754099502661684) (lf 4228309015) (lf 4228309015)) (node (lf 15101272279) (lf 8265006136212335362102) (lf 15101272279) (lf 15101272279)) (node (lf 3309873) (lf 119855224012890) (lf 3309873) (lf 3309873))) (node (node (lf 10268893333) (lf 702645113209454616) (lf 8191327228716233981974) (lf 10268893333)) (node (lf 14161633475) (lf 1080976072030158924) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764496) (lf 8486367067296275890234) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3514795) (lf 1130496975293464602) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 963853888912949272) (lf 7453340383171314171946) (lf 1351717)) (node (lf 981896882577490058) (lf 1035922479140896812) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 925797) (lf 1008911878103760960) (lf 925797) (lf 925797)) (node (lf 954848892238331932) (lf 7453115184498247565320) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1368199) (lf 1035927979182309430) (lf 6493920523659648335884) (lf 1368199)) (node (lf 516135) (lf 864776897073512476) (lf 516135) (lf 516135)) (node (lf 972894631594852500) (lf 954862083760619572) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1720444884563509310) (lf 981901274113589332) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801155093) (lf 116557561708628) (lf 8781587009179482718228) (lf 46732801155093)) (node (lf 3691421721) (lf 100066833006646) (lf 3691421721) (lf 3691421721)) (node (lf 121510733373595) (lf 8043699250522946633782) (lf 121510733373595) (lf 121510733373595)) (node (lf 3506491) (lf 1080990361923174502) (lf 3506491) (lf 3506491))) (node (node (lf 120409073885339) (lf 92369178312728) (lf 7305658340891777351716) (lf 120409073885339)) (node (lf 954875284410613892) (lf 1008926174573494362) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616103) (lf 963872581550260282) (lf 61029942616103) (lf 61029942616103)) (node (lf 3285391) (lf 1130514568150859812) (lf 3285391) (lf 3285391))) (node (node (lf 810742502202318980) (lf 954846691000483864) (lf 7969930285327948841008) (lf 810742502202318980)) (node (lf 121509793800333) (lf 954857687458938924) (lf 121509793800333) (lf 121509793800333)) (node (lf 16108085478) (lf 112157300195400) (lf 16108085478) (lf 16108085478)) (node (lf 105564391661632) (lf 7453160220494521352200) (lf 105564391661632) (lf 105564391661632)))) (node (node (node (lf 1400971) (lf 105562444988480) (lf 7674521151578461880332) (lf 1400971)) (node (lf 1080969475564863656) (lf 8486466129995403804700) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 119311441748167) (lf 8855419039062914973748) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 8265123247394833252438) (lf 3195149) (lf 3195149))) (node (node (lf 99516339626117) (lf 119856096591962) (lf 8781397859094644441110) (lf 99516339626117)) (node (lf 1126004372998013082) (lf 102265856491578) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832803997) (lf 8265105215404137693238) (lf 14832803997) (lf 14832803997)) (node (lf 3162443) (lf 1130517864806744072) (lf 3162443) (lf 3162443))) (node (node (lf 14832345237) (lf 8264952076524132401176) (lf 7453277330577507614758) (lf 14832345237)) (node (lf 48933166964805) (lf 131952670539882) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288199) (lf 102263037968442) (lf 135805324288199) (lf 135805324288199)) (node (lf 3441023) (lf 1130514568553513002) (lf 3441023) (lf 3441023))) (node (node (lf 97318121824393) (lf 1008889886529028120) (lf 8781650082664010203198) (lf 97318121824393)) (node (lf 8781650092566125297862) (lf 94566456573996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789224625) (lf 119855223881800) (lf 132506789224625) (lf 132506789224625)) (node (lf 131952670728304) (lf 7231871349203642138632) (lf 131952670728304) (lf 131952670728304)))))) (node (node (node (node (node (lf 548869) (lf 94567328710700) (lf 8191102041038283653128) (lf 548869)) (node (lf 128104447385737) (lf 1080947480969642008) (lf 8781541999571487998020) (lf 128104447385737)) (node (lf 62128917192777) (lf 7527091336166825705524) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506722107568) (lf 126450683117640) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1207006483456303108) (lf 105562176782400) (lf 7010528436916257636364) (lf 1207006483456303108)) (node (lf 3691421747) (lf 981870487788011548) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 8855446060660679245876) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178773) (lf 981902374967394390) (lf 3178773) (lf 3178773))) (node (node (lf 7822122132367603810436) (lf 1080987064931844192) (lf 8191120063133374562326) (lf 7822122132367603810436)) (node (lf 4362592315) (lf 918839888374759488) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701915) (lf 963870384271835190) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211601) (lf 1130485979237498892) (lf 3211601) (lf 3211601))) (node (node (lf 12953297049) (lf 810731504266543128) (lf 7969849215037097885734) (lf 12953297049)) (node (lf 44535120453641) (lf 7896017206044386557996) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394310) (lf 105561572573248) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 92369178386456) (lf 1130534359763107882) (lf 92369178386456) (lf 92369178386456)))) (node (node (node (lf 1597579) (lf 954862086377865268) (lf 7305793433487435923464) (lf 1597579)) (node (lf 94569476931722) (lf 92369446748188) (lf 8191327255104513048646) (lf 94569476931722)) (node (lf 6107603027) (lf 7896071253637961613364) (lf 6107603027) (lf 6107603027)) (node (lf 1126035161941164210) (lf 963882477154910284) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187981) (lf 9060515912) (lf 8559964871516177481748) (lf 1187981)) (node (lf 3557072917) (lf 819749701456150572) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348809) (lf 8043618185729653817398) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391773) (lf 8486511200076538052698) (lf 3391773) (lf 3391773))) (node (node (lf 963870385950048390) (lf 9329164394) (lf 8560172038198548529174) (lf 963870385950048390)) (node (lf 1597507) (lf 126455112319048) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 8855473083357955145782) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359067) (lf 1130493676490096662) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 837753100688637976) (lf 8191264187117543702566) (lf 2885984291)) (node (lf 1663051) (lf 8855256905078282829868) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 963875880487796800) (lf 132506789404841) (lf 132506789404841)) (node (lf 83572212662296) (lf 1130514570432561222) (lf 83572212662296) (lf 83572212662296)))) (node (node (node (lf 10000343173) (lf 864791193073483830) (lf 8781587002582412951560) (lf 10000343173)) (node (lf 96768634470564) (lf 810733703289798684) (lf 96768634470564) (lf 96768634470564)) (node (lf 1531272257522515988) (lf 7822338320538517733428) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2015464) (lf 1035940071595622476) (lf 2015464) (lf 2015464))) (node (node (lf 12013707411) (lf 112159515197516) (lf 7305793440084505690132) (lf 12013707411)) (node (lf 100617327796375) (lf 954862088324022324) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368537) (lf 864791192469504054) (lf 14564368537) (lf 14564368537)) (node (lf 3506485) (lf 123153758847072) (lf 3506485) (lf 3506485))) (node (node (lf 119307280507017) (lf 864783497632940056) (lf 6272640667264605274138) (lf 119307280507017)) (node (lf 46734412161093) (lf 1035944473802883156) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 102261292859450) (lf 15504007363) (lf 15504007363)) (node (lf 3359079) (lf 1130517866014703642) (lf 3359079) (lf 3359079))) (node (node (lf 95119098552483) (lf 1080947480969412632) (lf 8781541985277836836906) (lf 95119098552483)) (node (lf 44535388921869) (lf 918828888695078956) (lf 44535388921869) (lf 44535388921869)) (node (lf 630829) (lf 1035933474525855808) (lf 630829) (lf 630829)) (node (lf 1035913685262712860) (lf 7231790284410349322248) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 145140366778372) (lf 100064887291958) (lf 7674512144379207122956) (lf 145140366778372)) (node (lf 1369155863667154988) (lf 918820092602056732) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 52232775721031) (lf 8043744285419708792884) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 8855446078252865290324) (lf 3227907) (lf 3227907))) (node (node (lf 83418980840616371454885892) (lf 117656804687958) (lf 8191048005539336503318) (lf 83418980840616371454885892)) (node (lf 171528109342744) (lf 1008906383364194358) (lf 171528109342744) (lf 171528109342744)) (node (lf 9224371956933029609626) (lf 8855355989767643299894) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 1130484879457419272) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 8264916047727113371672) (lf 8781532974780047196196) (lf 8043618171440365453450)) (node (lf 1468229558448218178) (lf 123156577419360) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 65427854647335) (lf 1008908577824047162) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473779) (lf 1130512369261789222) (lf 3473779) (lf 3473779))) (node (node (lf 100616656707747) (lf 963853889852588056) (lf 7969876249829001691198) (lf 100616656707747)) (node (lf 990906280989720716) (lf 981879283881033772) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 116555346772040) (lf 1974385) (lf 1974385)) (node (lf 116559507972180) (lf 8781325793804024987656) (lf 116559507972180) (lf 116559507972180))))) (node (node (node (node (lf 1161964990027153412) (lf 963864887586111532) (lf 7010528434717234380808) (lf 1161964990027153412)) (node (lf 8560081976655523119240) (lf 83571340296216) (lf 8191327254005001420868) (lf 8560081976655523119240)) (node (lf 123709085573325) (lf 8264961099116549947444) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 126450951569480) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 1080969472745799744) (lf 7969786150348663422988) (lf 112711552966797)) (node (lf 12282405043) (lf 8855446047466539712540) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 1080962874132430900) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293461) (lf 8855446079352376918102) (lf 3293461) (lf 3293461))) (node (node (lf 7822230220957885309060) (lf 126453166162020) (lf 7305766419586253045782) (lf 7822230220957885309060)) (node (lf 8523341883) (lf 1008911880922333248) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195727) (lf 981884781439172662) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391829) (lf 1130496974353940492) (lf 3391829) (lf 3391829))) (node (node (lf 15101075613) (lf 7527091320773662916632) (lf 7305793449980110340134) (lf 15101075613)) (node (lf 48933703852101) (lf 8486313016404165951532) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 8855355995265201438784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 810731505138958360) (lf 1130517867491098672) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 7158066364012550996100) (lf 1008905281637974068) (lf 8191237149027105013768) (lf 7158066364012550996100)) (node (lf 1417261) (lf 774704904928591900) (lf 8781650087062056714310) (lf 1417261)) (node (lf 14698586323) (lf 864790091615698996) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 963882478899740748) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 9329000520) (lf 7305658332095684329492) (lf 11879456905)) (node (lf 12148162708) (lf 963864889532268588) (lf 12148162708) (lf 12148162708)) (node (lf 53332287332377) (lf 837769593363054646) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195173) (lf 119853881786458) (lf 3195173) (lf 3195173))) (node (node (lf 48929945346069) (lf 702645109585575960) (lf 8191246163922941165590) (lf 48929945346069)) (node (lf 13356277955) (lf 954875282463555660) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 1080963974583681078) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539291) (lf 1130507970141470742) (lf 3539291) (lf 3539291))) (node (node (lf 15235063971) (lf 8265006119719660945432) (lf 8191291208715307974694) (lf 15235063971)) (node (lf 1486246156249423938) (lf 864785691287486508) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 7181262891) (lf 8486484164185122619456) (lf 7181262891) (lf 7181262891)) (node (lf 83571944439832) (lf 1130525566220091472) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 11074117765) (lf 954863185621057590) (lf 8560289124092278980616) (lf 11074117765)) (node (lf 401451) (lf 7896026204447548293148) (lf 401451) (lf 401451)) (node (lf 117112149942421) (lf 8486421107193269551156) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 1080976069211586636) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 1008922874092453972) (lf 8191237155624174780436) (lf 12013756563)) (node (lf 855784546461073558) (lf 98967321608244) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909840411) (lf 1008906378532159542) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227961) (lf 1080987064327864416) (lf 3227961) (lf 3227961))) (node (node (lf 14563877001) (lf 963862689435271192) (lf 7010528444612839030810) (lf 14563877001)) (node (lf 97926681079912863791333380) (lf 981902377785966678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806309) (lf 918836585679126586) (lf 6778806309) (lf 6778806309)) (node (lf 3228009) (lf 1130534358689366042) (lf 3228009) (lf 3228009))) (node (node (lf 99517145063557) (lf 918817893578801176) (lf 8781559999676346351658) (lf 99517145063557)) (node (lf 121510062301387) (lf 918828890439909420) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826572574827) (lf 105561572851776) (lf 69826572574827) (lf 69826572574827)) (node (lf 94569275416620) (lf 8191020976244990836744) (lf 94569275416620) (lf 94569275416620)))) (node (node (node (lf 6198790635083801870468) (lf 981886982677020730) (lf 8781316788803793485836) (lf 6198790635083801870468)) (node (lf 106114751766673) (lf 954848889621086236) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470487) (lf 963869283418030132) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178761) (lf 116556689080404) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 1080981567373705302) (lf 7010510428015306260502) (lf 117108525670547)) (node (lf 1414164371814629418) (lf 1080963977402253366) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 8265096208204882935862) (lf 14832853205) (lf 14832853205)) (node (lf 3211591) (lf 1130494775062216712) (lf 3211591) (lf 3211591))) (node (node (lf 156132597514260) (lf 6715425574329711493144) (lf 7969930278730879074340) (lf 156132597514260)) (node (lf 127008023044291) (lf 123156577632352) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118569510) (lf 102261695742010) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3449251) (lf 1130525563401519142) (lf 3449251) (lf 3449251))) (node (node (lf 1035920284480454790) (lf 8265123213309972791320) (lf 8191246185913173721150) (lf 1035920284480454790)) (node (lf 16040730831) (lf 1035922479141126188) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 1008923970718318664) (lf 62129856716849) (lf 62129856716849)) (node (lf 123156577706080) (lf 6493992579054663139336) (lf 123156577706080) (lf 123156577706080))))) (node (node (node (node (lf 1335429) (lf 1035922481624170540) (lf 7305703361494888349704) (lf 1335429)) (node (lf 1400875) (lf 864783497901375516) (lf 8781650085962545086532) (lf 1400875)) (node (lf 132505178579089) (lf 8855256909476329340980) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 131949851967560) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 112159246352456) (lf 5682272796012252938260) (lf 7527046286980775231620)) (node (lf 12550856883) (lf 85770363502620) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 1035926878798266420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 1080981565830103126) (lf 3277079) (lf 3277079))) (node (node (lf 1252047977019793426) (lf 9060728932) (lf 8191210135125922136086) (lf 1252047977019793426)) (node (lf 12886466746) (lf 1080969474960392256) (lf 12886466746) (lf 12886466746)) (node (lf 123160269373646) (lf 8486511180285328752694) (lf 123160269373646) (lf 123160269373646)) (node (lf 3539285) (lf 1130525561656688652) (lf 3539285) (lf 3539285))) (node (node (lf 15101075601) (lf 8264961083723387158552) (lf 8191237165519779430438) (lf 15101075601)) (node (lf 48933166948361) (lf 7527091331768779194412) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 954868680830386240) (lf 57731273498697) (lf 57731273498697)) (node (lf 918817895927611416) (lf 1130534360165761072) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 2483101701) (lf 1035926879670681652) (lf 7969885227341442498568) (lf 2483101701)) (node (lf 3020251149) (lf 7527082315773431414812) (lf 8560262142076933308496) (lf 3020251149)) (node (lf 14430134467) (lf 954862082686779444) (lf 14430134467) (lf 14430134467)) (node (lf 2023655) (lf 981896877409255500) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 954875280248963148) (lf 7231916391796985692180) (lf 14027202705)) (node (lf 4228309043) (lf 1035922483570327596) (lf 4228309043) (lf 4228309043)) (node (lf 12691792317210438467608) (lf 7822284278442500816950) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3309863) (lf 8855473103149164445786) (lf 3309863) (lf 3309863))) (node (node (lf 1677893641) (lf 8486204919017992585240) (lf 8191291199919214952470) (lf 1677893641)) (node (lf 13624729795) (lf 112161461141580) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 8043645209526441345082) (lf 15101305049) (lf 15101305049)) (node (lf 3408225) (lf 1130525562327777302) (lf 3408225) (lf 3408225))) (node (node (lf 12013887651) (lf 864774699795087384) (lf 8781650069469870669862) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 864785693569187884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 876645) (lf 1008911876358930496) (lf 876645) (lf 876645)) (node (lf 810733704162213916) (lf 6272523563778688778248) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 13221798021) (lf 100064618643510) (lf 6051198665889813790732) (lf 13221798021)) (node (lf 352295) (lf 819740902544556060) (lf 352295) (lf 352295)) (node (lf 121510330671253) (lf 7896161325630509187124) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438225983) (lf 8855401042256591503444) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801122323) (lf 116557561544788) (lf 8560181044298291658772) (lf 46732801122323)) (node (lf 1107989974220062870) (lf 98967321821236) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558295504352788506) (lf 100064014434358) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391803) (lf 131948912394340) (lf 3391803) (lf 3391803))) (node (node (lf 50031738707987) (lf 1035920283473330200) (lf 7969849208440028119066) (lf 50031738707987)) (node (lf 954875284410613892) (lf 117659019329622) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134550210374361710628) (lf 954865384040333370) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3457387) (lf 1130507971080994852) (lf 3457387) (lf 3457387))) (node (node (lf 774711505958748292) (lf 8043735262827291246616) (lf 7674737344151785357360) (lf 774711505958748292)) (node (lf 121510062301381) (lf 8486457131592242069548) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324327) (lf 981896874993221704) (lf 69826438324327) (lf 69826438324327)) (node (lf 100066833555510) (lf 7010438362724686807048) (lf 100066833555510) (lf 100066833555510)))) (node (node (node (lf 756688309946753158) (lf 102263910383674) (lf 7010438364923710062604) (lf 756688309946753158)) (node (lf 132504104607913) (lf 954848891365916700) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511405016791359471638) (lf 981883681524891700) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293449) (lf 1080980466318524500) (lf 3293449) (lf 3293449))) (node (node (lf 99516071190661) (lf 119856096378970) (lf 7969741119849947774998) (lf 99516071190661)) (node (lf 105015911211163) (lf 954865386858905658) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 8855392018564662329398) (lf 15101305037) (lf 15101305037)) (node (lf 3342663) (lf 1130511267736879112) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 7822230218754297856024) (lf 7305676356389798494246) (lf 86322065875085)) (node (lf 1035945575865442438) (lf 11275321444) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726957799) (lf 8855473085556978401338) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359103) (lf 1130507971483648042) (lf 3359103) (lf 3359103))) (node (node (lf 97318121824421) (lf 981868290106933272) (lf 7969930293024530235454) (lf 97318121824421)) (node (lf 14966972615) (lf 1035922479409578028) (lf 14966972615) (lf 14966972615)) (node (lf 132507192074449) (lf 1080981565829988424) (lf 132507192074449) (lf 132507192074449)) (node (lf 126455112622182) (lf 8191093033839028895752) (lf 126455112622182) (lf 126455112622182))))) (node (node (node (node (lf 1335431) (lf 837768496066019380) (lf 7453340364479616499720) (lf 1335431)) (node (lf 3959775267) (lf 1008898685977493532) (lf 7969930297422576746566) (lf 3959775267)) (node (lf 1080987069898670224) (lf 837768493851426868) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056371) (lf 8855392030659290234956) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 117657073008712) (lf 7453160227091591118868) (lf 1695883)) (node (lf 12550824083) (lf 1080949679992946716) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 837769591081353270) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 1080981565830152278) (lf 3195163) (lf 3195163))) (node (node (lf 819738705199775878) (lf 1080990363735162982) (lf 7453367393773962166294) (lf 819738705199775878)) (node (lf 4362592305) (lf 117659019165768) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018385) (lf 100062672486454) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473751) (lf 1130496974890811412) (lf 3473751) (lf 3473751))) (node (node (lf 123158188490896) (lf 8855256894083166552088) (lf 8191246172719034187814) (lf 123158188490896)) (node (lf 57729796874249) (lf 8264961094718503436332) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 954868682575216704) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 963853892469833752) (lf 1130522266477199422) (lf 963853892469833752) (lf 963853892469833752)))) (node (node (node (lf 4630618117) (lf 1080962875944468532) (lf 7674755336560062316552) (lf 4630618117)) (node (lf 97318390292621) (lf 810733701544968220) (lf 8781695136252470034526) (lf 97318390292621)) (node (lf 1744981) (lf 1035926877187407924) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1035940071327170636) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 1008918476045942860) (lf 8191147083631627206676) (lf 1812127763)) (node (lf 3691307031) (lf 837768498012176436) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509721) (lf 864791190724673590) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375413) (lf 1080983765792981082) (lf 3375413) (lf 3375413))) (node (node (lf 84122774184073) (lf 774711505085366296) (lf 8781623039076013375510) (lf 84122774184073)) (node (lf 15235375299) (lf 963886879764824148) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 864793390150582330) (lf 6913040483) (lf 6913040483)) (node (lf 3375461) (lf 1130500273828397082) (lf 3375461) (lf 3375461))) (node (node (lf 55528894341157) (lf 1008889885857742872) (lf 7969849217236121141290) (lf 55528894341157)) (node (lf 981897982089117834) (lf 94565114118188) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 925773) (lf 1035933474257403968) (lf 925773) (lf 925773)) (node (lf 963856091224653852) (lf 7674476113383164837896) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 1630343) (lf 100064887128118) (lf 7010429357724455305228) (lf 1630343)) (node (lf 909351) (lf 954848888547246108) (lf 909351) (lf 909351)) (node (lf 990909030104334484) (lf 8486457135990288580660) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162371) (lf 8855419056655101018196) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 981902375571374166) (lf 8191327227616722354196) (lf 46732801187861)) (node (lf 4362526745) (lf 918834390816620598) (lf 4362526745) (lf 4362526745)) (node (lf 122610245066955) (lf 8265060179407863906358) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522875) (lf 126452293779558) (lf 3522875) (lf 3522875))) (node (node (lf 120409073868947) (lf 6641602569237720039448) (lf 7453232293481722200100) (lf 120409073868947)) (node (lf 116561924366468) (lf 119858042536026) (lf 116561924366468) (lf 116561924366468)) (node (lf 57731273252903) (lf 963872583295090746) (lf 57731273252903) (lf 57731273252903)) (node (lf 3482023) (lf 1130525563267301412) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 8855392002071987912728) (lf 8191291214212866113584) (lf 1368103)) (node (lf 990906280989769924) (lf 8043744281021662281772) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131957436235982) (lf 1080976068271767624) (lf 131957436235982) (lf 131957436235982)) (node (lf 105564391694400) (lf 7674521149379438624776) (lf 105564391694400) (lf 105564391694400)))) (node (node (node (lf 1663115) (lf 963875882433953856) (lf 7674539165976971395084) (lf 1663115)) (node (lf 1080961228892078224) (lf 963856089278496796) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441748119) (lf 981883683269722164) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 981902373222563926) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 123154362826848) (lf 6494019608349008805910) (lf 117108525670533)) (node (lf 1126002723126591642) (lf 1035930180151722042) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832738461) (lf 963870382527004726) (lf 14832738461) (lf 14832738461)) (node (lf 3195211) (lf 1130522262853320712) (lf 3195211) (lf 3195211))) (node (node (lf 14832345229) (lf 810731502521712664) (lf 7969786164642314584102) (lf 14832345229)) (node (lf 57729259987013) (lf 11275321450) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608413863) (lf 954868679756546112) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473791) (lf 1130517867088445482) (lf 3473791) (lf 3473791))) (node (node (lf 128104984289447) (lf 8855446045267516456984) (lf 7674737355146901635140) (lf 128104984289447)) (node (lf 1712209) (lf 1080958477025542188) (lf 1712209) (lf 1712209)) (node (lf 132507124957392) (lf 123152013983816) (lf 132507124957392) (lf 132507124957392)) (node (lf 11275395198) (lf 7305658325498614562824) (lf 11275395198) (lf 11275395198)))))) (node (node (node (node (node (lf 286739) (lf 918828891312324652) (lf 8560036922513145774088) (lf 286739)) (node (lf 128104984289417) (lf 83571340247064) (lf 7969930296323065118788) (lf 128104984289417)) (node (lf 1513262256791060552) (lf 7822239241346715402292) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 974931) (lf 7114358856) (lf 974931) (lf 974931))) (node (node (lf 1207006484530044932) (lf 105562445217856) (lf 7231889365801174908940) (lf 1207006484530044932)) (node (lf 3959857203) (lf 1008892085149630492) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 1008905281033994292) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195157) (lf 1008923970986836054) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957885309074) (lf 123154363039840) (lf 7305703369191469744150) (lf 7822230220957885309074)) (node (lf 69823350956091) (lf 954868685393788992) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 8265123229802647207990) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244369) (lf 1130488178260787212) (lf 3244369) (lf 3244369))) (node (node (lf 15100780697) (lf 6863008534118911098904) (lf 8191210143922015158310) (lf 15100780697)) (node (lf 57730333745223) (lf 8043591158634331406380) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394278) (lf 8043699256020504772672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 92369178419224) (lf 1130507971886301232) (lf 92369178419224) (lf 92369178419224)))) (node (node (node (lf 1335443) (lf 963869285364187188) (lf 7453367386077380771848) (lf 1335443)) (node (lf 102266125508746) (lf 7895981168451274506268) (lf 8560262136579375169606) (lf 102266125508746)) (node (lf 5704933395) (lf 8265006135112823734324) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 8486466156383682871372) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 9328951368) (lf 8191048004439824875540) (lf 11879456909)) (node (lf 1387137825643986964) (lf 94569274867756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 8264979114614571089974) (lf 53332287348761) (lf 53332287348761)) (node (lf 3440925) (lf 1008926170412744794) (lf 3440925) (lf 3440925))) (node (node (lf 1253401) (lf 131950456062064) (lf 8781532967083465801750) (lf 1253401)) (node (lf 4765294659) (lf 11275157576) (lf 4765294659) (lf 4765294659)) (node (lf 193520556769360) (lf 1035927978309894198) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391835) (lf 1130494776001740822) (lf 3391835) (lf 3391835))) (node (node (lf 11208532131) (lf 837753102030815256) (lf 8560199068592405823526) (lf 11208532131)) (node (lf 58829979623499) (lf 819749698637578284) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257833) (lf 963875881829974080) (lf 15638257833) (lf 15638257833)) (node (lf 1035911486239457304) (lf 1130517868967493702) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 11074084997) (lf 864791193341919286) (lf 8191327221019652587528) (lf 11074084997)) (node (lf 96768634470540) (lf 7084369465202851627036) (lf 96768634470540) (lf 96768634470540)) (node (lf 1531270608053633044) (lf 7896125296833490157620) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2015448) (lf 8855473095452583051340) (lf 2015448) (lf 2015448))) (node (node (lf 14161191059) (lf 963886877550231636) (lf 7453367392674450538516) (lf 14161191059)) (node (lf 105015642742935) (lf 963869287578779700) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272217) (lf 918834384642572342) (lf 15101272217) (lf 15101272217)) (node (lf 3522869) (lf 8855473106447699329120) (lf 3522869) (lf 3522869))) (node (node (lf 10268876937) (lf 92369177870360) (lf 7010510430214329516058) (lf 10268876937)) (node (lf 55530505183301) (lf 116559507701844) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 102263037689914) (lf 15504007331) (lf 15504007331)) (node (lf 3408231) (lf 1130522264061280282) (lf 3408231) (lf 3408231))) (node (node (lf 99517145063587) (lf 83571340017688) (lf 7674755355251759988778) (lf 99517145063587)) (node (lf 42336231399437) (lf 8486421102795223040044) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734147099646853164) (lf 8855473088855513284672) (lf 13429734147099646853164) (lf 13429734147099646853164)) (node (lf 85771235967004) (lf 7305577260705321746440) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1188989885655097348) (lf 864793392365174842) (lf 7969660049559096819724) (lf 1188989885655097348)) (node (lf 106114751766697) (lf 8486421093999130017820) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232775720983) (lf 8265105214304626065460) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 1035944469373681748) (lf 3285391) (lf 3285391))) (node (node (lf 99516071190675) (lf 117657073123414) (lf 6272631657866327261206) (lf 99516071190675)) (node (lf 171528109326360) (lf 100066833236022) (lf 171528109326360) (lf 171528109326360)) (node (lf 9224362949183415074970) (lf 918834387998048310) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178821) (lf 1130485978969063432) (lf 3178821) (lf 3178821))) (node (node (lf 981886983751221386) (lf 774702705502683160) (lf 7674737337554715590692) (lf 981886983751221386)) (node (lf 1468229559387750471) (lf 1035951070872649824) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 108203214782563847118798918) (lf 8486511182484352008250) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506547) (lf 1130514568285077542) (lf 3506547) (lf 3506547))) (node (node (lf 127005875314855) (lf 8486466127796380549144) (lf 8560172060188781084734) (lf 127005875314855)) (node (lf 14027448523) (lf 1008900881242652716) (lf 14027448523) (lf 14027448523)) (node (lf 7584210993) (lf 1080980466318344264) (lf 7584210993) (lf 7584210993)) (node (lf 117659019567190) (lf 6125012661583527231496) (lf 117659019567190) (lf 117659019567190))))) (node (node (node (node (lf 1106053) (lf 981879286095626284) (lf 7231889363602151653384) (lf 1106053)) (node (lf 1044928033423917192) (lf 1080947481909264408) (lf 8560262135479863541828) (lf 1044928033423917192)) (node (lf 132505178595533) (lf 819754094939258932) (lf 132505178595533) (lf 132505178595533)) (node (lf 1666396739890462770) (lf 1080990361923141704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6346382602072256233604) (lf 1080969473014235200) (lf 7305793435686459179020) (lf 6346382602072256233604)) (node (lf 12550840499) (lf 1035913683048103964) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 98964503035956) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 1008923972731666518) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 9329000548) (lf 7453340372176197894166) (lf 1237015)) (node (lf 106115691405495) (lf 105564391374912) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245099727) (lf 8855419040162426601526) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424597) (lf 1130500272888872972) (lf 3424597) (lf 3424597))) (node (node (lf 12953264273) (lf 7822239225953552613400) (lf 7453367402570055188518) (lf 12953264273)) (node (lf 57729796874309) (lf 810742498040643628) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 7896161332227578953792) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 819738704125280280) (lf 1130522265537675312) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1089541) (lf 98965107015732) (lf 8560172030501967134728) (lf 1089541)) (node (lf 26941055131685) (lf 6715425576528734748700) (lf 8191327257303536304202) (lf 26941055131685)) (node (lf 14295916739) (lf 8855301945472603127860) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 8265123241897275113548) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 131950455947336) (lf 7453232284685629177876) (lf 14026940553)) (node (lf 99517749035156) (lf 981879288041783340) (lf 99517749035156) (lf 99517749035156)) (node (lf 48933972287513) (lf 8855274924974350483510) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227941) (lf 1080983764853358682) (lf 3227941) (lf 3227941))) (node (node (lf 1677910025) (lf 7895909108658213191704) (lf 8560181045397803286550) (lf 1677910025)) (node (lf 13624713411) (lf 963882481718313036) (lf 13624713411) (lf 13624713411)) (node (lf 15101321433) (lf 864793387868880954) (lf 15101321433) (lf 15101321433)) (node (lf 3162463) (lf 1130514567211335702) (lf 3162463) (lf 3162463))) (node (node (lf 11476983971) (lf 864774698050256920) (lf 8560226090190170095654) (lf 11476983971)) (node (lf 1486246157188948034) (lf 7527136367765052981292) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 61030076604459) (lf 981890278997311552) (lf 61030076604459) (lf 61030076604459)) (node (lf 83572212875288) (lf 5460866824533992112136) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 13221601413) (lf 963870384875814966) (lf 8781650052977196253192) (lf 13221601413)) (node (lf 401447) (lf 819740900799725596) (lf 401447) (lf 401447)) (node (lf 121510599237829) (lf 918833287144243252) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056379) (lf 963886875201421396) (lf 2056379) (lf 2056379))) (node (node (lf 14161240211) (lf 116557293060180) (lf 8781532965983954173972) (lf 14161240211)) (node (lf 1107989974220161190) (lf 1035926881616838708) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224275530) (lf 100062269603894) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277113) (lf 126450951569508) (lf 3277113) (lf 3277113))) (node (node (lf 972861642219094152) (lf 981877087944785944) (lf 7453250302382673575962) (lf 972861642219094152)) (node (lf 117111747289283) (lf 1008923975550238806) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258181) (lf 918836587021303866) (lf 7047258181) (lf 7047258181)) (node (lf 3309929) (lf 1130494776941264932) (lf 3309929) (lf 3309929))) (node (node (lf 99517413499013) (lf 8486421091800106762264) (lf 7969849220534656024624) (lf 99517413499013)) (node (lf 114912724082829) (lf 7896161321232462676012) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 1080969472141819968) (lf 69826572574823) (lf 69826572574823)) (node (lf 98967321894964) (lf 8559955857719852957704) (lf 98967321894964) (lf 98967321894964)))) (node (node (node (lf 684626317392527492) (lf 1008908580172857402) (lf 6051207673089068548108) (lf 684626317392527492)) (node (lf 132504104607917) (lf 8486457122796149047324) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 8855401024664405458996) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 1035944469642133588) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283283) (lf 117656804900950) (lf 7231871356900223533078) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 100066833449014) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 954863183272247350) (lf 14832853197) (lf 14832853197)) (node (lf 3227975) (lf 1130496974085505032) (lf 3227975) (lf 3227975))) (node (node (lf 156132597465100) (lf 7084360455804573614104) (lf 8191291207615796346916) (lf 156132597465100)) (node (lf 963883583311200390) (lf 126455112319076) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777123) (lf 1080966172667314234) (lf 131407277777123) (lf 131407277777123)) (node (lf 3187075) (lf 1130531060959739942) (lf 3187075) (lf 3187075))) (node (node (lf 8486322021408760414342) (lf 981868288362102808) (lf 8560181067388035842110) (lf 8486322021408760414342)) (node (lf 13893198023) (lf 94565114347564) (lf 13893198023) (lf 13893198023)) (node (lf 7584161873) (lf 117654455763016) (lf 7584161873) (lf 7584161873)) (node (lf 11275395172) (lf 7305649318299359805448) (lf 11275395172) (lf 11275395172))))) (node (node (node (node (lf 1597573) (lf 94567328989228) (lf 7969786148149640167432) (lf 1597573)) (node (lf 3959791659) (lf 954855490448949276) (lf 8781695121958818873412) (lf 3959791659)) (node (lf 1080987069898670284) (lf 819754096684089396) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023603) (lf 954875277900152908) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 112159514787912) (lf 7010438369321756573716) (lf 1187979)) (node (lf 12282388643) (lf 1035913683316555804) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 1080962874132480052) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 117656200708182) (lf 3293463) (lf 3293463))) (node (node (lf 1252047979033067543) (lf 9329164388) (lf 8560145016600784257046) (lf 1252047979033067543)) (node (lf 12886466742) (lf 105564391587904) (lf 12886466742) (lf 12886466742)) (node (lf 123160269340878) (lf 8855446061760190873654) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359063) (lf 1130485979774369812) (lf 3359063) (lf 3359063))) (node (node (lf 105563586494608) (lf 819738701776470040) (lf 7453376409769309945894) (lf 105563586494608)) (node (lf 57729259970569) (lf 7822239236948668891180) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243913) (lf 8486457142587358347328) (lf 62129454243913) (lf 62129454243913)) (node (lf 954846692946640920) (lf 1130512370872401982) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 4630585349) (lf 98965107064884) (lf 8191246156226359771144) (lf 4630585349)) (node (lf 26941055082509) (lf 7822230220953321111580) (lf 8781623070961850581072) (lf 26941055082509)) (node (lf 14430134419) (lf 963869282075738164) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 1008918473428697164) (lf 2023639) (lf 2023639))) (node (node (lf 1204243) (lf 963882479503720524) (lf 7305703368091958116372) (lf 1204243)) (node (lf 3691405351) (lf 94569275146284) (lf 3691405351) (lf 3691405351)) (node (lf 123709622509781) (lf 7896071254737473241142) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162411) (lf 1035947769519194202) (lf 3162411) (lf 3162411))) (node (node (lf 5972893717) (lf 702645111867277336) (lf 8560226081394077073430) (lf 5972893717)) (node (lf 14161600707) (lf 1035940075756372044) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 8265006138411358617658) (lf 15101305041) (lf 15101305041)) (node (lf 3440993) (lf 1130493676758532122) (lf 3440993) (lf 3440993))) (node (node (lf 15235113123) (lf 918817891968155672) (lf 7453277332776530870314) (lf 15235113123)) (node (lf 927853687049044106) (lf 8855301941074556616748) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 876621) (lf 8486511185782886891584) (lf 876621) (lf 876621)) (node (lf 85770967253020) (lf 6493884492663606050824) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1122439) (lf 100064887078966) (lf 6124985642184786214924) (lf 1122439)) (node (lf 516139) (lf 837755299309240348) (lf 516139) (lf 516139)) (node (lf 990910679573217476) (lf 8043735278220454035508) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1720444884563640414) (lf 963886876946251860) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29139004497941) (lf 1080980467862077524) (lf 7674755343157132083220) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 837769597523804214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 7822338321638029361206) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440955) (lf 8456585316) (lf 3440955) (lf 3440955))) (node (node (lf 1270046982634954770) (lf 92369178148888) (lf 8781505947684724785178) (lf 1270046982634954770)) (node (lf 112163408068740) (lf 1080981569588297814) (lf 112163408068740) (lf 112163408068740)) (node (lf 1892455) (lf 8043744288718243676218) (lf 1892455) (lf 1892455)) (node (lf 3506539) (lf 1130511269615927332) (lf 3506539) (lf 3506539))) (node (node (lf 810740302977712260) (lf 954846690597830680) (lf 7969885249331675054128) (lf 810740302977712260)) (node (lf 114912724033677) (lf 954857686116761644) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960551) (lf 112156897542216) (lf 7449960551) (lf 7449960551)) (node (lf 102265856778298) (lf 7231799291609604079624) (lf 102265856778298) (lf 102265856778298)))) (node (node (node (lf 1155211) (lf 102263910547514) (lf 7231799293808627335180) (lf 1155211)) (node (lf 132504104607889) (lf 8043744272225569259548) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215052822) (lf 8486484157588052852788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326217) (lf 116556689129556) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235077) (lf 119856096428122) (lf 8191102048734865047574) (lf 117108257235077)) (node (lf 1126004372998078634) (lf 963872586113663034) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304989) (lf 954863185017077814) (lf 15101304989) (lf 15101304989)) (node (lf 3408201) (lf 1130512367248523272) (lf 3408201) (lf 3408201))) (node (node (lf 121506572230805) (lf 7896017195049270280216) (lf 7453250308979743342630) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 126455112351846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 1035930177333149754) (lf 131407277777095) (lf 131407277777095)) (node (lf 3383707) (lf 1130511270018580522) (lf 3383707) (lf 3383707))) (node (node (lf 92919941079177) (lf 1008889886126374936) (lf 8191327250706466537534) (lf 92919941079177)) (node (lf 16040714439) (lf 8855473077860397006892) (lf 16040714439) (lf 16040714439)) (node (lf 132507192074417) (lf 117656200593480) (lf 132507192074417) (lf 132507192074417)) (node (lf 11275395178) (lf 6272640657369000624136) (lf 11275395178) (lf 11275395178))))) (node (node (node (node (lf 1597575) (lf 98965106786356) (lf 7674701293364533772296) (lf 1597575)) (node (lf 7181131819) (lf 92369446535196) (lf 8191291226307494019142) (lf 7181131819)) (node (lf 1080987069898653840) (lf 837768495193604148) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859795) (lf 954875279644983372) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 119855827861576) (lf 7674521155976508391444) (lf 1695879)) (node (lf 1482805) (lf 85770363551772) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 7527109351664846848054) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 117656200757334) (lf 3244315) (lf 3244315))) (node (node (lf 963853893275631750) (lf 126452897923174) (lf 7674728322658879438870) (lf 963853893275631750)) (node (lf 175926223028272) (lf 119858042454088) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 1080963973644058678) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490135) (lf 1130500273425743892) (lf 3490135) (lf 3490135))) (node (node (lf 123158188458128) (lf 819738703521300504) (lf 8560181054193896308774) (lf 123158188458128)) (node (lf 57730333745161) (lf 819749696892747820) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621357445551800392) (lf 8043744292016778559552) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 981868290710913048) (lf 1130525565012131902) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 2483200005) (lf 98965107228724) (lf 7969930263337716285448) (lf 2483200005)) (node (lf 95119232770189) (lf 8486313007608072929308) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 98963160629300) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 112157300392012) (lf 16577650871) (lf 16577650871))) (node (node (lf 82814444134824463330082835) (lf 112159246549068) (lf 8781442893991406600212) (lf 82814444134824463330082835)) (node (lf 7986405415) (lf 864790095776448564) (lf 7986405415) (lf 7986405415)) (node (lf 14564384921) (lf 8486367065097252634678) (lf 14564384921) (lf 14564384921)) (node (lf 3391797) (lf 1035951066443448416) (lf 3391797) (lf 3391797))) (node (node (lf 119307280507029) (lf 810740302104395800) (lf 8560289131788860375062) (lf 119307280507029)) (node (lf 8338874188302428700867) (lf 981901278274338900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 918836583665827898) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 1130507970409906202) (lf 3391845) (lf 3391845))) (node (node (lf 10773132750418740527108) (lf 83569595187224) (lf 8781505956480817807402) (lf 10773132750418740527108)) (node (lf 1679437) (lf 1080958476085690412) (lf 1679437) (lf 1679437)) (node (lf 925741) (lf 105560230625344) (lf 925741) (lf 925741)) (node (lf 963856091493089308) (lf 5534689829625983565832) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 1122313) (lf 1080963975187660854) (lf 7231790286609372577804) (lf 1122313)) (node (lf 909375) (lf 85768618442780) (lf 909375) (lf 909375)) (node (lf 990910679573102740) (lf 954862084163272756) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3187075) (lf 981901275455766612) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122309) (lf 981902375839809622) (lf 8781650059574266019860) (lf 46732801122309)) (node (lf 4362510361) (lf 954863187835650102) (lf 4362510361) (lf 4362510361)) (node (lf 122610245066907) (lf 918834386253217846) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 1080990362862747750) (lf 3350935) (lf 3350935))) (node (node (lf 837755303000948874) (lf 7084324427007554584600) (lf 7453250307880231714852) (lf 837755303000948874)) (node (lf 1630279) (lf 1035947772337766490) (lf 1630279) (lf 1630279)) (node (lf 61029808365607) (lf 981886980059775034) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359091) (lf 1130496976098770982) (lf 3359091) (lf 3359091))) (node (node (lf 56628540137507) (lf 954846692342661144) (lf 8191327243009885143088) (lf 56628540137507)) (node (lf 936861435992506508) (lf 963864884968865836) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16108085454) (lf 112158642372680) (lf 16108085454) (lf 16108085454)) (node (lf 11275395144) (lf 7969669054559328321544) (lf 11275395144) (lf 11275395144)))) (node (node (node (lf 1155085) (lf 963875882702389312) (lf 7231871351402665394188) (lf 1155085)) (node (lf 1080969475564863632) (lf 8855401011470265925660) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110881991) (lf 1008905279289163828) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260685) (lf 8486484176279750525014) (lf 3260685) (lf 3260685))) (node (node (lf 117110136348821) (lf 123154631262304) (lf 7010528442413815775254) (lf 117110136348821)) (node (lf 9224227823600260169882) (lf 102265856540730) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8265136760400524181660) (lf 8486466144289054965814) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244363) (lf 1130525561388253192) (lf 3244363) (lf 3244363))) (node (node (lf 121506572181645) (lf 8486313005409049673752) (lf 7231979452087373643814) (lf 121506572181645)) (node (lf 40136939708425) (lf 131952670654576) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 105559827742784) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506559) (lf 1130522265135022122) (lf 3506559) (lf 3506559))) (node (node (lf 128104447402121) (lf 1008889887871205400) (lf 7969885260326791331908) (lf 128104447402121)) (node (lf 53331750395977) (lf 6863008549512073887796) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124957360) (lf 123152416637000) (lf 132507124957360) (lf 132507124957360)) (node (lf 11275427966) (lf 7453232278088559411208) (lf 11275427966) (lf 11275427966)))))))
set_option maxRecDepth 524288 in
private def p33937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd432d5363809a023a934d33104a649a29b0c5cd1d6d4d7e03b8043011d4d763278d770b9a35ca9acc651008601140c043cf87ce0f3a9a9c76b0ddd1ad635a87310de50f3e03b864d079d4cd6195846f06d14a66013822aa4d34cc40f48f5b84ba3d820edc07903b52e36022929883d307a49a6932d26622e341298f729eb302dc05e93191e753d5e02392689e37011c0384b8d84b24cc25bbc04500e51aee03e83e7014119a63278caf174a086c69446678ed61a4a32fcdcf1b9617546e341e9814a07a40268077268e016c998864f062a0c64050831b058e4d5c32f46638cd21aea32fc2b30c9a094c79e8f731e5602f432f92a307d20fd47c586011f1a3e442d784cd1d722d842f481f91f25197e7c4866303ee07e47788f93025e15641c581130d1e1a5432f86670cda1bc4033800506c9198e0d3805b00e23bc409781130d1e197c36482e1053e075a0f4c077268e016c998864f0c3a09140f4831506320acc16382ab014a02849ab893d16ee198c5c682a504a63c7a5c6caa317222e3c0f385d517192dde122893d063601dc7ac8b770c02103c0498f1b1e4a3cdc05e8f569e3708bc79d8f291e363c725bbc245127a1874155831b1eb22ddc3314f599e7a3d4c7958f1f1e3702f478d493d80ee05e449e4f1b854a04ac170811315fa1b225bbc077045e3cec79480bd1e36023c017804b00863c745bb8eee9e3705e40c28f1d054a04ac4c089830b9a2612331c24500ee187430d8f251e6e3d4405e8f570126023c1df817901a23c6c0d6812b064a0ec40898f5b0d2216bc33186fd07593d5e017804b00863c6c7758b7782564cd257ec76f0d1d0f5e237811883d3193c0f481e5063107a600a8077268e091402d93310c9e187499382c703d20aac9a983d715fa3d4479480a5011e0c540bc81851e3a0a94095893e87af4d4c015801500ee2ddc5be8ad10b9e2dec30080a90126103c1eb807106e22c9c7ab81bd16e13d5e7ab8eeb06fe3d6257ec64f04362c042ea8afca6a72adc55c85d515694d1e3279358a663193c9a3935300ee4cc47ca9343048a4d660d7822a9f2b4d649a18f94a6b7099c0385359849e3dc2998d353268e09047ca823f049a3e12359d3310d654d5e0b9933c80df015c037535580ae01b29a9d34726a34d0c9a6534f8ee21a729a6c64f048e092c9a4c07b26914d2e1259349835208aa9a3d32d1f0a4d0c1268f94a68b1dbc37553438c9e4d061908314a67f010c038533d8c9e193499dc07902c54ce630e861100b2016c1699326a66f030408e533582260184999c68f26631dbc336532f8ee21a1a996c64f265701ec11343cf879e0ee2945c07d25154ca60c480a0956319a435a47518ee61d420edc64f0c9a2ac20e9c1d3002a076a558c0c902cd24f6025808e892b193430d861115722abc49e85090a0a2ab455884bd09294c9e3278318a64b016c991c1a703d501ce02b8072a6431844322531f80b6069c0f6531d8092496a98dc0ab00d94c66327864d262f01e40b3531587ea1462989c4c10c8d4c463278314a61f09d42ff860507da178a986c4f908ad4c2e25c8646836706c40d98624a613169c322530784ea1812982c11b05a54c0e0a9816c8d7f1dcc35f530181e24be297fc0b303394bf62d48278a5f718bc1b08470a5f30a3415652f78c72191a97ac7750cd64bce3998520a5e3168c32252efa5ae1482976c1ab00594bae15983168dc319ac37052e98a42108c39b92e78e1e1112972c637097e191a971c04d03a94b7621584b925b94b86316865aa5bf03c496d52dd81fe116296dc28f05594b6628f92d78e1a1dcc39a52d589f603cc22c52d381f20ab2968c42508894b3e2118444a59b13bc32952cb8b9e0d8491147638ec6183a353c6a70e1f1db438752c987d64b1e05980a0a58b168c961c6350c894b06395873b0db54afe38592bd8eee1c92321c5a30c854aee23892b98e161c5e3bb87168d831db4360427784ee02822a4c0270052152295bc633094e107e0888472882f105c04d841ea56b1284959c42308854ac6009802906a94abe849823723a54ab617e92ab80f606a411252a980ae02b4100806ca54f015c1028072a54b13d40cc52a380fa0fbc19a83bca54304ec0608102a53f4a7c81f838320694a7e94d9043070e40ca17ec64f05f94a7604d8198a5370e641c09038a533015c055814700dd4a5e37892958eb61a52949c5710af61892948c28f055506b604e809f005906ae0d581ad0c494a3e02e83ef06dd4a3603e8eff25170fc41de527d80ae02cc93e5289815605040cb528787f20282942c4f507c14a0e31a86488a4714142915281815605040cc527f8156015c93ec14d00dd49ee09d92798182041293bc4f507c949d6298927387d61072938c64f1af549be2d5926d8c6a191a935c057015a0804038526980ae08140385267816209fa932c6eb0ede1c0a24cc0e7039200b2249c4990c2a124a931c5370ca5498677c84cd1dfd497e0cc852b0ca50ed603e832f0769497602e832d06e1496e02b80af00e1496629883eb0a29495e02b83e906e1495602b80af00dd0ed61e583e70769494e1f4836ea4a313f4329473f8ee61cfa927c4f50ca549362c19242a4971ddc3ba5249819e0582923c42f086200b2922c28906060bb28fdd1fb23da158c8c35243835e07ca920c5030852133a91fc3610741) (ReplayFast.packedGroup 6 0x59c0b180270026030c78b82a51e4a07443928957030a2c4c18393511e591c9678b8137026a3ccc93f8ee68e1b0a7c32681dd16c22df430881db141a255c16f89a516261c2c32387770e1a1c945a380db084a3c6426880c1020e14140c68b68941b18440a18646934b19340ee8b610c22191c24e870d168e036c968470d8c9a07745b08b7d098212e45b4851327351b8678c8ee9008a4c6a349cf2326e63c5a334c71f0e761dfa32fc7730e19085e1688aea83bb085c32f866903ba26943498f870c9a193c0b38027049a08ac7ba469383b61b84349861d0c220b42370c61d0c220b4418d864f0dc24e9493846938646193c34941dd8cd2197c10b8a0d03ba3ce2506cf3f134a193c9a38a0d17562fec18383231769283630893af04891a4e3708d3c83bb197c33481dd06461a4a4d2c07b00ee091c40b46938cbe3cf43348f3f0c9e4e5c3348f3f0c3a184416786e08cd3197c10b86691e7a1a4c4b4c24f1e711a4e9c2934d00ee4d1c34946698c9a1874308864f00f2076c99393732632058c18a802705a608ac9ab81850d26091c4b48f2b02563c7a32fc217268619a430e8611134a3cfc506826b04ce1b8432f83071dc20b3c0fe81e71e963b742c98ed68cbf19a44d28f3f141a099c370826b0c3a184432f81e7059d197e2ed865f1e9928364d28f3f0cd218743088bfb060e0c2c5da8ba304ea2fe416781fd03ce3d2c5fa859317dd1b86370830306163732370cd2b060e3302369c6e10da526960ed80790cd2193430e86110c9e0b444d2826717f62e8c185816702c63cb406181851e4204ac4b449a58c3a18441688669141a33046e6830b134a3cb2506c61d0c220b443348a0d060e0c0c6954a0d8c3a184416886691e5a28349cf864d1a1a187430882ab1eaa304c15282a105be0bbc4cd86d30c8e13143bb849d19e61c2c9684a0d8c22269615e93a91ec519a630e86110c9e49c45d582671a7a4c4433481db05a232b41848f2d057a0b647b18c1d03ea0aaa334ca0d1e7d085e30e86110c9e085c9388669134a3cdc0ed9327062a0b4c13a81e71af235cc2ed93989e6f08b49968669042e3cec79b82551e713cde30e864f03ea3cdc155936b183926963348217134a4e829d2c30919594e8679f864f10ea08b430e8a0d1a7a089c79d93a727423cdc1558233183a4e9478353a7845a193c43a82271e7618743088cad274e07d41674a0da4e21874308864f06124eac65649a5a4e21874308864f03b60b4465689a51a7a0c2479682d9057a30747b193af05552696327861d0c22076c1688cad10ea19340b381630186061415689a505b63072334c2170cd228349d6536b837a35b2506c22d26d6076c938861d0c22193c19182d11a7a32b41848f87141a3dd29d6c2170cd2193c79f8f3d06464e5e18e8d3ca61f17942ed4669845a4cb43348f3b1e7a08bc1188f371e0e013432783150c9e21d4052808f030a4eb44d24669845a4cb432788750c9a076c9b98f0902c60c547958f1f025606144d24217845a1874308864f0cd24cb410b81db264e3c24169831503ce4d0c93493971ee6176c119930f03f23d4a9d6c93d1e3204d409b8ee924fe3d1a9cec62b0a0e196a10bc22d265a085c79d46698cd23cfc116936b042e3dd2506c23114194dae03c864f273928369ab8f108cd308b43278669141a0c2c492936b044e3cea9b5c925045a193c0ed936b273b08a40139318a6d70aec7944a0d8cd20c04116864d0c3a1844327939d060e283403c81db05a233040b38163044e030c0c28f2926d63c729cec66906024e740ed8a0ca747076c03c864d0c3a184432782d118260ab40618166941b08b4327932b1e7519a618086692746283418393a70c3a18449d6832319820b3c9d7c1f90c894eb6308939ea74f08b430e86111e6e08bc1198f3d1e0e0aac9d393ab859e4ea60fe8644a74b08b49d253a798264e96152893d1e3128366958a0d0602187430882cf03ea3cf4191831d1b994e8e334830b0606373450693a186020c8c0fa82b91e71283630e8f37055632640de8ed68cd30c0430e866906160c0c6e693a10556326403c864d0c9e058c0c282db14194e863088323273f080c322466983b60c049ce830703b608b430e861105a2330419182750b7e19a29cec61d0c220b44695539b8a0a3d220bac0790c9a193c01880331e223c84061817502c94e662e79330a72f4d5c7874f0983b61874308864f04c249a418c831505a6079c2ed9357261e07e4784539585120c2c177493d814a24f29c9c6dd0dca1cb4268539187da17d42ef46878d0e1dc4337538fa70a2adc2da8ab2a71b02ac0a0806ca71705040395389a4c23ba29c3c64d24b20fe430285dea70b4cb4349937ea707186430885e30bbe16942c5538187da02829bfc24d26fb093c7af537b854a06fa9bcc3f90a291a4e13092690c9e4c4418d83190566079c16385db0bc617941fb83f926ee099435c876b0d2609347accf811ef23d641eb5377849a3ca29afc0a326bd4dce06193188d6f1dbc35b4f09a6e63c2478652a7808e4a9a9bac64d1ef64a8c7bc5373846e08c47a853718ed619c29b7c64d1df24a8c77b536d8eee1b4a6e2c0b30a72067a32fcdc50cbe173c6e6536b8256266a784c22f1e114da66958d290b9e348a9b3c64f0c3a18441698318a6cb3d9c2b18fa48eeb1dc433d466b8cd6)) (q (ReplayFast.packedGroup 6 0x18442ef85e30bee162c02e80b1014201ec9dac25b1ebd4e969a18f9a9e27026c14041559e2605549d282591f454ece9a18f62a75701f432693aaa75b4d0c7cb53ab87ce02d49e383bc9e2705549d293ab176a3c4c7ba53ab82aa4e94998cfa31ee2094c12e93431ec13e8e9988fa2a74b05549d293a7976a3c629d2c15527370c047b853638062021a789d34303d11f5e12e8f66843b01f41f9864d077a007c9b185de82ab055410e87d71f02055412b8f131f3d4e66195838506c91f5e2ef81550c9e01ec9a3822704563db400e80a104e24ee210ec155013a08747cf87d71f020554789c24d274d1f5e9a393b4843b055404e821d079f095c7c04155899a05541f685df0bf249c49cc864d1e250556328864d0fae055403e93a482ab1f5c2f185df02aa0f3c2668f99277a4d0c302857926cd1f5e0aa83cf099a0fcc7cc824d27550f3e266864d0c9e1f5c2ef85e3079e01f49d683bd1eea007c18a82770c0a3dcc2bc937e879f193c7cc8f7b062a01ec9a382271ece09bc1e747d7813a0fcc7cc93b31ef5055626681550c9a4e6c1fe83ed0bbe17e493893b10fae3c4e03e83bd003e4d8a3ebc3ed0bbe17e4938864f01663c4c050805b00ba4e0c3eb4f139f16193c78953b184a23cd2938c64f00f608ac00e9270a74b4f0c1dc539b84ae133432693a9274a01f41f9801f07793c4e03b8f13048e08c440153638c9a01f49dd83b8a4e3193c03d8227045602840d493b082ab05549b1939b1f3e49c49a18bb51f2209347c05363a78a0fb432685df26c601f41dc83bd082a4f1e00f80a0a78b4d8c03e864d07e60ee432893c3877a0cbc1f2801f276d4efe117938ea6c74d8c26681551f324d9c9a18bb527333e2c1268f7aa6c71334326864f05d64e6400e8019003e027c115936282ab193c0aa939b1f3e0c6416393b5a76a3db29dcc24f1f214ed612793a7a6863e429cdc2eb1f0201ec10ed34704b63db20aac0590c9a193c266939902aa4e6c18c82c7043a0fb49e085df254617e47b383cf849e3e2a10ec05927321334328864d043a4ee49de421d80b24e6426693b482ab01649cc84cd02aa054c326835f274e4efc1fe83ed27820f3c7cc803100fa0ee41de83bf064a021433e876b0cca087400653c187da1864308864f27220c642f182c70b154efe266805927320d7c9d384cd277a01f432683f3077219441de832f07ca01649db53bd8c9e3e6418c82c704aa3d9a9d3c0590c9a4ed41f693a71ef601f41dc85df2777105405053b580b2194432693b5277301f41f983b9077a0cbc1f293b7814a02829dacf7b1f3201ec9d9d3471ece093c9d5d3431f154e6626682eb27564e6403d9347275a4e8a9d8c0a904954eb6327807b045600ac32683f307794eae17584cd06be4e9405983ed274e3dec03e80a0a74b1334328864d275201f41f983b9077a00ac19793a507c94ea67bd807b268e4e8a9d3c3ed0c32184403d93470bbe178c2fa858aa74b193c12880a10456029c7b953a384b63d9a7d3c5df1e4a3e242fc8fa6879f3e7c7cd8f11099a0f3a79acf730bf23df2797cf35099a3cba9d0d3a104ae09647cb8f251f454e865da8f751ef23c9478c539f8ed619929cbcf19272d4e6e3268f971f3e4a8c2668f98a7334dd42668f80a72f3dd412c8fa2a70b04a408a536b8b5e0eba78cc2571e314d8e1de8f7a879f0f3c7cc53379e664c6e1288f74a6333e4c2bb8f889ee33dc412e825f1ec53dc67b8825b1f451d863b987610c1d49c69b38f9e9ea70c1c56b4f4d8bf60a0276ec64d0c9e3b7418183091ac53d2e326864f197236cc1858d349e8f00d40304f3788c2146c2894f3384ae09347c34f258b06178a78cc25f1f093c5e15d8f749dbb19343278d11060e32926e6c5f70bb535ce3278f5326923dca589c1a9162534f60eb81a9048d343636f86f4998317dc1404bf580ee193c11e82268d0f1a1c0704bb580f64d1a589c64f00f608ec1144a0d8106018c4edd3710cf9044e05e8112934b10a428184d092d3140c76245d98bb21864308858507d217f249bc7790dab1dcc36a47f9815a01c23fbc6df0d011c9e03b80a704824d8a392d3431e791b8637080d701b629c2370c9db01ba24da349c49b0286124210bc059266d0776060813b023907462fc85de82c71dcc393412d8c9a187432781dd0ff204b4589816302ce030c0e88aeb05b20ab456841d183a2043c30e861105a2193c096831482c707745be864f15fe04b45898307062a3cfa096c64f042e04b479f869302c60c62349c12d03a207743fb8957025e04ac3704163842e04b479f81dd2686184430e81d1021e0b4c0f4864d16c22df43fb87f90326063c5b480a10a0a0fe47a4412d842e074432681dd16c22df43fb87f90c9e059c0b18013018606140c6818912ae2da403685050d261484098812d1dc91a4e28287350e721dcc39d87270efe1344303865a842f0744087864f03ba2bfc5be861d0c220c04185821683a3193c0ee8aff0c9a2d845be87f70c3a18440e88ad1055a0aac02887250d261c341858aeb27460b4409d80c1271a255c08f8ee902723d1c2408f490a0a2da40c684b724f51a4e0ee81d115a2187415680d30fee4d0c34993730276030479e811d058e25a2392c1dd0c9e2bfc5be8b13060e0c54386cf3f03b63cb20e8c29f0c9e077457f8b7d0ff219343868f2326ae) (ReplayFast.packedGroup 6 0x3e1a44bc3cf27911cbe1e78f328e070f3c34ed31b1ee5174e326864f05d619546b143cfa6860f3c2e98bb50d3a4e5c13085df03a23cd412b8f9a8dfb0fe41f68fac8d3b0f3c2e98bb502aa4e5c326864f07e60fb47d58f9b1a823df21e7d343079e0ff42e9805b02aa1944326869d0162028403b807d1e220f847cc86f5878a22ea34ec5d3079e016c0aa864d0c9e02c4050886d061a23ea1e7d343079d142e75d8ea70a0e3a021e7c5d3176a4e5c2e98bb502aa193432783f307ee0f3c7cb8f791a823e921e7c3f90ba62ed41e7838507e6174c02d81550a16095c7cc832b0d3a176c2f286f50ede1bac34d86fb06c60ebc230846f08ca087c7968f9d02b2050c05b811e8deb19b4381806900ca102c09381350062146c7908f1102f24a7234ec32b070a05542ab93990dd61bb43b787710cda1a7437e8065075e000410f81588a17174c5da8155070a0fcc04d864d1eea4ea419586f50bb61794285851b0a3a3dfc397866d0ede1bac1b1846f0a0e3ca45b1814304ea067a397c06900ca049c09a8031253a3c740bc8f0c8a17102c38387090e061dac36f876f0ce21a8439780650a16000418681588deb0e145da855727321bac3b7866d00d201940978139026a00bc01880371e523dfc78e8f0d1eee05e4229927a879f0f3c7cf45d3a686174c37a8f9b112e07447b848978ba61bd47cd83ed1ee11bd62e988970dea3dc27d0c0b51edd1bd62ef85f90de9225e44b8f709a830bac2d68d60912f174c1f686f584b63da22e9c6f51ec6174c6a088971ee135060aa83f507f20fc47cb8fa31f32158c19593991a821bb43fbc7710df91bd62e981550dea1fdc7b84f6f80f602821dcc07d07711fde326864f1f0a01749d893bd05d621b237ac5d307f23dc22e9c5d30fee1bd47b18f9700ba3dc42ef8f1904aa3dd237ac7f71ee20554326864f1f0a177c02e85f71e32096c7b78f5f073a1bd27b5c25b04ae3d7a78cc64f00f6089c785c271014135ee05881988fef174c3fb8f9707ee3dc26a0d36b07563dd41e28bf51e211fde2e98f7107ee096c7b245d386be174c7c28f708deb0bac6a045d38ba63d8c7b8815507e63e6419586f52732155c2ae85db0bee3e8237ac6ed0ee21bf41d583c504aa19ee7888bf51ee9174e7b8809f013a193c2e9846104ae096c7b68f5f08de11941158f271ed6009c0a1811e8ba70fcc04e83850c9e095c12d93a91ebe0cac5fa822706c63c2c11686f5078a1fdc9b1415582aa19ec98c85d31af64eac0f445d38ba6055478c935ca633174c0aa8f1926ba4e9432692589af7055478c93650ba7174c33d8f191af64c647d1933103d2094c7c35331a68619ec2e993a11af54c661fe8f250bbe178c7cb8579268618126bdcf1926620ff42e9867b1e32055444b85df0bc618142c88577263235361278f64912f0ff432686511f0a017495193b10bbe01dc2fb93431e220f847d08f99078a0e7444b45d382aa19ec78c85d31af635349d681e926c94eb60aa93aba786178a6a6c5d31e324eac6a653658c9a4d929d5cd7b0ba60d7c33d86190c22177c2f1858b0bea4e967b4824f1f194d9692c8f9a9af7174c32681550cf6145428d851908c23c641c29365176a35ec7d181e904b23dd29b2c5d30c9a055433d85150a3614642308f191a9a0e146bd45d382aa3c642e9935c9aeb0b1c18c4d4f976a193428a85190c22193c30d8f7d1eea14b418c82c7092d174e32681550cf614549d58f191a9e3c6433d81550c9a146423085150a3635d41c28d7b1f460cac1b186eb0ede1c0c2058407078a0e9c5da82590ba63c3449280a7278935ee2ef85e30bca155c6bd535d8c9a49649d24f5b8c9a0ef603e83bc9e6f4ce40504d7b86ce49942054d759e320d7c33d8f851f4609749d9467b9e3205541fa83f90cf63e5c9348f1902aa0fd49d6867b9e3205541fc83eb0cf63e6c9348f1902aa0fac9d2867b9e3205541fc8fa304b219ea1e1c3c30811352e6a58d7b0b9e35e26a7d3431f3119ee0aa83f91e3219ec6a78bb503d23dd26a7c15507f219ec78c8d4d8fae3e8a6a5c64f26ba35d23ebc2531eb519ee78c867b176a4f2a33dcf1902aa0fe47d183f107ea0fac04e86190c22163c33d8d4b0fae4f3478c93431e211f5e328807f078a0f843eb4d4b8c9e3dec9b28f99044e4d7418a826f1ae91f5e3278d4d1a9e17546a5467b9e3205540a987d70cf63cdc9e6cbf527974d0c7ba4f379e3205541fc8fa304ba3c2a3ebcf1902aa0fe47d183f10fad19ee018832b078a021433e867b0ed61dc437787051e6d4f1602d80a09f0b18643088f849e33095c78c5375a6ea177a9d5c07d0c9a0ef4197801f07724eac05080a724ed4f0e2bc9386800b001403253758bc615e43024f858bbe178c2fb858a9e6f19341c283631e6e101a78cc1551f0a19341f8807d077a00ac327822b0c9a0fc428a851b00fa0ef4197832507720efc1d293751eee4f0c1bf86eb0ede1c0c2038f7d043a3c627c2c25f1f094f0e32685190a2a11841b18389070a4f0a9d8c3f5273702c40504f8582aa4ec47c2807b268e4e6a9d8c64d07f2145428d93cb176a3c942ef85e31ef217942bc93c51f061bac1c5876f0e06102c9d853cba77a4f26128825b1ec14f1e2ef85e30aee49c430253c58c9a0fe428c846127520cac1b485570bc54f0e7be852d1efd4ef61fc93bb8c32))) (q (q (ReplayFast.packedGroup 6 0x7ec7bd80b10ca2187445d8f5104920aac13e85d9008a4d640248f1d1eee0f8c0b582a5078e28d22ecc1fb0162016c30e8611271a0b440f581f100461ae42ec93c4912f225c00e48bb83f6016c30e8611008e4c8c9c682d0912f4c842bc8dcc8faf069c0ea472f83fe191237ec3f71e49007600e86fd1a811c9693e86468e07012492a46fd803a4f2233dc67b060e339a37acd250baa4da2375c3f50b1d174e0aa8eef2712174c77f422780f6193c9a582268d731694038468b815601ba33dc64d0c9e32b465283a7193d007600e8f7083a302d41f480a08343050408e4175816a0fac050401d8c9e0ea403d822b17ea0554328861d0c22186c0e883e1003a0fe41fb81751e923d0479f8f431dd23ce47a28f070d720f1416b8f2309360b042378cd882eb0ea400e83f707f219445fa81d107c2193c03d822b042a055432686110c3605d47798f991f3619ec7cf8f970d720f142668f2d093611bc710401d8c9e01ec115801d1e32177a0bac3a900f6193c11581750d161ae49d181750c22187416b8f8501362fd40e8864f00f608ac0d0801d002a089c1168b130dd602f437a84cd26b6087237acfad1f523d7478a832b00760f14043800d273e19f2375c65107c219343278f2f1e623c141e28d491c6a0c2c66d46b9804e007430e86110c360b3c08e8125028a1242345c15504b63bb2338c2b905763c9a2d6c5ad1e850ea61d4825704aa3d8a1d4d3b51ee908663ad868a82eb0fe47c2415582ea1bac3278319058e0c545da805b0c9a1bd403c933d26e605a41d481e926ae06240c2934d01421ae437e8155049a4e3c78e87031ae63c24094894e82ab05540968f1f1ee63c3c3388f8d006604a410c838514191bf69bb8f2a8deb05d40aa8f3b049a1c92375c1750c3a184432783190dd6076c16946eb82ea055479c824f0e490ea69a18175875205d437586951ec51bae0ba83a911751a565da86948d3b17b420443a987524e9c37545ad9e7616b409643a98d3a05d4326864f075201e40b3801b0dd64b1c9ba46eb82ea4f221d4c17507511a760ba864d0c9e02741d48167004e08ac34acf330d390ea60aa82511e7905d60ba83a91f46096437583a982ea4e9c0ba8f70861b0b440f5417582aa193432781d1061a3cfc7cd807902ce006c9cd81550e1a3cfc326864f00f2059c0618f21025205d41f983f907ee3e647cf8f970656358a186c1d102aa1934327830d1d6a0c341d481d102aa1a54753830d0bbe0ea40aa861d0c223e1402e8277043a0b5c0ed87d68d2b1944326807900ee01f478383e10dea3d0a186c3a903a2055432686110c9e186c1fc83f70e5e1a547a286fd03b63cc424d846f1d0a0c346ab472f87ee027412b88968d2b0fcc04e869504ae1cba34acedd176a0fe404f809d0c9a193c79a81db02ce009c05b80c31e6e155c9cc86f104ae1d6c7c08f291e3a1a5423793849e6f187430882d103e53cd676e8bb502aa095c79d4edd813a19343278edd02ce009c1158f6a9dbb05543ebc25b1e710ea60e881550c9a193c3eb8f3f1f3601e40b3801b273605543868f3f0c9a193c03c816701863c840948175025a0fcc1fc83f71f323e7c1d48f969d6b3d1403c81671d67006c9cd47d784ae07440aa87d7176a3df479d80791ae63a9e05893c49ae7055479d81db1e521934327807902ce030c78e8129006604b41f983f907ee1cbc7c0889707530ea46b1c38508de018c6a7c3631a9b4d1433641d187da0742375c1550c9a193c79f8f7500f21baa3ebd3bb013a096c3eb489782aa19343278f410dd63de23ebc1550c9a193c79c86eb1ebd1cbe0aa864d0c9e3d0c7bd86eba532059a35cc3ed1e6d0f3e9a786ec843b3b747a54155879e1bac93486b9049a1bac327831905660c0435c8155079e1c0c1f69391043a49c47c1872f1e4a0b1c6a78f7907161f5a397c6b9079e055438183ed24e24dfa381cf7d00f64d1c1278f688dd71ae41e78d63176a4cda35cc3cf0e0649a43818155079e3e341f692711ee61bac7d386b88dd708747c583ed0bc6155c9c88f9306be0e2c19593c106ca3cac375876f025e19b40344703879e1c0c5da872f1ee505561e7815524d2055475a8f7102ab05541fe83cf0ce2225c5da937507ee09347bc4897879e19c444b937f049e4f1c7b2489787ee3532338cf8907ee4f1c79286b91ee505561fe83cf02aa193430c861106be19c43008ea703d23e542c788971ae63d842b193611d653a9e3388ea71d6b2ed49cb4ea78ce23dc244bc5ed1ae519c6338838506be0ff41e781550c9a4dd49c18b1e8e070f3c44b8f868ce30f3c3388bb50e0607a49cb470387e60fe43388bb5070a0d7c1e781550c9a1844327861b0e060c6415982c709361f5c1268ea71d02087c6ab4ea79f2211bc79547d786be3e047bd8f2906563d6423786991a1a0d8a381c3cf1e6619c45da87028ce30f3c33887d69ae7193475e8eb90baa3ad23ebcf710fae3e52338c3f9079e19c49dc8f6c8ce30f3c338821526fe1ae612a8f608ce3193c6b1831506360fcc04e8385079e3a9c1158227004e06840d4822d1ae6093c7b38f4f006a019433686710ede1dac37586b9273209942ab930e9ae7027c1e78f8b1ae60cac01a80650cda1dbc375865d06c60034230846f08ca02ec7958f8f1e3e04fc08f4ea7a6fa3dca6b1c3cf112e35067b188bb849e) (ReplayFast.packedGroup 6 0x95c8c1832101c7065c01a81a500c2038c857877782761ddc87940e38cde1ab4997866d01760a9432e81bf0386038c1168343011e013c8c744b3862e0a5417e41578966055a783c0ad008601c236fc043015a1c9c1208093a4a2024a33cc105021a03141554407864e0d8a110cef922ee45243b28321080e4204110814d0282051c87990af02d602f40568259235219e48ae820105021ade2fb864a8cf300e41198f0684430c84056821d032e45740b482330076069404186790d6e0884259c2e90629101e0568ee92292050487980bd029a468c02b80770142010c12c91a9250e0fb41fb91a52342465c233851d0702045434c8d0d0e121b7c1b1840709660c9419383bf087a0d548c74ee9815a3ba277ccef922f609548db4f1f8182049278ec04700e13c6e01f80e1854a038277cc24f1df13c6602884531e2f0ccc1ac4f15971a42ca788c32d06dd3c3e04285c501053c36017804b009a013c03090b322be470433780bb03460a9499786ad0cc2038c784c34303851ad635a83669e0f0a9404180e10d1219f2782c169251104f609e806e9e0305fc3294eff857a044a77ec28705d93bee27c84589df309348bb4ef787d2106277ac02b06ad3bce0d581d49de3114c1ac4eefa6e20192776c32706c93bae1fb80a09dd3010c0374ee78e3e1d62772c0a300e13b8e19683589dbb011c3454777a5d61dc23b9c0b303310cce19983310c491dc6030933302251dbe0558147008a4d523b6c7390a3d1dae05984188ed3011c0374767a4c6107216ac11f0c7e0b3a166c2cd0c2e0b523b2d18304ae45da3b1c04500dd126607a84988ebf164494f475d89fa4a923adc0b10339074602e81d08eab0e6c94d474f8c9a4a323a6c15524c11d263b687628e771db43a4471b8eda1c6a352c7730d4900363b5800c8df71dac3a646cd8ed61b32357c76b0d5d1a263b586888cbb1dbc32e46e58ede1bea05fc6e5017d1b7637286dc8d8f1b9436346ab8dca1aaa39cc73b0e711cae39d872a8e3f1cec38f47138e761c4a354c73b0d511d2e3ae87548e8b1d743a546f98eba1be23a0c75d0e8119963bb86648e471ddc3a246df8dbe1c8a384c6df0e111cc6398874e8da31cc436846b18e621ac2390c75b0e411b3e3ad86ce8cc31dc433046e98ee21ba2356c7710d59183e3b4860e8eb31d9c30746838eca183a332c75f0c1d171e3ac85c6817f1a0c05f400d8cca0032330c6610019197632e800c9d6b028c02193549c6b13ec96e4e218c6e4c2a6e6c05d24a535ce0599274812b01dc04a409380ee024a6b1c05b249907ae02d81ea876f01f41db43bb80fa0eea0f9c05b03e507be02d81ee83db016c0f641f180b607c2115c07b0455089603d8224845301ec11442f98c9e0be2271c64d09c5139632684e489cf193427344e18c9a13821b8c05d06e1047602c811c82470164091412580b2049203ac05700e9024603b8090811f01dc047412180b2048208fc059023d0bfe32782fe85f7193c17d42f78c9e0bda6abc0792491058603c816082bf01e40af416580f20592274c64d09d10dce02e837286eb01741ba436f80ba0dba6a5c3a5075135260aa936e8c8718d43214d41866a4a3a656c0af1ead3296024927e993f016c9214bff82aa3c025fac1551dfd2ed60aa8efc9627055477d4a0d82aa3be245dc1551ded225e0aa8ef48ff30554778472f82aa3bba392c1551dd51c360aa8ee68e03055477246fd82aa3b8a377c1551dd11ae60aa8ef28d37010c051806e83bb01640ee469582fa194a347c75b0d9e0b920d0c059034119ee29c841c8ce314bc0cc437780ba0dda2ecc0b30835125615c82bb21e50ea69a1801c861b1b7c380421d808e4aa20b3c76f0d350076186801d1f1609447cc401d803a054430e861103b60b44096830d00f20554326864f26ae4cf40b3816902e2009c00d821d0e1a3bcc7c38f111e4202ac01c83a9176a3dd42d782311f46020c37e867d014207cc7cb876b07f2155c37793351f3d0ea610e830d1a8108761868695003a054430e861103b60b44096830d06460ea4326864f00f2059c00993570ca219c410e872507c10ea60aa82511de10c360aa83a9176a0c340fd8ef304ae3bba186c3a900b600740ed80790c9a1874308864f02ce009c18643a9803a01e4326864f02ce009c24a83a88ba700a40098358892b193c115421d892a0872038c05700e116b6061802c892b0e9c33d8cb280db011c935401d803a2ed42d6801d02aa18442e98ef30e5e174c00e85d91f0e2ed47ba8f9902aa3bcc02d861d0c220c8c34782d100da3e8c2d784951eaa09141178ab6892b055477980ab00b63c6a036cf8702aa3bcc0558bb51eea016c0f581f1002a069c2bc806d1eaa09149c38127045e12547cf45d982aa3bcc45d81fb00b602ac5da85d9267e0922347d28926b24e322e9c5d30d2a00722e9c01d00b6225c5da868f0ba607ec45d85d90492010c3fc45d983f602c402d861d0c2209f42ec801503d60b440a080748ba70bac5da805b02aa193430c86110c9e3be478085d30b5e496443a93b10d7207f42fe85851a951ae60aa8f010b5e193c57f468f816200745da805b02aa193430e86110c9e3bbc0fd88bb1ea21ae4021938d00da3ca40938147017a3c5c08982ab05a23c74347803f054a1dbc5ff8c0b0d0a054c07046b9803a2ed478681551dde)) (q (ReplayFast.packedGroup 6 0x104c1f0485780fa0c6400e482590ae1f1a3ddc5c311811e6625692d08f1b01f403c84ed22bd1e0e3c187bb0f1a03743cc47bb81b2035c41247838f061ed406d87baa2f7108c2518444a2ef18cc08884a301b211cc95c84448d8f1b1c38a515f885a139a8aec30b1125453e47d830b10a11f0e3d885c30f85452603b807b04de091a887c5b9101d440e2de85bb1181215e0a988f69003215c4004923a20616ec2da8922a207243c2d989128da31b4433a46878d0e018287ac6dd05dd215e2e18856a1e701f403c843309cd276e018806313b64d8a859c7490ef542be0109089823a4b940925081835e07b2808c1a703ea07b20dbcb43165a0d1c58d41b5836a06dc3124fad834e07e40f64fab8a5e145a7d4c1a30cb93e9e2778f4c837f068c0df4fa581ea0ac27d1c6290cb13e7e1fb83749f3702ac02393549f2301647c84f0188663c027ccc0551e2d22fe7cb8895069222fa7cbc34b068a22927cac3c50782417a7c9c53d0a7e3472098d067026241427c8c05d09253e3e05980a520c93e361c2867d06cd3e2e1cd839122413e262c181f29f0f01540164f858a8a18f43124f838ab20d927c0c09b03da00540384f7f819204927bec47f1ef70fd41ba4f3d87de3cf27bcc30f052a0bda7bbd24b0cad3dd6263864a9ee7141c9744f71857643d27b6c423093e11127afc4231ebd3dae211849f0a0e3da697784449ecf127c7b2c5071ec74bd49ce4f618e721dfa7afc49f273a11147aec70f0ef53d6607882ac9eab185c1564f5189e6194a7a7c4f308ad3d3621984e2821b030c0af4107821a004c0834f4b8d4a1cd27a4c64d1e8b13c43294f43885a115a7a0c4c11e693cfe1fc85e09e7b0cd41b8435d80a60d5a1a9c353002e0d7279dc6370c8d3ce630a86469e6f14142904f3589da10b422c4f31851e0bf226bc50909ad3cbe2118f2d8cbe110a790c42d08b93c6e32686529e2b13bc046815b03013c3e31f849a9e0f0a347834f0d8c7e0b42784c42b08b13c1e31f811b05a13c1632f85070e6a147a780c15b09c5134e28284d29dff109477cd2e70e511c1637487049de3072c7994ee981fa1172351d36d0d45355e14782f68eeb09bc30042f1850e0bc236fc2670645125639a8520846b08d424a82bd2305135621284d48d5f01dc9db46978e8a1a0a348c04f01211a361dc83bd065e49da298c0b30a611a263ba86ec8d0b0cac1c5867f86ca19f66a680648cc311bc99a92970231137e26f91d7072a474226fc37f0712474a19cc043012108d624a910e843303240af420189be355a0e1c09b0bbd055e13c827f0bee083a066c0cd051e057a01dc0ad009200ea072c0c302e2057a049c1d303aa0a441564087807a0f24043403f8732167a01ccef90072024c01f917681c719b4032403f807e40447bd8127027204bc09a91c9220642cc060811f08c212148e180e3211200c407280b11ef60e141c591c7239617ec29c841724a20662072c0650cda4d141b18325064e470405dc0531de100fe01f8b8d024e02b4859813702564724881927d002601d40d0811f040e18fc322403f824e08748af81a3229e471c78a8127043a457c05d8137007e0a948e48ca523823ba4844816b0792021433e86890d5e003478480e481c702c449e81790096090404881a50cf1038627d86528127095404940bd86720cdc31240a782f6194a049c039024e3be40588f6704ae460c1908f2481070fa41b8403b840e01c201cc0e11df208d401c8f2f012600ec844803100c219bc3ba8f0e807700ec8598f7b1e02020a049c03b2166453c0b48083211200c4030866d01620c840cb8afd0276055a041c03b2166453c7bd80a71e1a1c9c047809122be08b40d180351e8e19b43378afd0d5a3bfc0df9103053e03040d2810a8077453c01980610cde1dd401d80831e1e4222041d14f00660184337932f00763cb48af8f7b01c500ee01980610cde1ab40b4816b2112029c7868727011e457c11681a326f500e611a80e11df23cbc80880ad229e024c844803b064209e4124876f043a453c84480bd045a42cc01c80830cfa050433381579dfe440a05ec16b0ede42ca01dc0ad0402081c8af91cb017a440c790803b034602ec152816b1e5a1a1434682190cba1ac433f8325038602142a883bf238201241ab40bd8402457c01d81a3040e472c05e82bd1dfe1a4434b866115620c940f1825d0aae15748e691c3027b0fdc1b8409381263c1c8084093a29e024c8088f7b0dbe457c02180ad1e623c140ab813c8d6b1ad40f1415781763c6c0ab86849e670a341554f31a022081c8e58f7b0dbe457c0d18077015a015c88182bd1dfe1a5c55881e304ba15748e68eeb2385024e8088f7b008602b4133809326bd3cbe11a91bb04b60382790cf2121653cb605d8f1a827b04f48594f2b816a3d32794c4550ca53c9e33b870908153c960cf81971e4713dc3294f21808a04f23b2c4fd07b91a562fb827c846b0954070422180b20282070cef922ee088407090810eca45247ff869500621ddc3378775046a020a0abc16702ad1dde01880608d2b00c40b4816b215e02c41908777032d14c6298819c834b13e432940e19df2029c1108fff1ece45dc8a481a504ae460c19080e322ba00d407040e38d2a1c9a070c0610cde4cbc0718179215e02ec07041a59df2029c1108fff22ee45240b4872722ba) (q (ReplayFast.packedGroup 6 0x26402e805b00b2015c00f800f098a12fc28b88eb12161074820921f11e20b34169829506b20c54904831b006e0dfc17286d100cd242e2d485a30fe523ae04f809900b6016400f800f0f8a10742d188a911a6242c1ac8349232a0af489147c580b6016447545258f8a1492426cf770e651f1625f84c5093a441496187c5109a21623e2d2c3220a027c25f8517093a016c02c879f0f8a0c5c872910f228a18c41b089a4a28b22c41848878a21f2224184891e8f8b027c25f85170f3e131424e86450c2e189c31a89a5221e0d8448088d30a3e1cd432f818502923db43e282ad01ba20ca887c4c5093a2264450851f0e6a197c0c281491eda1edc15680dd103d269604f851700b623bc47088e90a3e1ccc92586570ac615648d9479f80ba016c02c912d057a46723c8c76d0cb5149624e809f0f421eb4882878f0c8a185c31b879b0a2e1494180910e8a4b1e8404c805b00b24394185879105f205440cc852502b61cd43cf81631349443e970876d8eda1dfa882c6390c891ece11d82788f031ecc3c050ffa572110a87dc4ed0ca543d63d3879306c21e6a3e7c7d30f0a0b6c3e750f380b6016414682d2a13b1e143ed82df0f9d42563a487368f471eac2dd87a2909b2124429884f11f6213283fd2cd08313c261a4918c9ddf1f7c3f98eef06c21f9a777c7e70fc61fbc211834925f60e8437c871c9dcf22bc2dd88a4921316ec48549038c5e3b9c97d48fb88464bec28f88f38e2e1cca478c849109e23c41b088590b4e1f4a478c84d1092017400f800f10aa0d641a491fc91d746b415e91348b3b1bcc398859c91c7081c03a48df802a07aa0dcc61f0c4606e246dc22b052a0be246ac32706f60d8a464c4fb08ad23167778706917b012403948b9835a0dc2451c09b0bc522760d981ea82b313340ac4825886a0cf431248198132025c19780530059205e09d811e902316dc2da8e408f7316dc723478b8f161ee449980db14d91ee606b80dd13ad1e2e4be8a3d01b2316a3c0c7810f2e03743c547b390221ecc06d87b89023036406b8822901b016408f80210141202602d81ed00460282403c64f0ca5201631f8624900710cc27088019e7a126a3e5c63f09211f1e28284ce8f87023412347bf846a452449147b180ee01ec13387af8396090a3cec4c50c8d08d611a8f0910051e2688c82b921f508d68578801046a06348e390f50f3a20343c486470f5e205a3c4c7b100fa008400880790982131c08288090f12108c06c811122ee425484e8501099a14d4272880e8f5f42bc04e8635102a178c18c88190baa0c2c88c87a9857a462a3ced0f5031a42bc03d87a90f8e086c18c87cb06161e723d4d0f5238e42bc04e80790f52132c0a983190a3220943d7821b11d6142449247af80f601e48a282b922991ea63d787bf0436471c03e807911ee23ac3c684eb09ca139c46a8501084218548bb8647098e1ea23d7c30b0f86453c27591c700fa01e427284e711e2236c28084210c2a45dc32384c70f5d1f0e3c6914e8f7f43d4857807b06321e723ddc0d922f51e768b982bd21fd08d640090af013a025c03b8025002243d440882350f7e1e7444e8f3b21e612748c1841906aa1eec46688a311e622f421283450886238c38592bd099e0f1483d82bd23211eee857880121ea20443df879d004a00448c18355013a025c20c885711721f0c46287bb100d1f0e3e18804918b0ffc1a29191057a447a45cc7c31011227640887bf10ae20343e1d25123411e7603b807909f638840c0818501fe1e7416d88288f7f08d440890f5100242bc3e1878d1c4222e43df47c38f8608d440890f5100242bc04b889d118a22e604e807911be1444484489da1ea42bc03b8025002243cc40688c9113a23ec45c8081068a0d5447148fb89de463a471d077057a41fa11ac811013a025c03e8077004a004403c8501046a1e3487984e52386203447187bf119213bc1aa841911722274040834507fe424211ac811012e08d44818097118a23ea481c8df118b4b940cc4235a20a13f487a8801215e01f418c82351206443c1d388bd0a0a2312481c90311ee1414492510590ae194a47dc8e30a0a23c2408c811220a140447d91c380fa01e427884e4a0f7470c83d83c120ed470e1e283c7223d441640891051001460e27e918ea2970614264510588c243d4857809d0632145c0c29104a1eb008c0f990f52585441603d8079104a439418582eb0f5e0444882481188c22004857809d004601e48c18511102218d40f9831911f62094872830b229e054c3e550e5a22a0af48c34811812e191c40884c5033124260a98825a1ca0af48a54811a15e20048c188110c8a43d4230809d0a22209447dc8fb11e6142448448fb8a06141c47d4825a15e209415e82bb0632461a412c07b00f24394882821b104943d601181eb0b4e07ca408c461013a1444144807910221ec4404880f02a6109428184d121ca0aec87a872ca3071e348e6918f2386460a8e6c4ef230613bc8d051cb813a01f403c86150a2e13a2879c09721e64b942788198a3930ffc1a29208a38f12ec79d515f89ea457a8e1d18f234147069258658a31f01f403b80250022463a8dbc7590e26110a8d2c7130eb1468e27e83e0a34317143dd5183a306201a8c7c35907c5460e2e088128d871d043614f098b8621c225bc4f3096e3c228afc07d00ee) (ReplayFast.packedGroup 6 0x19fc46588e111fa240421186d08cff149425f84c500ce0d6c031800b0b52169c2c8849d080a235c488891b0f8a207c1a4853d0e86145615285548517220c202888c8017149401e800b0cfe1454262828a8f2b149425f84c506b6018c320849d00ce016c02c90f305a620b4411882705061014211883b0b4620bc41986d18a7a240a33fc1270a2b427487987d2801700f4005852511d60a2e1ad80630a4a127403387850fda1f8c25f828b0fde1f9c3f98349084643fc97d435b80c61f7c2d48ee680170b743ed40038016000c33f4063807a02640318085824e067a031c085007a149404f805b00b2441418b88b1109221e43c98309097e145c872403d807a1494033805d00ae018c25c84c50f421e4c1ff86d10f2a13e404285a321ea353a042c0670c8a45148a64063807a019c04291050c8a18d48a2914d00c622a4424879f0a2a3bbc2f2914d00b6007c00788af00d219dc3848409077e0d6a457d2130aba4652031d14d113222a44248eef0f3e179428a803700c619dc3848f970811145602d80571eee4012042c067007a145404281490a49225621192fa8f6f16ec47e4085810a019c00f800f0f6e0d64425481f920a246c476842325f64ae47b647b7810a00f4292849d0f26228444c84bf25d2226a042c03d0636019c0428033103e061444a88af00c61edc33986cf05cd22be033805d00b60e141c8918323192256019805d00b2007c00780610ce61b3c17382e5057a0d643db83850722446a3dbc89901ba1eda40fc03d00ce14563c283438b521b443c94085807a14940428793113212fc0c287b701ba207c87982ad0c3a03341a1809f0132016c02b800f200a3f9c288816b1f664b3404843439092027c02c8057057a0d0a042c03d00ce021448586d0810b149425f8085013e015c00f800f0a2e0d64816408580ce027c02e805706f2145c81b403d8a4a027c02e805b00b24134320803d059a0b4c99c8623010a126c887851490970174425838507224312425c05d00ae3f1c1bc8fc4810b049c04284c90a49021602c852500b600f41668301093a019c04f84b90a2e0214450889b1ec622c23e2c7390a410216896805900ae0e141bc8fe1205a04ac2298fcc807b1494033805d00b200f404287c5070a0e4409a812f2136114c88d47c5810a00f48268067114205543ef85a9115e100c0d28894884f03fc0cc40858a4a00f425c80851092109c44d40858a4a00f425c904d00ce017402b808507fe10143e2842710be212c2d184f910b20d846a7c8bb0ca5109e08884268f8b23b42d487e6884f149425c809f00b2015c1a1c5171fc1021602e805900ae214c47081111fb21fb41b085a7120100f6826805900ae007c007803d010a0d6421388531142232c1a188fc884f007c007806706b20a2c21388490fbe22a42d4805d00b2015c15e8fe11fb23cfc2b18fe4884f016402b8405084e16a43e987e306861fba213c05900ae235c42f891106870d2415e8fd68517169c2d187c483bf101442f408580ce413401e8525093a353c4508849113222943ef85a7115218c40ef853d010a00dc1a180650cda19741458427212a14826a7c391010b007c0078359025e017402c912322360e143ef85a70b5222a479f8563224d00f6033805b00b244fc230803d010a04bc8c190ee810b00dc1c8805d00b6016409790f100ca0c9c6a7403d80b6015c093805d00b2006c0078ffd1fa204ac7e0810502f205a47d991831ff60de4193803d07920d8c3448084a307007c0078358a27f149409384c8a09b441489f4f7780b2015c7f0904d057a3dda89fd183227d453602e8057229a48ac1ce9036a307019c02b8645228a44b48a6c38507064132896c05d00b2015c81b812f225944fe02e805b00b221248a686450c6a451445490f7225a157489f517790920b6c40f514d8222226c89dc6370c891b463d084050f551496368806700ba016c02c80570a4a411c89d91b1244a0af41c292f710911f163ef84050ff51b4602e80590da21fb429284930fce12943ef46d180ce1494323805900ba124c04f86350c72192c2d485e1229a1b443e2839b115e22a42e788b0a29b213c44d83810f3d43ce31c90f2892f453431b8496885718dc215514fa29e127c255889aa29f228425088e0a29b453c24b842b2299453e3d084970f2610ac2558796892f125c8a788e10962226a8a7c4a70952228224bc7a10f2612943cd442b80ba01642158496a29b453425784ad1141453646584b11131451604f86370a2d1b4602e805900ae411c7f08469206d019e03386d10c8d1f1602e8059247648b423491408da3019c292805900ba124c04f80990c6a18e432591450b52107436887c510b145163f387df0fa61fcc1b0879e8a4b027c79d851680cf019c8a28524a0ff193404f809920fd451604f8515226b1934887c12701323d140cc452580ae2fd4033812700b2149404c809f08321d743294f778aba2162777c09f00ba016c2ab85e1134b23c48d9919d0ab246d2478c8f12456156c91648f18aba158c91e4525a26a04bc820406780ce149424e88f1097e1e843d686290a3e1ccc92586570b9e1eac485c5a90f0923c62928067013e145c36885a90aae164424e8eef11d713143c246d18aae027c04c805d00b610742f091ad243e158c91c40678a4a019c3d385a30f45019e2928641013e))))) (q (q (q (ReplayFast.packedGroup 6 0x193c32984f524c24a8c327865309ea38341e885ab04ce0c8c180819925ca49d453e80d31516473473a4a8b9ebe2a2a53eca9d239a3d9c53e50dba1b639d2545ce9d0b763a4a2f3cf1b077a0cf42ba85df0446193c951865309ea0f4c1e68a8b0bce325c322864b0c6e18e426481f3029a4686108823b041d325e31a85848bcf0ef400f807d0bce09a405045e78bbe0ef401480170216169c2f38e0d24f646d42da91b30b663abc7688a930a0a175406e90de8bcf0ef401480170216177c64b926124ea0ef419785df25462a748d0923d01ba179a54eced51c2239d475c8a9d25d14cce2dd8ed695172a2c1de80170446075c3ad824aa5d7193c31282f90c720c5a3afc3612459179e2f3875ea5373cec25f8824a1b7173c7374a9d953a037473a50bf85b22bba2f3c5f10bce436a545c3bd003e2a2c1368f6e95170ef400f824b1516191432586371ede063c2644a8b877a00a400b810b065e0cf419d801f0bbe193c95190bf0b4e0c8c18082f3061e3dbc0c78625023a2094320929b236a2a2c64b529ba5d6383494d91b2a5d7325c37091b1137629f486e90d308de428285fc3bd002e088c0eb50b98b9a175476350b78b9a1754738493b81ba036c49d49bb895a26ea412c33b0052193c31b849b104a0a5408e50b58b9a1754649475fa16a42fc85c90b706f21d7a64bcc971932324463c8c83187e173c2828405247115d678d857525d6201c27a93308f8f10943e3533181360672997c44308e20de428f4755886e1892176c2ed0ea94afe3e392bf08853a262848e88a6470304169531980aa0d62975cf1b26324baa98dc2d91a114c661de801f00fa4e6a975c64f04463c6c1de801725d54c5616c8cf2a61f0814302530b8a124392975c65325960f4c0eb824a9df3037477c52cba5964b9a974c50506924332973c5a90c094b2e1e6865295172a2c73145758c9e09bc96583bd06760cf440383cd0c02181492482f30c4a15d42f152dd87a6194a965c40f258f0fcc30052bd9af216ec6b65271a4e216c2954c5cb1ce54a961b085668b6314fc2ea85b0a4f716d493d529f8a0e148274fc0dd1ed93a661a492b48ebf1d7c7084a7d94fa3a747458e9f1d3237cc06e85cf080a436a45ac49f01ba22d47b6529b8b6a46d494c929b01ba16cc549529b9ebe49ea94cc5b50b663a52947c77d0cb14a3616c8d24a5130b64680527b8b663b6293aced70b763b82938c7490ea549ae2e78fa2a4c33b042dd8eca95172a2c7608dff1d1603741a484a121952a1e54385bb1519472e2da91caa4ab2a442dd8a9ca4a7393c2528de2a49b12ac24f8c36a49309bc1915243835e08aa91ec5bb152147366f28e6f239a394a4ddc4ab093e26ea8e6c4052595472e2d98dc0a38716cc2da8a929e3713bc78d51b58b6616d4761493786164e5449b8658a36716cc2da8e6aa36339d48d0c5bb1cd138367068c8b0b663232706c5bb0b6a325a3e2c6290f891d0e1fe8e0c85170e2c14546d18da21d0a0dfc035037d135e21484d6a33b05347cb406789fa019a8cac63723953c0618492e08e9f13c4780415582aa1d3a772c059003e193404f83bd00b64d9c00e461f8ae6187a215c4b90855010e0218ee490af193c42b518f82b6138c31182fca29b0a54167514581b645ea89fc5a7258544b6013801303ad448e0d381ee8007000c0f1510f8c42162a87fc2bd109143be31182d283eb07d4992509d87e6177284ac0510215392632f84449023204472485bd0b7638fa724c8111daa170472448118b662042826c4f308b104de09b8fbe9c1b0e14417475f8b9e173470642ed85da1d7a52fc2fd04764ab23aac2ed20861d54824467f9876378c06e8a5e85db19fc176501581ba3d7a802c34b06922c627f3c48726290ce694a81168147028c19c4fe1835207527e6c42d09c53f2e2a3802c86530ca41e083aa9f7b0bf418c4fb38aee04f2112c1af04493e5e05580749eef07f42bc81f0808301041c7855106993c960588f249ddf069c0f9461f8c26186430f81fd1a9f06cc0f649119f9604bc850490b809201ba471c0ad11c523ae03a80730136005c1b7481f80b2207c1bf8385223d235e27c845c919f0de482048bf884a110a45ac65f0e6a149a457c4251e5914ce29986529077130c0cb411588de04521aac3cb076a3cd41aa4833869212848ff482f905e0e441cb9220905f47f41ce9202905b007c00784ef089e0d52411c05d00ae208c8129033071e40e2411c28b205e0de4821481f80b2015c7eb87e386f23f72145c38305151f162e785668f6f173c1848fa28f3f188c30b849a8f2b0e1c1c990248e871d0c8ff839f24051d0e1ca8397244d1b461bf838b0712483a33fc389070a0e2c91a4609a0720dec817458d86f640522c4d3bf0e5d1496229918286b7352c5064343a07a0f1c7de4305917e22d41a388ce85db0bb41cd839d244d0bb690e839f24410a2e1be902883bf16343098588810b1834304847080cf02341f24063860a0bb201ec0990109002e1ad8063007a1494033800b0b4e16a4145867f03be0b741a184c5097e1b4420287b68da3007c007835900ba016c02c88d71222246c476834906c2446c15e918c8cff019c01e835b00c6002c2d4828b21e619fc1a182df1076101441641df83be214a33fc525097e1314031800b0b4e0d6c320849d00b6016416987950506) (ReplayFast.packedGroup 6 0x49ee39886f2a4eb0a547bc830f0c72089416752718a0e195a930c639059d495614286310cc9490629f85d52549472e2da8bd297af2f5c2dc85c31cd146c613a832297af2f4c2da8bd6a35b1ce438f87130c56108c283932ea34318f4169518f897e18dc324492d81b624b2514c5b9145129c68d682a6815329c40544f73971e170c6454ef98c7238a2774c4130a753b8631e92f09c3716d470d4ebb87fa3ae62e485fc9cc7185c32244db8136136a71cc15109c538a62d486449c3716e45c540a9815236be2488a849af30a5418782f8979318f48a64a85950a170c2e08bc8950b2fbc2e28e3e94fb13ac32944db87ce0fcc2ba92fd0bf912462db85b50b722f1209dc04d012102a6327813b150a124432984db05f60bf414a80a9062d1b0e36182a6815309bc2ba8245048e0edc026802b012202a43ba860514fa178a3a5c0a901211b6e14a92ea8aeb0f9c96344918aea1244137813b258a16d436d85a90b822ce22bac4911af209bc09d8a850c9e1d2c7348e3f152203746d78d1d0ca64b142758c9f1d8238a436287131eda386c2ba8e929c530a1415381bb04962dc405185a92341386e22483451c0d1d2e248826f044604ec32783a50ca6136c77c92c50b6e390c66f8e3d0c5a1d2a6d7c30f06451d2e10a85d50b621d2c3be8d530cb135861f383b69aa70c0419146db8c0a17fc1f385e28923354c219813b1ac22a1431b86db092212fc0cd4d538276354c6d785b50b82386a6d7ce170b6e39a264bc5a3192d354e6bc813b150a193c32984eb1aa636bc2da85c11c52127c71c4daf9b5e16dc749849f1d8136be71b849f1c49354e6a98dae9cb717045344d538b6a17046a94e5384d618126a9ce291c72354c7254daf9b5e3a4c76b8ec11aa7108c2838d53092936be53280dd0b6e38dc7128f731c8535e609d8d451ad7322c2e08c4e9ac30cd41f783b69aa7197c222844301ba2994548834b14d129962da85b714c935162db85b518952a162788806827713bc09d918f097b04ec5388a85100e0f4c123824904d644b425e84b382c212ca25ec2f705f60a6c25e81d695ff10942118e7c950b193c13792dd048d29f62d281d694e313bc4034a6d89f20f2c1f38457085e10b41de4a5787ce10723afc6350b1d1d4e31d858e8e5b13e4403470f8baa1d7a36ec3bd07ce0f922d6c07d08ae116419785ac89a7141c73e44bd8026058211ec4f906a23ba2113c0c3020504ee78d92a3047a13f404684bd044e1c3c98b81810ea606140c381490276124c26991b3042a0e9462f8d531b32398c72d8e5324821cb436e8efd060e39da269d2a3011a13f4387931703021d4c09d81490926061c0c28e0d09a6023427e870f262e0604069927b0b6616d48e591b5253235bc1838f5e8ea7042400a822a8e1f009c11544d38ea64a8c269870f2486023427e8653030e186c30886190db6163c52b933314da05440964a6d83022e349a88bf517fe195435c4a57884a3b547708d791db638445058e9d050e14f4257850912051c3e26983a50e1e4982511c5bb1d811f1e01480170211089e78d823d097a089a3a4c5d51d55089e27e8653044e1d223abc01703ad089e046822b044e005401585fb06b2019a395c26704951c3e93a85050f8e058c39a852109561b8670885bb1c0d135e21a802c897b0bc411e43d18c5a0c2432c42f189fa201a11ecf1b07a208541d2823d097a0bc426b85b50b6639ac5498aff1add135e2da85b31d5d0bc678d83d1047a12f426b9255097a0bc236dc4bb0db318dc24842f1842a0e9495e815305e21b6c39584d52361135e78d83d1047a12f4269ca7d1d7112f63a99243254608541d284bd0b6a134c26b8d511cda29b40a982f10db21d2c2d8870f1ccd135e25e83a5042a16d4269875324864a8c21284d7152a295c14386e1151e1c3e2d181de8dc314fc314927089af0e9410a85b501ba2bfc2128d71042a0e943a485910b4635ac6a2853f0c52175438785b089a71d242d48b5c897b08541d287571446354c73b8a7102a60bc436d86a90e56135c2698e531cc613d4209853b097a1b840b64a238eae08541d287490b52288c5428aff82a6135496082f08e931d4c2fe83e70e912a162d48afe8eaf490c10a8d61150a396c75d80dd050e1d5c35e936d1dfa0c0418392491b5d1d5e15381bb16c209ac2d4820a8ea70fcc3a4423d87a23c6c706822b002a00ac1de809b081e0fcc300823d04de0d6493b819c8e9308ac01583bc8bcf18a42ea85b10bce1d2c180928e8bcf109429f86290b621d4c3ab87490e560a0c2f384d4a47b03240b051ad8c1a111277fc0b308393be618788da9cdf0fcc2ef45e782a20be21e8c5e70136193c32984f507a20672545c4ab1dfe1f1a53ec5bb1d5915d624e8f3a87a3179c1f983e701363c6c2ba83d08e1f1d4c387873b088e11141bd85668ebf14243af48f18c52173c32b43d18c9e194c27a83a507a223c493d91b3236a16cc2da8eaf1c122a4c3e3842509563be2478c5b30b6a32321e8c64f0ca60f4427a8223254629f496191051c1a07cc9309275151639d472d8de51cde141420288f123592a2e5458107239b05243254a8b951649d253ec64f0ca613d470683d114fa18d4930927523622a2c0838a9d8292191a545ca9d151603742dd8e071d5a101428290d895172a145488a630a0a10141a4920894fb)) (q (ReplayFast.packedGroup 6 0x133a0dcc1e503714e5630b8646a7230cb41b9420b84221da4105441f8a12107a9c6c42508463a0a9c4c42316994dd69ba82aa883f10a420f52a58b964a929c3cd9d18c60b6467b52afa55e458a997c429265d4e162638646a70713dc403537f89f61162971c1a925c5354e13a8d529b174a6c6c5537d8c7618947e5c5451f95317e62f802ca6f701541ab860d80560752268c60d09a14dde32f84d4a6eb071c0e6802ca60b18fc9825373886a3e12997c633265d3a3e31686331d1d4cbe088932e957306f455c532fa65e13429b8d1a5088d4dbe25c8648a6d70b6c4ff4e238a12388a85cc4c90c911b9e85c86e71d994da616d8cf493c333e416d89e0a6cb49446d75361a5ea196a26dc4db0b6616e42da8bf0909b2134290535f8a0a141c741535d81e6131422c535b8a0a141c4f04945928a0b7c16c8940a6b336ac16f89eea6af370c16f8a06a697378c7af8deea68f0bc46d7533f85b2343a5cdc2d917354ce616f8a04a66f0b644c8533385b2264a997c6d908e54c5602e8eeaa5fb0b6466f52eb85b233a2974c0bd06ed4b7616c8b0ca4eb129461a4de1a4ea378425389b8a59718cc23952c78136145a95fc8f30a41135639a877909a9470618091c10e154a6e1f883b8a5070f9c1dc5275894a12c44e9523989563c1495a52158c8a192c31b84c889ab18ac28384d4a397141c4784d91809e0602536ca6d1b21472616c8d109d930c5c17c4df18c5237c2373c5cb1d9119761a292b4869b1974373834c85370a6c17b516587e2145a75dcebb07c9456608f82cca29b13ec07984c508b218543ce50cf8806101461950c1851e03fc1564f739ee631f42818c709ee7141c2828c649d770ec420e4e8b85f20bec03d829c9cb701e403d82fa9c7f025c0cf429d85360a740164e3380f201dc0c04945928a0b6c56c4d8ba5461d425fcc181014a067a36ec6dd07c526b64d6899505be32ea4d6c2d905b626b2387c4fb0e1d2fbe2c892c28caf1db432b4b8f861e4532542c3f706dd29b616c8cea8e1f13143874a698b4e4a0a394c425257d1b6638d872889b7136c2df85bb17dd136e76a85c317f10cf62798806815302a45348d6b09b629a41dd833d06760ee41f983e701521b643ba88250aea09ac6c585c116e11d4608e849a8e5b482490f837f20811c3e079845e8db302a45348a84815302a436c84f3098214ec1f38a6d0ea20edc216832f1e9d1b6605484db25461cb41dc83bb07e60cec19e832f192e1b6441283e707e616d45c7870f09a638cc2ea9215245a48e42db83791bad38ce2db8e3c971f3a5c7058b8f1d8a1294719470f9bfa3a1c75f870f1d4538ce7588e971da6382c6908ec50a0610a429f82851205134e28284d29b770c249ce4d199a320b646dd46d989721b6262fc63d0a8e18925e4c4fb100d2a7e0de8aae94d31cb40544a2d87320e4c1c391fc9077142474344db815213b440344bd8e76159a1aec32f06b912ce41d853a892313b4216805500a21172054ca69092212cc62f80a90c9e0bc425e84db258e2d1a26dcd9909b60ef419d833d145929a624884b314d2317c05483bb067a0cec00b802b07720fcc95181d9104a325c67981f305b236645328b4694d302a424884b307760cf419d83b907e60f9c62f87751b3228b64129314896712cc24885b9239512ce2598a2c94cb16a413a820a945b12442db85b51c2d209632782950c721892349c29505fd12ce3278bc90ca512460548693092212cc951864f104a43046a29275031a0ee41dd8a41145a2a4453483f30aea00ac00b833d065e06f41a5827503d6076464b916122ca45642b18a96904b1a4c24884b3100e2f2427b8a648d2702a424884b30d26209470d82f107720f9c54f4e1b945a170c5484a9fa5460ee41dd809b09b615d400b832f04ea01c470d8e331c7e396c284850525363a2a412ca9f05e2392a349c0a909224a8c4038bc907720eec04d83e70aea005c19d832f04d601c47258e1b1c6638fc72d85090a0a3a2c31b86931049396e9049201205a0e145934e3f86960d246ed4e339d8238fc70385052391386e75685c11c65314e06d844494cb396c54844d58cae3aec28f44918966135424882f1145316d451444d5896602a44038bc909aa13dc5324bc989fa12f226ad2a3074a0ee41dd83f3067a325c95e85b50b6e38c471b8e3d0a0a18a426a877915152e3e64785c118a51d461f392ca8b630cbc98c44d58a7e10940b187510ec2135470d85b09517175431486568bcf079c5e444b38966179c0548f7301ba2e3c5428d451516170c1d290ce95173b0475683a51516381a965c4130771433e5f28be915162ef2860c4db249e0ee25c7ced70b862fea36dc5c3171d12ce0548169097a0eec01483b907ce0fcc3ba84b30bce005c0858161065e0cf419d8e4b1ad603742ba826b25d61b6c1798b711b160d2c86790cd0caa43026c5cce305b2362a725ced70b82392a70dc2151c354b1e13a92ca9a8b13d440345e782d2179c25e8d450152193c963924f01ba16d41d285b917c62f9c5458bb8a58f05a42f384bd0b6a16e45f952c1814a023a2f3c49101520eec19e802907720fcc1f3816925460e943ba84b3042a16d464b92bd0b6e38c42f38e3ca57b16d42db8e42a51f03644c24ee989ea3ba270dc15105060bf2259c161096535160b48d45097a386a259c4b305f5) (q (ReplayFast.packedGroup 6 0x1f0652c87c105062a1c13a85a90c0a4fb42ff477d8e8a1df225ec4bd0ef523be02a93d09123016474580c9005901061e0804090d70cac1b1452d815e14b49db482584d607623e4c4ed1f991ef629e87718c5e46da36bc65f0ded00f601e800b11ba240404f85170036003c36b8103021213c4225883e8daf3b9400d800f0f9100f63b8800b0506209c4808305007a1e6c26288e1118e1b5c43e81850c8a1ef406e87e7118e0a0c04f8099003e003c2d488ed083a0d6447284050692432236bc05b00b20b6442782d30c46209201ec771001623744138ee5007a036c87d88c6807b1dc400588dd104e23bc04f8517060a00f4360c2db109d00f600581270132016c02c8057007a0b34169819911fa2e3c18083210c4613c443584e302a20bbc36b86c1054e06ec10487e68ee31dc4005913511b920fe0b884e28ee3002c3d689010ee23b9400d800f11ba1f262628f4502151dc63d6805912020c14141805b0016131428388e111b220fc3b8889105b2218c169829527751dc6283805d00b2015c0c287c901ba3db438a86ab02da05bc3b88fbf08de3f1a3b8c05d00b200c43b8909b06c2247c89f87fc8ee3017402d846f215a0af43b847ad85061eb40054901860a191a47ec2830a0e016c1428287109e2e3c43548258636149602d8525104a395a182c00b060a23e414188fd0c7218dc42982d9104d23f61418507060a23e431c883f05b2218a47cc283001618dc448850710f9217e42a85bb10bd220e71c816c905b108c23843058c6e0a0c18288270016141c41f468385764602182c8830c6e0a0c00586830c82237414188e1060a2282411c37f24150c1602e8057105a13bc83f8823060a20bc3a1828b2415237614188f90a0e141446e46838c72214c02c80570036003c16d86830f5b1eb4283879a91c3226c28388b09197017402d8059223243b42b1910c910718dc44148a19dca194a441c28300ba016c02c800b0c7218d442982db1106247c45887ad11de0d8425284c523360af489548839dca141c28290fb11b9214e427850710c51fb615d82b921ed1e8606e84488d07053c0c2810a8a4b016c02c86210c260b4a236c2870cc9038e01a8fa901c50a0e141800b0a023b9402d80570036003c450852508da23842158f91097e1e84095812f1f82029c08245258506017402d805900ae3f44878838b27fe43e2236c2830016017402d805708de119c8cd8ffd025e1e8426288cb1142017402d801f001e23f41ac8f088507002c28087ed00ba016c02c85251106214c31c8ef9220a0b4c48285910b4e188c141890111fa2284787853d11c218bc1b0846d0d061d143e2890691070af4292d4030fda14943d09401220a214c02d80570422027c04c805d00b20ae4441841d04ea17e418b81df0f12445c2ac890091072284a00805d00ae007c00782ed1106207aa01c7ed0a4a1e84a00910510a6016c02b821100ba016489782b9221a0c5c89f8275114224042cb8904a8031fb404f809900ba016402b801f001e16a49ff88a1083a44a47ec83910736446c8958883898a0d62292c7ed013e026402e805900ae220c2d488a1083a4ffc8948fd9072204d41cd911b2136149489553ff8fda16a404f8099083a22842d38901003e003c40f836106b210ac47048838fda016c02b910510a6084447e82dd110609d42dd8904a7fb09bc2ff53fb857a11bc8c648db836a236a9fcd2f903ad12ee31b84baa5d70234975535d89f64d727a1c4ed1e85205e0608816a7ef18e49c253f584da02829f9c0532562041225dc4bb0c914fc60e582aaa7df0a4c15653ed81664e029f5c1cb25211a9e21280d9088a1a9c98153e98bc617f29f3c22b04914b8628292e0a7871b4481593c320914f962c08624888f10942234987860e261a9f1c3e708314f8627d8e3301e638fa9efc099013e10629eec435067d4f6e0b88ec8a7b3069c9824f85851a3e12996c7f9265a1bf23aac63b0ea94f5e03c807b05f94e3e9c791e4a7a301f49e853d587d6145a9c7d20d0caa484213cc09b04f14cb6996938f04621cba114c1a904512446488813502563f7a9e9c0c902394f46197802ca79f09bc1254589a65616229e6cf5b00394f2e22e862305594f2608f82d2a78f07b49824805851a201216ac2d505994f0e1be9034a7832c6c7af8b20a77318149dc85fe993b0c1c64e53b595de2c041818b169ea74ed47a98ad8a77f03ac01653bd85220a4c01653bb80b6395a23ec47d0c494ee61f68418a76f0fac20c53b586120c2c57853b387fe149a47cc90711f2140c477527591b2127c477524da49a49d462a53b18852142497d53ad95c6141457240ed89f6491c01680ed08b1468e04691a2a75703c415847cb8f9618fc31182ce99470c1c1848ca2934f0c0c4d353a98a0a2b229adc2df15a937869ad89ed0a12278a4ddc9bb1bc14e9e4fa93a58a0627aa9d1c5070a0a2d32698cd31061632d2726ce1507fe39329d0c94515762afc16e893e853318e414c539f818a031c31253978136067a14cc299059d4bae27e83e2a17f2b5485f8b1690df0c2c872486b90de141c4354fd7860e49aa72bc059062a0b326f4cde91fae12bc25089ea9bd3395c4ef84a91bd13f5e6fb84a3138d263e942868d07624a2a4bac98f05b225d236cd2eb18a90e9e88f8fd7070a446a0f2c63308520e9c284841f0db2) (ReplayFast.packedGroup 6 0x3eba46fc55920be15441be8f8324f6166a26ec1fb11be01c2054c0a907e21372495c0ab1ead24a678186529243094c82d40058de619d40028f82923b1cc42cf491983fe23de12e9056918b417c65290669173050c83348b3916640ac1c2920691670de41bf903e91270aac97c888f80a20412445c967110317144e6487f8b8617045e6487b8b82258243bcd95060e354243acd3b1aee0c0c69348739a42370c1818d7090e321c465e830b1a7121c61848307195121b669d8309060e32aa245c48308f61892243c487091606ca420c233134e26d2119c841133d08c61188233045e41ca118d06f046243a2434c83d13bd219e7ca90c8878f219c86b83c720c9219e1e483c120c52196462885c90c3014c085485d8782102242dc93f129603744954851809201c2423d081202209223f6c7ed21c9210e49a8a6f01b628fa420c987131120f649d928f148920d62e18bac905f0c2464e482b99ee35541818d9c9053357468283031b4d20963158df090433d7445f481d88464ddc22145298a52194a40dc38506f240ba40ac38f2439203e26384bf0a251a4e27783528b3300540158358862303c4719420f80ee01ec124401980320094010801100462fbc45c401994b22fbc34988ab003221cc438859510d1006600c86930f622fbc2cc805f0622083c44547b191561ec411a431197de1a4c00c859900be0c6c40a820f91560c4401181f3013a01f403d80790b22083c41081cb103a191431b88770a32178c8d38f5523f61334436880e902b1a4c455831b06222fbc01181f30032166402f859110b60c0c107881b0396205410d8918904320848ae8846904320841818864903701dc03d9085006201f403d91bb0d0a46e23f5c6170c421612349c599003229642c887eb10361644961859114b2017c008802303e6084410788250d2520861838309108520768a9855d228d1a4e52c85910fd6208418b8693013a178440e886105b220f2410c82f106920762c9891700f601e42e7915104ae455a349c5910fd60bec18a8693103618e477c858b111e222c2cb887a9037224c17d8867062a027401190af108e191418586350c6e21dc0f9851910fe4c2c44046938b221fac17d8315013a008c3498841103a0c1c41090af1036191431a863710ee07cc28c8829261620aa410c5910fd60bec18a86391df2162c41e88350b2e2082420c591220a16443f582fb062a027403e807b0046191431a863710ee07cc2f18519105e3d548cb887505b247ec2668850905f0b6442d46938b221fac17d882f10810bee03d80790d260c5c17d469380f601e442e8692905f16443f58315105e18e477c858b125224842cb88b2905f0b6443247ff8b220e2c41747eb80f601e48828645123a185c7de47d98c72192200cca5911ee01ec03c8591062e191430b863710ee0bfc04e85190042049418b8019012e50043ee87d50ffe1f643f587e906064c2a47bc591220a1efc2c8910500f601e472d8e631f7921b6436821b11ed3d567aa855b0ab245d27aad1c50aba45e23fac7f51eaa3ec41178fb69eab08c41198fec8b333d542cc4fb58c2e443a7aac0110b2249fc3254f318c96052c492cf550c89154682a855120bd21de03e80790c2a465427584e690bb217418a459994b2166242ec29527ad16665f785990b222174322487585d6219c421830910ed217630b802303e601ec03c8fbd05fe3cc442e8919124a21d42ae830b1ff13cc6857802303e6027403d85e31e623ed47ed855d10b6248418588729fb73fdc2d790089f6b40342d790229e63008c0f9807d203a3f6c7ff91970582216a48ece5b0dbe08d22c5c1e70b16188416748ab80f601e479843cfa66a0f3c0ac47f59f6a3fac11b900a8b332fbc2cc85910c8a027401186390bc607cc81d855b1ff9166648680230b221fd44558599123a3be40f9885b1ffa01ec03c86450c2e3ef415c901aa8430ecc28684e0a83f33f42dd8d02a83b16ec74b541b9a2616ec68b54198b7e2e7a5c0c5c31701505e2dd8c9a92bb170c4ae54158b76303a61bcc6f080a30daa09c14305a125ce4be85c112e550460d181e2a74f16ec2de8e2493a7047401381f292ef4e6c2fe492f92ee24bc06e89d29bc337849d389fea81f09a4125540d8b1e22741618624a2cf07ac0d882aa89bb0cec26e83bc9fe33fc41c491669deb005477a540b815606629cdc3f927354a962cb92a4a1f7193487d54098986117aa03c4eb09ee0582a02d3cd065e0072a01c05308ad4aee959879988464aea291c79925ae148a84ec5f7213948c606180c709c534ee6e48d3b061632fa90dc3e906e948662d4864aa353130432451a7a32e469c90c85632461465e90d91970ab246a290dc55d0ab6486a456c5af11595006050802303d5441e01381029fa744247e98389220d4ffe2bc81eca7b3132c0b0533da67a1bba9e3c5bf0b762ee29ddc0cb024944d60099134a76f0a2417751818e02194a89ac02906ad1a0e15e8682a23302bc03a50f792f625dc2838984a1670684009938a9f9b06bc0f54fc7815a0a027e0c0c9023d3ea6055819e9edb0fbc19a83769e8b074c3eb8f09851a01441564e8b8aba16762ce83649caf03040904b8f8a0614820ecc05503b12a1e9de802d01ce0ab252cc5912209241e14693d9278d241607f92f891fb42cc32d47c18f82287234bc6970acd)))) (q (q (ReplayFast.packedGroup 6 0x93c82d825b20ba02dc014801300420ba414e82f520a613340ac869f0d424d4c186832920be297c82a81a3001a00d47d7803b126a1c822a8c25d20da0fb449d4407835e101c83644dd84ba415c0d78406896b095c82c4409803241aa203c25920b10d8e2ab836320ae07f4840880920b20fe41e1c25920d90d8e2ab85631e7e41b219cc379080d0c9e00b806e836b06d4115422f8afa07b2110c007025e3eba0fbd06920ce0fe47d541e38032078c82e81f720b2164405a93c503a20fb41f3906120da418c2ac832b04423ebc11781f506c64152117c2c720a204bc4b0422183f644147e641e384a2097c0f141f7849a09640f1d05b20da02d41f693c480070e2c2ae8002808300d41ce80650cee1c2433a8731008241b42f48559081217042cd4041806a0e7403286770e120fcc83185ef078500fe2f485ed20d607f482d4007867241ac003803f20ba078c83084dd03ee41540209065044208bc82f855106fa1ad4833927d0026068466782bb20a108be00384dd03f6416c0fb905503c6418401f905d194a1a2c833814120a20aec234822e84430ce41108ca50fb1088600384dd03c6418419c906b03ee4154020906503f6416c00c805720be0c9c2d041e3800e00fc82e81e304be41b210ec4b524ad078e19c906b003202ac02b8eea800f415c2cf800720c22eb453740078d6a419c652905f0b3e415c19c906b003202ac02b855d06fa0c9c1b293530e0e001c828822127da0fcc8329063043a416c2f9885c800f415c19c906b0aba1ad48338ca520be0df419388e320d20d943798ab10de24a5415e81e3000e0f5a35ac3390d331274325468b80921a2a2cfca5920ad137605584dd029a01d226ec64b0673167c83084dd067241b482e891920b6081c01d919d20be419c35a905705721bec859905108d22f3434c8d0d11a91bee02b82cd02824e2c008801327361f2c08f46b5a5ee3dda2cfc0ab148a415c0ff89a7096b005c0384339807e415c19c8207070d0ce626e906d007e415c0558339070f093c82d43398642330201fc0ab067201c419c80ab00ae07dc0fd81ff20aa416c8358019007e0284830838707da4194020c041096a23121c3c01900ae41b435a85590bd64194964927d07ce41a48339063070e1194435927b0b3d0ce602b8011008e012482a905f067207ec0ff905b20d600fc8308327008241942d0d3ed20da17ac46f4339802a07b419c906b0afa15e483084dd20d90ce6024905f008e00fc2a8906106fa2c8a01fc0570156006405083e920ca0fdc83685e907de418c1fa90690b2232ac301803f20ce329482f83df1f2a0e3c6ee403f8732147420587070df6168401f855706721544196804906b20dcc25b8e009957015c055801901420fdc1f48591064207ec2fe8fc6993b0c847924bef88fe3eaa5e6c4690266045a5d6c3f70156015c7b74a6f84aa4162522c0570156291452cc25d20d929167d983f7004a0282359c6b300c924861f9906d0ab241ac0fe892086ab11842378354947f4d1457e836705660b1c82889df825e045a1b3cd63193e41842ab857906ce274e1c5906a934f15f47c0837092c30e2c1b28d4d00d11a3e18e88eb0d1e19ca49dc24f04aa416c7d0905886670ccc7c348eb80b63c0c7a3806120aa00bc0d38037005a0ccc82f48e3994a417c0a688eb20c23c0c0558671127641943b49055008241ac471891920b524ee928852c91d73df423f913f11d52466126824f04a6416482b906d035e07fc9ff472186ca15748354493a0b6124c382c24f20ad124e49a905b006a019433693450926155c490906d07f20fcc834906310d611bc232905120ce050c4e9859d858e094482e4493a732418c1f986e886c700d43424355824a414219cc1a703ee07b2117c133045e0ce4378422f849e415c099822f1f5e3d1c3368afd022d08be1aa822f096a41aa1aad065093a235482f8049263a07fc835838710d60d8c831832506a908be13084dd20da02ac02b835f0af207fc84081ed1f5a467482c8015004641541219067271608bc8288469155a4a1c24944dd8b921c1482889210b3a00ec103905f233a419c46a86f1252a238c09388f70156045c15984dc8e0b050437488e320b51ba6129906c8b3b1184374859d20a11ba62349067029a238c490459d8156050408f801312324d52020c327126a006435a821d20b617cc49d83f320c621743828040843b12d48338ca520be0c9c0a680ab126a08742a88e8b20ae07ec9aa801503da155c2ce46b5896a419c652905f064e053483682530bd2416c10e88de896b02ac02b86b520be0c9c4b084b520b6011c374906d0bd2237a374c55120aa417c193835f093a006449a939b20d211941b186ed0dd2010483183f30442124c6f746b5803202ac02b8049096a0cac83186b507e6028235ac49d0b2224d483685590d6a0d9c230846920a205043ec81228d6b17a42ac86b4896b24d425a906d0ab23e0c2f486b58de61cc401f44b5815624d425a836308c211a4232905120d205041fc880c896b0064055805701424d4c38386f10e4202ac49a83f920d2119428e898720b612d4093821d26aa41540fd90570aba096c0d186b5131341741598321062d261e2f9840a92c3094c83685f3126a25841fc83f320d2418c232885d24ca21aa4b0c019127702ac02b80a0926b0e141c08379118a) (ReplayFast.packedGroup 6 0x41ac12a905703fa05d49e288ad20d902fe05f80c8808301040038faf1ede09fc02c823b20a2415415e81e6819300d403e93c520ae09742ef906c817f00d403e93c520ae000c0e8906a806b4184020800320d602fc01a80c919820a04836825d20ae187c64b88468193055c01a8003008202fc0648846819f13cc1a940c9800641ac2bc906d04be032201ac003008202fc83580071f5e1a5413e906d0bf6419412e90570346415401a8f8d00ca19b49a2939920c60fc4067906883473d140fa40cf88de033a05fd06b040607f482a9057017e2962067c0cf20a101961c28064817f001c7d78035001a059c1fc906520d23e341c283550566079a020c9290082415c07180be82af415c071c25b01930c8482e40bf800e3ebc001906b0382080c82a80350082415c0ab80c920ca074413f822d044241842b185650ac20e141b1906d00ca068c83483f30cda19bc83193450dca1ab4195886b037e038c235846f0542183c05f85b5099a0eba110c3f714b1055e02090570aae000c83581570bee41b4054856320c1055e001906b0382080c0ab906100ba3dbc124827e82af088483280071f5e000c83581c10406415401a804120ae155c2b1838506c641b4032906902ae19b412493451ede427402c906320a211bc4354221800641ac2fd811883c70e6c28e8f2700c907060209057000641ac0e081d18bee29620e0c0030aae16ac83541a3834600d403281c10d6219d2054c05d01520282064c55702ce41b42b1906107d20744054c02506e101062ab800320d607f48409059078607f442386948007001c7d780190006155c0f1905700b63a9c8089055015241842ac906d01920102054c0071f5e034405441e3800600642ad855d20da4c5483040038006001c7d7805d20c20e2c454800300ba016c02c85911f6a46840f141e7a82200d435941e38006017402d80071f5e41841c5905700b243fc8284003800641b447b8221000641b400c8591278a095c83087eb03ce078c83241e7800e3ebc1c58019001a3c0c117905503ea069c31e833320be079c01b867c84af00341b58257005e13740d64257800e3ebc00c81d120ca0e742f48065123a19d2110c019000e3ebc11090571d4e404482a822f20c207440689064845f001c7d780350d0a418c1f3804180824192110ca59000700640038faf0192419405083f707e6418483193990de62ac41108685006a4154808800320ad088600c80c920ca001c7d783f320c60fdc83093991a1a19dc3798ab107f241a41ce800320ae160403280071f5e00347818001006e00d482f905503ea069c19982b3058a1542001c0071f5e096c4c48002843b02bc10e41e786f23bb2098c13120b506be0d7824d20b104c61fb86e881a304c48348f032022415401a80d107ee0fbc836906303ce41ac1ce85e900ca2194336867720be2bf4384832d08161474833837308c2121423d848320a206cc0f982b313bd079e0fe8407045d04c61fa813101a302c475380d1081104c67be906707360fd4781905b03ce0ddc230848d090e414409880690cda2bf40f982b3022d079e196905f006e0cd48318f7d20ce0e6c1fa81e700c906c60d882c503e507ee006846108d24144163812483cf19dc384925d20be3e5401b88650d3a17942ee906c82eb15e44044159816605620b3d06b07fa3e3c2fa83ed02b2059c050807b20b2095482b85790bc1059e833805700b201747d7814f026241841c4879282b317d41f6867a8233106c27a841c81a307f440440cf801a118423288b9023d032605a9380816f04bc03440a987d2419201fc2f90455003600680b70036008401380c920da097c12c825320ba416482d9243044a0bd4174823b20a6415401f81eb03fa09a40fd906b01423ebc0f1803520ca0e74020806520c219b41fa83ef02ce41a40ac9062807f0034064906d04b24164921825f20ba0bd482980290042006c009829d05d202dc15982c720a2034421d803f20c23f9c951906920c6056434f86670442044a01fc0290042006c009800d019241b412c905924860a7412f905d05ea0b1c068843708764144187825320b6089411d82af019e418c1de80a92516026c1f3828120d241940f3803f124211bc74d40cf8052008400d8013001a0324836825920b2490c14e825f20ba0bd416380d1086e10ec013924720a20acc829825320b602dc78183a5019e41a42898175250a419412b80cb08d214a483340cb8196046212bc3792562417a067c4cd08de19842eb8e808193003405b802706520fb41fb83f907e64194830906920c6033c0f982b3126a0324828846f07ae032e94b886a8193009c00680cf03e63c0c06480cb05960b1c82e88db0969033e19483f720c20fcc831832b07f241a41f69065001a02dc01480130036008478185570af241ac1c183650dda4d3c12b82e9053a05641e780cf20a5095e194855707e6418c1fc906907ee418400680b7004e08ac82c825720ba0c646ba82b30aa3198482843298036008401380a1065208ac82c824d0162416a194c0210036003401480131e060a7419485e3079f15fc9f2432980520ba400680b7019610ec067843720a20ef482990630bc6155c2c19061079e1464834400da0ae093c82d80211d66415c127905b04b641749a0825d20da0fcc83183f720c20cac1fc906900361544832825520b2)) (q (ReplayFast.packedGroup 6 0x16261c1881a8a5313cc29441e789ea079a11fc23f25c5160e1fa8bee8b034d34996457f89d650822b4c26f048902460bc8090883f18ac20f45678c9e1622196c32d066e11722b2cdeb1bf6141c6fc4561814a1a422aec05125d905de081810700a63d0a05fc3e7017d001606181770009156630a90ee80d301a4459838907020dec814406980d215641ca838d206515668fe839b204901a603491fe8aa313cc260853a8a870dac12544cf8a3e133c1fe83a50ec9124e283879086d318dc9b741e19c1a0da44c0849303c21912249c559092630b21b4c55106d2320c2ac8c2d25ca31b42a186391932304c28392f51b75150e6368c3f25e23244317836118da15441b48c831932141c29087370e361574238842918f10d3629e8543069915667068c8b0ab215462b0855118d915665688e290b5218dc63683691906326428385590db515462a88c3e8ab30da46418559220a18b4609455186d2320c25885508ac30da464184a5187d15763268c8b0b824b346274559a7fa07042e483fd0cad15469728980892718e424945298982116228ec11f27ee049226ec4f309824bdc26cd3bb1e3e116226bc3f90bbd13462848bf4896b05fc1ab436986d23832248d2b908e90da66b583691dd2131c4c084f5096a30b40c684910ca512d62498ef915a1124e16e8c1289232904327864d025a30740a98c78891f18f42c5448d8a7a16542b34369991620dc41c85c1189e104c23e81e18b522b42034c0692439045e326842d09223bca08ac0dd02d9002601880610cda2bf49a2811508de002408b81e106d1122629f85d50ad1121e29e88f109071df43e2447d92ee181219ac5390ed508c619a823120e111ae058819e88170a1c15340658c9e0a5418780651af110266a782d2880f07cc10443d7a6063d2c5c743cf8b6a2ef21e2d39505550f0e260864a875f241c7994387a5f23ccc07a87d686ef0c1c9ce436b9a7a074a1b3c48102450d962ca836124550d8e13585fe85df1de436a816309a20bba0d1c3f103450d5681483c5204d0b1e83d911c836f0b1c0db8b348697014c3e38358866b01fc11890e7046e43f2195c0bd06dd0ca600a802702090bd661d82e998660d2c61a41b7836e0b1c1a28b22859703ec0758fca8593014c78b42c7a00a06da162c5a722090b0e42182c301b203744bf42c393b2035c62e429d87ca13bc1de83de84ff0c0c1858d8484d3031c26b4265851a3e1462f425780961d2a0b0c0c302c10246052804b012109461498120846702f41b9422f89f2392c27c92bc844b328c65b42218a0a21320fdcc3718cd07de18192450da60c7a0f3c6110ca5078e013801303a9074675887491d5907061378604837f4ef415741b386a2235a0d7cf091e65069e146930483470cbc1de417f8052005c081417582ea036406d8a4282eb29cc06b8c6082cf055c53580d718ad055e06c80db147504de03e83f1014104c6098909f026a3f72098c12b025e3f22094c5051d19046e2818ea081a339fc2838ea481973aa49af8ebc81934a7428b40c58c2a188c16840b786c215b2054d141209e04a486f406991660e4481a40658c72441497b926105a20c8c30f847d1f81010668985c3173900d60e78101055d00be15582b1018a012c0bf809109f20412006c911026604e409b400784662104184830b1341000600080b120b6094482e824d20b2094c836824f20ae00bc82880071f5e003483080350cda28fc23081fb08de07da01ac0011f1e001c7d780b120b600348308385005e02dc828400d84a24174126905904a641b41279057005e4144000809b012e001c7d7800d1e06160c6b182c305924ba4097846111d628fc336402f800202c482d870520b60034017859d023900be82d80350002026404b80071f5e0034781811b008241842428489091e123483381b320d207cc7c4836d0afa41b4016906b005e17ac0f18f8e808300d408d8127000e3ebc020866d1e8e41540d381eb03f2274c0344041a68a00d408d905b08c2001c7d78253049a41b41b39058806b000404b80071f5e0034092811f0566049c01a905b0082415c16382cb058a1a3c82e4041870e00d605880008007050c08f400180060004382400589b20582000c001000a4182000c00120ca016c1f480a1004a0064835857d0105001600090650006001c7d78005071600d2002c00120ca016c0018005006b059c37440058006001c7d7801901420fb483685590bd62474002400180b6000c13080071f5e00d48358019073a0284020813120c2094c83681af07f20fcc0f9906920c60acc000859d20a1000623780cb10d60004686867700c901068358003008241842c186e88083155c0038faf073a000c2f9825320da0fcc83193990de64d4c68686630e0e19dc4c380690a36049c0cf831b049a099482c822d044900d600180350af21ba201ac03520c2000c7d69055049a416402d800304c2001c7d784931edd00d600186e90afa0fdc0544003800e3ebc82d800320d600d402090650192415c2be80d081c700dc1c888648193416c01a805d04aa097482c906d07ee3dba020d05b000641ac2fd803507d23c0c3b34035800641ac7818035008217ec3b340bf8796106a020c03520c2000c83580071f5e41941c280bf20b201ec9e2905701c6074402040bf817e418c83080071f5e41941c280350006) (q (ReplayFast.packedGroup 6 0xd547dc400b803e00f400591c70fce1564292400b8f2e006c00f803d013e0164007800b0a02460c02b879f055a04140bd88a080af002c02e8057099201a483f88dc80b3082c141809900b2015c21587f30f361f9c0cc85a901fe23b420281308417026490a86450c2e109c156409f80161404141801f00ba016444d8637093610cc44f8505116100f601e8797013e45dc3c9409f8f2e007c01e820b238e10ac007801b0212460c04f8099060a10743d587d302561e8a105c79b0d82209a01ec01f25ee43cc31c87a7007a471c3ef87a9113500f6879800b0a8200f200fcee50416007c04c879700b20d9402b8497001a03fc3fe4497803e13043cb8ee501c202640cc436588c21e5c3d6801f1dca3d42105c01f08c21e5c1b2801b001e00f43d386470c2a0634081904c803f082c24b8461003d125e24b878f0c8d1fbe14783188f1f3b943c0c5350ca5125e10587970c2e1e3c156420b88c21e5c24b805d00b2015c00d800f007a042410587df0f021ea431a87ef001a43d486947ef8a721fba3efcee51e451ea68c18647001e1e5c00d81090f021fec3e9420b88c200f43ef820b1dcd016e1bf9190803f002c141850721e6237442988e120fe236402e805b003e003c1ac89150f560d249fd47978f52002c14192e511ba1e5c28389150b823c6c4614797a5ca1ea400588dd11ca170478d88b6892f12743cb8283001614047c88901092e213493a8507229e231a24bc49d092d1e5e77283650f2e12743d4801b031a003c3238617055a3d44082453f8a7e4a923cbc365093a063432386151e761ea402c80570036003c0818529001a1e5c3cd84a10f251ff67a881988ff7026429c81988fe73b940d293de8f57017402c8057103e0e9c3d591288a8314042a047efa3061f4e02e805710964344864837f1f911e7e02e80590f3d1f3e316830b26c10c160058501060a00f471492e50a821f3a2acc36500b6015c13385588f570e447ec420b86ca026402d921904ea16a4263820a8f53064c1b2478589da3c823b3c76722291a0e046824a8ab3072c104454180ba016c02c85591e1d149640585c311c90d961b2805900b6156429243658a820d9418b87d30d06168c2d4878506121ff23c2c7a90fbe0b743f9878506c24b943f346839dce0d9434185a70fde16ec3fd47a980ba016c02c884e8d070c5c3e98541108a0c2442482dd013e017402d85e10f52246c3d588cb057a1a0c1c48361230a12fc47647a98a820c24484805b0f51211649385bb12291ea62e787a911951f4e42f83650b521f4a3d3c4c1085600f23c7cee50036003c791810486cb0c5c2a0805d00b601643c783650f4e2114424838b109f1a0c886484980b6016402b8ff9057a3f523d3c05d00b6016402b887905760ae47e8838b21e10d962a0831706ca21523c7c8a506cb0d9442488b10612192c322863711360b743c984c5098e1e3c44c43658c96191431a863706ca23a448f885906120b743d384c5098e234c3c7cf6705050d9604f805d00b2015c2ca887d10f2218c4278361225e40e40978fab0f1e0d942638507050521f602e884523de0d844274541910a15042dd888c90f3016c02c887385760ae487c487189e614ea422c05b00b21b9637291888fb7108c8db454180ba016c02c88790fb6471c43e85410c6a18e418b8889108a0d84435c683221a0ae487847db91f2150632285a90fb50d362a0834c90d31d9c889486580a63642411cbf10b8a39022c4c5892086208c910485d80aa024a426d2d30c2e1e723a1ce070b722ee22c4c7430b1240e2423c0ab029a214422f4801823a2002421d243048921062dd8c60907b01e405042f585ea316c1a28c4a8de33dcc3788c72907719548fa48398102000240ac37d102920de27f86529037483c9138379246920263d080dd0bd10936126825323891fae15d91ee8f971874168479188d2119c8ec47678ece11bc23391ea8ecf47b423491f68e9713a427f4749851a0b4221dc43b087200b219dc33b1f090b1e83d82c720f20f2489847318b361dfc8e547218c721e72348c3db0d211c267618e950a0e3b62383cc8d26723702382c12f02563f0a09ad097026a3f52373c1cb05611a263738eca86730fcc1db408786721a2404346fb80f64a1a379cccd1a2a0d8467d46f1990e142463346ed90763b12374c5050a0637da372c2bd222d1b6e55c8ad48da705d449c80dd13051b1e275850d09c91ad605a841c890f140424346b388ca119c88646b180523d6a356c4a1256a1b5c1d046a78e66147a350c4a50852140c481469f895a1a9a34ec5bb19dd1a3e96b8f368d1720bc6a3468581563c72121c077048519f641e886914ea035c631467b8042040a085c029002e042a33bc153084a4e4c9db467580aa3b8a0b3c16713aa03744bc466f8b763142336cb350b762cea333c0691bb5198e34d88bd22320f92240c481161d198620986048caf4bd4780461f9a3e16d4694460f99ca0b6462845f38be628142da8a0a8be716ec2d98a028bdf07f492182428bd727342dd89d08bd31b1c15342198432200a2eec52725ae1e82240cacd05be254a10cc48104323d322ebc87110e5168630b861d0c4606d22cfc4290a1211c22cece2d0b823a5a2c9c405080238ba074c0e901ee00b2244c6290911121e2c984868b3712848d643638b520d8a2c5c62b24e1) (ReplayFast.packedGroup 6 0x184c10181cb0bb623941568323011e0c949558a6f00d235047de816109960eac1ca839b0eee42421d5c00f14520eac1c6902694eb0814539c3c502960ac2129c18f11be049c89f8a59078a080c0e585db011e094a537ceff24360f9c19f425384a61ddc03080372125296652c8a6b8646052452fd2db25f20c6252cc20312230524158490186a62444264921512024bdc1e28a45908a29061018a3f86320c8a514d045207a16bc80949119222136a129d01704a6412a304c6d10c11288e1fa8f1093bf2c4c44b8379117527563b4806f02020ac2474c453069e23a248ccb771f360ac20e1c84d0386066208dc8ab051e4b6c2a389188197046c06548859e660a3444249d39e660a3431c931f023d151e31085450a8d269e315924081973a3476685090195046e9af811b019526862da8b72931f0aac156805124f1263612484da93131014511415982b23bfc1f4889d0b1d261e94e8efe9303441431c828d035e3ccc0ea81f9023d246622586248dcf246415845ef84ce1b9c9f581cb0bde19e2480d3eb12011ab620086ac92ff079c32246ad868a0d8435649798826263c774421f836a02b2031c21f00c525de2e685d51a49130e2e18b96896f12dc261410d8b76372a066c0cd021925c6021803b0495130e2798847098525862dd8d9a837f07240df44c3898641340a78431024923a647482ac92772dc42dd8b7a92731e4c155493587fe3142496c0670f2e468a369c9970b8226320bac6d302ea27723f3c4051c6d149629287e7146524a601f82fe924f0dcc19b845691d3188c474459f8c56167a490c41324ed0bce17985a091270a3444948919cb6224229fc62f0a7d247e30f891d8b7616cc68e491b81fe0ab430e80e09233014c33c49159cae4fbc09047afa7d6099c3d749118dce4fac0e58267048a490c0a38208921316ec69049078112503a2f7c04b008a17bc10448ed8c76188447687929203072c37393f1052223e433c808b81164f9a47cc22b01591ebe0e5824524864fc40e582090d3616843d748f7a40e474c2f6921091df188430b8623067e39bc2c7447d8826457c23e48b98692335a2a3c547117123b61b6858e83474a8c0d1849a91d710741ef48e9852221640d9879291cb1e4c472475189ae1d421afc35f105923963cf802700b9083626d93eb0396099c10648e388521d82470c1a51021237e0e68fa491bb16cc76748a58b9a3b4a376c285195d134e26986ec9087357c2818d5a841b210c1064875914a15a2436c86d10e9034606885051d11236e13a821184263bbc108410d821a0ab20e3c8d9039a071c46a48d985560ac407d879291ab1e4c00d82ac91a7234c5cf85b51745234e2dc85c31a39232e18b828f25224aac17b488f85560ab40f1888e918f28a470d47df85221f7a3dec5ff0f7a18123ffc8a504890a2e3ff828b204a0e3c81948c581863b22461c7931173216415648b7917e31ea459c61d1e4522c61a28e408b0f1eb42c348ada73e04123dcc8ad0f723b6a456c5b30b7a3912454c947058e2c62259c4f307f212ca452c13b048d228691c8b52913f1a140a741c1a7fa1ef40e0440f882a103c050489b8b862eea44cc02b002e0752446cfc1059903160628d4e8ddb1bb47514889851a3ccc7a282ce910b3d1408f487d8b6a2ada43cca9f1591219642f802c90c73cbc3bc411f85a60a3408f80c1055916b642f85ac90b3040442c40e989f2218c22c8457069e03a2431c4f9085e1b04074835108bd125e14a849705f1217ea01845888fb11f4774485981de00b242ac5bf17d9214e183884b8a0e4d82424c30126c11eae14692f909320aaa21ac4350f55211614782ab039a4ab496d80c302090bbe18592e10a0a054c177483d8c9a29f2417c5b5199d1fce2e08cc68d17159428285091bd90d0e3f9808d0685027e215809e86070d4c19f427f860632c4181827f1a5d0c0e3458303105e3352413c45105590b5e14a80e105ee0be487d9081247a0b5a40fc2df128d05de9188176901703e497c412b825e04ac7e743c98136065a1e0cb230b762ca21a1c4fb1e6a11642188180858f0b1c097800f801e0d0c1e083c91f75060698b81808ff71fec56047f389f63cd422c845f086210bc98b87f2900716d459347fd8ffa0b6416f898a8ffb300c16e89708ff706f455347f390ca0d5a3f3c52512591f7e19482ae8df70b645c9400b80161bea3e9c00b107910ee005843a8abb002c2ae40e9801603a23dec00b27d911f6005847c837f002c0df4137801604da134c00b04d11eb60058fca8f57002c9be42cb80160b2a132c00b04c91aee00586ba8667002c19947a9801623ba3d3c00b26511e8e00593f48f3f002c543479b80164e6a3cbc00b27a103b600580ec8f27002c9de45ad801616b23c7c00b1edd1d0e0058f0a8d5f002c3574277801609da24cc00b0931028600580a0805b002c01646c18016491a2f4d0c5219a11bc84c45598b8226da2a0c2dd15b5149606e80d912e1125e7e082d0885716d42dd8e10884f108c3de428385061d0a1e7c5a9231d0d9621280db0bd2314a1aac5c317050c162e18b928507170c1e7424982921b9a105c20b0b76170c5df420ba78e38220b8c3010dbd02b60468248813f382404cc5b31c0d0176005937480b34f4c401405782e2065a01ec34f2619007e05680748037002c07d93be801f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c002849d25ee191c99286110c2e0ab4069805100120c8c180800b03aa03347f0802b06e6290424e80690bea194c0b0811f049e127426f858d120105861e68d60823f127452c8389049a137a005c323060212743238617055a205c0c780d325ee168c0c99149093208342ba816104a61dd47cf800b0b6a047c705934b1bf9047e08f824f093a3f4c3c882bd19f9047e08f900107023ff208fc38907364662004c49d0c8e185c156805101a64bdc99285a3032609bc2fb85fb064207540668fe1102e00ac1b98069105e002415c8a408013002415d825f0f1100268b982592315001601c85a30326047c97b8647264a185c15680d300a20a0c0ea80cd102e00ac1b9830306460c0452092f70c8e185c15688170b460dcc1818323127a2ed40938653061a0c64956800500110c3646f9002860717ec1908069105e0b8e17182bd0572444a171cf7123090a0e3238617055a184c30a92f7264a168c0c98127045a09bc8a492490932063c40b820d0aea058411f82530eea3e7c005833f06a60efc004900321060a0c4ed4009849e405c88491d723be00248464283a006466c1c291aa84a7184c30a840f1dee0c0a0b0c1610ffd08368a480a0823f00e42d18641023e177c0a492db147e00e42d1811f0292024c00b837310ba4b6c11486410bbe4c942fb85fb26820596141803304aa097412d91be823f00e413791490392073c924818f02921e7c15686230c3a1884179865310ea29f412383d907a61dd47cf833e807300e408f81650c8a485430b81950ed20aaa0b2c11f007205941028252823f047c01c416580720cac3428038823f1a2c53a8f308073047c1068038806700cc374411f8072047c2f784da823f00e408f898d0789047e2bd803880b7384c7b58dfe807300e4937864a8073016c01c84c902ca047a02dc03900b60ac433c804b25221f7c9f3416580b61a3202ec617111d016e01c805b00ba132444787ef023f0c8c0ca827c80bb4be40d7832903a9016e02e86e1039e00e4264805b0c8a4b0c308861703ce0ab41a981050052162202dc0390b56047c26483230a6a1c9c329805b12460fcc1d4411f8072132408f864f0f01047e01c86410b56047c18c415992ae0b1c59c412d93360b1c671411f910a0a3408f82d10af20c8454f403980722442066c60d06b100e63d880cd0fee049c02e831b053e3b8c2d5835306b218d42a284c7077e00ac014832506620cbc0ea822d07563c6c0b2812d0c3a0a34329932502b20f6c3af822b14fa00e49a084d702860eb437f830d0d9a1a0417187ed0196142c2668583131215922c1d07d26c6160a096c359065e131c31a8f17025a203c3a6850b17e903363d880cd09b5177e97c828d1e8a04fc16940cd819a0eae0a492da819b033430e83aa85530f941dc40cd8b5629ac99284c70c6a073c0e485df0ae215dc06682ad0c4605641548a3e8b0741047f484cd0a150aa615682930c46131c0af8582819b0aa407380cc8bbf18d40a482ad0c420a4c2c785df11de06b2535c14925f1237e8c9837f2335221648a828d131d08ee11d92aa8af7072c26d411f851a18f408f432b971a0ac2066c57b017a06b4195405d80ba1a2c0668a6f00ba1a2c06688de8d1724643428a72819b03341e282ab0c3a1a2c3c084c88dd32a1c800468da5223ccc18c41e595b62cac58e8b1f163207944a3468b819a15be15881490789159634585650dd2380a066c05d0d1a18d432380cd099229ac1918535110a073c558856f0af22b4440b810526ce4e7a442c635110a1fbc4474ab180ba1a3431a80cd14d6191c264853515622b461568ab98c3a194a558c63506462a7c32384c90a6a0aa440b82d3154f4c9c3294a9fa64a15cc0f492f9273e224a535c68d0c6a191c06684c914d614d4737835b0ca529ae31a864709920c8429a8653124718d430c861d003a263c6a0874903ea1d7a41bd24f102119d62e08a04819b1a3431a864700ba064c5358a9f0292050c96d82ad25f20334311861d0c4207d40ac8583016219d449180a08ceb188c1f983f909d216cc06587ed0b6a347a2c1c7270c6a163c6a086750b060f7c2748836953f0c845354a879ff60de47fe49a18b662682535c68d0c6a29ac3234a7d86a6194c1ed82468d1b01742d5405b8a7214d4329864d0d1a0072019c03307220e148c6403380b64662018c03300620002520cb2b27822c7202ec05d148229be522921494b33f6c7ff4a458c8a18443c0864a9483017446f41619f7a3c6c0b042538562011433c405d84a60f140e5805d0415094e89f85db04a6132452088e505552906101832324d21e02129c05d0492082a02ed13f04a6064c0ca805d0c961914308861705560ab40e68769020a00a41ac858986e614cc145c28b0b11017612981930bde211402e92f714820f12480d00f206216bc813405d84a606540c989010ec601722a4c12f0c4a0e9a02ed13f04a6064c48081950c82152400b80130022239402e406185ce1b3c33980608c4b0e441bf91288a9317bc04781050cf20a4c063854904061894514c5810645240612982ad11cb18743c047f780a60154158425384a6132490a92f7078a1b2e2f78a4484a7240418d829f024e0b9c36586cf0fee19cc12988df8c961ec63228617075705241564253831e237c093913f14ea296412992f70c8e0f143d886150c2e) (ReplayFast.packedGroup 6 0x1431b86451c424b94365429d800a18dc3228277053a16ac155862125ca38843ef9291031e28fc1588e2125ca19e4008832b253a1e8a195c637011e191214ece2125ca0ac433c80110fbe0b84139829c842f085c24d429da5ca4a740504277800a4b9431b8e21258a38a413b828d1126263c21b840884ef0014972829d012b09bc04a929d04ed0a7696280050c6e38a49728e21053a046c447429d8fde0c8a005c29d00150c960ee93ef02390c362e08ce68607362c01483ba85e728141a489dc84fb026c13e42e78ae2122a060c63b020a09a445680c10ae2126a106c055019905661068159073e0e4c1cc9028846b4f0c36887950c1100260048fe2845f1d5421a802c84530f1c43390c6841b05641068395071a410a106d02f0736482a0fac1f507fe101459d41f596d6100459941eb9dba0caa0eac6450c223c8a002c005031a07520f2c8b305550756002818503aa246c26441d58c8e184430b82ad014e00120e1d1331f163f7a0dac349247106ae20b83b11dfd05661068159071e0e448244159a07e0e5c91a412d89f613f41a94117834a0d5a054c9c5136e100c4de4009a26e0e448924005800a213400480ab13a9024e09689fd0802272a047c0b10d2900de12380a50ffd0026002800909e600dc55c82aa806f002400281c3012646c413a81cd006e065404781aa812700dc0e1800500120564054805526f6024c49e811682b3070c0048037000a13cc9e5893d02b20c8c0d5c5811ea101361d386250099056644c892102b243ec1dd415986b63d42030c0611281045e87d8978820316d44df4095915608d2004c0090556187400281a5006e36ba030c2c715b901363f18fd88013070c96280090b523be446d400983864b1401b8005109a002432392f70c22185c48a8899034a0ab41b9810106ae02547a183bb04b201a44544009800a0024030400f9bb60b1c4e1400983864b1401b889906e6070c01b81e303d600140548641022e127400485130aca2fd4007889917ea06941dd884d03aa2604026891503ca0562004c0a90c82277c004800f802a06ac22580928013190408b88990152277c0d283bb258a213418d829f03aa2604080804d122a448c96d82290012003c94e8511036900260198549001107ae9628005109a17ec191929d00061dac98f93670349077e45587be838700dc26d41b5836a0172054c05508a6024a01bc005006e02a20dacb33165e140c59840a985560a4430b861d0c464a449f380a9036a0912054c2ab0c3a2134136802f0ca500de00280371ea218449894037806e001442680a9023709bc0cc80b311461802054c037000a21343d785ab0c960014030d3210c8a194c30b8826806f001401b8061039e072403e88c3065e1b042608f4e80c300dc00281c9039e01f4461832f00c209bc39380a880c300140e481cf00fa230c19786c1109a01847a1930d253a0ee2054c1c9039e01f43608d41109a1ebc05492f90f0a0ab446b81eb11de0eea054c26d039201f42a38d41109a1ebc42c8e6f0152105c08d926f0b0a077c31e81f482370e94228865321f6352444b8b1325360de42b28bf4815313e475d4037806e02a408d412d87fe10144e840a9839200140548f51064618749a882ad00ee15841a78858823700dc0e48005023613cc7a88323100e186c9a880a504563d3c3ff853907b9046e01b80a9839249b4030c005109a18d4191929d0d5e091c9a8811b045500de00286350c8e00dc229844f15a100de393800504de09b442687af0c6a191c260803707be43ec0e4851300c207ac48a835b0ca6046c0e18451045e0c8417382c702620bcc18180a90fda04b42e68ce48607032c2c984051c450b9e002884d122a144c6f08005109a1fb44a040618c6a191c97c84510ca64d4400e4037882e107427c83e3013a23a2004c2e70d9e19cc00480610eee00da179ccc71bbe34fc4378ddf1baa14246e942e1a27e101a14ec29d20020e548c8429d87360e347fd4283a336464c1bc91aa842714cc325418f83d61d7a02ed02d119e40da01cc8b919bd00de01b82bd20ed001602e832b000a01743ef8f330072063c13a82130b4a101a106d20f240e0e74815418f80ba0f141068005031d094e7f9916d070a45a2126c05306b1083602e80390ad2492417982aa80bb001476e805d041a001401c86452586441430b88db111d083602e81650071017612980050072083490c805c841b00e40e781cb04a6083400285a325ee191c44283230c22185c1808653055a034c082802901860dcc1ac82590eea01a42f188a31f7a0fcc3ae8283047e09341638dd10946374a141ca41164e1b1c0f24259a4c61dca129c20d000a00e426485a90b4614d419189d3154d09362ac89be841b001401c827504de063c02e41c1a53a1f4c14e83b70e95017602e8646831f132429a8ab9111d00160028925000a47320b2d149038105861e693e2823f2d9c5a288a116f10016002892b14e5001601c85a90009002e8019193072246aa004c25505c21b3c3398777210e0e4484540058ade064c002800906460c040058a5e80b74b6c18c400b81a62d1c5aa8b691ebe2df2004c0390b4609bc2fb85fb20224aac00492db01264d0442e801706e60592004c03904de064c00285a301a601440ea80cd00560dcc0048df300b63792004c5fb029201a2002c0390b46)) (q (ReplayFast.packedGroup 6 0xa344c793af05a502a676185c11c75024e04980a8877b07e479943bb911a0be21dccec30b7e2f9a1dbc5bb0553170c5d2402f855200ba1d8c3b10b7e170c6e043b1976e16ec5d943a98b82170c5e1435b8b82170c5d7433fa7a63b2219ed2ab064b0c5c17b43119f3e486c2fe43038bc61802177c4c524310b862e185bb17d50aa600785bb12cd0a462608f391e9d09f6090800c83cb14e409941cb94ae0f8a0e3c06b041103360e3827d019a0a4492740cd819a072c6d740cd819a07940e341358e0a04d213ec27d27e2136a13ec1c7116603320e3c0cd038e0a3c9f89346838f0334002827d038e0aa427e93e105c2204213ec0cd04fa0bba170d2191c520b84060427384e642dc86d42ef819a204401584db039623e2170c6171eb10b1e30a8613067d0aa61888e3e853b4944148c6111c5109f690c8e290c2e3d6415680ff018109de04d85e0844b20a4112830b194634ca139ce79255239da120c8351afd07a61208a2d03d2482c1c09202819b03349f5800511950906120881a8493335c2e08cee84832054903838323fd07a61c6837b244103360f481cb078a07a412480cc846316ec743422f840e092a0f4c0cd03d2136c10bc4c72431080e4158d31060e0c2465041e9800a07a46d784db1c52184432984ef0406175c46388d317ae085c2dc8be317e62f9c5d485050ced085e6b68ed71d820bbc7564203918e234c2da85c317562fa45f282ef17f507a642680cc83bf13ac71c41cd8b8622020d1ca070b76283a066c11b000a0334147929125b6073419e8105918a0412066c0cd0346072c1e241a3819a046c90c86470c22068a0d7d1f3237a16bc8fc40cd8236033447293f0835b17ac0d5c5bd0ce9033608d853515a2046c29a80cc8347493c02d41398b8216ec67241338266444c0979020826704cc09c8fd4819b14e449e800506260f24066418f8fea04bc118411b800a066a066c08b0ca5030626486371c51023e0578604810f25a475840618b96229202dc05b0b7e16f42dd8bc480b7208c2e085c3179500be4b5800f8b7e170c5024005800a18740078b8d05590016002818503d6003a002c00f005e1a14007802f000a081489d402f801e001415882ab008a185c31092e51c4222b2007c00f031a00bc00792f91e66016c88280c1040601841378321011d01860178f33000a003c02d910525f2030407581af040616ac030822d0392090404381ad26864f32043c6fd06da021c19783a8810f22ec30c8461112e4f7404381ab16250186326827d11320ef41ad405b805e003c05392f8805f003c0c68005001e016c30e8f59055a44ec1558857005e4fc40e0932500c216ac13780c182f228a2030c64d0c32184430d836d0ea64de410b402f800a003c02d861d1eb20ab407f80fb0556194432686110c36018471480cd113205e401786dd06050186002800f00b618747ac82ad22760aac328864d0c22186c1928179005e28a40d18303040601841f2405b801e030408d8653249205ec02d411b83be003c0028e35018249441a9913b0382046c0158029002e16ac3d6836d031e4f741f987a6838323640e481cf11a9046e00781c70396099c01582e08203101467240c1a6ca003a04ac99d0b76265a019c8b11cd5003e00291c7000a003c308861d055a0aac01992e51c421914194898f1e1a0b4c0fc81ed0af20c840f4408f8c222222045c6510c9a0074a0282a880670014972800f0c3a0ab415580510c9e001451f835b1c424a743588104805f00745068d4b0b01003e00292e50c6e3884322800f1e664be40d7828d0065003e00292e5001e00bc962811b000a18dc71486531c424b9404580050c6e38849728e29111e0a4c31192c51e3602543ae81c1011e200204ac00525ca0252045c7f7019a1b9a017c005011618dc32292e5001e16ac060865303961cac483802e8183001431b8645011616ac0028e2125ca211400292e506320c8c13981988117001431b86451c423cec972800f053a3c6c04582ad05560b2419481cf04ee08bc06085452516261c08086708117003c002829d051e0a4416381cf01150eb64f983a78b7627ba1cfcd0f073316ec68443938b7639721a7ce650b763982198cb410a0a2cfa195c5bb1a250b1e0028637227e188c44e8e21058e0b9e012835904ed0b1e14986230c6e4b943c988ed06da1d4214ed13f1c424b94447828f1af628fa13bc07700fa025c04e88ea83831054080c0a507bd023e9bc92590c01018613e86b4809b268449d400f800a003c79992f9035e0a3431f92e51c424414019c8ad131e0b4c0fc8573263d003e13b80050c6e19140078033009a16ac0028f3b08fe11ec31b86451c424b9420b82e706da0d4c147831906461c9c05881c10ca5013613b800f0066001431b864525ca44fc1018323253a0dc43f780bc8067001431b86451c424b9494882b10cf2005c94e8371227e15f451f80051c424b9437383210782105c0db81f523c6096c8c8400f800a38849728277082e0a741959325011e0c8c94e83250d5e0c6496d805127e6041401483b70066003c08082c70b663772019c033009a0af4030426d8b762b9a047d325000a18dc3228e2125ca023c13681cf06a616ac32984ff08660cc492f849a866342bc4c788ef0f25023e00286370c8a16ac99286370c8a3884972888f0c42023c2c7432b853a) (ReplayFast.packedGroup 6 0x252a10cc297042a18e4115810d00ca191c32285a30b22127410c8b2115962d045b38b6d069214f431485c105422ccc78d8b5a8433492418086470c8a168c24e821915aa2b3c31493610a0a2b24326865309de17045614219a4920c0432285a30c8e132424e832d16562c9431485c126c22c64280850504322c7a196d2490602191c26486450b46164424e832d0692112439a87790a4e14849d983fd0a021dd42e485b516fa127479b8fa316be086459b432d893a2d2c5a286290b824d845968501066208662778f4904310b5e2dd8b7e844716d45bd4215842a241408d4215852e08ac08682150cda11ec31c86450b46191c24e8e210ce2088c16b90fb060219d2111c10d1c4218e432285a3042a19b4338847b0c8e12741118abf158e214c55e4223821a388431c86450b4619c4323849d065a43ec111432d929a0b7c5844223865a0b7c5888b0315e2088c585432d92aa250c4a785df0a7a0a1c47142158c7219142d18647093a388408690fb092e08541968b6c842b388487d9249060219c433a8b2115962d3c5b38af916b614f41438509042919d69d193608ce318a43158b528cdb19b458b466f928e2c0c16f8ac08457043402640ad811a194c0569351045519b69ad895a8ca3255416f8ace86532c1c1a48b0281d70a340758329055e078c07dd31f279103ae1468f3325f203ec07587d72791126e2dd8b6a88f7254456582df16190ca6194840b83da4c8c9e441cb8396105a196cb0116f22d8c5ac8ad504462caa062d2c501890b362da8b68852f043423d40c58c72031416642478a0a2d62001c027052e000a122c17f0659090e0fc81fd04850856214890280ff091c20581bb0496091403f821502de1a8c77e42478d7a1b149b686a91dfa05bc10a807f048d043677c84db021a126c31dd13f0bb6204413386df09be194c28580890eb918962dd80ca8a17091c12581a90a150a6614c91588007000c168410d8c4a3be4066810d05be3832312cef9093617ca30cc5c106923112150c425236e22fc15087110e821552309c3490bdd0d465c788f3276103f62dd89f281db00f4076835101fa117a306c3490c19126e9fb849a8c1b12842f54609852a0c3ca0945f5880a124a2f0c8630b15126e77c849a8ad34acc2a7c65f0bbd126e97285bb058a15a4066849b0692383c6fa8e011882385429e862f093e153c2a9843f0bbf1cd494f449b858a1c8424d8e648ad34b942dd85df058a03342b48e011d1a3b1c64284230c5e4ad429e85950b5d15a639085df058a17842b485950855178606687210bbe0b142f085688bd7108c3b845e18a7a16d42f586290bea31046fa8423093e17822face9d0bdf12ac31483610a0e4aea2f5c53d1c2a326c75084230c5e16bc95a45699c1e3a6c2b484ab0cbe1cd494f8ede8bc34acc2d7c7110e261d042d745df8e4216ec2da8e74893739e46f38e550936129428392f2893739c473c86290e46379c24d8273091916be2aa82a10eb116961ff92388b4312ac211850725f515a67078e9b256a39c21a1d0a70226428a111c2870ad107162628a68837303cc262935d01d20d0c0e282230371164e2da89568a2b170c4af4387819a0e1a224c73f0cbe110c224860b0a29161656985bf154515f685a81e084cb1934132457996520d245a44573894e053a14dc2230535031e31e828d1126263c06391a105a215e42be857326225032107c585041d163e31f828d0556263c2c6d31f05a51626075892c892f0c3c24b4585804600440eb42e780220b9a086c5b5021910fe32f86bf0e7e155453882a3087e1d82121c07b0485160e02483588acf159c3fc458180561d5a2bfc5c3172115ee2dd8d2c8ae306542bf80a08adf14f492a45698a7a1a822b2c4050a4d15862da81e08ab30a1c37645498b862e12054c5bb015111fe23f8c8d0a8f16f462544b588b2217c25a8456885f4d0c64e403d885e00f216bc64f05ad12ce04d84b28a8b22ac3a14539971a211a249c62b092505de27681771e6911fe2e0866e86670a141438ad685ab11fc19941cd9116073443d4167889222fc0ab8167126108ae92185a10456009c16a418189f6004c07e81808a234a743b583028a170c3c11544ff8b8a16f45fe44df84ce49a226bc8b718c109fe112827f06c221b2266c125029d129e0558850893739c472a83611bcd126613c860081a303442e780ca891717042e18b9488ff17042e18aa88677129c94f43339566171459a401b81d60a340e4801b06660cec97543af819a0eba23dc5c310f910ee11a85f500d1099621d826488a7470c5484451943e2acc0408b34805b039c07a802c837f06fc0164437815216f471b443581f22b9a20cc5bf0b762aca207c425271110262e08cd687c733bc1e6c5bb19e90ee61dc83cc87bb16ec5a443cd96e60f1e2de8b34878304e468f85bd19bd0ee62e0866c81f3170456e40b5816a1062066c0f90c6e03347148ef109b50b8617083b8877b130497b40f981f20334146930125f23ccc07583dc81f303341f180f9220a0ef41e340f9819a0f8c07c83c1079903e631c828d01de03e49e48f3303f244121e0c0cd25ee13049fb83c0879b18e426483cd077a1f621f1d2f901990f7631c864503f24f221ecc4010fcd0f4e31586291d210f36066828d131e0b4a1e0c3c11e650f1e31c828d05a604fc97b43c18c72))) (q (q (ReplayFast.packedGroup 6 0x4d8421b40c5818a0d941dd801b27ee12021ddc365018a063406283bd27ee006c3c5810725ee467429a9180866f3dec7b68373066e13821d8c66911e10dde4eb8d9505be316a1b2cef909b50d367058e971db239b472186ad1da50cb63158a8b05a71df492042198c524d820b1c59b0efe0dda062c0c505a6006c59140c585a6006c5b2832d018a0b4c10c816285ab12ac16a41638c72006c5b992c50c8e4b9424e8b511566171459a8f1b02c507d66478c5b05aa32220b1cb75159a2dbc59a8b5d03ea2d0c20786710bbe0d849d892bb1ed6058c38d834101ba1cdc2678a1e85ab141c16a43318a0e0baa196c2d308310c8628192bf11290c3e1a6876085d7147c7b088f085a703149728ef904320b8477c820b1df2006c14b82c505a63b4474a8ed90e1239ac16ac8950e361cdc94f42d3803616fc5f98bd317da1cc45ef42a18b361dfa14bc4ab24a5086639080c483a34d6463a40c58036031410c81d084cb4d5c647422b939a312c16f8d888433006c77c8480842b31fc6da82df13ed07461d8802f05be0742107c4ad095626fa0edc0dd1ed5031600d80c5258a44fc09b41d1971616fc646413788322dca062c0c509b63be40e940c5818a061426d8ef9018a4bdc8ce8137085e08649b2413789b6031477c801b00ca2d9419181ed220a3d242fb818925ee3be48ce86390036494430e801d0d722ffc99582d1026e074439781db17ea1bbc28282eb1ae1031631c82150f3a4b9426d8ef925ee006c0a180c50602083a062cef90c721f2c062421589b63be400d8265020e1e2c10a801b253a1abc2288000842b136c00d82651df22d9477c821500ca006c1158653143e2bec4a98b4309de1a7c5ae426589b63be416a8ef9042a0694115d2f71af6467410cc5670e4908566bd832282cf2a540b38c8e841f2dd45668a1f16ca2d4480a8b4283eb2dd42828b5c83db2dc42db8b3482f3173c76b416781ba39b20abc79707c1043626986f11bc22a5406b8a951ae23b1475883d71d2d03d603391a306820e943944023852a125c7bc830f0c7a42041dd401b821a18e400d8023002203d40ab828d04564b1432381ed05a604fc9fc82ae82af043400d85c3041e1f3207ac01b004218e407a828d115600140ab91c70a3a0c541684157800a38fa07ac01b021a004404e802500421f443c382df0fba4bdc10c91c70a3a063426087e9020e1e0c3f0836f06b21f941a4852f0bd1006e00d883d0c72006c32286470982471c9fb810d0456168c07a80eb851a03ac97c840b03923cca07ac01b238e043431c86450456168c07a840f0b22191c24e93f702ae05e433783310cda0d2429e867108860a843858ac70e2e4ec20abc6390c8a191c26093f700ca059c137818d032a467429785350ca6041c050933d0e0215d42c9874d02ad059e8e385a30b22130424e81f5031a059a0fac7fb163e251c5608af3050e0d920b3c34902ce1c4438587410e2e07d429e85550b861b6c55693b110f107d62e18ab481eb18e432384c1093a471c9fb810d01ea2cfc5628b1b167a2d1403284290a7a2bd414389030a122d2a0ebc6390c8e0014260864527ee031a001c06525ee18e4329808d015a28a40eb8321000505e64a78b0b05be2b2207ac32d1589006e14b8639021a006c0bc92f91e66123423d864725f23ccc24687ab005603d4073880b0c7212fc09f874903ea0c0413282150b763b3210ac2150b763a3470080cb1d3218ac335870a891b18e49628647027e07d223dc6390c8e0a5c0bc801b1e661eac01592f901ea039c069880b0c72043424e84bf027e052c3a481f50602099423d85bb1cf24e34222865f0e6a032c290447b897e1274405880f0b764d7c5fa8f8508423da47b18e54889307d409f85ab0c9109a624f8b4a83eb0a342c64179803618e4086817904d24b1432292e50b2207d45a08b67169e2b2c590853d0c5e108c74c843f869216ba0fac63904d219142c88647093a006c97292c502f2043423d81f515822cac58e8b25104a177c29e843f0aa611220fac01b02f209a496292e50c72191c24e86450b2211ec086834903ea2b1c56a85ef159d07d61a484490e8e07d45ac8b7906c218bc29e848d04ba15aa23dc10d08f507d60fa84958b6a2d5223dc5b5168d09a600d92e502f20434134849a85af153c74c4269821a09a416b83dd0b7615e42b48b5687bb127c2558b1c84d304341ee42158b7639920fac5070692112424a41798e42006e08682cd021a086414b92f91e6607240e782150c7216ec00d8179220a191c2d1849d0b1e3d240fa85930b8209a4165c5b516f909a606985b516c22ce429183fd0b1107d65a58b45167e2d1c31485d5044105e614b8219021a08542dd801b000a18e40bc401b83d64be479981c9000a0a3431c84c91376102c3248bb50c86031c5948b490af22dfc5ab801b03ea48e20bcc64525f23ccc0e781c904d216ac06382cb100a4e5c77f817926a2022a198c6511621086610a810d0456086423d86390c8a168c323849d021a0cc45608acf0cda2b142e08ac3069219d44038ac505e213bc0b3868f159119d63148abf157a17041838ac326c23c6c9d443318c7219142d185910c8e12740868675065a0cc43364675903e2c0a198c3490b820cc416f8b11160a14f43148f1b05422c2a198c955129214f43148f1b0542253a196cb0705be) (ReplayFast.packedGroup 6 0x6c0114025838a000c3c6801b11ce23fc47a890d114e08b448b402392260b9c88140198006006c3d28023110e006489f87f080470b7c41880cd0fe10066002801b00061e9404e809700fa01dc0128021002220c43f88ef90032471c710841d11a204241ac83df01b608a446040198006004404b801b0f4a1fc403788a71df2244c882890d00320274473880d0c5e008c14c8301122e243c169926a804701dc03d824303f207f40c788128007000c01980ad0c9e008c00283151e0d008e00180ad1e6600cc31f828d055a014403280cd003601cc01191c71dc2388432286471646031c03381c903820db40628dc50b1103161a9841713bd02b60198003051a01949b980ad034e1eac1c340ad8066000c146806526e6008c8e380670382066a033c01b000603340328ee1026d0196019863f00060a3406680650c9e3ccc011931f062a0b3a032c03300060ebc0198003019a006c710858f24a207b2019c0670066019431e8a9c80cf00cc001828d25f218f401180670c9e0c5440b82d080cf019c79180ac80cf000c05692f9019a034c482801b00cd02b600180cd004600cc31e8065015a075c06390b8815b008c1de819a811b486c1ba8f9f0931019e5a88b6516ea3dac5a14065a5f2000a019c0030066019406692f9091a3cca032c003006618e406692f908923cca019c28d019a18e407592f901de03ec7994023800a000e001803300364bdc8e38b7516a220f429a852f233a194c2688b5c8007000c019801b03a2000c07a8033018a006c5b292e5220a4bdc7108b751686127401192c516e60f1c03291050036023427e8f1b0ca602b45ae9351003a1604953850502a9008e2d592491e920c045ae8f37084a141439a82190cbe32246298a00800706e407a8033018a006c001848116a24b143908b4307722d945918b73080a120404684fd16ea48e41a080670306072a001c0f50006452c97b400381ea03140dc8033258a1c844088023220a13ec0468f1b015a06049538002837300cc00d81b916ca12045a88b2316ea1c845a182d516dd06e601980c5220a16ac9248301041d043620288fa80bb1cb402e83850722480207ac033003603d40dc84810c724b1439092e50c8e2c8c5a8849d16862d945ba810d03e906e607a80c5042a06e413792c525ca3c6c28841b9803600cc10a8e2103722d9210ac0f5018a49241808033041f006c97b849d16ca2d447b28b7483a34b9424041638a0a4b6496840f5806603d478d83b881eb006c01980f516ca058c0dcc01b25ca4bdc3c58b43093a2d740448b7482c7388407a410d83b6287a07ac01b006603d45b28b73164610145a884a50c72120439084971686141c31584930846147c18087370e3611cc08782d1052a2c3c0b18afa81eb03d478d881081eb18e497b80f50c121e7424e801b08a2043426988431d2e2a540b383d71d610436290873508a6383432f810d15fe06e2086d1b31cd103d601980c50036441497b849d0046132440881a521f6186c289810d17ea2ddc7cd897111ad00ce77c803281130a1c79b40338066471c04480f500664b9411540f5811203140198e2125ca18fc00d821506ee083c0cd808d09fa09949cb8eff07ca03d48d181d1065e0a5c7ad84332632087a14bc64f052a0b2478a4287a5ae4b42044c811018a00cc13386df01120234285408984ce1b7c97281990112142a019cef9006501fe252936080c7141c196403380664fdc20c403380c6006c1e98033050e0f4c031807f274e006c21b82c50036382c25283d90b7a3d2471e8e171c62140c47d407f80c64e9c00d8063086e1064143818507a6018c03f85a714d21274183407f8a0e006c03182e507a601fc7028de3093e0baa143c3d300c6006c14380339d863a547048e41006639ac2d28ed8850f0f4c031801b050e125c00d82970b4e29a424e93a7003610dc183c62b0036141c17284930a3e0c0439b85e7091e1c6c1af887685cb0f642018dd6852f10dc21793a6850f018c00d83d3018a441497b913f0dbe164424e8301069a0d9421b8507274d08b6252835080c710649fb80628373037422240638832031400d8063045a3b0c74a8e0903720b141a18e6a845b006c172806308320614162801b045a31fc6fe8ec51d7e36d414382f11ac90a1e2e785970c563f5c18387790ef61b5439d8efd04aa02da116c0c500c6006c20c81b9058a0efc11685b31dad08b600d862b00fe30ec7028de30b9e472c24f84231ed617843bc80d501be0a8c187407f8a0e006c14b840505d62372031c01b00fe0efc20c8127018a08b415983d3058a11ec7618e951cd638246468a931da2370414b842301ba18bc1b08321088a3abc385871509de4db438b86ab100e11d40b68d6f02260a1c57e80630b8d11ee00d847b092f382c7628a951d2e323c7368405116911ee228842f05c911468da8ec0885f10bc6f1867f1ed510be2838405052e0bac7338a8f116a32221e9c721083101fe062807f08310d0e76c82d51da10b962d98e9280ff099c00d831b024e0acc31c879d25ee44fc36f82e5093a182418086c90286052457e8f1b26760d0c54a8c8f1ae2059c03f43438a26134c1e9865b06864d843bd867f1d0e398475f871b112908ae00d87070b7a08aa20cc41900361c1c2d985f31c1a0b7c6df44198c760312205c50707771014175436587a6)) (q (ReplayFast.packedGroup 6 0x29445268a4b145e0d8406d800921aa1654527400182a60f0c03380050c964b0c001816d01020454000812b283d0a862dd8cfc8257000c03392c3000a0f0c0a9816d0102192c08a8001025604c669285bb1a3504ae0018067258600140ea83c3020e054c0b680810c96191408a80010c2a12741b0800921aa165c67a8d2d22f61c2c38a87170d5622549d885011a1e13ac441400980064e44032921b06e63e7c015812303e604c4004812f02560e3c7e2411580060f0c033800502a64b0c0b686450c2a192c24e8abb00062b845748adf15de1eec38587150e2e1aac44a93b10a02045457141df80062a92000c16503aa0014083800304ea236c330869b00ca00045ca8b99172e2e841a28361194a4312040c0d901ae301a000c2750cc200040408cd919c20d8486a859519bd05b60ea8005020e000c04f828d02ca2b6c5c9827511b6198434d8839198d054e0ea83c300ce001408392c300060b6c0a9809f051a2b04519827502ca236c3308b830d3620e4619415385b607541e18067000a041c32286270c961274961816d02a631ac51c8c7118aa03640ef8c6f0b2e173c2ed90e083bf00140ea8a390786041c961800304ea059446d8661170a1a6c41c8c46832b1c2c92587110e8a165c2e78659057215b20a9c1d50786019c96180050c961274322862702da0b6c30b80030222077c6318c5d146e0d841508c570a124ec4997871f02a2054c3bf8c1911e20bf46308195193e236c3b48a648543019c00292c3078631740ea8107000613ac19b8123213644bc2ca878a83bf04440ea83c300ce001408392c30006077c1b082c3024642941c1837d0716427c84c87031f7d077e211811103aa0f0c03380050c961274322862705b6185423a87190cbe1eec32e8a3503be28ec9688e990f15077e3da857082db0b6c5088acf043e0b4c562406783aa000c32583c30c8a18d424e86150c4e0b44066816d05ba28545848b11160e019c15087bb06c2108c248416d85a2033400182e515c2284c5748adf15de1eec1b080d90e161c5438b86ab105a167c0b6850103be2b8a172c00315b50b4600182e505a21ff465842d180060b9c16f8a2f1822301c604836101b21eec38587150e2e1aac416816d0a02077c16842e78006300465b8cb5148e331465f914506c21c2c38a87170d5620b42cf85011972045627584e302a20452172c2db05ba28c46108c23184a30ac169c4230f7604441b0849085a3302460b850918150a860018b030a82251a115c22b133909e61508dba811f260c49f8e290c22493c047800312da24fc71489850c6e486424e896f12f643dc32b408f92fa023c137895c811f4b1413c8003127e16a446d808f03674b1471492190b52236c30a80c100de1d8c0d9427989ea201c13c895d12f909e6001826f147d098613c878e8227000c67740a785a20c5c07a8f9d0ede077409980a7062e0b4407a81130ede4082089c31705920b4407a91850226093c8e7411385a203d40698317059209840ee80e505c6444c8aa8ad91426044c18f92950dc619cc352877702dd0b4618b8d57252208ec18b82c905a2473c12d917c85a30c5c16482d1063a093c8c242d1a5b60c5c1648ad905c63cec78f42cf9a5a349c2e58d2a84531ecc11442cb959e2c4416c8ae8859349b40f842c5869e2d041628d93119a072a162c00319da0b6462c80cd16810a6689f81d10dbe176c26f429785b22b1214ac68326921f0a146c5251372297406b8c34850f285c56280d7129509c6279940884cb20849704253800a254c0018ae705ba2c3a122c00315aa0b6c57740bf87960ed405f84171dea0d4c89a88191e81090e4f285bb13d108fe066868a827b00dc06688711dd21a2c09e4229851e0c9201bc53b09ee21c4774824304a604f401b867f0b6a07846f280dd14c504f61a98244806f14ec12184f710e23ba409e864b0b5217dc1a9912d0b02074c01b9095047e0ce4114413d8486094c4388ee9027a0d4c1228dd684a701b49878684848b0564122843a827b0d4c32185b524321a142c0813d0ccd090e121864b04a63ba459185c1163103ee07d886884a714ec12285f71dd221c41a984f700d2028c1258dae848b3cec09b42438d6e4b9a11ac4a925f508b6283876d0b1508ae4c182d91365087e56382db12990026004821f1fa2156c7f2421f873a0e5c88f41c380ca4e441b9921b005204840e1405989de01647d34215802a441a107c8730dc907f6265851283f3472c3bf8739253d02662dd809883eb10ac70441ed895a02220ebd2190b52053446d41d18b5205920e5c2750b521ef20e0c2531fe20e6c1c08fee83732b1c16c8ae08277029409d407380e6004c08e41a780aa013c9f34087810e134c74b418fa426479c32a92168107056404182348307127c0c0c50725ea162a00ec3130039055629e856a826f15dc7cf41099c86337c1848d88810f134c04340fb8d661d9a07acf53276903be5568b0904c62d5a075c0cd1f9a0c92063c64f062600741d286b904fe3522062c3c906e902b61658b74813b3ad403a8271049501ee1948b0e80ef277425089e880cf2b640888b0880cb0dd41b9809b064d00ce1228372804b271c504836113d5008e102824a80370fe4375401982ea19f42e782c280070064972801927ee000c00d80231df21fc2011c0190006006c3f88003004a) (q (ReplayFast.packedGroup 6 0x36c087831b05aa06143e04183a43206140fa8a8d0c262a4a087c43d06ee0d7c90c89fd05e617ba06fc4230102191c30b80d3055a0bac24f850701be023c95f92b681bf141c24f84230102191c069862724da192c97b80df257e11ca06fc10f029e4d841608f7103fe07c206ac6470c2e034c15680d503060baa06ac0810c8e189c06e80d501be036c0d08185013216ec07489f683430a1418d87c10b9e108c24f91cb01d21784198877908060c3a040c08125ee0c340d0824901ba294c323861701a60ab42dd83c88493092404092f707c50c361d7824901020c3479d92f7031a0ec46748cf507a60b121d8c18d010206141d781a1061a3cec97b80db13220f5c4ca43af8492068493692f719e2037406d8a51030a2662124c08101a6191c30a926d25ee3bec1248ce10b7a3492124c6470c2a034c97b8efb0a5202041868f3b07620924672828d8b6e34a2124c5bd075e33620d0d2f70c8e185c06982ad0102305497b86470c2e0ab4a0a40818c8e185c06982ad0c964bdc2d48abb0c9616a406986470c2a3cec97b80811df6116c89a80f9117a048400686d281f3192c32386151df6116c89a85a91e764bdc14681a109990206323861125ee03e412492510102292a124d2f7049203e632585a90c8e184479d92f707b203e466c85c119f903e632585a9061a4bdc07c87f3062103e606e80f9149e337c0c6834d1a250f6606e925114250c36323861701a60ab4308861525ee305c690830d19ee03742e08a5524a2339a186cefb06190f5e06d92f7030606144ce41838b9e060a040c6470c2e034c156926d1e764bdc04083d7011e301c6048c171822064c1758507093e148439b871b0b42300a1ebd2f701ba33bc2da8cf287a703a466443c9981e037452743c79fbe411c2379034878734941b08d02877b16ec65e43b980062b92131caa904c62c121dac5a91ca50ec666e85c11a250ebe2dd80e906210e9616c80031a1103a6252840a8043009c01080e90ba50e5e16c801e871f0db404743878a36019c2d4835e827b14d409e437d8b5209ac330437786d2270a1b6c0cd06bd0da62da831086cb0a1c06c80db142108d62148509076208d21afc59312a50d66002808e86a30ae42b5432d92b2000c1968aec869f000c53641ed81b207b2039c14500e50d361a285a481db13ec0764343800642fa19cc00312890cde1f684b28447088c5b9432d85ba0b6c58a800515a50ca647e87790a963cba193c74f0a1e1e9a190c425234a111a18fc80306230c7c1888c3a863f033459143118006333c04f82db05b226fc6bf8b23060f4b140eb42fd8c22069204ecf9b01390bae2b08c7e85cf16ec63f42d39712170c63f42d180062b9496e8aca815302a421b42a781ba0b12145c2eb18360a2c16982e705a2192c153926e85cf000c17342d385d6306c00182d285d7033457c42a78b520a9a173caf9019a306c2d482e70c960b4414542e7819a306c169cca705b234da168d2e505a2190457c8e29054d0b466ac84c5058a001460d8d43220a4b0c6538d6705a61c2c16842d39ab20b1421192550a7a3592168ce991ac90a2e14589a2854f35a42dd8d64851b1e7426285730c2a116a145c00305b6329a13ac5cd0459094e0348f4f1e863f9a11cc6350b4e46a2047c97d0b76023c4b94211851a0b0c1b0892e827b14dc295813d0c0100de29a852b006d047e08f8b2483ab2a2c3be8488837b2aec55281bd15cd073601e8864825718ac211937080cf007c000800300ce26b416d92c30c8a27fc4a889f90c2e26f409583010616268c17b82f92362327c9e989fd0b2e083a095c0010006019c4d6801f05b627fc96189f9137a191431b89e313f604ac4fe81650b722592095d26b0efa14fa033c0670002007c4bd82dd184e4b0c0018acb0256236c322863718ce04446408c39024601941b0912f0b2a31fa095c00100ce321c00f897b2586320464285cf0c8a18dc63381110006027c1b08597024644bc7cf9142810b502c1084067800203344a880cd003e000416e80051619007e0008003003e019c4d68c0d019a2b92033c0010006007c03381652835019e00080030082007e00f80850256019a0d9c5c31549019e03380cd04a505be57680cd182904ae3228611003e021400085c10256069490a416d8b76330a09cc00315bd0216002801f039a021432286370c22000c2dd816d02ca04e4681416d8b86000400181df076e122c13a8605082a06ca09cc5bb0006059409c8c15034a05b467a40858c96127432286370c224b0c0018d1b19fa0014607816d15ce33bc66783610a0e038452780d70676086439a873706021a9435f871b0dbe05bc0428b9f04720a9a0e6c0031a4219143088001242a17040d28ce68357170c5d3410187fe04020b6c4ad0a0e4bbc8a241538006331416f8c17019a2bba095c00319660b7c60280cd15b9045660480cd15c1019e0018c0f05be32f200fc0031336000c4cb8a6f1316267c1b489910002265428386450c6a26642ca832c800300044bf81cd00020f0c033897f136e27341a985bb003e2742033c067077e00041e18353022a007c2e089be803f12ec3228635062204ac302828b04d6007a095c6450c22084a08ac0010355019e00085c50b82259a000c4bb00010026895812f171a40d2000c06703aa000c1e192c3000a041c0a980011492) (ReplayFast.packedGroup 6 0x105c1e593d505b60f542708de12449040e22a84a7028207fc13b408182063cec04c8081094a5072040c0250101040e081824380160a7c0c286470c223cec97b8021099a079e79488608043008489a4103832a002c00c864b094e2e340a081ff21620af4850402583ce063479d926d00164e440ca829f00324bdc0c9824300a6395c0818027004a44ac124c2bd03e6466a121d0d3004b0b6c01241e78326191c30a829f031a3cec6f484f303ce12d20cad2f71211002e97b800b1212179404f819525ee191c00580d501d216ec68985bd03ce337a0cac00b1e764bdc150400b8bca035479d800b032a027c07485bb25323a4a0cac64b0c8e185400580d50b2249b479d92f7283a179404f8405094a0d842d98195243a0dcc0c080292356049415e9132832b0d84252851b2436105c8ff930d03460d2476b400b8bca0a7c06a80190c8e189c30a8f3b013e0b6c0058249048604f4162823106c2065425092ce84874bdc325926d0c8e035400580190c2a3cec0c68f4f0326090a13ec2bd0c1611e2121c2db0bca027c14f810706be048c03281ff04ee0d841214277a15a0af484d424980160064323861524da3cec09e8081031a064c08380651bd2009486940818b763b12005c5e5013e03549368f3b25ee02042e8800a8103027c936864b1e7604dc13b806907da1074040841a8017002c124922924220dfc8254249849248141c4903084930dec1ca903a80170dcc90d81810052002c09282bd224e44f41c6913883030dcc01581f2827b2e3422d40d5a4da092490c80d51da616ec76f40d59e7649b4323862701aa092490c8181027a0a9c2dd8bed1d220c4436f830104f90a9e74d8bf703ea141c25288490dbd09f625285f4827b04f475f41818b860602124d26d0492170c5b7424981aa191c313926d1e762d9c5bc8ab516a6013403fc50724920c7c180807e830316fc768413d8b763b1a07cc2fd096900de329826f0a6e00dc30040d581aa191c308926d010203e409e8bc70b8638f209ec5c10b8a2fb207cc65301f21704768826f027a0c4207cce4704de04f46ec40d5a4da16f42dd8e3d0103079c32340198032191c30b80d3055a49b404085611911020607c801924da020406a8185050d03560c080f9003249b406a8e19049216f4738424981f2035493680190c9616a45a240d58492060404080f901aa006493680dd030a298413e834d14cd09260c98080830303e400c864724da09240c081e704f90606936801901f209240c0828795360374739427d854e2a220c0c0f90492035400c926d0c9609f414380dd093e2a640c085cd152d0a1e325926d003203e4124827d1ce216ec733427d8b522d1406e8a208493191c3089250810303e400c86470c2e034c156861124da0b0c92880f9003249b40408e1901b6273a040c0f90032191c30b80d3055a49b4161818d01aa020416d89d9141227e41a689c081f3006432380d30c2a49b43258f3b25ee3bec22d82490b5203e42539135024200344aa42498c8e18540698efb003249b43dc40d58032191c30b80d3055a18549368f3b18d60354728937f1df629ec71380d713ce03e42de8e9a81ab191c30b80d3055a3cec936801918d6037406d8a7b030a279a00cc64b1e76006406a82490b522cf432582490b52035404086470c2e034c1568f3b01f2087a124cf3b01aa006404086470c2e034c156864b0c2a49b497b824926fe3bec22d85ab226a068413e820501461cac02d427d81a6133416d82428493395406cc5bb1c9d035600c80d301aa486406c809f0c8e185c156861524da3cec1b0810f0a523cd422d82eb0a261bc49c884a52449043e63085bb18b5036632580d52432006406985910c8e185406c810f1df60b1404f81a3834639e4108c5b31ced068e07480631ce9043e06c80d52432006408780d301aa486497b8f3b24da191c30a80810032192c06c81a3030a116c9c89135099a4a040ff820504220d8404f4211854a456c15e90ea8347105c0878f3508b6144c9c8809f06c20b6c0498de1243d043e162809f021e03a473685c11c3d043e70e85c11cd5036632381e701020b6c06a9219032606b206ac0190c8e185c06982ad0c9603540b480d916960a1c0c9831f058a16440318b4681bf03a404f40d981a6191c30a845b1df63cec97b804d01f244d445e827d06bd035606a80190102191c30b80d3055a285c50882db06be03e402640d580320204323861701a60ab430a937f030a2b1416d894a8033035406d80dd0032192c06c85a912b6061451240d981aa036c06e80190c8e185c06982ad01b206140d140d9887a2a842dd816681ab0064323861701a60ab456a9219193616ec647401981aa006406f818d0c8e185c06982ad1422036412440df803203540c686470c2e034c156921901be290c2dd8a3c8033043c21180d5031a10f404086470c2e034c156864b0b22189c9368f3b050a037406d82492432064c4998019042214f434b424983260d7a087c0d5031a3cec12480dd14323cec90c810e849303540c686470c2e034c1568f3b1472037e06c8193011d0356323861701a60ab479d80d501be2b1c79d9219034331bc0c1c5bb18d1037e06a8f3b01ba036c06f921904860614087ca790b7629fa06fc0db01ba035479d8a19030a0d7a06ac0d501be037406d810f03060c7c06a80df01ba))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec0bb81998af634820bbd41b0c5205dc2e785bb04423c6c684417799ea07b478d8d0e82c700940018ae5048a2b7c0f68ae31e3610d206dc127003e0b942d4809e804b00940bb831f027a00940cc81770006038c50982f115ba049c01b8ae501b62f2426440db87fe038c00187d5048a04f40938037093a388456f80db02c60c9c5714177824e007c00185a903760bc40bb41bb824e007c2d4800307810666093801f033216a40128003270605da0ccc0250c9e000c7918a12804b04f40018199004a038c0c68a12804b000c0128d21024e007c2d485bb0367000c6964025824e007c2d4809f238e0b7c00181b30a7a16ec66180250ab2340c2608cf501b60d2409541b3800632f40c68a4e8333049c00f81990b5204f416f800302b2007c2d481a3000606cc2dd941883672e942e18d1e835706ac69041a380060c6436f4199827a049c00180e314262b941228037093a066457385c303be49241808f49275a08620ccc13d024e038c01b849d048a18a40018ae5065a173c2de8221032b2b7478d8ae282ef293c2dd8a5282b30ef4661413d80062aec093801f0b52040ea0a816e81c7000c09393a0803b193c00e40d585364d1a067c20110be089c22c40b7976a1c3423488ba810318bc3198ae880ef12c42b2405d8b7a0a3200cc2ed27220562004cf3b0c96002402e85a9000a2b1c325805d000a16a400480d5003216449368f3b25ee2b5455d831f00ee023c0c982eb000a0784031836880bb001400492f700ba0204607405d9e76017400481830049017605b809f004a0354004805d011e03a40c982e68197489490d9232816f002464780818b76009202ec0250b76049c00480d5003249b479d92f718d201741884077824e017608883610952070c8958e5721a5009600280090ac23232005c0051935002679d80250012191c00c80d50016017403b81f51caa3a541a4853d050a189c190807f9d06170478d8e2a80ef0024012864b03ea002c01b80d50b2201dc0c981a3058901de06a8009004a07d402e8285006e01dc0c98ed905aa3b0a03bc53d0c190176012800925ee187a005c02500160024323861524da3cec0fa8f4f1e86144c065930d027a105c02e8f3d00ee411c919920d01c648ba03bc077072a0e348204077a4120e6c8164037804a002c004829f0c8e18549368f3b03ea00dc7a7845b261a3d0c464813d082e032c289817f06e6017201bc009004a07d479d92f700fe00dc16d807680ff002401281f500160a7c00c92f700fe063408390cb02ee0bcc16d8d1e80ff0024012864b00fe07d4005829f0032191c30a926d1e764bdc0408103019e1c2405b8177a1960bcc1a49368820707d49638f7b24e601a410381ff0ec642ec1278282819f0064323861521ba02de08384f1107d02060fa829f0196144c90690dd05e61f1c16d83730786489203fc025009900de681899d094633d2012c07f004a192c2d486470c4e3cec97b835f05b6021c012864b0b520d7c79d801900160c7c323861501020b6c14f861125ee06347a78037020e074c0de90a8810312bc25484b1167a3d3c5a7407f804a192c2d492f701022b9a012c64b0b5203542c88f3b032601fc1888b7516a200945b2407f8c9616a405686470c9603542d48193063e189c79d82cd0b5216442e180b700fe125205bcaad00c62ada043c5a9016e06ca012c06316e1002e3238611004a002c79d92f70c9616a42538021099a061414f81e68017192c012800b06223cec936939125ee16a414f80d50c8e184404380370ca604b40cc825911461dd2043c29f010e087c67e4087853e0d8404382db12a5021e0e981bd132e12a48b440258016002497b8d1f0016002406a864b0b223cec1888e951db20b6c50281931d86018c76a400b80124bdc012808705523cec004802525ee021c6818d2d01aa14f41a0864b0b22033c00581f50376155439e8723134e34a2067c04d010f009414f86470c4e18443258f3b25ee021c01b80b78b522b84577807f15c9021e79d926d0c964e4497b85a9094e009406a853d06820a7c2c886470c22074c0de85550e7a492c043832315c22bbc18f830103824e749318ae4810f4bdc79d864b004a16a4253926d27220a7c0e981bd0bf607041824025853e192c79d92f705b600942d484a706be06140ca4025850a035429e83410032192c2c880250d861552012c04d0376136c005c6470c22002c32983db0e55002e13386470c2a49b497b83531dea101c5c680ab26fe1164348824a801316ec00481031e76090c79d829f0016040c05b80870012179428080250c8e1854283850905b627dc4f7853b017e1382043c50102ee021c27a80ce82ef04b40bb8692816f02dc00481031e76090e16d89e4816f035401288f10ef61cec38d80090b9e179432585910c8e189c04f80b706c209f43e240098b763cec936800b2722040c06a801925ee0c444cb8cfd09520d8486981230011040e081802501aa3cec97b81930b760c4467e80e91a25040e06a800b0032192c32386110c2a49b479d9391048600ec2dd83110b7a064c5c6810306a6194c1ea84ef0a26021c85e85f121b1040e22c8efb02060d84712419580421334323861103cd020616d835e804b0654012808126d63cec93685e5032a002c9c880250102027c06a86470c2a101413b82db13d509de1b084a5243a) (ReplayFast.packedGroup 6 0x35a16fc099059a01dc09592e50012127420280d71cfa09d475641a383663962095c2cd036604ac1c985c317a2074459f412b81ae0b3403b80990b760d2497281a3025629dc50d82d5227e2a0a095c0d70c5a0a14004849d02562024207854d236d068e0d18d0e8257170c004849d0f421c2c06e80d7050a18b4404854d0cca04ac9c681d117b901de16681b325ca026416182eb1502341c1628e7b050a03745ad913f1d4a3a8c1a48077010d0b36161800b00120b3425c835f01820eb2166c2df059a035a16fc2c313c23192166c2cd0a0e0264004849d05ae0d7c89f89f1077627cc0e889ef0b86258a16bc2c300150b36161800b13d90b0e06682b5058316d45b042b5819a2d72154c005000603345858ae305ba0d7a09ec0cd02790a9e1c6809885430e2404c429b872a0262146c39b01310a261e48cee85070e4404c427d870a0262136c39d0131099e1c5809884830d2404c420b85764b2a0fac10b049905e669085cf1a3d027e04f85d50b963b62030cecf00c23b4204fc1791da90266001809903ea334404f8d8103ea0b6418f80cd1879027e18881f5013e0c7c0e8889a83eb07d4105831f03a2027a105c311041616d413681e08417000c18885b519a60b646c141f5863e0c4412081f504ce082c77c86fa848303341aa41f584820c7c002809f00160ddc2ab8ef903ad026604c92c503e909de10082ea84db033418f42678b860c42132c00b12e9096616e8062848b291c06e8c00821b1794281810d013d090e3a3856a8477002c1af4235894a124a113c043279d087e5a982271b46033410f8c6a844f089c5f085c31d21089e5a981d11d3616ec748421f80060b6467f40639b2a25846ca821f058a4b146cb8b071c5218dc6ce8d8f1afa16540318d98843f087c0058b07042e26a210fc0cd160d022e18a808a84370fe428b4219a64a459a100c09f219e24d20f6c5bb1b69079e9728358839f073c49c81c90f3d073e0e78fa483bf0c2c144862d0846141c9ce849f0651070e30c82e883834a4411d8d56820b4f6c94892db00a20a3c0018005020906ee25282d68367131400441a5a2e20a9486e41a3800600249628d0b01ae342466580050016264c97284c7098a33e4683861319d50656001839e82ef16ec6d5416d9b56184c6cf4163a6620dd209ec00315c504c60018c0a8223170c55741018b822cc2075c003267d03a60018b9a81c7130400440df80064cca06dc2db1391035e6fd808796c63ac404385bb1d79021e06b80cd18fa021c1778ef90b52463c9628e5f1a223a1475b8349050a109a06bc0cd001627d2043cb63019a31f424e80091b66000c8e440678c5a24da032c0cd00150176005808e80b300140054037851e03aa012c0110cf5002e01282db00164b1402e85a90006016446d81d11c5218dc01b851b024e019409181e1010e035c0888067192a2e446218c1f06c2086c995910081af16e45c2408783a24d1ca054067806e0164093800b00ba146c90c80c11c52189c2838067010e1dfc6a9865a810f017401282db001616a434c92c50e3e107c87d8c7680cf00dc283802502220b6c02c800b00ba07840e885a90d3238a43138a8b0ef61c6c23b83610b722e0a02cc05d004a0b6c00585a90d3238a431b8627258a00dc16e8c2b184a30c4088850718420d8423b871d0e3e1d143bf8c290cb6165429e83508017009416d82dd0072027c01b802505b6017489f80591926002c0338c6f0a0e04443188009093a0d8423b871b0e6e0cea033c02505b6017489f80591926002c01b8c8d0a7a18c4004849d1c42027c63085c10692314478d8c6118f6135c13284250e160ad43324059804a0b6c004849d00ba44fc01b8003024e16ec6448c8f00ce31a431b809f077614042828c7500b2151a033c0df006d017601282db159a009416d8560806f009416d8127006e017456792c5065a16ec566405d804a0b6c17591c7006e2b1c071800909822b14211831f093a18cc088836108ea1c6432f87bb031a284201ccc2f0b7630a201bc02505b6049c03385a91c1900960128127003e000c01b85a90b4e04c201bc127004a000c57492c504da0cb2012c0db024e04f416f801f000600e401285a902da049c00f80250b5200e401b800303460eda012c0390a7a049c09e82df004a021c01b800306662b947108ae10b821a840ca4039824e007c0018ae70b52247a012c037004a155c09e800301b600e48e3805d15ae2b7c57080810f76108c385846d0a7a2b9a02ed1c701ae049c00f80030b5201742ac8d03036633d468f834900ef14f4095405da38e000c2dd8ca919fa33bc31787bb08461c2c7c9846c8073036c093802502d2041c01b813d003e000c0b185a92836035c01c8f1b00ba01dc39a85bb0d4a32a49818d0880bb32bc67a869f1a1d00e6080841706a6432402e8038806f049c09e82df006e021c8e38025003e164400180db01d209145708adf0f761c443a289a715d503a609382df010e471c00f80030b5203a468f8d2119fa08d441e8d0881d3049c00f8591000614f42dd8d2d1a0633d431487bb084610fa043c01f000613040048086806f04f416f8127003e000c01b8087867216a40ac4037824e007c00180db006e38840bb8ae5048a2b8431480e9065a021c57341778c9e06940dd4037824e007c09e8037093a009400181630b52)) (q (ReplayFast.packedGroup 6 0xbcc0178299106d0346068819302020bce2d48000820303440668101001105ae83a816b21c5034606882ed898e002206fc00501bd0ba610e81a285cf08d40d142e5855e08b20d9c1b301a10b7e036823508b10b6e28382af0a4102661d0809885af0e8c04c42d586f20262169c38301310b361c0809885870dfc04c42c186f6026215ac36101310abe2528098855312ac04c429d8996146200ec4e300390a56272801c84f3139c00e427189d20072135c3b300390986286801c82bb057400e415b82b60072129c439003908de278801c846b13b400e422b89d6007210ec433003907c6326801c834f00540d340a7819a029a037c00b00dd0596001816483df14e47cb404783a2011a0e6c0cd009906d627c81cc82cb002c11540eb8006346204ec405013101d698e925b223201140a6800900ea09c438792fe80eb4c74001809d258a087403a85fb195a446492d8015029a07bc0218165013206d41b081f1094a128455582c5082606dc07541f1a336093c8eb41b596de2ad45a2834909424aba0b2c09d22324b9408fcaad0b862d4203ac09d000602bc1fe811f00ea19143258617093a44640a584c701323c74157834305a208d418080f5031e08b42e48164831f036c5ac830915c105962ff826105ed01d68c78074823f00240a69118813b094c0b28253023e463c04e411f846e193c1359119029614cc96d82d1263a000c129826b223201cc962821d03e202bc78e82370086092c2fc83fd0c9e14cc0a592db036a3c6c296831704f2131404c8343036e141c0c7811f0b2a2d4213cc9a50fda2ba20dac4c5003a203c1a182d1274606d44d2821e836b026428189a506862dbc0da8b4484d7094c325423784a6000c05783fd01324464038918f0022005c32584c7039e08da129c5fb195a010c125423d8132089413f82031066175a11ac23505a108de1a182d101ea08d611a81b901b507a60f480988033006404c4227898a08ea111ce29047503ae07591d0808f0014023822683bf14143e741d78612124a04fc5950131018604f806080db10b400e4047808601b40238d3c837f29e406e8e4e8117026c327808a8107020c04c41bb8f0a00720d1c4e1003906563e4801c831b323c0668b7482ef316c0668b4282db0d1404c41578942026201ac035037d04f61ff8098826348fc04c41118132131c27985510a72094a080c4c7098206340804105800a0a3c08292da820305d42dd878a80b716a402d40fd932e0b644d740eba2c208dc84740df86ca216a034c069013101561a980550ba613d40ab40db9b4216d46d240d786be2b9416e8b0c80ef13bc00e406f872e023a00ec06f0132007403b80db01be061c6d484051b62035c0d1806281af01bc00e8dab01ae000c65c80770132036c06f81871b520ffc6c382f11a6a077c16640db80de00746d580db1b6200740378b0b01ae01bc04c801d0b5203ac10b918f05de36a46cf81b500c503ae00e806f00ca26aa06fc2a9003a01bc0ca40db80de00740bb406f80de037c06d85bd1d5d036e06f80eb01b6000c07e8b5c81bf03ac06d806f0006026406f80fd16b60ffc08040fda58a00240eb80c081d700140058077229a03aa06fc0df013201bc1df80db082e0d1c002800b06a603f400492e5101e1894904410181ae001404c823b167e4b940da8b4c81bf036c03780df013103ae03785c113dd037e1ff84011d5101be03780db831a01da037c06f000a002c03b8185075901be037863725ca38a4068c005047501be03b806f22960022037c009097201dc8a684fb01b6037c89f8189053a194c03b861b047a035c28985db00de2fd40688bfe81bf001403b914d0475036e03b914d000a000c66d80db1891007600e82b5003a037c63a401d803a04f400e80df0261007606f801d01d603342dd8c7a81d716ec111801d80ee0074928810100ee007492880df019a1704624401d81d60acc18d80770c9e007416083b504d60a5494140eb81be03ac16e838e81d7035c08880df019a085c17792e505a6026462b827918c9037e16c83a501be000c571816d042e03aa0b6c00302da33ac1d280d701be341c9728099037633e20b6c00315c60e9406f82ef01d716ec07540df853e002c06f412b8b2e0262074c4b10131021e200809880ef04ac2e180e90b8216ec03b8087058605b46c38db106fa2c2a161c2c3010e31ec624837d159105b600182d901d62b8c1be8cda81d301dc1618b8701d22ec2095c00300ee0b0c63a931b1b55021e161800b0132021c161812b011e05b462b82ef159105b6161812b011e000c60580d705d605b413c92e518c904ae001812b05860b54005899285ab0b640b6412b82da0e9400180d702da021c03b812b05b24b94571809919f20bbc0dd834e859b4b946cf416d80ee021c0b682d71356068e1778b0a82db01dc03181a300ee021c9628dad01ae36a4972816d0131068e03b82c3032b002c4d5412b85b2000c6834087858604ac0438c7a8257065403b812b05b236aa095c12b05b20652095c0770b7636c203bc0030256002403b84c705ae0e1c4f9412b801201dc263812b07320b6c1d3412b8586021e2dd8c7480ef026416182cd03664b9403b812b18ae31940438c7b080a31d40da80d6810f315c9628c7518ee0d242f7808682570b7c04c82cd00ee04ac0d192e51cfa3abc9628eab05aa) (q (ReplayFast.packedGroup 6 0x3eac31182930fda057c02182710b6235048bf82c3109d028e00c80cd009202341af884d0076001499885170fda119c59e82a9169d00ee5708ae5093e2b7a00cc0cd011a0d7c07893ab0032127444f40198092033401b8019006302445724019809200dc066808d06be03c400c80b91eb2188c0b4829f05c60af40a68ff9006205cc0be803b03fa010c8c3403180621a1a00cc84d003242aa048cae11eca2bba046c127019a246401b8049000a049c0998135033603fc2644075819a0862025c0050095005e00b93a513fd005e2848016809300dc024405380a6016c80d829b23d5016e16082c32041014e8f2901905424782024d1c7047e001402493850c6a131c001802d0626184442680cd249e0d4c0db91e520320a8414691e12436478a024c0030092012e01683128093000c02491c7019a0db402582ad04a201d2025c36d00b601240e491c7019a395c02584c1047e0c140f2924f01220154029405b8092471c06681e30242016c1af80759f3604d202dc049019a22648e381e302420d7c02584c1017608fc182924f00a706dc80c812f2215012e066876f026501261e280cd000a08fc1828780808b0894101827f02ae4aea021c0cd0086091c5a74043819a140c2848b6c807709e48b2801c806f00b40028003019a03d2016c00500060334147802d008a014c02482ab25b600dc0218b771e3a2134073814b015e07a476493d90b32206417e4037a5b6014c016828f000a000c01b8ec9016606747ba8056806f012c96d8049005a0a3c32780050006192c01d924f006d012e016913a809300b4024918f005a012425d80748093012c016800325b6016c03a8049006e052c325403780ea213496d80d3008a00b40028003006e023405180b5003244bc13e9136816b46bc13e919e81474b6c069802d000a000c01b900700323f8a046c075109a4b6c0698005000600dc04680a305a6400400c8fdc81474b6c0698045000a000c01b8ffd00323f62046c075109a4b6c0698045000a000c01b826704da46648948019857a006203ac0530235016e0168a44809700b43278213005a105c962804b2772026c05a4053a5be000c8608104808b00b489d828f05564b6c028802d000a000c01b88ab019a011431a83751f3e486c04d82290c060732022c64f017a08cc54288c50b0d00ee09f833e806b168c79d8374805b0a3c3278005000603341558053007600b44268035036e493c022833c806b00d43234053800601260ee92da805b4b6c147864f000a000c01d80e7005a3b24a038652805b012496d803b109a000c0028035014e0a3c155805101a600dc066802d24b63d5c04d83170c8e001400180cd0c6e18d400c851706ea1fb44358465059a063c8f1402da5b622ac01d828f0556000c002803525be0c940d4802d0092039c3278ec9266206749ec80b304a601a405e92930c6e0dd2022c03b1156073c0258049006a193c066926f008a194a025c00500060c5c0e040458c6a18dc025860101660112025c6350c6e04dc2f18575058d012601d92df109a00d414782ab0c9e00140668f99041a0d4c31a924f0ca649bc99883d50a8a0c0a01dd2db0006001401a80a7019a07ac1b680e9020a035c860807c806b193c14782ab25b6190478c83ab000a000c08290c10522066a00cc003019a0a7c577811515ca3dac56f40118022192a00bc50513c5004600c84f91c421c844268035007616a432386150022005c1ab8455226a16044b884cc807749bc01a86470c2a005c22a872109f613e47109135099a028c01d8022806b08d42798e21001200d402481fd00a62c340048e2101b608d427984f90a060abc0258643011a36f415a92248097002420b804b2465014e710823509e607f442680090e4213e402d8075082e09ec029813d01f248cc8ee82af01dd03e628284fe80eb016c710823509e607f442680090e4213e4321808d03a603e403a81bd05b22b3203ad16b22e20a841668ff500ea45ba07cc50501f1016e279884d00120b42029c60f001209ec131809d0b7e476c1578bc0809704f404e8d8c80931c8411a84f309f2388400485c3075221fc1ad85c109162f0428282af0cad00d627c805a8033002427d84f30335005e7108f4f11924c3400c80350c9629a400b80a3040a08ba01ad219082d00667a7930d08b6232400880350031011690d8161058d00d612b80090c963cac125803506d500667a7845b1192006201ac84d0335006632386351c421dbc00bc00902c601a2008c85f09e600540088013036a005c7108009006a116c02280510096014c1258dcd06de0dcc00c809b0c86169c140403590be012422a80150022004c0da8017006a191a07cc5030b39020e90f92330542410201ace210012185c31c8035099a0484006808f067248640d640198c9218d400c4053802e014c028804b00d2092c20b85fb0c86020a03ec4c101c613cc03e864709e6130430a80f880fb0334182865280f301e403e431f8c560abc42542e780da0b9a105c20b27390c6695986d702550c4615a847082570ad40958098861f10840d1419383260402186c2a9117d0c2e2d381b2860b193c988800301ea1ae217ec07707c108ae115880685ef388403140b5a7d202d42f185fe85e72b3457382d9161d01f603e827884c3098429d429582b608dc14a40c381864f62080c0cd0016) (ReplayFast.packedGroup 6 0x108c00d85070a421cd432f92b31d3e0904549401b8006010c0c9801b001e002424e808d1d86345c76384450ade1c2a018c0310b76019a018d2e50086064c11880b525ca006c10f85cf014601640218009093a01dc2dd82210b7a0a640188e24814702d40048149029a4b940218193004a003c24e800502da09040338e871c4a06fc38080890061019e05a80430326006c004849d00ce3afc05181711ec9019e21180b525ca006c02c8043001212740fc85cf011a019c22291c10dbd02d60048149029a4b9400280430326009424e8019016a02eca0e80b902da090476281671c860434380803081734acc05c87108177006c2dd8ed281731be42dd812b013a3b1205ac009008e4b94001801b001e12746968edf1db23a84053c2850c62090429e87da80ef4b940078009093a02742ee80768147006c004849d03f22152042c08517b6170c7364085800a02142df8bce810b001400d8009093a07e42df8bd480ef009404e80770b7e289a03bc01b004a002424e83190b7e28aa033c04303260b84023c003060e010e00c823b009a4b94021800f000a2cf40128a1901ba028c00d821f0c620a14004849d16a2047c120853d0b82011c8db8b2f02921c04329842500ed010e00280a7010a2d2c026804300cd02160538025010a1c2c38b87110e8a108c05380a30c66006c004849d015e2de415a8475057a2dd404f8154815f1c5c92585070415029e051800505da006c0078009093a2d9c04682c508461114385856f16c9028e17683b90146006c012800f00121274002800315be2bbc5748a130102141c15a87991d3d02160078009093a0212051d2e500062b82049c5070621006e89f801a81230064002817525ca003c53f80dd1ca902360688025001e001418d82c501ba1f02042d2b31d3e090450f40679556170c5a140658016024a02cc6290c56087a012c185004a013e00c8049801617ca012c019030a08ec002800902020302007c0250032013c03280590342006402782ed05d6003c0328059040244fc0028009093a01240338c51188a0c6462640678032013c17682eb0092019489f8005001212742de8c61192618bc15a92bb0a0e326a032c00f00322b0c2e08acc8093003c00c800503860bd2019c0190475003e0078185009d003e019801900924b146468049227e00cc0128009093a00646348c8f001e0bac04e827503c101260328033004a002424e801918d2322464781f9009101960328033004a00646348c8d191e0744033800f85da003a033c01900860baa032c0330032019441881cb1599019601980250012127400c806503260bac6348c8d191207e464740658032161202ccef9060d013e00c805c80930bac1768101001f13d400740438012127492483011ec900ce00c8560801f006400281070ca6198c00740258032002c0f3400f800a037c3804005801e01240128005009e4b02002c009004a113c0028652801f003c01988e1000b002400284c5053208ea019c009004a113c00281d104de150c40381a6801f00240128005098a003c3818003001608ec019802e801f002400284c50476003c02c8009098a0194021896a80b3179400484c500b200ba007c0050016003c021c5a9260d003e00484c5001d00ce89f85a911b5009600484c5004a0124071940a804b019c0048049098a038c0d985a9130e019c0d985a9004a06ec18580090092001426280e31c42010c01984f9102100960048e2100ce0c2c2628005009205fc1b9844b004a085432080e3019206cc2d489870086000c0f8819503e635ec072815d0aba082203ac6bb05cd010e0fe804280cf012400484c501c635ec00484c50092038c0d9913f220a0212021c0430095012602480e08097012c816904105aa40da025c04b050609f4900404ba4120b0c90f4049809613ec0048005098a038c710861b03e211740fe81890ec60122025c4fb0012001426280e31c42194c0f881fd0312242c024cbf50087002c00b403b9fb20aec80d403782b60be2018c0770ca500b600580198006033400c802d25ca0d7a016c0050092049c0cd80cd0092001409380d7008600647108031095a00b401b803b01a603940bd8089043a0074280852126c21cd43038e488087033458b82dd02a500ee11f8127000a00b41898037055a04d4149811c8063096409c4019809600640928f1f27dd006e962804c803301d402480cd011a0d7c42680370036006401d80908033006c0668037000a02341af884d00920064876804325b6019c1568623057e028c59e8af7014e444c0ef93610a0200c411b807726622cbc19a813d2221029e01b9097019a1274220814f094e442a051c0cd006e001400c90ed0036010c96d831f00cf2c5c5778b01049e09540fb40438036006401b80cd011a0d7c4268005009203c40a49331014e145c88a804304d22d62021c84d019a141c1ee8b3c8037006401b90ed019a02341af884d000a01245a78ae5058a0adc00d814902ae029a00dc0cd00922d3c1af884d058a108c5b68e8f006e43b496d82ad212e0ac431186170c420a4c02185010436145c47e87890036157c5b34043851603345b69115008600c411b8077143a057c09d816a806300740a8825d00cd006602480cd006e028c01880a300320334046835f109a001401b804905c60af40a68ff902924cc401682b1055a)))) (q (q (ReplayFast.packedGroup 6 0x6402e82eb030e00e202ec00500f6021401e830900320b6405d80c705de000c26280d31c420abc0488c6e807b02ec06381c5098a0224710807b010a0b6400c803d18e232540c382b500ba0232042c00300820324063869d19ea0ed404240c9818e02ec1778003123d031e00280bb003203247ba80c705a10326002807b00320d0c0208077000602ec051803905b2001400c807b008201dc06382d10aa202ec28093850c6a16441a1800315d203240ea8aea8193001405d807b0032010403b8003018e0b4471085510222288c06093850c6a2ba415a80c9049e4752064c005017601ec00c804100ee000c06382d11c4215440888a2301824e1431a8ae9056a1f541a1879b2446175457540c7800a006403d804100ee388406080030176028c26283430a360abc249831d0eb6476a060c0030371028e26280111c4203cc9ae843103de1332020c0bb25ca001403d804100320b640518ad5061202ec0018ac702ae124c16884c7270a18d456780c90181028e03d804105b20064066913f01463234649809f01a231bc0ab80c681a3001400180bb003201ec02082d901a20c248e384bf05d60aa4069c31723e9028e03d804105b2006405140d180f6010416c818d0032033403d804105b2505a066c0bb00f6010416c8019001216a432583b5042e127417580cd0afe0632066c309092615246344041800600640208abb019a0ed45c08c0e819b006400180410205030615a921c80830104001891c8083000c02080c1009a002457040c1800601040608009076a33f42e18b988183000c05d804125ca340a020c157084602ec00180c11eea03340208d2d1a2e18ac7b585070546147c39a865f0ec24acc2a58d1e808302ec7ba8003076a01040ab80030bfa172411681aa819b001405d8f75003201341a182d11d7208b2060c1570b22033402692c515ce030457440cd8b22055c2d485a71a4a030468f40c7991a324c63780c184820ad495986d7013101de0018076815f000c68d82d9191101ee00280af017601ec25f80c101b502be00280bb00f6131403184bf098e127400c8635015e4c2416840af800a036c00180c70c6a108c00c80af26120d0a063c0050c6a4c2456c407ba4da3cec002807b018e000c06d80c9243a0ad465f800500060c5c8fa886d05760ae489991ab1efe06c464f82fe819300147cf8f7b246e48cc18b883a80f7001403d8dcf0b76370a063c00501760064063863514d24e1416882af05520bdc06d40c7800a01ec0638e21238e018c15481ed1b71031e063800501b6055c0318011055e02ec00182a1056a11a46db93850c2a136422c81471fb9031e00280db02ae018c008808900f6000c26c912902b2001400182bb062e47a203dc0050176000c00c92c50012036c06092190c962c4455f8b0f15b202042c8853d056a0a1403d82af02ae0b440318187096e03dc04492a12252118c15e8761048501ee00280db16220ad490e9391011201ec90340c1800a000c24e84c5098e018c21180c1197a370c6da80af815e141c35340c18846090495987110e161be405e809f026102f600280031b9236dc0578cbe8177001401680190476023c02785a9076a02e403785148173001400180fc816f0b3c4bb8d0080c301841208272816b0274726407581360fac03a408d8032001407582ea811300447109391124d0176157921c807b00e4647803d0072505a01ec005007201742629219068500e67108089011a130401c847d0b522b1c71084c109f2137423e85a903de00f43218373016e194a01cc04d1c4206840028039011a130411c92f71c420164051816f1926323415a809f0a7a15f425e83d0814716cc0f0408d811a3834177805c812338840c1408d9c1a4b14175808d05b61ccc925858b03c21754567408d9c422b1a044ce210112023404880a3188e170463440a385d6078405182e50baa31342e08c88814704f45614091811a022411d800527ee388427981ef018e194a046c08d098213cc04886470c2a12d2048c08d042e11fa043cc4d010e324a046c0891c420174262921904ee0bac04682af0afa08b2046cc470b7a31ba044d2c508fd003e007800300860b140128089000a141c03182af0cae00646034089800a0b1403182d905b61ccc925858b0b922b7c1f18363010b130c6774077852e2b7a021c025008601dc00c8ac4808701dc001804280ef003c00180cd00ee085c2638f7514d2164403fc00500c60f8c16c8c6118ba316c15a87b70a7a120a03bc005019a000c1328062801f01dc007811280ef0014007806305b205da033ce6b1c9e2d0c1e789d6808f001403182d90811010e002806305b22b7a018c00500c6000c00c91c70db10096002801900064e1a007c019001e006e00183cd000a018c16c8840801f0014031800300321b64004c0190c6e4b9411140058036010c0c98005001e00240608019004a002c5024025800a010c0048193001e030400d85b5005a282a00dc5bb001e16cc0168a02801f0014972800f0036036400280430326003c162801b25ca021400280430326003c1628009093a006c04e86df0602124c108401b800a010c0c98047001e0b149728009093a395473c8e6b1eca170c18086df17b1003e05a804725ca010c0c9802500121274018800f1d1a024474a808900fd003e01880b5008e00940078009093a) (ReplayFast.packedGroup 6 0x224710802b1a0634b428486f5245900ae001800d007201d41f692191ae629a40448e21003200ac2dd8cfd00ce14240bc922c8057000c484401594d202240069219000600f400e91eb00be005401c8d7307da48949148655033100563258a690112000c006801d00be00f48f5801924320ff400a801b021a03cc0a781ff02a9006e0058003030e21c40998997133e121c4cc4015800600f48f58121023e097c914400d801a0054008801b270a064430a861100ca388414e92630aa1006e3258a69002a0224710801b0006003490c80191dfe145c01c802b244a01b40a5804301b607ec04e811480db0044036819505ce4b542d6808b01ed00ae00e80891c4209f404b801700620f1c0a3820505be052c0d2401d8022388426c4015801a4b9400d8003001a192c2c88a69243200641ba801d005600541fe80b31dfe35cc08c93850c2a005c01b82b500be01f412091ff013202fc37b88af034501f60bc85db2451017e89582bb007a47aa00ac02b00324864534864b0b220034001801b003a0dd400a80972256092400c921914d2192c2c88003005600e404b800d003600741ba807d030e017c0078147040e021c03f4097856a005a043c5f123ad01fe681816f14a60ad406e90d280fb145c03e8d031a5a345c15a8507244901f604e832a8057006c001864b0b2229a490c8019043e019c01b8241084600ac77f803925661c2c05e803105b201e62dd8d2480630bac04e8c92805729a410f80192432192c2c88003006e019c120800d003600741ba8187270a18540158039002a017c0a3820500f213d429d829d006101e61a9808721960a948b1405f8032053c0fa8068806301ac05b80210f2e09e46a2815e805700340c38019243229a43258591000600dc21180670482006c1fe8d731e5a1bdc16b805f029e042c1269121241a11bc04c401d86ea05040ee93bb1efe0494010806907fa02cc77f8d730232061c00e802b2196005c8ff920d056a14241438c94805700ac01b824100620ad4033c0af01a100c606590d30a12059a015c02b048200c200dc003001a192c2c88a69243200640ae8039003611840ab8037002201549c281910aa2185414e806580f2028202ac2af00a1006e09380171c42471c028809d0552006c033405185d6014402a85bb01dd015616c832a80a3345c16c80ba8083055c01bc07f0049005e00b85bb0057036c67e82d918d1005e06d81531a05003679d800c802b00ac1b88014801b29a41ba815d00a200dc28b80e914d20064020812b0226022c0348083000607cc2e9834b0246082400681610f52005c14a403780a20574534837500324bdc32381230c2e015427b818b0a760a7401e8037022e0d2c4858071001a001a02aca6906ea01440ae92f7002a07cc07586af016202ac104805500d1014602880e901d602ac03e40518022057402885512626062c14e86150c220b7c22b805704f2493c1ae40518006019409885170022057453483750246035404580b1015607cc104806902b2033c028844d0346025c07691350f2d0356098851700221f4c0ca80cf12161d8c22f40cf80e2020c0a5812880cb057490c80cf02b6000c01e810f0072006406a80ed00c9056e2a892f726260a7430b815b020d033e008815d003203a42a892f7262603ac067803d0c2e022c494416181f229a400c8159069604ec029415da4323bfc3238611249e17620acc019001a023c00380fb266e036a0aac25b2335031679d92f7003203141b980290216133200ac599002901c60aa8071051a0b3480d4155a03e47a415091f480e3408413e91ea802b022c00a806900e202de03481e9007207fc2d48207047e176c0a880b711ee48448ff91930ac6349406682d9192502de2ed82cd23a248142f6827302ae0aa434491c7016e036c0a9c2d918dd05462ed82d5054e0184914414da80e4f6413041178276029605291eb23ea0b548f240a5814a47a416091e2814b0a9c16691e0811700ac04d808b1e760dba045c0b3015601a404585988107020c0529037059a411a052c28d04fa4892045c0b3015601a4052808b0056005408b414b8a06142404640c18182036a08ac2d919f503fe08a824102350116031824102da03fa002c0050089052600282f2827f0014165413b800a08f2045c005011504e6002827e826f00141224135800a0b42099c00502c904c60028314825f001478940f5800a03d2084c0050211031600280c4825700142354129800a0892090c0052661047e0028336823b00149334057800a015a08dc0050bad001e0028006822b00141014113800a3ea2088c00517f1043e00282fa821b00149cb4107800a3b22082c0050a61040e0028db681b7001406d4063800a018a080c0051b1903fe0028d8881fb001452d40f9800a0c4a07bc005033903c60028dc081df00146da40eb800a065a074c0050335039e00289ae81cb00144d940e3800a26d2070c0051855037e0028c2e81b3001461440d7800a30c2069c005136103460028dbc819b00146e340c9800a32f2063c005197502ee0028db8812300146624085800a373a03dc0051b8501760028dc8808704a47504041800a067a01ec005062d00e600c807b0082021416c8039004a0c2402e803d00860baa02ec07b0072010404282d900320024087403d98aa4934249403980f6021401e80bb05b2)) (q (ReplayFast.packedGroup 6 0x164000800d0022127400f80db005600cc08180ef014e031a019c5a90a0e00cc120804501a20ad426a882d0cbe1c7c74f877f01fa4e74178811a806716a440e402b800a127400c82eb01c2036428382b50053090495d401f8032007c2b08005002a003c00f8241002212fc000801d093a00a408a92b30e22170c37c82d9173a345437983b5013e0ff404c4029803e001400a800f0482009425f849d002216a440e85b52511007e007801d004a001400a84bf00b20004006849d0032007c67e8d1b1a26303c15a850703b64aec4168a4f02da1c7c66f877f05e203fc9ce401f801e00740128005002a12fc02c8001093a006416c82eb191231a415a85071b7619a4416400f801a003a00ac02d0022007c31b8e29002a0064016808f0022007c31b8e2905b2025200fc00500020034264400b8b76002a006c019000a1314016808f1c42007400880b9005216a4006806f003e027c06d82b50056060401e820e805744bc01e87ea80530014262804e804f023420b80b5007100960128d210b6a34aa012c02505b200642b08c8e804b004401280db0c6e38a400284bf005a0052012c01d000a127400c802d0122017406b807b01c60a1429e84c500c609042f54015802a0392010c423000a127400c853d048216ec95980df24aa1c2a00ec6352612004200dcf052565002e005806f01cd005e0028019097e04ca008c0050032089c0008005093a006411d81350036052425f824101824acc211870b0e2e013496280ad027e02040494001800a131c00080110b520014263804e802300142638032800b000c79d8017000a006493680c1003a04fc012864b006a052415a80210022006c0ab8241004e47fc2808ee906a5004601286470c22006400280171e7649b400e864b006a00847918615018208ec00884b708ae201c0ee84a701f203d407d810500e1009e912802701f203d48f54027853a08aa010c13f01820ad409a82af0a0e145c912401d804200f400c8f3b000a030400e88070c8e0524008861700360be40ab8f7f0b6a0b8c5754021807a026c00c8f3b000a030493680f5004204bc32581490bf6009c04493910036055c12091e4804f01c442880a48043001407a8019007a3cec060801700420fb41fb83f907e600e407d8f7f277609c428491f7059a47b2010c00501ea005c79d926d00b20094300841100410096002804c8043005c00c8f3b000a030409a8507013608ec07b80a30036127c9b0401d80060014164401b80ee018a00bc005015900562dd80e68027006400b400d801601bc0694007819a02740814005800629a490c85db000e0d040068005024200f400a8a692432004c1f383e9082e4bac0309347003603fc16091f0803701849a380ff23f1004e003800d000a048400a8a69243200e400d80131e7a054200dc015000a001c00e9219003209dc022801b25f900760b6813d0589006e120804680270d043b24007801a0014090810d002a486401e8a690032001c00983fd0036014409e809d004a00741f783f707ea468c9c7811d0b32076477181f3038d007600680050242006490c801314d2005400d8051027a027401283fd000e00f42ed801d07e20082012c27719ca0b640804021a346136a00ec3fb271e0d4c197858304d61414041401b811a027464d8d2d05b20212009c007001a001409080152432192c5348019007235cc1f683e7082e13f40098025011a149c39a865f117e0c3c22140138b22014429387350cbe004c00b92b3006d004e1748505061a09cc91d4007801a0014086801524320064325859114d201049728016800b191c3138617238e003401e80150c96164453492190032005c01b8041000e006c0c3801300420d042cc8353211213340f984f5081a01ac171853b029a1e5c28083f9007e24a495d8005056a06bc69140138036061c0038019243229a43258591002a471c00b8041006e00f4009824102da007410381ff02820b8c14480c921760c74861401d801a00f400a8a69018a01a4029840d0211004e00d8187000e006490c8a690c96164400a91c7002e010401b803d23ca00740a08125018a009c0098029112204ea00ed0cb0032053c89082070576474c18e81368037006490c8048800f006490c8a690c96164400a91c7002e010400586470c2e003401e8b8d0036007401d87c7000e0dcc8f5805b23c9007600c80150036471c5c686470c2e1854006803d14d248640c380c500d2014c6b9853707ce04ec0d180c3020d006e2e9834b030e218200aca6924320064710801101120054001803d003a006c989861508b2115c5c6802b002e04e40388d7301f5006e001801d001a00f400d80151c42192c90c8019021a010c16f814f03fa07fc00b82e308ca1fb2021c10d01e60482015c00d003a00ac01e93130c2e00ec01080f3020e05349ec80748077026c02b82f88057004422c814f0c2a4c4c086401b800600545348e212432006400b82b500f2019a00aca6901120044710800d2432006400a802b07fa0a3401d8003002e00f402a93130036047c30a8459171a01c412f903a8077192c00a802b051a29a404482b3007a007443581ff007500ae00a864b14d20224710800d2432006401c8d7300560acc01e801d10d607fc0f9803b0536005c07d80550576103477a911a8057000c006803900ea0fb490c8d7314d2) (q (ReplayFast.packedGroup 3 0x51403982070d36008a007c001000a003c26391c70245003e0008005028600040078e210245003e00081dd000a1324000848527a60d9c074811109fa08dc09680270152105c282804a801b05140914007800200b40028143005d00060028015097e00340098001004a0034007801d000a005425f80590032001c00882eb05b2506a008c007000a1274283801103f20ad495d882d04821c7c68f877f1b750046002849d00223b4468d809d03ad0046002849d0032090400d809d251a00c2003c005093a004400f800701a2090400d401f8a0e07e415a802901e1004608180ef0042031a006c00f003a00940028015097e) (ReplayFast.packedGroup 1 0x18005000e050c0004007800e00040048122800f00040028019000e003c0a28011001a002c00b400d800a0004006800e8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33937 : (runProg 6 (evenMask 217) (s33937,get4 s33937 0) p33937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h46 h54 h64 h79 h80 h94 h100 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u16 := (R u80 Z758 80)
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s33937 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4196,Z6813,(R u1 Z5 1)⟩,⟨Z1008,(R Z4889 u114 114),Z7800,Z1008⟩,⟨Z2042,Z5314,Z2042,Z2042⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z5690 u100 100),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z267,Z4440,Z6965,Z267⟩,⟨(R Z1233 u87 87),Z5029,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2222,Z5398,Z2222,Z2222⟩,⟨Z3380,(R Z5792 u117 117),Z3380,Z3380⟩⟩,⟨⟨Z486,Z4654,Z7231,Z486⟩,⟨Z1553,(R (R Z5114 u20 20) u127 127),Z1553,Z1553⟩,⟨Z2401,(R Z5477 u117 117),Z2401,Z2401⟩,⟨Z3670,Z6028,Z3670,Z3670⟩⟩,⟨⟨(R Z703 u94 94),(R Z4795 u117 117),Z7598,(R Z703 u94 94)⟩,⟨Z1823,Z5193,Z1823,Z1823⟩,⟨Z2657,(R Z5593 u100 100),Z2657,Z2657⟩,⟨Z3974,Z6484,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4268 u100 100),Z6852,(R u65 Z28 65)⟩,⟨(R Z1048 u5 5),(R Z4916 u20 20),Z7825,(R Z1048 u5 5)⟩,⟨Z2083,(R Z5340 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z5717,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4486 u100 100),Z7049,(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u28 Z1290 28),(R Z5055 u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2244,Z5421,Z2244,Z2244⟩,⟨Z3449,(R Z5815 u127 127),Z3449,Z3449⟩⟩,⟨⟨Z543,(R Z4708 u127 127),Z7268,Z543⟩,⟨(R u80 Z1640 80),(R (R Z5131 u20 20) u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5498 u114 114) u127 127),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3729,Z6136,Z3729,Z3729⟩⟩,⟨⟨Z811,Z4813,Z7618,Z811⟩,⟨Z1839,Z5217,Z1839,Z1839⟩,⟨(R (R Z2692 u20 20) u60 60),(R Z5619 u114 114),(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩,⟨Z4022,Z6596,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4312 u127 127),Z6875,(R u1 Z45 1)⟩,⟨Z1114,(R Z4948 u117 117),Z1114,Z1114⟩,⟨Z2151,(R Z5360 u100 100),Z2151,Z2151⟩,⟨(R u124 Z3105 124),(R Z5740 u114 114),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4532 u114 114),Z7137,(R u65 Z415 65)⟩,⟨Z1358,(R (R Z5076 u20 20) u100 100),Z1358,Z1358⟩,⟨(R u124 Z2280 124),(R Z5439 u117 117),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3566,(R (R Z5839 u114 114) u117 117),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z577 80),(R Z4753 u20 20),Z7291,(R u80 Z577 80)⟩,⟨Z1712,(R Z5150 u20 20),Z1712,Z1712⟩,⟨(R u57 Z2521 57),(R Z5524 u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3780,Z6268,Z3780,Z3780⟩⟩,⟨⟨(R Z887 u20 20),(R Z4844 u100 100),Z7661,(R Z887 u20 20)⟩,⟨Z1925,Z5259,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5640 u114 114),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4096,Z6735,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4360,Z6894,(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1182,(R Z4997 u100 100),Z1182,Z1182⟩,⟨Z2189,Z5379,Z2189,Z2189⟩,⟨Z3319,(R Z5768 u114 114),Z3319,Z3319⟩⟩,⟨⟨Z461,Z4594,Z7172,Z461⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5093 u20 20),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2342,Z5459,Z2342,Z2342⟩,⟨Z3614,(R (R Z5870 u117 117) u127 127),Z3614,Z3614⟩⟩,⟨⟨(R Z647 u79 79),Z4773,Z7539,(R Z647 u79 79)⟩,⟨Z1773,(R (R Z5168 u20 20) u117 117),Z1773,Z1773⟩,⟨Z2629,(R Z5562 u117 117),Z2629,Z2629⟩,⟨Z3835,Z6408,Z3835,Z3835⟩⟩,⟨⟨(R u23 Z935 23),Z4868,Z7769,(R u23 Z935 23)⟩,⟨(R Z1974 u118 118),Z5280,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z5663 u100 100),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R (R Z4144 u20 20) u100 100),Z6761,(R (R Z4144 u20 20) u100 100),(R (R Z4144 u20 20) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4216,Z6817,(R u1 Z16 1)⟩,⟨(R Z1017 u92 92),(R Z4897 u127 127),Z7809,(R Z1017 u92 92)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5318,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u57 Z2941 57),(R (R Z5695 u100 100) u114 114),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,Z4450,Z6976,Z289⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,(R Z5403 u114 114),Z2230,Z2230⟩,⟨Z3415,Z5797,Z3415,Z3415⟩⟩,⟨⟨Z490,(R Z4672 u127 127),Z7244,Z490⟩,⟨Z1560,(R Z5118 u20 20),Z1560,Z1560⟩,⟨Z2413,(R Z5482 u114 114),Z2413,Z2413⟩,⟨Z3696,Z6048,Z3696,Z3696⟩⟩,⟨⟨(R u80 Z798 80),Z4800,Z7603,(R u80 Z798 80)⟩,⟨Z1827,Z5201,Z1827,Z1827⟩,⟨Z2662,(R Z5602 u114 114),Z2662,Z2662⟩,⟨Z3984,Z6508,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4280,Z6858,(R u65 Z32 65)⟩,⟨(R Z1074 u117 117),(R Z4931 u114 114),Z7829,(R Z1074 u117 117)⟩,⟨(R u57 Z2095 57),(R Z5346 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),(R Z5721 u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4494 u100 100),Z7091,(R u71 Z364 71)⟩,⟨Z1322,(R Z5062 u20 20),Z1322,Z1322⟩,⟨Z2251,(R Z5425 u114 114),Z2251,Z2251⟩,⟨Z3456,Z5820,Z3456,Z3456⟩⟩,⟨⟨Z548,(R Z4728 u127 127),Z7273,Z548⟩,⟨(R u1 Z1666 1),(R (R Z5135 u20 20) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2481,(R Z5503 u117 117),Z2481,Z2481⟩,⟨Z3737,Z6188,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z843 65),Z4828,Z7622,(R u65 Z843 65)⟩,⟨Z1888,(R Z5229 u114 114),Z1888,Z1888⟩,⟨(R u124 Z2710 124),Z5625,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨(R Z4036 u117 117),Z6644,(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4322 u100 100),Z6879,(R u65 Z65 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4954 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5365,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R Z5747 u117 117),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4556,Z7147,(R u65 Z424 65)⟩,⟨Z1385,(R Z5080 u20 20),Z1385,Z1385⟩,⟨(R Z2290 u100 100),(R Z5444 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3581,(R Z5846 u127 127),Z3581,Z3581⟩⟩,⟨⟨(R u80 Z585 80),(R Z4757 u20 20),Z7326,(R u80 Z585 80)⟩,⟨Z1726,(R Z5154 u20 20),Z1726,Z1726⟩,⟨(R (R Z2556 u114 114) u117 117),Z5534,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3787,Z6284,Z3787,Z3787⟩⟩,⟨⟨Z895,Z4851,Z7674,Z895⟩,⟨Z1937,(R Z5264 u117 117),Z1937,Z1937⟩,⟨Z2825,(R Z5646 u127 127),Z2825,Z2825⟩,⟨(R Z4118 u127 127),Z6743,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4376 u100 100),Z6898,(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1220,(R Z5008 u117 117),Z1220,Z1220⟩,⟨Z2198,(R Z5384 u114 114),Z2198,Z2198⟩,⟨Z3326,(R (R Z5775 u114 114) u117 117),Z3326,Z3326⟩⟩,⟨⟨Z470,Z4602,Z7204,Z470⟩,⟨Z1447,(R Z5097 u20 20),Z1447,Z1447⟩,⟨Z2347,Z5464,Z2347,Z2347⟩,⟨Z3633,Z5968,Z3633,Z3633⟩⟩,⟨⟨Z652,(R Z4780 u117 117),Z7548,Z652⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5174 u20 20) u117 117),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2635,Z5569,Z2635,Z2635⟩,⟨Z3841,Z6432,Z3841,Z3841⟩⟩,⟨⟨Z958,Z4873,Z7777,Z958⟩,⟨(R u71 Z2010 71),(R Z5294 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2884,(R (R Z5671 u100 100) u127 127),Z2884,Z2884⟩,⟨(R Z4156 u20 20),Z6774,(R Z4156 u20 20),(R Z4156 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,Z6823,(R u65 Z20 65)⟩,⟨(R Z1021 u92 92),(R Z4905 u20 20),Z7814,(R Z1021 u92 92)⟩,⟨Z2064,Z5322,Z2064,Z2064⟩,⟨(R u121 Z2954 121),(R (R Z5702 u100 100) u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z295,(R Z4466 u127 127),Z7011,Z295⟩,⟨(R u121 Z1270 121),(R (R Z5043 u114 114) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,(R Z5408 u117 117),Z2236,Z2236⟩,⟨Z3424,(R Z5802 u114 114),Z3424,Z3424⟩⟩,⟨⟨Z503,(R Z4682 u114 114),Z7260,Z503⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5122 u20 20),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R Z2449 u79 79),(R Z5487 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3712,Z6068,Z3712,Z3712⟩⟩,⟨⟨(R u80 Z802 80),Z4804,Z7607,(R u80 Z802 80)⟩,⟨Z1831,(R Z5207 u127 127),Z1831,Z1831⟩,⟨Z2666,Z5609,Z2666,Z2666⟩,⟨Z3994,Z6524,Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4292 u114 114),Z6862,(R u1 Z36 1)⟩,⟨Z1079,Z4939,Z7842,Z1079⟩,⟨(R u121 Z2119 121),(R Z5351 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z5726 u114 114),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4510 u100 100) u127 127),Z7103,(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5066 u20 20),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2260,(R Z5431 u100 100),Z2260,Z2260⟩,⟨Z3495,(R (R Z5827 u114 114) u127 127),Z3495,Z3495⟩⟩,⟨⟨Z555,Z4743,Z7278,Z555⟩,⟨(R u65 Z1694 65),(R Z5140 u20 20),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2489 80),Z5511,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3756,Z6216,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),Z4833,Z7627,(R u65 Z851 65)⟩,⟨Z1898,Z5239,Z1898,Z1898⟩,⟨(R Z2745 u61 61),Z5629,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4056,Z6717,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4340,Z6884,(R u65 Z69 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z4961,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2175,Z5370,Z2175,Z2175⟩,⟨(R u126 Z3198 126),Z5756,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z436,(R Z4568 u114 114),Z7153,Z436⟩,⟨(R Z1390 u92 92),(R (R Z5084 u20 20) u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5449 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3586,(R Z5854 u114 114),Z3586,Z3586⟩⟩,⟨⟨Z599,(R Z4761 u20 20),Z7342,Z599⟩,⟨Z1756,(R (R Z5159 u20 20) u114 114),Z1756,Z1756⟩,⟨Z2576,(R Z5545 u114 114),Z2576,Z2576⟩,⟨Z3803,Z6356,Z3803,Z3803⟩⟩,⟨⟨Z911,Z4856,Z7705,Z911⟩,⟨Z1955,Z5269,Z1955,Z1955⟩,⟨(R u23 Z2832 23),(R Z5653 u100 100),(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨(R Z4128 u20 20),Z6751,(R Z4128 u20 20),(R Z4128 u20 20)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4400 u114 114),Z6905,(R Z190 u100 100)⟩,⟨Z1224,(R Z5017 u117 117),Z1224,Z1224⟩,⟨Z2210,(R Z5389 u127 127),Z2210,Z2210⟩,⟨Z3353,Z5780,Z3353,Z3353⟩⟩,⟨⟨Z478,(R Z4620 u127 127),Z7220,Z478⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5102 u20 20),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z5468,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,Z5988,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z679 80),(R Z4787 u100 100),Z7561,(R u80 Z679 80)⟩,⟨(R Z1814 u100 100),(R (R (R Z5179 u20 20) u114 114) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,(R (R Z5576 u114 114) u127 127),Z2642,Z2642⟩,⟨Z3868,Z6448,Z3868,Z3868⟩⟩,⟨⟨(R Z968 u87 87),Z4878,Z7781,(R Z968 u87 87)⟩,⟨(R u71 Z2018 71),(R Z5300 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u54 Z2894 54),(R Z5675 u100 100),(R u54 Z2894 54),(R u54 Z2894 54)⟩,⟨(R (R Z4168 u20 20) u114 114),Z6801,(R (R Z4168 u20 20) u114 114),(R (R Z4168 u20 20) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4252 u127 127),Z6848,(R u65 Z24 65)⟩,⟨(R u23 Z1027 23),(R Z4912 u20 20),Z7821,(R u23 Z1027 23)⟩,⟨(R Z2078 u100 100),Z5330,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2958 121),Z5712,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4474 u100 100),Z7045,(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),Z5048,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,(R (R Z5414 u117 117) u127 127),Z2240,Z2240⟩,⟨Z3430,(R Z5807 u117 117),Z3430,Z3430⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4696 u117 117),Z7264,(R (R Z519 u3 3) u15 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z5127 u20 20) u100 100),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5493 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3718,Z6108,Z3718,Z3718⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4808,Z7613,(R u80 (R Z806 u79 79) 80)⟩,⟨Z1835,Z5213,Z1835,Z1835⟩,⟨Z2678,(R Z5613 u117 117),Z2678,Z2678⟩,⟨Z4012,Z6580,Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4300 u117 117),Z6867,(R u1 Z40 1)⟩,⟨(R u54 Z1095 54),Z4943,Z7847,(R u54 Z1095 54)⟩,⟨(R u121 Z2126 121),(R Z5356 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z3048 121) 124),(R Z5734 u117 117),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4520,Z7123,(R u1 Z389 1)⟩,⟨(R u28 Z1346 28),(R (R Z5072 u20 20) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u124 Z2271 124),Z5435,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3547,(R Z5832 u117 117),Z3547,Z3547⟩⟩,⟨⟨(R u28 Z566 28),Z4748,Z7286,(R u28 Z566 28)⟩,⟨(R u65 Z1701 65),(R (R Z5144 u20 20) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u80 Z2498 80),(R Z5515 u114 114),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3762,Z6244,Z3762,Z3762⟩⟩,⟨⟨Z859,(R Z4839 u100 100),Z7653,Z859⟩,⟨(R Z1921 u117 117),(R (R Z5252 u100 100) u114 114),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z5635,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4082,Z6723,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4350,Z6889,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z4984,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R Z2185 u122 122),Z5375,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5762 u114 114),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z453,(R Z4586 u127 127),Z7164,Z453⟩,⟨(R u28 Z1395 28),(R Z5089 u20 20),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2325,Z5455,Z2325,Z2325⟩,⟨Z3594,(R (R Z5861 u114 114) u127 127),Z3594,Z3594⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4765 u20 20),Z7493,(R (R Z625 u5 5) u15 15)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5164 u20 20) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2619,Z5552,Z2619,Z2619⟩,⟨Z3810,Z6376,Z3810,Z3810⟩⟩,⟨⟨(R Z915 u114 114),Z4863,Z7715,(R Z915 u114 114)⟩,⟨Z1965,Z5274,Z1965,Z1965⟩,⟨Z2857,(R Z5658 u100 100),Z2857,Z2857⟩,⟨(R Z4136 u20 20),Z6757,(R Z4136 u20 20),(R Z4136 u20 20)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4422 u100 100),Z6911,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u87 87),(R Z5023 u114 114),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2215,(R Z5393 u117 117),Z2215,Z2215⟩,⟨Z3372,(R Z5787 u127 127),Z3372,Z3372⟩⟩,⟨⟨Z482,(R Z4646 u127 127),Z7225,Z482⟩,⟨(R Z1496 u94 94),(R Z5108 u20 20),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2391 126),Z5473,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3656,Z6008,Z3656,Z3656⟩⟩,⟨⟨(R u80 Z689 80),Z4791,Z7577,(R u80 Z689 80)⟩,⟨Z1819,(R (R Z5186 u20 20) u127 127),Z1819,Z1819⟩,⟨Z2646,(R Z5581 u117 117),Z2646,Z2646⟩,⟨Z3882,Z6468,Z3882,Z3882⟩⟩,⟨⟨Z1000,Z4884,Z7793,Z1000⟩,⟨(R u71 Z2023 71),(R Z5307 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2914,(R Z5680 u100 100),Z2914,Z2914⟩,⟨(R (R Z4176 u20 20) u117 117),Z6809,(R (R Z4176 u20 20) u117 117),(R (R Z4176 u20 20) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4200,Z6814,(R u1 Z6 1)⟩,⟨Z1009,(R (R Z4890 u114 114) u117 117),Z7801,Z1009⟩,⟨Z2044,(R Z5315 u100 100),Z2044,Z2044⟩,⟨(R Z2929 u128 128),(R (R Z5692 u100 100) u127 127),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4442,Z6967,(R (R Z268 u5 5) u8 8)⟩,⟨Z1235,Z5031,Z1235,Z1235⟩,⟨Z2223,(R Z5399 u117 117),Z2223,Z2223⟩,⟨Z3410,Z5793,Z3410,Z3410⟩⟩,⟨⟨Z487,(R Z4660 u117 117),Z7232,Z487⟩,⟨Z1554,(R (R Z5115 u20 20) u100 100),Z1554,Z1554⟩,⟨Z2402,Z5478,Z2402,Z2402⟩,⟨Z3689,Z6032,Z3689,Z3689⟩⟩,⟨⟨(R u80 Z795 80),Z4796,Z7599,(R u80 Z795 80)⟩,⟨Z1824,(R Z5196 u100 100),Z1824,Z1824⟩,⟨Z2658,(R (R Z5594 u100 100) u117 117),Z2658,Z2658⟩,⟨Z3976,Z6488,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4274,Z6855,(R u65 Z29 65)⟩,⟨Z1054,(R (R Z4917 u20 20) u117 117),Z7826,Z1054⟩,⟨(R u57 Z2086 57),Z5342,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z5718,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4488 u100 100),Z7050,(R u71 Z361 71)⟩,⟨(R u28 Z1291 28),(R Z5057 u20 20),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2246,Z5422,Z2246,Z2246⟩,⟨Z3451,(R Z5817 u114 114),Z3451,Z3451⟩⟩,⟨⟨(R Z544 u79 79),(R Z4712 u117 117),Z7269,(R Z544 u79 79)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5132 u20 20) u100 100) u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5499 u117 117),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3732,Z6172,Z3732,Z3732⟩⟩,⟨⟨(R u1 Z814 1),Z4819,Z7619,(R u1 Z814 1)⟩,⟨Z1844,(R Z5218 u117 117),Z1844,Z1844⟩,⟨(R u124 Z2697 124),Z5620,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨(R Z4026 u114 114),Z6600,(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4316,Z6876,(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),Z4949,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5362 u100 100) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R Z5742 u114 114) u127 127),(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4550 u127 127),Z7141,(R u65 Z418 65)⟩,⟨Z1378,(R Z5077 u20 20),Z1378,Z1378⟩,⟨Z2281,Z5440,Z2281,Z2281⟩,⟨Z3568,(R Z5840 u114 114),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z579 80),(R Z4754 u20 20),Z7292,(R u80 Z579 80)⟩,⟨Z1720,(R (R Z5151 u20 20) u114 114),Z1720,Z1720⟩,⟨(R u57 Z2522 57),(R Z5525 u100 100),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3782,Z6272,Z3782,Z3782⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4845 u100 100) u117 117),Z7667,(R Z888 u20 20)⟩,⟨(R u54 Z1927 54),Z5261,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z5642 u114 114) u127 127),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4100 u114 114),Z6739,(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4366 u127 127),Z6895,(R (R Z163 u3 3) u8 8)⟩,⟨Z1197,(R (R Z4998 u100 100) u117 117),Z1197,Z1197⟩,⟨Z2193,(R Z5381 u127 127),Z2193,Z2193⟩,⟨Z3320,(R Z5770 u117 117),Z3320,Z3320⟩⟩,⟨⟨Z464,Z4596,Z7179,Z464⟩,⟨(R (R u28 Z1417 28) u60 60),(R Z5094 u20 20),(R (R u28 Z1417 28) u60 60),(R (R u28 Z1417 28) u60 60)⟩,⟨Z2344,(R Z5460 u117 117),Z2344,Z2344⟩,⟨Z3615,Z5956,Z3615,Z3615⟩⟩,⟨⟨(R Z649 u79 79),Z4776,Z7542,(R Z649 u79 79)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z5171 u20 20) u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2632,(R Z5565 u127 127),Z2632,Z2632⟩,⟨Z3837,Z6416,Z3837,Z3837⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z4869,Z7771,(R (R Z941 u3 3) u20 20)⟩,⟨(R Z1975 u118 118),(R Z5286 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z5666 u100 100) u114 114),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4150 u20 20),Z6762,(R Z4150 u20 20),(R Z4150 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4218,Z6818,(R u1 Z17 1)⟩,⟨(R Z1018 u92 92),(R Z4898 u117 117),Z7810,(R Z1018 u92 92)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5319,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u57 Z2945 57),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,Z4452,Z6977,Z292⟩,⟨(R u57 Z1251 57),(R Z5038 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2232,(R (R Z5404 u114 114) u117 117),Z2232,Z2232⟩,⟨Z3417,(R Z5798 u117 117),Z3417,Z3417⟩⟩,⟨⟨Z491,(R Z4674 u114 114),Z7257,Z491⟩,⟨Z1566,(R Z5119 u20 20),Z1566,Z1566⟩,⟨(R (R Z2425 u15 15) u39 39),Z5483,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3707,Z6052,Z3707,Z3707⟩⟩,⟨⟨(R u80 Z799 80),(R Z4801 u100 100),Z7604,(R u80 Z799 80)⟩,⟨Z1828,(R Z5202 u114 114),Z1828,Z1828⟩,⟨Z2663,(R Z5604 u117 117),Z2663,Z2663⟩,⟨Z3986,Z6512,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4284,Z6859,(R u65 Z33 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z4932,Z7830,(R (R Z1075 u87 87) u117 117)⟩,⟨(R u121 Z2112 121),Z5347,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3030 57),Z5722,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4496 u100 100),Z7098,(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5063 u20 20),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2253,Z5426,Z2253,Z2253⟩,⟨Z3458,(R Z5823 u114 114),Z3458,Z3458⟩⟩,⟨⟨(R u28 Z549 28),(R Z4733 u20 20),Z7274,(R u28 Z549 28)⟩,⟨(R u1 Z1672 1),(R (R (R Z5137 u20 20) u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2484 80),(R (R Z5505 u117 117) u127 127),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3739,Z6192,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),Z4830,Z7623,(R u65 Z845 65)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5231 u117 117),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z5626 u114 114),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4038,Z6656,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4326,Z6880,(R u65 Z66 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4956,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2166,(R Z5367 u114 114),Z2166,Z2166⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R Z5749 u117 117) u127 127),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4562,Z7148,(R u65 Z428 65)⟩,⟨Z1387,(R Z5081 u20 20),Z1387,Z1387⟩,⟨Z2295,(R Z5446 u100 100),Z2295,Z2295⟩,⟨Z3582,(R Z5847 u117 117),Z3582,Z3582⟩⟩,⟨⟨Z587,(R Z4758 u20 20),Z7329,Z587⟩,⟨Z1729,(R (R Z5156 u20 20) u127 127),Z1729,Z1729⟩,⟨(R u54 Z2566 54),Z5537,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3789,Z6288,Z3789,Z3789⟩⟩,⟨⟨Z901,Z4852,Z7676,Z901⟩,⟨Z1951,Z5265,Z1951,Z1951⟩,⟨Z2826,(R Z5647 u117 117),Z2826,Z2826⟩,⟨(R Z4120 u127 127),Z6744,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨Z181,Z4386,Z6899,Z181⟩,⟨Z1221,Z5013,Z1221,Z1221⟩,⟨Z2200,Z5385,Z2200,Z2200⟩,⟨Z3341,(R Z5776 u114 114),Z3341,Z3341⟩⟩,⟨⟨Z472,(R Z4608 u117 117),Z7208,Z472⟩,⟨Z1461,(R (R Z5098 u20 20) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z5465,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3642,Z5976,Z3642,Z3642⟩⟩,⟨⟨Z657,Z4781,Z7549,Z657⟩,⟨Z1803,(R Z5175 u20 20),Z1803,Z1803⟩,⟨Z2637,(R Z5572 u114 114),Z2637,Z2637⟩,⟨Z3854,Z6436,Z3854,Z3854⟩⟩,⟨⟨(R Z964 u87 87),(R Z4875 u127 127),Z7778,(R Z964 u87 87)⟩,⟨(R u71 Z2012 71),Z5295,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2885,(R Z5672 u100 100),Z2885,Z2885⟩,⟨(R Z4160 u20 20),Z6794,(R Z4160 u20 20),(R Z4160 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4232 u114 114),Z6824,(R u65 Z21 65)⟩,⟨(R Z1022 u92 92),(R Z4906 u20 20),Z7815,(R Z1022 u92 92)⟩,⟨Z2070,(R Z5323 u117 117),Z2070,Z2070⟩,⟨(R u121 Z2955 121),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R Z4468 u127 127),Z7012,Z296⟩,⟨(R u121 Z1271 121),(R Z5044 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z5409,Z2237,Z2237⟩,⟨Z3425,(R (R Z5803 u114 114) u117 117),Z3425,Z3425⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4684 u114 114),Z7261,(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5123 u20 20) u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5488 u114 114),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3713,Z6080,Z3713,Z3713⟩⟩,⟨⟨(R u80 Z803 80),Z4805,Z7608,(R u80 Z803 80)⟩,⟨Z1832,(R Z5210 u100 100),Z1832,Z1832⟩,⟨Z2667,Z5610,Z2667,Z2667⟩,⟨(R Z4002 u100 100),Z6528,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4294,Z6864,(R u1 Z37 1)⟩,⟨Z1082,(R Z4940 u100 100),Z7843,Z1082⟩,⟨(R u121 Z2121 121),(R Z5352 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3034 57),(R Z5728 u117 117),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4512 u100 100) u127 127),Z7112,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1341,(R (R Z5067 u20 20) u114 114),Z1341,Z1341⟩,⟨Z2264,Z5432,Z2264,Z2264⟩,⟨Z3498,(R Z5828 u117 117),Z3498,Z3498⟩⟩,⟨⟨(R u28 Z556 28),(R Z4745 u114 114),Z7283,(R u28 Z556 28)⟩,⟨(R u65 Z1695 65),(R Z5141 u20 20),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2491,Z5512,Z2491,Z2491⟩,⟨Z3758,Z6220,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z853 65),Z4835,Z7630,(R u65 Z853 65)⟩,⟨Z1899,(R Z5241 u114 114),Z1899,Z1899⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z5631 u127 127),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4058,Z6718,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4342,Z6885,(R u65 Z70 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z4963,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2177,(R Z5372 u127 127),Z2177,Z2177⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z5757 u117 117),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z440,Z4570,Z7154,Z440⟩,⟨(R Z1391 u92 92),(R Z5085 u20 20),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5450 u100 100) u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3589,(R (R Z5856 u114 114) u127 127),Z3589,Z3589⟩⟩,⟨⟨Z609,(R (R Z4762 u20 20) u114 114),Z7363,Z609⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5160 u20 20),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u54 Z2579 54),(R Z5547 u117 117),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3805,Z6360,Z3805,Z3805⟩⟩,⟨⟨(R Z912 u114 114),Z4859,Z7708,(R Z912 u114 114)⟩,⟨Z1959,(R Z5271 u114 114),Z1959,Z1959⟩,⟨(R u23 Z2834 23),(R Z5654 u100 100),(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨(R Z4130 u20 20),Z6753,(R Z4130 u20 20),(R Z4130 u20 20)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4404,Z6906,(R Z191 u100 100)⟩,⟨Z1225,Z5018,Z1225,Z1225⟩,⟨Z2212,Z5390,Z2212,Z2212⟩,⟨Z3355,(R Z5782 u127 127),Z3355,Z3355⟩⟩,⟨⟨Z479,Z4624,Z7221,Z479⟩,⟨Z1484,(R (R Z5103 u20 20) u100 100),Z1484,Z1484⟩,⟨(R u126 Z2386 126),(R Z5469 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3649,Z5996,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z680 80),Z4788,Z7569,(R u80 Z680 80)⟩,⟨(R Z1815 u100 100),(R (R Z5180 u20 20) u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2643,(R Z5577 u117 117),Z2643,Z2643⟩,⟨Z3875,Z6452,Z3875,Z3875⟩⟩,⟨⟨(R Z969 u87 87),Z4880,Z7783,(R Z969 u87 87)⟩,⟨(R u71 Z2019 71),(R (R Z5302 u114 114) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,(R (R Z5676 u100 100) u117 117),Z2897,Z2897⟩,⟨(R Z4170 u20 20),Z6802,(R Z4170 u20 20),(R Z4170 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4256,Z6849,(R u65 Z25 65)⟩,⟨Z1032,(R Z4913 u20 20),Z7822,Z1032⟩,⟨(R Z2079 u100 100),Z5333,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2959 121),(R Z5713 u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4478 u100 100),Z7046,(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5050 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,(R Z5416 u127 127),Z2241,Z2241⟩,⟨Z3441,Z5808,Z3441,Z3441⟩⟩,⟨⟨Z529,Z4698,Z7265,Z529⟩,⟨Z1606,(R (R Z5128 u20 20) u100 100),Z1606,Z1606⟩,⟨Z2454,(R Z5494 u114 114),Z2454,Z2454⟩,⟨Z3719,Z6116,Z3719,Z3719⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z4809 u117 117),Z7614,(R u80 (R Z807 u79 79) 80)⟩,⟨Z1836,Z5214,Z1836,Z1836⟩,⟨(R Z2689 u20 20),Z5614,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4014,Z6584,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4302,Z6868,(R u1 Z41 1)⟩,⟨Z1103,Z4944,Z7850,Z1103⟩,⟨(R u121 Z2128 121),(R (R Z5357 u100 100) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),Z5735,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4524,Z7124,(R u1 Z392 1)⟩,⟨(R u28 Z1347 28),(R Z5073 u20 20),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u124 Z2274 124),Z5436,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3550,(R (R Z5834 u117 117) u127 127),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z573 80),(R Z4750 u127 127),Z7287,(R u80 Z573 80)⟩,⟨(R u65 Z1703 65),(R Z5145 u20 20),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u128 128),Z5516,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3763,Z6248,Z3763,Z3763⟩⟩,⟨⟨Z864,(R Z4840 u100 100),Z7654,Z864⟩,⟨(R Z1922 u117 117),(R Z5253 u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z5637 u127 127),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z4084,Z6725,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4352,Z6890,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z4985 u114 114),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R Z2186 u122 122),(R Z5376 u114 114),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5764 u117 117),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z456,(R Z4588 u127 127),Z7166,Z456⟩,⟨(R u28 Z1397 28),(R (R Z5090 u20 20) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2330,Z5456,Z2330,Z2330⟩,⟨Z3595,(R Z5863 u117 117),Z3595,Z3595⟩⟩,⟨⟨Z635,(R (R Z4767 u20 20) u127 127),Z7494,Z635⟩,⟨(R Z1763 u114 114),(R Z5165 u20 20),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2620,(R Z5553 u114 114),Z2620,Z2620⟩,⟨Z3823,Z6380,Z3823,Z3823⟩⟩,⟨⟨(R Z916 u114 114),(R Z4864 u117 117),Z7723,(R Z916 u114 114)⟩,⟨Z1968,(R Z5276 u127 127),Z1968,Z1968⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z5659 u100 100) u117 117),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4138 u20 20),Z6758,(R Z4138 u20 20),(R Z4138 u20 20)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4424 u100 100),Z6912,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1230 u87 87),Z5024,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2217,Z5394,Z2217,Z2217⟩,⟨Z3373,Z5789,Z3373,Z3373⟩⟩,⟨⟨Z483,(R Z4648 u127 127),Z7226,Z483⟩,⟨(R Z1497 u94 94),(R (R Z5109 u20 20) u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2393 126),Z5474,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3661,Z6012,Z3661,Z3661⟩⟩,⟨⟨(R u80 Z691 80),Z4792,Z7582,(R u80 Z691 80)⟩,⟨Z1820,(R (R Z5187 u20 20) u117 117),Z1820,Z1820⟩,⟨Z2647,(R (R Z5583 u117 117) u127 127),Z2647,Z2647⟩,⟨Z3883,Z6472,Z3883,Z3883⟩⟩,⟨⟨Z1002,(R Z4885 u117 117),Z7795,Z1002⟩,⟨Z2024,(R (R Z5309 u117 117) u127 127),Z2024,Z2024⟩,⟨Z2923,(R (R Z5686 u100 100) u127 127),Z2923,Z2923⟩,⟨(R Z4178 u20 20),Z6810,(R Z4178 u20 20),(R Z4178 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4208 u100 100),Z6815,(R u1 Z7 1)⟩,⟨Z1012,(R Z4891 u114 114),Z7802,Z1012⟩,⟨Z2047,Z5316,Z2047,Z2047⟩,⟨(R (R Z2930 u118 118) u128 128),(R (R Z5693 u100 100) u114 114),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R Z4446 u114 114),Z6973,(R (R Z269 u5 5) u8 8)⟩,⟨(R u57 Z1239 57),(R Z5032 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z5400,Z2224,Z2224⟩,⟨Z3412,(R Z5795 u127 127),Z3412,Z3412⟩⟩,⟨⟨Z488,Z4662,Z7235,Z488⟩,⟨(R u23 Z1555 23),(R Z5116 u20 20),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2404,(R Z5480 u127 127),Z2404,Z2404⟩,⟨Z3690,Z6036,Z3690,Z3690⟩⟩,⟨⟨(R u80 Z796 80),(R Z4798 u127 127),Z7601,(R u80 Z796 80)⟩,⟨Z1825,Z5199,Z1825,Z1825⟩,⟨Z2660,(R (R Z5597 u100 100) u127 127),Z2660,Z2660⟩,⟨(R Z3978 u20 20),Z6492,(R Z3978 u20 20),(R Z3978 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4276,Z6856,(R u65 Z30 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4920 u20 20) u127 127),Z7827,(R (R Z1072 u87 87) u117 117)⟩,⟨(R u57 Z2089 57),Z5343,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z5719 u114 114),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4490 u100 100) u114 114),Z7051,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u28 Z1302 28),(R Z5058 u20 20),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2247,Z5423,Z2247,Z2247⟩,⟨Z3452,Z5818,Z3452,Z3452⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4720 u117 117) u127 127),Z7270,(R Z545 u79 79)⟩,⟨Z1659,(R (R Z5133 u20 20) u100 100),Z1659,Z1659⟩,⟨(R (R Z2479 u16 16) u64 64),Z5500,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3733,Z6180,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),(R Z4822 u117 117),Z7620,(R u1 Z817 1)⟩,⟨Z1871,Z5219,Z1871,Z1871⟩,⟨Z2699,(R Z5621 u117 117),Z2699,Z2699⟩,⟨(R Z4028 u114 114),Z6632,(R Z4028 u114 114),(R Z4028 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,Z6877,(R u65 Z63 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4951 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5363,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R Z5743 u117 117),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4552 u127 127),Z7145,(R u65 Z421 65)⟩,⟨Z1381,(R Z5078 u20 20),Z1381,Z1381⟩,⟨(R u124 Z2284 124),(R Z5442 u127 127),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3569,(R (R Z5842 u114 114) u127 127),Z3569,Z3569⟩⟩,⟨⟨Z581,(R Z4755 u20 20),Z7320,Z581⟩,⟨Z1723,(R Z5152 u20 20),Z1723,Z1723⟩,⟨(R u121 Z2547 121),(R (R Z5526 u100 100) u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3784,Z6276,Z3784,Z3784⟩⟩,⟨⟨Z891,(R Z4846 u100 100),Z7672,Z891⟩,⟨Z1928,(R Z5262 u114 114),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5643 u117 117),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4102,Z6740,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4368 u127 127),Z6896,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5006 u114 114),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2194,Z5382,Z2194,Z2194⟩,⟨Z3321,Z5771,Z3321,Z3321⟩⟩,⟨⟨Z465,(R Z4598 u114 114),Z7185,Z465⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u60 60),(R Z5095 u20 20),(R (R u28 (R Z1419 u20 20) 28) u60 60),(R (R u28 (R Z1419 u20 20) 28) u60 60)⟩,⟨Z2345,Z5461,Z2345,Z2345⟩,⟨Z3620,Z5960,Z3620,Z3620⟩⟩,⟨⟨Z650,Z4777,Z7545,Z650⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5172 u20 20) u114 114),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2633,(R Z5566 u114 114),Z2633,Z2633⟩,⟨Z3839,Z6424,Z3839,Z3839⟩⟩,⟨⟨Z945,(R Z4870 u114 114),Z7772,Z945⟩,⟨(R Z1976 u118 118),(R Z5288 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2878,(R (R Z5668 u100 100) u117 117),Z2878,Z2878⟩,⟨(R Z4152 u20 20),Z6763,(R Z4152 u20 20),(R Z4152 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4220,Z6820,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1019,(R (R Z4900 u117 117) u127 127),Z7812,Z1019⟩,⟨Z2058,Z5320,Z2058,Z2058⟩,⟨(R u57 Z2947 57),(R (R Z5698 u100 100) u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,Z4458,Z6988,Z293⟩,⟨(R u121 Z1265 121),Z5039,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,(R Z5405 u114 114),Z2233,Z2233⟩,⟨Z3418,Z5799,Z3418,Z3418⟩⟩,⟨⟨Z492,(R Z4676 u114 114),Z7258,Z492⟩,⟨(R u23 Z1568 23),(R Z5120 u20 20),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2429,(R Z5484 u117 117),Z2429,Z2429⟩,⟨Z3708,Z6056,Z3708,Z3708⟩⟩,⟨⟨(R u80 Z800 80),Z4802,Z7605,(R u80 Z800 80)⟩,⟨Z1829,Z5203,Z1829,Z1829⟩,⟨Z2664,Z5605,Z2664,Z2664⟩,⟨Z3988,Z6516,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4286,Z6860,(R u65 Z34 65)⟩,⟨Z1076,(R Z4933 u117 117),Z7831,Z1076⟩,⟨(R u121 Z2115 121),(R Z5348 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),(R Z5724 u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4500 u100 100) u117 117),Z7100,(R u71 Z366 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5064 u20 20),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2255,(R Z5427 u117 117),Z2255,Z2255⟩,⟨Z3489,(R (R Z5824 u114 114) u117 117),Z3489,Z3489⟩⟩,⟨⟨Z550,(R Z4739 u100 100),Z7275,Z550⟩,⟨(R u65 Z1689 65),(R Z5138 u20 20),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,(R Z5507 u127 127),Z2485,Z2485⟩,⟨Z3741,Z6200,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z847 65),Z4831,Z7624,(R u65 Z847 65)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5235 u100 100),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u54 Z2729 54),Z5627,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R Z4046 u127 127),Z6680,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4330,Z6881,(R u65 Z67 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z4957,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2171,Z5368,Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z5751 u127 127),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4564,Z7149,(R u65 Z430 65)⟩,⟨(R Z1388 u92 92),(R (R Z5082 u20 20) u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2310,(R Z5447 u100 100),Z2310,Z2310⟩,⟨Z3583,(R Z5851 u127 127),Z3583,Z3583⟩⟩,⟨⟨(R u80 Z590 80),(R Z4759 u20 20),Z7334,(R u80 Z590 80)⟩,⟨Z1735,(R Z5157 u20 20),Z1735,Z1735⟩,⟨(R u54 Z2567 54),(R Z5538 u117 117),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3795,Z6292,Z3795,Z3795⟩⟩,⟨⟨Z904,(R Z4853 u114 114),Z7677,Z904⟩,⟨Z1952,(R Z5267 u127 127),Z1952,Z1952⟩,⟨Z2827,(R (R Z5649 u117 117) u127 127),Z2827,Z2827⟩,⟨(R Z4124 u20 20),Z6745,(R Z4124 u20 20),(R Z4124 u20 20)⟩⟩⟩,⟨⟨⟨Z188,Z4392,Z6900,Z188⟩,⟨Z1222,(R Z5015 u114 114),Z1222,Z1222⟩,⟨Z2202,(R Z5386 u117 117),Z2202,Z2202⟩,⟨Z3351,(R (R Z5778 u114 114) u127 127),Z3351,Z3351⟩⟩,⟨⟨Z473,Z4610,Z7218,Z473⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5099 u20 20),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z5466,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3644,Z5980,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4784,Z7557,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1805,(R (R Z5177 u20 20) u127 127),Z1805,Z1805⟩,⟨Z2638,(R (R Z5573 u114 114) u117 117),Z2638,Z2638⟩,⟨Z3861,Z6440,Z3861,Z3861⟩⟩,⟨⟨(R Z966 u87 87),Z4876,Z7779,(R Z966 u87 87)⟩,⟨(R u71 Z2013 71),(R Z5298 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,(R Z5673 u100 100),Z2888,Z2888⟩,⟨(R Z4162 u20 20),Z6795,(R Z4162 u20 20),(R Z4162 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4236,Z6832,(R u65 Z22 65)⟩,⟨Z1023,(R Z4908 u20 20),Z7816,Z1023⟩,⟨Z2072,Z5324,Z2072,Z2072⟩,⟨(R u121 Z2956 121),(R (R Z5706 u100 100) u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R Z4470 u100 100),Z7037,Z298⟩,⟨(R u121 Z1274 121),(R (R Z5046 u114 114) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2238,(R Z5411 u127 127),Z2238,Z2238⟩,⟨Z3427,(R Z5804 u114 114),Z3427,Z3427⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z4690 u114 114) u127 127),Z7262,(R (R Z515 u3 3) u15 15)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5124 u20 20),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5489,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3715,Z6092,Z3715,Z3715⟩⟩,⟨⟨(R u80 Z804 80),Z4806,Z7609,(R u80 Z804 80)⟩,⟨Z1833,Z5211,Z1833,Z1833⟩,⟨Z2669,(R Z5611 u114 114),Z2669,Z2669⟩,⟨Z4006,Z6532,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4296,Z6865,(R u1 Z38 1)⟩,⟨(R u54 Z1086 54),Z4941,Z7844,(R u54 Z1086 54)⟩,⟨(R u121 Z2123 121),(R Z5353 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z5731 u127 127),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u71 Z370 71),Z4514,Z7120,(R u71 Z370 71)⟩,⟨(R u28 Z1342 28),(R Z5068 u20 20),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R Z2267 u60 60),Z5433,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3505,Z5829,Z3505,Z3505⟩⟩,⟨⟨(R u28 Z560 28),Z4746,Z7284,(R u28 Z560 28)⟩,⟨(R u65 Z1698 65),(R (R Z5142 u20 20) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u80 Z2493 80),Z5513,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3759,Z6224,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z854 65),(R Z4837 u127 127),Z7631,(R u65 Z854 65)⟩,⟨Z1919,(R Z5243 u117 117),Z1919,Z1919⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5632 u114 114),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4060,Z6719,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4346 u114 114),Z6887,(R u65 Z71 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z4965 u127 127),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2180,Z5373,Z2180,Z2180⟩,⟨Z3231,Z5758,Z3231,Z3231⟩⟩,⟨⟨Z450,(R Z4576 u117 117),Z7156,Z450⟩,⟨(R Z1392 u92 92),(R (R Z5087 u20 20) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5453 u100 100) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3591,(R (R Z5857 u114 114) u117 117),Z3591,Z3591⟩⟩,⟨⟨Z618,(R Z4763 u20 20),Z7366,Z618⟩,⟨(R Z1760 u100 100),(R (R Z5161 u20 20) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2584 u58 58),(R Z5550 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3806,Z6368,Z3806,Z3806⟩⟩,⟨⟨(R Z913 u114 114),Z4860,Z7713,(R Z913 u114 114)⟩,⟨Z1961,Z5272,Z1961,Z1961⟩,⟨Z2836,(R Z5655 u100 100),Z2836,Z2836⟩,⟨(R Z4132 u20 20),Z6755,(R Z4132 u20 20),(R Z4132 u20 20)⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4408 u117 117),Z6908,(R Z192 u100 100)⟩,⟨Z1226,(R Z5020 u127 127),Z1226,Z1226⟩,⟨Z2213,(R Z5391 u114 114),Z2213,Z2213⟩,⟨Z3357,(R Z5783 u117 117),Z3357,Z3357⟩⟩,⟨⟨Z480,(R Z4628 u114 114),Z7223,Z480⟩,⟨Z1487,(R Z5105 u20 20),Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z5470,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3651,Z6000,Z3651,Z3651⟩⟩,⟨⟨Z683,Z4789,Z7571,Z683⟩,⟨(R Z1816 u100 100),(R (R (R Z5182 u20 20) u114 114) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2644,Z5578,Z2644,Z2644⟩,⟨Z3880,Z6460,Z3880,Z3880⟩⟩,⟨⟨Z997,(R Z4882 u127 127),Z7787,Z997⟩,⟨(R u71 Z2021 71),(R Z5303 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2910,(R Z5677 u100 100),Z2910,Z2910⟩,⟨(R Z4172 u20 20),Z6803,(R Z4172 u20 20),(R Z4172 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4260,Z6850,(R u65 Z26 65)⟩,⟨(R u23 Z1034 23),(R Z4914 u20 20),Z7823,(R u23 Z1034 23)⟩,⟨(R Z2081 u100 100),(R Z5336 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2960 121),Z5714,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4480 u100 100),Z7047,(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R Z5051 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z5419 u100 100),Z2242,Z2242⟩,⟨Z3443,(R Z5811 u117 117),Z3443,Z3443⟩⟩,⟨⟨(R Z540 u79 79),Z4700,Z7266,(R Z540 u79 79)⟩,⟨(R u28 Z1611 28),(R (R Z5129 u20 20) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2459,(R (R Z5495 u114 114) u117 117),Z2459,Z2459⟩,⟨Z3721,Z6124,Z3721,Z3721⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z4810,Z7615,(R u80 (R Z808 u79 79) 80)⟩,⟨Z1837,Z5215,Z1837,Z1837⟩,⟨(R (R Z2690 u20 20) u60 60),(R Z5616 u127 127),(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩,⟨Z4016,Z6588,Z4016,Z4016⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4304,Z6869,(R u1 Z42 1)⟩,⟨Z1105,(R Z4946 u114 114),Z7852,Z1105⟩,⟨Z2136,(R Z5358 u100 100),Z2136,Z2136⟩,⟨(R u121 Z3059 121),(R Z5738 u114 114),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4528,Z7125,(R u1 Z398 1)⟩,⟨(R u28 Z1349 28),(R Z5074 u20 20),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2275,(R Z5437 u114 114),Z2275,Z2275⟩,⟨Z3563,(R Z5836 u127 127),Z3563,Z3563⟩⟩,⟨⟨Z574,(R Z4751 u20 20),Z7289,Z574⟩,⟨(R u65 Z1704 65),(R Z5148 u20 20),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z5517 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3775,Z6252,Z3775,Z3775⟩⟩,⟨⟨Z882,(R Z4842 u100 100),Z7656,Z882⟩,⟨(R Z1923 u117 117),(R (R Z5254 u100 100) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z5638 u114 114),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4086,Z6726,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4356 u117 117),Z6892,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z4992 u100 100),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R Z2187 u122 122),Z5377,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3317,Z5765,Z3317,Z3317⟩⟩,⟨⟨Z459,Z4590,Z7167,Z459⟩,⟨(R u28 Z1400 28),(R Z5091 u20 20),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2332,Z5457,Z2332,Z2332⟩,⟨Z3596,(R (R Z5865 u117 117) u127 127),Z3596,Z3596⟩⟩,⟨⟨Z644,Z4768,Z7495,Z644⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5166 u20 20) u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2623,(R Z5558 u127 127),Z2623,Z2623⟩,⟨Z3830,Z6392,Z3830,Z3830⟩⟩,⟨⟨Z917,Z4865,Z7724,Z917⟩,⟨(R Z1971 u118 118),Z5277,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z5660 u100 100),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4140 u20 20),Z6759,(R Z4140 u20 20),(R Z4140 u20 20)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4434,Z6927,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1231 u87 87),(R Z5025 u117 117),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2219,(R Z5396 u127 127),Z2219,Z2219⟩,⟨Z3375,(R Z5790 u114 114),Z3375,Z3375⟩⟩,⟨⟨Z484,(R Z4650 u114 114),Z7227,Z484⟩,⟨(R Z1498 u94 94),(R Z5110 u20 20),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2394 126),(R Z5475 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3663,Z6016,Z3663,Z3663⟩⟩,⟨⟨(R u80 Z693 80),(R Z4793 u114 114),Z7584,(R u80 Z693 80)⟩,⟨Z1821,(R (R (R Z5189 u20 20) u117 117) u127 127),Z1821,Z1821⟩,⟨Z2649,(R Z5588 u100 100),Z2649,Z2649⟩,⟨Z3884,Z6476,Z3884,Z3884⟩⟩,⟨⟨Z1003,Z4886,Z7798,Z1003⟩,⟨Z2030,(R Z5311 u127 127),Z2030,Z2030⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z5687 u100 100) u114 114),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨(R (R Z4186 u20 20) u127 127),Z6811,(R (R Z4186 u20 20) u127 127),(R (R Z4186 u20 20) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4212,Z6816,(R u1 Z15 1)⟩,⟨Z1015,(R (R Z4893 u114 114) u127 127),Z7808,Z1015⟩,⟨(R (R Z2052 u8 8) u39 39),Z5317,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u57 Z2940 57),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z4448 u114 114),Z6974,(R (R Z270 u5 5) u8 8)⟩,⟨(R u57 Z1242 57),(R Z5036 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R Z5402 u127 127),Z2226,Z2226⟩,⟨Z3413,(R Z5796 u114 114),Z3413,Z3413⟩⟩,⟨⟨Z489,(R Z4670 u127 127),Z7241,Z489⟩,⟨Z1557,(R Z5117 u20 20),Z1557,Z1557⟩,⟨Z2407,Z5481,Z2407,Z2407⟩,⟨Z3691,Z6040,Z3691,Z3691⟩⟩,⟨⟨(R u80 Z797 80),Z4799,Z7602,(R u80 Z797 80)⟩,⟨Z1826,Z5200,Z1826,Z1826⟩,⟨Z2661,Z5600,Z2661,Z2661⟩,⟨(R Z3980 u20 20),Z6500,(R Z3980 u20 20),(R Z3980 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4278,Z6857,(R u65 Z31 65)⟩,⟨(R (R Z1073 u87 87) u117 117),Z4928,Z7828,(R (R Z1073 u87 87) u117 117)⟩,⟨(R u57 Z2093 57),Z5345,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,Z5720,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4492 u100 100) u114 114),Z7065,(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5061 u20 20) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2249,Z5424,Z2249,Z2249⟩,⟨Z3454,(R Z5819 u117 117),Z3454,Z3454⟩⟩,⟨⟨Z546,(R Z4726 u127 127),Z7271,Z546⟩,⟨(R u1 Z1663 1),(R (R (R Z5134 u20 20) u100 100) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5502 u127 127),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3735,Z6184,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z840 65),(R Z4825 u127 127),Z7621,(R u65 Z840 65)⟩,⟨Z1879,(R Z5221 u127 127),Z1879,Z1879⟩,⟨(R u124 Z2701 124),(R Z5624 u127 127),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z4030,Z6636,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4320,Z6878,(R u65 Z64 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4953,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5364,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z5744,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4554,Z7146,(R u65 Z422 65)⟩,⟨Z1384,(R Z5079 u20 20),Z1384,Z1384⟩,⟨(R u124 Z2287 124),(R Z5443 u100 100),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3570,Z5844,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z4756 u20 20) u100 100),Z7323,(R u80 Z583 80)⟩,⟨Z1724,(R (R Z5153 u20 20) u117 117),Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R (R Z5531 u100 100) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3786,Z6280,Z3786,Z3786⟩⟩,⟨⟨Z892,(R (R Z4848 u100 100) u127 127),Z7673,Z892⟩,⟨Z1931,Z5263,Z1931,Z1931⟩,⟨(R u54 Z2795 54),Z5644,(R u54 Z2795 54),(R u54 Z2795 54)⟩,⟨(R Z4108 u117 117),Z6741,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z4372,Z6897,(R (R Z165 u3 3) u20 20)⟩,⟨Z1219,Z5007,Z1219,Z1219⟩,⟨Z2196,Z5383,Z2196,Z2196⟩,⟨Z3324,(R Z5774 u114 114),Z3324,Z3324⟩⟩,⟨⟨Z469,(R Z4600 u114 114),Z7203,Z469⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u60 60),(R (R Z5096 u20 20) u114 114),(R (R u28 (R Z1420 u20 20) 28) u60 60),(R (R u28 (R Z1420 u20 20) 28) u60 60)⟩,⟨Z2346,(R Z5463 u127 127),Z2346,Z2346⟩,⟨Z3632,Z5964,Z3632,Z3632⟩⟩,⟨⟨(R Z651 u79 79),(R Z4778 u114 114),Z7547,(R Z651 u79 79)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5173 u20 20),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2634,Z5567,Z2634,Z2634⟩,⟨Z3840,Z6428,Z3840,Z3840⟩⟩,⟨⟨Z952,Z4871,Z7774,Z952⟩,⟨(R u71 Z2007 71),(R Z5292 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u54 Z2882 54),(R Z5669 u100 100),(R u54 Z2882 54),(R u54 Z2882 54)⟩,⟨(R Z4154 u20 20),Z6766,(R Z4154 u20 20),(R Z4154 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4224,Z6821,(R u65 Z19 65)⟩,⟨(R Z1020 u92 92),(R Z4902 u127 127),Z7813,(R Z1020 u92 92)⟩,⟨Z2059,(R Z5321 u114 114),Z2059,Z2059⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5699 u100 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z294,Z4460,Z7009,Z294⟩,⟨(R u121 Z1268 121),(R Z5042 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R (R Z5407 u114 114) u127 127),Z2235,Z2235⟩,⟨Z3422,(R Z5801 u127 127),Z3422,Z3422⟩⟩,⟨⟨Z493,(R (R Z4680 u114 114) u117 117),Z7259,Z493⟩,⟨Z1580,(R (R Z5121 u20 20) u114 114),Z1580,Z1580⟩,⟨Z2438,Z5485,Z2438,Z2438⟩,⟨Z3710,Z6060,Z3710,Z3710⟩⟩,⟨⟨(R u80 Z801 80),Z4803,Z7606,(R u80 Z801 80)⟩,⟨Z1830,(R Z5204 u117 117),Z1830,Z1830⟩,⟨Z2665,Z5608,Z2665,Z2665⟩,⟨Z3990,Z6520,Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z35,(R Z4290 u114 114),Z6861,Z35⟩,⟨Z1077,Z4937,Z7837,Z1077⟩,⟨(R u121 Z2117 121),Z5349,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z5725,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4502 u100 100),Z7101,(R u71 Z367 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5065 u20 20),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2257,Z5428,Z2257,Z2257⟩,⟨Z3491,(R Z5825 u114 114),Z3491,Z3491⟩⟩,⟨⟨(R u28 Z554 28),Z4742,Z7276,(R u28 Z554 28)⟩,⟨(R u65 Z1692 65),(R Z5139 u20 20),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2487 80),(R Z5509 u100 100),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3750,Z6212,Z3750,Z3750⟩⟩,⟨⟨(R u65 Z849 65),(R Z4832 u114 114),Z7625,(R u65 Z849 65)⟩,⟨(R (R Z1897 u5 5) u39 39),Z5236,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2735,(R Z5628 u117 117),Z2735,Z2735⟩,⟨(R Z4048 u127 127),Z6713,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4334,Z6882,(R u65 Z68 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z4960 u114 114),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2173,(R Z5369 u117 117),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z5755 u114 114),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4566 u114 114),Z7151,(R u65 Z431 65)⟩,⟨(R Z1389 u92 92),(R Z5083 u20 20),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5448 u100 100) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3585,(R (R Z5853 u114 114) u117 117),Z3585,Z3585⟩⟩,⟨⟨(R Z596 u92 92),(R Z4760 u20 20),Z7337,(R Z596 u92 92)⟩,⟨Z1743,(R Z5158 u20 20),Z1743,Z1743⟩,⟨(R u54 Z2572 54),(R Z5541 u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3799,Z6352,Z3799,Z3799⟩⟩,⟨⟨Z907,Z4854,Z7701,Z907⟩,⟨Z1954,Z5268,Z1954,Z1954⟩,⟨Z2830,(R Z5651 u127 127),Z2830,Z2830⟩,⟨(R Z4126 u20 20),Z6746,(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4394,Z6903,(R Z189 u100 100)⟩,⟨Z1223,Z5016,Z1223,Z1223⟩,⟨Z2207,Z5387,Z2207,Z2207⟩,⟨Z3352,(R Z5779 u117 117),Z3352,Z3352⟩⟩,⟨⟨Z476,(R Z4618 u127 127),Z7219,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5101 u20 20) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z5467 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3645,Z5984,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4786,Z7558,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1813 u100 100),(R (R Z5178 u20 20) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2640,(R Z5574 u114 114),Z2640,Z2640⟩,⟨Z3866,Z6444,Z3866,Z3866⟩⟩,⟨⟨Z967,(R Z4877 u114 114),Z7780,Z967⟩,⟨(R u71 Z2016 71),(R (R Z5299 u114 114) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u54 Z2890 54),(R (R Z5674 u100 100) u114 114),(R u54 Z2890 54),(R u54 Z2890 54)⟩,⟨(R (R Z4166 u20 20) u114 114),Z6799,(R (R Z4166 u20 20) u114 114),(R (R Z4166 u20 20) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4240 u117 117),Z6835,(R u65 Z23 65)⟩,⟨(R u23 Z1025 23),(R Z4911 u20 20),Z7817,(R u23 Z1025 23)⟩,⟨(R Z2077 u100 100),(R Z5326 u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2957 121),(R Z5711 u114 114),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4472 u100 100),Z7044,(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5047 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,(R Z5412 u117 117),Z2239,Z2239⟩,⟨Z3428,(R (R Z5806 u114 114) u127 127),Z3428,Z3428⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z4692 u114 114) u127 127),Z7263,(R (R Z518 u3 3) u15 15)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5126 u20 20) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5491,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3716,Z6104,Z3716,Z3716⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z4807 u114 114),Z7612,(R u80 (R Z805 u79 79) 80)⟩,⟨Z1834,Z5212,Z1834,Z1834⟩,⟨Z2672,Z5612,Z2672,Z2672⟩,⟨Z4010,Z6576,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4298 u117 117),Z6866,(R u1 Z39 1)⟩,⟨Z1088,Z4942,Z7845,Z1088⟩,⟨(R u121 Z2125 121),(R Z5354 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z3047 121) 124),(R Z5732 u114 114),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z387,Z4518,Z7121,Z387⟩,⟨(R u28 Z1343 28),(R (R Z5069 u20 20) u117 117),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2269,Z5434,Z2269,Z2269⟩,⟨Z3517,(R Z5831 u127 127),Z3517,Z3517⟩⟩,⟨⟨(R u28 Z562 28),(R Z4747 u117 117),Z7285,(R u28 Z562 28)⟩,⟨(R u65 Z1700 65),(R Z5143 u20 20),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u80 Z2495 80),Z5514,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3760,Z6240,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z856 65),(R Z4838 u100 100),Z7637,(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z5244,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z5633,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4074 u100 100),Z6720,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4348 u114 114),Z6888,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z4973 u114 114),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R Z2183 u122 122),Z5374,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5760 u127 127),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z452,Z4578,Z7158,Z452⟩,⟨Z1393,(R Z5088 u20 20),Z1393,Z1393⟩,⟨(R Z2321 u61 61),Z5454,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3593,(R (R (R Z5859 u114 114) u117 117) u127 127),Z3593,Z3593⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z4764 u20 20) u117 117),Z7369,(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5162 u20 20),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2613,Z5551,Z2613,Z2613⟩,⟨Z3808,Z6372,Z3808,Z3808⟩⟩,⟨⟨(R Z914 u114 114),(R Z4862 u114 114),Z7714,(R Z914 u114 114)⟩,⟨Z1963,(R Z5273 u117 117),Z1963,Z1963⟩,⟨(R u23 Z2838 23),(R (R Z5657 u100 100) u114 114),(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨(R Z4134 u20 20),Z6756,(R Z4134 u20 20),(R Z4134 u20 20)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4420 u127 127),Z6909,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1228,Z5021,Z1228,Z1228⟩,⟨Z2214,Z5392,Z2214,Z2214⟩,⟨Z3359,(R (R Z5785 u117 117) u127 127),Z3359,Z3359⟩⟩,⟨⟨Z481,(R Z4636 u117 117),Z7224,Z481⟩,⟨(R Z1495 u94 94),(R Z5106 u20 20),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2390 126),(R Z5472 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3653,Z6004,Z3653,Z3653⟩⟩,⟨⟨Z685,Z4790,Z7572,Z685⟩,⟨Z1817,(R (R Z5183 u20 20) u117 117),Z1817,Z1817⟩,⟨Z2645,(R Z5580 u127 127),Z2645,Z2645⟩,⟨Z3881,Z6464,Z3881,Z3881⟩⟩,⟨⟨Z999,(R Z4883 u114 114),Z7791,Z999⟩,⟨(R u71 Z2022 71),Z5304,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2911,(R (R Z5679 u100 100) u127 127),Z2911,Z2911⟩,⟨(R (R Z4174 u20 20) u117 117),Z6806,(R (R Z4174 u20 20) u117 117),(R (R Z4174 u20 20) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4266 u100 100),Z6851,(R u65 Z27 65)⟩,⟨(R u23 Z1038 23),(R (R Z4915 u20 20) u114 114),Z7824,(R u23 Z1038 23)⟩,⟨(R Z2082 u100 100),(R Z5339 u127 127),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2961 121),(R Z5716 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4482 u100 100),Z7048,(R u71 Z329 71)⟩,⟨Z1288,(R (R Z5053 u117 117) u127 127),Z1288,Z1288⟩,⟨Z2243,Z5420,Z2243,Z2243⟩,⟨Z3445,(R (R Z5813 u117 117) u127 127),Z3445,Z3445⟩⟩,⟨⟨(R Z541 u79 79),(R Z4706 u127 127),Z7267,(R Z541 u79 79)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5130 u20 20) u100 100),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5496 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3722,Z6128,Z3722,Z3722⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z4812 u127 127),Z7616,(R u80 (R Z809 u79 79) 80)⟩,⟨Z1838,(R Z5216 u114 114),Z1838,Z1838⟩,⟨(R (R Z2691 u20 20) u60 60),Z5617,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,⟨Z4018,Z6592,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4310 u127 127),Z6874,(R u1 Z43 1)⟩,⟨Z1108,Z4947,Z1108,Z1108⟩,⟨Z2145,(R (R Z5359 u100 100) u117 117),Z2145,Z2145⟩,⟨(R u121 Z3060 121),(R (R Z5739 u114 114) u117 117),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z410,(R Z4530 u114 114),Z7127,Z410⟩,⟨(R u28 Z1350 28),(R Z5075 u20 20),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u124 Z2278 124),Z5438,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3564,(R Z5838 u114 114),Z3564,Z3564⟩⟩,⟨⟨Z576,(R Z4752 u20 20),Z7290,Z576⟩,⟨Z1706,(R Z5149 u20 20),Z1706,Z1706⟩,⟨(R u57 Z2518 57),(R Z5521 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,Z6260,Z3776,Z3776⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4843 u100 100) u114 114),Z7659,(R Z885 u20 20)⟩,⟨Z1924,(R Z5255 u100 100),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z5639 u114 114) u117 117),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z4088,Z6731,Z4088,Z4088⟩⟩⟩,⟨⟨⟨Z141,Z4358,Z6893,Z141⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R Z4996 u100 100) u114 114),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R Z2188 u122 122),(R Z5378 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3318,(R Z5767 u127 127),Z3318,Z3318⟩⟩,⟨⟨Z460,Z4592,Z7171,Z460⟩,⟨(R u28 Z1406 28),(R Z5092 u20 20),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2334,(R Z5458 u114 114),Z2334,Z2334⟩,⟨Z3613,(R Z5867 u127 127),Z3613,Z3613⟩⟩,⟨⟨(R Z646 u79 79),Z4771,Z7506,(R Z646 u79 79)⟩,⟨Z1765,(R Z5167 u20 20),Z1765,Z1765⟩,⟨Z2626,(R Z5560 u114 114),Z2626,Z2626⟩,⟨Z3833,Z6404,Z3833,Z3833⟩⟩,⟨⟨Z932,(R Z4867 u127 127),Z7727,Z932⟩,⟨(R Z1973 u118 118),(R Z5279 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z5662 u100 100) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4142 u20 20) u100 100),Z6760,(R (R Z4142 u20 20) u100 100),(R (R Z4142 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨Z247,Z4436,Z6963,Z247⟩,⟨(R Z1232 u87 87),Z5026,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2220,(R Z5397 u114 114),Z2220,Z2220⟩,⟨Z3376,Z5791,Z3376,Z3376⟩⟩,⟨⟨Z485,(R Z4652 u114 114),Z7229,Z485⟩,⟨Z1499,(R (R Z5111 u20 20) u117 117),Z1499,Z1499⟩,⟨Z2396,Z5476,Z2396,Z2396⟩,⟨Z3665,Z6020,Z3665,Z3665⟩⟩,⟨⟨Z696,Z4794,Z7597,Z696⟩,⟨Z1822,(R (R Z5191 u20 20) u127 127),Z1822,Z1822⟩,⟨Z2652,(R (R Z5592 u100 100) u114 114),Z2652,Z2652⟩,⟨Z3885,Z6480,Z3885,Z3885⟩⟩,⟨⟨Z1006,(R Z4888 u127 127),Z7799,Z1006⟩,⟨Z2041,Z5313,Z2041,Z2041⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z5689 u100 100) u117 117),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨(R (R Z4188 u20 20) u127 127),Z6812,(R (R Z4188 u20 20) u127 127),(R (R Z4188 u20 20) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33937 ok33937)
