import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s24343 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6198808653873847435288) (lf 90117) (lf 90117)) (node (lf 2214830105) (lf 126459138850916) (lf 2214830105) (lf 2214830105)) (node (lf 114362968211596) (lf 8191210140623480274976) (lf 114362968211596) (lf 114362968211596)) (lf 210014640652350)) (node (node (lf 1155211) (lf 119857237147676) (lf 1155211) (lf 1155211)) (node (lf 2751782921) (lf 1026940569324912730) (lf 2751782921) (lf 2751782921)) (node (lf 53332287332377) (lf 8781541999571487998020) (lf 53332287332377) (lf 53332287332377)) (lf 3359035)) (node (node (lf 1543675923) (lf 8486457131592242069548) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 6493920523659648335884) (lf 16040583343) (lf 16040583343)) (lf 7181475939) (lf 3244399)) (node (node (lf 88520954929301) (lf 8043699250522946633782) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015844192430) (lf 8781541973183208931348) (lf 105015844192430) (lf 105015844192430)) (lf 1630363545429098570) (lf 1026915282369413164))) (node (node (node (lf 1204359) (lf 8633850929201975492632) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 112157702930508) (lf 1368227) (lf 1368227)) (node (lf 13893198023) (lf 7969786164642314584102) (lf 13893198023) (lf 13893198023)) (lf 3195149)) (node (node (lf 7527046280383705464964) (lf 85769423945756) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 128104984289417) (lf 999910175803162698) (lf 128104984289417) (lf 128104984289417)) (lf 122610245066907) (lf 3260743)) (node (node (lf 99516071190675) (lf 1035922479812231212) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318323159184) (lf 8781325796003048243212) (lf 97318323159184) (lf 97318323159184)) (lf 15638241477) (lf 3375485)) (node (node (lf 50031738740763) (lf 8486484158687564480566) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953868503918561476612) (lf 7305703369191469744150) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7584211047) (lf 100064618741814))) (node (node (node (lf 10000375941) (lf 10201333784) (lf 10000375941) (lf 10000375941)) (node (lf 15369412777) (lf 8412697198885266473044) (lf 15369412777) (lf 15369412777)) (node (lf 14027423888) (lf 8781442906086034505770) (lf 14027423888) (lf 14027423888)) (lf 3244315)) (node (node (lf 1433739) (lf 11275075624) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 6125012661583527231496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6241820701) (lf 3424597)) (node (node (lf 7822230218758660702340) (lf 8043735278220454035508) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 8781415867995595816972) (lf 135801968320663) (lf 135801968320663)) (lf 131407277777063) (lf 810731505138958360)) (node (node (lf 18143888187405) (lf 8486529196882861523002) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 8781541974282720559126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1657386792662138928) (lf 15301959780))) (node (node (node (lf 9739988966106397196292) (lf 981868289167409176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952419553286) (lf 119854284357718) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311307415701) (lf 7969885249331675054128) (lf 119311307415701) (lf 119311307415701)) (lf 3195179)) (node (node (lf 5435957257) (lf 8043600165833586163756) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 8191120055436793167880) (lf 7449485359) (lf 7449485359)) (lf 122610177917086) (lf 3375461)) (node (node (lf 819742003801809030) (lf 8634103146174271488052) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1414164371814629402) (lf 8559982885914686996500) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1908841) (lf 837761898996252712)) (node (node (lf 4228112411) (lf 14227996756) (lf 4228112411) (lf 4228112411)) (node (lf 1053962173263995018) (lf 8191210137324945391642) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 958565) (lf 9329049686)))) (node (node (node (node (lf 548871) (lf 8043483061248158040088) (lf 548871) (lf 548871)) (node (lf 88521357631641) (lf 15435956326) (lf 88521357631641) (lf 88521357631641)) (node (lf 6376005711) (lf 8191237162221244547104) (lf 6376005711) (lf 6376005711)) (lf 3187075)) (node (node (lf 1155085) (lf 7822338307344378200092) (lf 1155085) (lf 1155085)) (node (lf 7046832169) (lf 1053967664244621408) (lf 7046832169) (lf 7046832169)) (node (lf 14564360344) (lf 8191291226307494019142) (lf 14564360344) (lf 14564360344)) (lf 3350935)) (node (node (lf 14161191059) (lf 94564443144236) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 7453151215494289850380) (lf 62125695672361) (lf 62125695672361)) (lf 15504023779) (lf 3375473)) (node (node (lf 119307817394327) (lf 918834387058524214) (lf 119307817394327) (lf 119307817394327)) (node (lf 860289795624386718) (lf 6493974572352735019030) (lf 860289795624386718) (lf 860289795624386718)) (lf 131407411962059) (lf 819754097556504628))) (node (node (node (lf 1335443) (lf 810731501582188568) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 8634058123372137234508) (lf 15235080355) (lf 15235080355)) (node (lf 16040714439) (lf 8781505954281794551846) (lf 16040714439) (lf 16040714439)) (lf 3244303)) (node (node (lf 647185) (lf 7822194198753371848744) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 5534653800828964536328) (lf 58827831894059) (lf 58827831894059)) (lf 122060489244826) (lf 3195211)) (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 6493974566855176880140) (lf 1482805) (lf 1482805)) (lf 61029942616135) (lf 3473789)) (node (node (lf 102815008792731) (lf 1035927976699232310) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840311429) (lf 7305766419586253045782) (lf 125907840311429) (lf 125907840311429)) (lf 131407411994831) (lf 102263910301754))) (node (node (node (lf 13221666949) (lf 10201464856) (lf 13221666949) (lf 13221666949)) (node (lf 15369347205) (lf 1026937269984690260) (lf 15369347205) (lf 15369347205)) (node (lf 6107619411) (lf 8781541985277836836906) (lf 6107619411) (lf 6107619411)) (lf 3440925)) (node (node (lf 1695879) (lf 8043735271623384268840) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 8781343808202534502408) (lf 1417261) (lf 1417261)) (lf 6510338139) (lf 3490135)) (node (node (lf 30238650343447) (lf 954862084565925940) (lf 30238650343447) (lf 30238650343447)) (node (lf 135252212498582) (lf 7674638245168773726220) (lf 135252212498582) (lf 135252212498582)) (lf 131407143526567) (lf 954846693215076376)) (node (node (lf 86322065875085) (lf 119860458373196) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 8191327228716233981974) (lf 1663051) (lf 1663051)) (lf 958547) (lf 15704612970))) (node (node (node (lf 92919001325701) (lf 6641584557038233780252) (lf 92919001325701) (lf 92919001325701)) (node (lf 100617059377319) (lf 7516979286) (lf 100617059377319) (lf 100617059377319)) (node (lf 118761551593620) (lf 8781587024572645507120) (lf 118761551593620) (lf 118761551593620)) (lf 3326251)) (node (node (lf 9731940489) (lf 116559775957036) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 8781505937789120135176) (lf 4228243495) (lf 4228243495)) (lf 53332690018385) (lf 3506533)) (node (node (lf 1677910037) (lf 837769592020877366) (lf 1677910037) (lf 1677910037)) (node (lf 104466155389082) (lf 7674566191972782178324) (lf 104466155389082) (lf 104466155389082)) (lf 1621357445551800420) (lf 1026913083346157608)) (node (node (lf 6375858207) (lf 15435874390) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 7674737332057157451802) (lf 44535388921869) (lf 44535388921869)) (lf 974935) (lf 1053962168632688730)))) (node (node (node (node (lf 286739) (lf 7822176175558769311768) (lf 286739) (lf 286739)) (node (lf 88521290514584) (lf 8412670172889455689804) (lf 88521290514584) (lf 88521290514584)) (node (lf 7449731147) (lf 8781541979780278698016) (lf 7449731147) (lf 7449731147)) (lf 3350935)) (node (node (lf 80999653353768227677749252) (lf 954848889352650780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11342766217) (lf 128650377511008) (lf 11342766217) (lf 11342766217)) (node (lf 52232909840411) (lf 8781650089261079969866) (lf 52232909840411) (lf 52232909840411)) (lf 3522881)) (node (node (lf 945840594210685075) (lf 8412697176895033917484) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 62125695639569) (lf 8559955859918876213260) (lf 62125695639569) (lf 62125695639569)) (lf 15504007331) (lf 3539313)) (node (node (lf 119307817394313) (lf 981884780365398070) (lf 119307817394313) (lf 119307817394313)) (node (lf 401441) (lf 7674566193072293806102) (lf 401441) (lf 401441)) (lf 130857656139978) (lf 954862086377865268))) (node (node (node (lf 4630585349) (lf 100065759117336) (lf 4630585349) (lf 4630585349)) (node (lf 15369314467) (lf 112157703012428) (lf 15369314467) (lf 15369314467)) (node (lf 12396644407632502292496) (lf 8781559997477323096102) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3162391)) (node (node (lf 647215) (lf 8043591156435308150824) (lf 647215) (lf 647215)) (node (lf 90068884532267570048622602) (lf 5682272789415183171592) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 6510321755) (lf 3457357)) (node (node (lf 117108257235077) (lf 125356405981236) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 7969714092754625363980) (lf 1499191) (lf 1499191)) (lf 61029808136231) (lf 3383707)) (node (node (lf 120409073868947) (lf 8634112154473037873206) (lf 120409073868947) (lf 120409073868947)) (node (lf 125358017388676) (lf 8781505945485701529622) (lf 125358017388676) (lf 125358017388676)) (lf 131407344681134) (lf 102263910432826))) (node (node (node (lf 319495) (lf 954846690329395224) (lf 319495) (lf 319495)) (node (lf 1026915284316078212) (lf 1026937270790029396) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 119860996235410) (lf 7674701315354766327856) (lf 119860996235410) (lf 119860996235410)) (lf 3277089)) (node (node (lf 7600842271574581133446) (lf 8486484150990983086120) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686315) (lf 6272640657369000624136) (lf 11879686315) (lf 11879686315)) (lf 6376087639) (lf 3391835)) (node (node (lf 84023517438318590189256710) (lf 1035926877187522612) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434217) (lf 7674737324360576057356) (lf 434217) (lf 434217)) (lf 131407143297191) (lf 810733704162213916)) (node (node (lf 87971467575436) (lf 128656551526476) (lf 87971467575436) (lf 87971467575436)) (node (lf 99740291233317385855918090) (lf 7305658335394219212826) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 811091) (lf 981896878013235276))) (node (node (node (lf 756683911430455428) (lf 756690505747988508) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875364007) (lf 1053968763756265558) (lf 127005875364007) (lf 127005875364007)) (node (lf 65427317907527) (lf 8781532989073698357310) (lf 65427317907527) (lf 65427317907527)) (lf 3457325)) (node (node (lf 10805715081) (lf 125355869110316) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 8191264170624869285896) (lf 11879702695) (lf 11879702695)) (lf 53332287299617) (lf 3228009)) (node (node (lf 1677910025) (lf 12214517814) (lf 1677910025) (lf 1677910025)) (node (lf 4228341815) (lf 7231916391796985692180) (lf 4228341815) (lf 4228341815)) (lf 15638257893) (lf 92368037347368)) (node (node (lf 14966595743) (lf 125358956118106) (lf 14966595743) (lf 14966595743)) (node (lf 12249052440094493409292) (lf 6494019613846566944800) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 2023607) (lf 125353654517856)))) (node (node (node (node (lf 1138821) (lf 94568200896536) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 981896874993303628) (lf 1335331) (lf 1335331)) (node (lf 14027448523) (lf 8781623044573571514400) (lf 14027448523) (lf 14027448523)) (lf 3260681)) (node (node (lf 112710479126669) (lf 1053928081825906716) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104447402121) (lf 999895882152001584) (lf 128104447402121) (lf 128104447402121)) (lf 12765570287955624935450) (lf 3227973)) (node (node (lf 46731190542357) (lf 1026915279752134700) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318457409704) (lf 7231799293808627335180) (lf 97318457409704) (lf 97318457409704)) (lf 1603345245998456930) (lf 3252619)) (node (node (lf 972865490711134344) (lf 1053942375477067830) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5033746499) (lf 7010510428015306260502) (lf 5033746499) (lf 5033746499)) (lf 1071985919098699946) (lf 12214919222))) (node (node (node (lf 9463472261) (lf 112160387203096) (lf 9463472261) (lf 9463472261)) (node (lf 12148121769) (lf 116554675699796) (lf 12148121769) (lf 12148121769)) (node (lf 114912791199888) (lf 7010555475006696325162) (lf 114912791199888) (lf 114912791199888)) (lf 3293463)) (node (node (lf 1302673) (lf 837761896110571560) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 7231799291609604079624) (lf 129205167038635) (lf 129205167038635)) (lf 6510321749) (lf 3293521)) (node (node (lf 117110136348821) (lf 8043699249423435006004) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 8781397853597086302220) (lf 34638307581975) (lf 34638307581975)) (lf 128108608643271) (lf 3506559)) (node (node (lf 1286173) (lf 12483035194) (lf 1286173) (lf 1286173)) (node (lf 12027664488512300269574) (lf 8191237156723686408214) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 62129856913457) (lf 1138784))) (node (node (node (lf 1368199) (lf 83570400608280) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 119853210615894) (lf 1368103) (lf 1368103)) (node (lf 102762974726246480931749908) (lf 7305793455477668479024) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3260711)) (node (node (lf 3288473613) (lf 98967589650476) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 8781397851398063046664) (lf 1433647) (lf 1433647)) (lf 122610177917086) (lf 3375457)) (node (node (lf 100615582834835) (lf 8634058110177997701172) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 8191327223218675843084) (lf 1531963) (lf 1531963)) (lf 8781695141208057757862) (lf 85771235885084)) (node (node (lf 2214846491) (lf 14227865684) (lf 2214846491) (lf 2214846491)) (node (lf 129207314784459) (lf 8781415875692177211418) (lf 129207314784459) (lf 129207314784459)) (lf 2023651) (lf 1035940073810214988))) (node (node (node (lf 106507) (lf 810733701276532764) (lf 106507) (lf 106507)) (node (lf 1384489) (lf 1035947767908532314) (lf 1384489) (lf 1384489)) (node (lf 1777753) (lf 8781560010671462629438) (lf 1777753) (lf 1777753)) (lf 3309873)) (node (node (lf 14027071633) (lf 918828888426643500) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 5682263784414951669772) (lf 12819226795) (lf 12819226795)) (lf 12986944728738332016672) (lf 3391851)) (node (node (lf 1677893641) (lf 126456051843126) (lf 1677893641) (lf 1677893641)) (node (lf 4228341815) (lf 8781442893991406600212) (lf 4228341815) (lf 4228341815)) (lf 128108541542568) (lf 94567328825388)) (node (node (lf 12819095703) (lf 15301640288) (lf 12819095703) (lf 12819095703)) (node (lf 936861435992506508) (lf 7969786161343779700768) (lf 936861435992506508) (lf 936861435992506508)) (lf 25502318684) (lf 1053967666459263076))))) (node (node (node (node (node (lf 155653) (lf 6641530511643681980440) (lf 155653) (lf 155653)) (node (lf 6509830173) (lf 128658162139236) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 8781505950983259668512) (lf 1695823) (lf 1695823)) (lf 210014640521278)) (node (node (lf 1269899) (lf 10469769244) (lf 1269899) (lf 1269899)) (node (lf 7046766631) (lf 8634112174264247173210) (lf 7046766631) (lf 7046766631)) (node (lf 12691792317210438565912) (lf 8191327254005001420868) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3391803)) (node (node (lf 1812127763) (lf 8634031084182186917932) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 7010429357724455305228) (lf 1450033) (lf 1450033)) (lf 7181492323) (lf 3285391)) (node (node (lf 84122774184073) (lf 918834385984782390) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015844192414) (lf 7674755343157132083220) (lf 105015844192414) (lf 105015844192414)) (lf 1630363545429098538) (lf 1035922481624170540))) (node (node (node (lf 1335431) (lf 774702706307989528) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 981896875395989580) (lf 1400995) (lf 1400995)) (node (lf 14966972619) (lf 8781442903887011250214) (lf 14966972619) (lf 14966972619)) (lf 3244301)) (node (node (lf 7527046286980775231620) (lf 8634112140179386712092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044931881915957384) (lf 999913474338046032) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 122610245001371) (lf 3293511)) (node (node (lf 117108257235091) (lf 100067638165556) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 6272586616372495335436) (lf 3691421747) (lf 3691421747)) (lf 127558718603460) (lf 3391869)) (node (node (lf 85231410240267290920763402) (lf 8634058111277509328950) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953940561512599404548) (lf 7674638250666331865110) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7449960551) (lf 12483387450))) (node (node (node (lf 1155205) (lf 125354526933016) (lf 1155205) (lf 1155205)) (node (lf 15369314437) (lf 8486484175180238897236) (lf 15369314437) (lf 15369314437)) (node (lf 1728595) (lf 7305766430581369323562) (lf 1728595) (lf 1728595)) (lf 3277083)) (node (node (lf 1695883) (lf 125355600674856) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 6272586614173472079880) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6241755165) (lf 3473749)) (node (node (lf 7822230220957683957892) (lf 954862083492184116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104465886920854) (lf 7010555458514021908492) (lf 104465886920854) (lf 104465886920854)) (lf 135805324288199) (lf 819738704393715736)) (node (node (lf 10478164982626875818004) (lf 1026922977138868282) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13826056326) (lf 7674755344256643710998) (lf 13826056326) (lf 13826056326)) (lf 1657386792661942320) (lf 15436144742))) (node (node (node (lf 9740061023700435124228) (lf 1035911484024815640) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 125351037239382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118761551708356) (lf 8191246178216592326704) (lf 118761551708356) (lf 118761551708356)) (lf 3244331)) (node (node (lf 3288604689) (lf 819749696624312364) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 7010555456314998652936) (lf 3154468903) (lf 3154468903)) (lf 53332690051161) (lf 3391845)) (node (node (lf 819742003734659206) (lf 1026919678603984948) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 6493974571253223391252) (lf 105015911211163) (lf 105015911211163)) (lf 62129454243941) (lf 11275395112)) (node (node (lf 6375596059) (lf 14630469718) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173398212746) (lf 8781505947684724785178) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 958549) (lf 119856096346202)))) (node (node (node (node (lf 155659) (lf 6862945483724127797272) (lf 155659) (lf 155659)) (node (lf 88521223381137) (lf 15704391786) (lf 88521223381137) (lf 88521223381137)) (node (lf 7449747535) (lf 8781532972581023940640) (lf 7449747535) (lf 7449747535)) (lf 3195139)) (node (node (lf 42333143965709) (lf 918820092333621276) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727649128457) (lf 125351842578528) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794139) (lf 8781587036667273412678) (lf 1794139) (lf 1794139)) (lf 3375425)) (node (node (lf 10403111059) (lf 1053936877918928940) (lf 10403111059) (lf 10403111059)) (node (lf 7583703085) (lf 7674512144379207122956) (lf 7583703085) (lf 7583703085)) (lf 15772459235) (lf 3408241)) (node (node (lf 119307280507017) (lf 954863183003811894) (lf 119307280507017) (lf 119307280507017)) (node (lf 516145) (lf 7010483406417541988374) (lf 516145) (lf 516145)) (lf 131407411962027) (lf 837768496066019380))) (node (node (node (lf 729663413244969092) (lf 8043591147639215128600) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15235113123) (lf 981896876469731404) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 7453376409769309945894) (lf 16040845519) (lf 16040845519)) (lf 3260687)) (node (node (lf 253963) (lf 98967321215016) (lf 253963) (lf 253963)) (node (lf 58827831861283) (lf 8781280757807751200776) (lf 58827831861283) (lf 58827831861283)) (lf 122060489179290) (lf 3244363)) (node (node (lf 99516339658901) (lf 12080300084) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187605) (lf 7010483400919983849484) (lf 3557187605) (lf 3557187605)) (lf 61029942616103) (lf 3506557)) (node (node (lf 102814874558611) (lf 100063075106870) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182341) (lf 7969849206241004863510) (lf 125908377182341) (lf 125908377182341)) (lf 131407344877774) (lf 1026922978950807610))) (node (node (node (lf 1613957) (lf 918817892639277080) (lf 1613957) (lf 1613957)) (node (lf 15369412741) (lf 1053958868151566420) (lf 15369412741) (lf 15369412741)) (node (lf 14698586323) (lf 8781559999676346351658) (lf 14698586323) (lf 14698586323)) (lf 3490077)) (node (node (lf 1433759) (lf 8412670153098246389800) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 7010483398720960593928) (lf 26941055131661) (lf 26941055131661)) (lf 6510338135) (lf 3277145)) (node (node (lf 47830836387863) (lf 981883680853770292) (lf 47830836387863) (lf 47830836387863)) (node (lf 450613) (lf 7969786150348663422988) (lf 450613) (lf 450613)) (lf 127008828350631) (lf 981868290979348504)) (node (node (lf 88521223348365) (lf 13690994764) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979623499) (lf 7010483408616565243930) (lf 58829979623499) (lf 58829979623499)) (lf 974947) (lf 917511))) (node (node (node (lf 92919001391241) (lf 6862945485923151052828) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338443943) (lf 1035953265466703958) (lf 127005338443943) (lf 127005338443943)) (node (lf 52232775721031) (lf 8781623053369664536624) (lf 52232775721031) (lf 52232775721031)) (lf 3375405)) (node (node (lf 10805715085) (lf 11543429164) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 7453376393276635529224) (lf 7449468967) (lf 7449468967)) (lf 53332690018337) (lf 3539301)) (node (node (lf 18143619768329) (lf 8633913996089433210934) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550750362) (lf 8560009907512451268628) (lf 12550750362) (lf 12550750362)) (lf 13282160193960349040680) (lf 1035920282332479528)) (node (node (lf 10805829787) (lf 15704342614) (lf 10805829787) (lf 10805829787)) (node (lf 42336231399437) (lf 8781541976481743814682) (lf 42336231399437) (lf 42336231399437)) (lf 974903) (lf 1053962168901124186)))) (node (node (node (node (lf 548883) (lf 8043537104443686584344) (lf 548883) (lf 548883)) (node (lf 88521290514576) (lf 8486457149184428113996) (lf 88521290514576) (lf 88521290514576)) (node (lf 6375989319) (lf 7969930276531855818784) (lf 6375989319) (lf 6375989319)) (lf 3482023)) (node (node (lf 81000833945388945089052676) (lf 8634031075386093895708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637749927) (lf 1053967664647323748) (lf 15637749927) (lf 15637749927)) (node (lf 50033349713947) (lf 8191327260602071187536) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 1220629) (lf 8486484153190006341676) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 8781316788803793485836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15772442787) (lf 3359091)) (node (node (lf 720660063086346376) (lf 100062001283126) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926021586976) (lf 7969714098252183502870) (lf 175926021586976) (lf 175926021586976)) (lf 130857656139946) (lf 1026919680415924276))) (node (node (node (lf 1409392645) (lf 8043600154838469885976) (lf 1409392645) (lf 1409392645)) (node (lf 12148121763) (lf 8634112166567665778764) (lf 12148121763) (lf 12148121763)) (node (lf 12396716465226540220432) (lf 8781587019075087368230) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3211543)) (node (node (lf 81605370723245044590002182) (lf 810740299420041256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 5903633718300100444168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6241869909) (lf 3178833)) (node (node (lf 117110136316053) (lf 126455917625396) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309031) (lf 8191075021639542636556) (lf 4228309031) (lf 4228309031)) (lf 65427854647335) (lf 3408255)) (node (node (lf 6862900449933387776138) (lf 1053942375879884854) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125358554259588) (lf 7305793441184017317910) (lf 125358554259588) (lf 125358554259588)) (lf 131407076245678) (lf 13691347020))) (node (node (node (lf 581639) (lf 981868287690981400) (lf 581639) (lf 581639)) (node (lf 1026919682362589316) (lf 8634112170965712289876) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 46734814781461) (lf 7969849220534656024624) (lf 46734814781461) (lf 46734814781461)) (lf 3162407)) (node (node (lf 1187857) (lf 8634058103580927934504) (lf 1187857) (lf 1187857)) (node (lf 11611234445) (lf 7010510420318724866056) (lf 11611234445) (lf 11611234445)) (lf 6376087631) (lf 3473755)) (node (node (lf 84023517546404981246148614) (lf 98963563397172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 434201) (lf 8781541968785162420236) (lf 434201) (lf 434201)) (lf 135805189808295) (lf 10470121500)) (node (node (lf 86321998758028) (lf 13691125836) (lf 86321998758028) (lf 86321998758028)) (node (lf 99740291233317385788735498) (lf 8781397861293667696666) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 811059) (lf 981896878281670732))) (node (node (node (lf 756688309476966532) (lf 8633850931400998748188) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6715398561535624495238) (lf 126451354222678) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 52232641372183) (lf 7674737351848366751806) (lf 52232641372183) (lf 52232641372183)) (lf 3522861)) (node (node (lf 11879456905) (lf 7822338316140471222316) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 8191327221019652587528) (lf 12819243183) (lf 12819243183)) (lf 12986944728738600517712) (lf 3309929)) (node (node (lf 48929945346057) (lf 119858981978166) (lf 48929945346057) (lf 48929945346057)) (node (lf 516155) (lf 7305703368091958116372) (lf 516155) (lf 516155)) (lf 128108608659625) (lf 92368305782824)) (node (node (lf 10671579287) (lf 126458467762266) (lf 10671579287) (lf 10671579287)) (node (lf 114912724082885) (lf 7010555469509138186272) (lf 114912724082885) (lf 114912724082885)) (lf 16577781943) (lf 126453166162016)))) (node (node (node (node (lf 1204357) (lf 7527046284777389129752) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 112156629188684) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 7305676356389798494246) (lf 14027448519) (lf 14027448519)) (lf 3293449)) (node (node (lf 112710479093893) (lf 981870487116922908) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879653513) (lf 1044931878425788464) (lf 11879653513) (lf 11879653513)) (lf 12765561280206010400794) (lf 3162439)) (node (node (lf 46732801155093) (lf 1035922479141093420) (lf 46732801155093) (lf 46732801155093)) (node (lf 797232803100295312) (lf 7305586270103599759372) (lf 797232803100295312) (lf 797232803100295312)) (lf 1603345245797105732) (lf 3449251)) (node (node (lf 972865490711117960) (lf 100063075024950) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5570617411) (lf 6494019608349008805910) (lf 5570617411) (lf 5570617411)) (lf 1957999) (lf 12214951990))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (node (lf 11611218053) (lf 1053958868151484500) (lf 11611218053) (lf 11611218053)) (node (lf 114912791199888) (lf 7231916403891613597738) (lf 114912791199888) (lf 114912791199888)) (lf 3326231)) (node (node (lf 1433745) (lf 116559507521576) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 7453160220494521352200) (lf 102816082649251) (lf 102816082649251)) (lf 6510321741) (lf 3342673)) (node (node (lf 117110136283269) (lf 918833286473154612) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 6494019602851450667020) (lf 105015642742935) (lf 105015642742935)) (lf 128108608643239) (lf 3539327)) (node (node (lf 18143888236565) (lf 125356808634426) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736546106338197510) (lf 8781532967083465801750) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856716849) (lf 15301640199))) (node (node (node (lf 1630343) (lf 981868288093667352) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 1026940568519524438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102762974726248130400518164) (lf 7969876242132420296752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3309863)) (node (node (lf 5435957261) (lf 810742497369554988) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 7010528434717234380808) (lf 3288719403) (lf 3288719403)) (lf 14967062686) (lf 3408225)) (node (node (lf 100615985504407) (lf 981883682330198068) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576050203) (lf 5903633724897170210836) (lf 34638576050203) (lf 34638576050203)) (lf 9076843046387410583718) (lf 1053928084040663068)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (node (lf 981897982156300426) (lf 7305703371390492999706) (lf 981897982156300426) (lf 981897982156300426)) (lf 2023635) (lf 112159515082828))) (node (node (node (lf 221195) (lf 810733702350274588) (lf 221195) (lf 221195)) (node (lf 3288670247) (lf 1053962166686449754) (lf 3288670247) (lf 3288670247)) (node (lf 53332287348821) (lf 8560226103384309628990) (lf 53332287348821) (lf 53332287348821)) (lf 3326257)) (node (node (lf 14027202705) (lf 8633995055385167888428) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 5903624713299868942348) (lf 16040452267) (lf 16040452267)) (lf 12986944727638820388896) (lf 3441003)) (node (node (lf 2214797321) (lf 128655075131446) (lf 2214797321) (lf 2214797321)) (node (lf 105015911309487) (lf 7453367392674450538516) (lf 105015911309487) (lf 105015911309487)) (lf 1925227) (lf 981879286095626284)) (node (node (lf 14966579351) (lf 15435874400) (lf 14966579351) (lf 14966579351)) (node (lf 936861435992506508) (lf 8191147090228696973344) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986864223) (lf 1053968765970890854))))) (node (node (node (node (node (lf 286725) (lf 85772107743256) (lf 286725) (lf 286725)) (node (lf 6509830169) (lf 15301738596) (lf 6509830169) (lf 6509830169)) (node (lf 5436465227) (lf 7305793446681575456800) (lf 5436465227) (lf 5436465227)) (lf 210014103650366)) (node (node (lf 1400971) (lf 125354795368476) (lf 1400971) (lf 1400971)) (node (lf 57727112241161) (lf 1035947768579670106) (lf 57727112241161) (lf 57727112241161)) (node (lf 1549291054346977304) (lf 7674755370644922777670) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3473723)) (node (node (lf 10134659219) (lf 954857686519414828) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 7231790286609372577804) (lf 3288703017) (lf 3288703017)) (lf 6913024067) (lf 3309935)) (node (node (lf 119307280507029) (lf 8412634131997808754742) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015844126878) (lf 8781587009179482718228) (lf 105015844126878) (lf 105015844126878)) (lf 1630363545428901930) (lf 1053936880133685292))) (node (node (node (lf 1204363) (lf 98966247473176) (lf 1204363) (lf 1204363)) (node (lf 1859747) (lf 8412697194487219961932) (lf 1859747) (lf 1859747)) (node (lf 16040714443) (lf 8191210143922015158310) (lf 16040714443) (lf 16040714443)) (lf 3162383)) (node (node (lf 253969) (lf 1053928082228723740) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 1071978764957499486) (lf 1400875) (lf 1400875)) (lf 120410684874907) (lf 3342663)) (node (node (lf 99516339626131) (lf 819754094670823476) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 7010456379322219577356) (lf 3959857203) (lf 3959857203)) (lf 1892455) (lf 3416479)) (node (node (lf 85232590831888008332066826) (lf 981884781841825846) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 7969786155846221561878) (lf 125908377247941) (lf 125908377247941)) (lf 7449960527) (lf 102263910219834))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (node (lf 12148121733) (lf 8634058127770183745620) (lf 12148121733) (lf 12148121733)) (node (lf 5839167571) (lf 7453340383171314171946) (lf 5839167571) (lf 5839167571)) (lf 3293467)) (node (node (lf 1302663) (lf 126455112319016) (lf 1302663) (lf 1302663)) (node (lf 8633913990596238000266) (lf 7305604282303086018568) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1826911) (lf 3490133)) (node (node (lf 1237015) (lf 8412670159695316156468) (lf 1237015) (lf 1237015)) (node (lf 135252682399910) (lf 7231916387398939181068) (lf 135252682399910) (lf 135252682399910)) (lf 128108608413863) (lf 837753102903230488)) (node (node (lf 10478164982626875768844) (lf 116561923440716) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 126457663250566) (lf 8191291199919214952470) (lf 126457663250566) (lf 126457663250566)) (lf 1657386792259289136) (lf 15436177510))) (node (node (node (lf 9740061028098481635332) (lf 83570400690200) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100616656707747) (lf 126450683084886) (lf 100616656707747) (lf 100616656707747)) (node (lf 118761551708308) (lf 8781541988576371720240) (lf 118761551708308) (lf 118761551708308)) (lf 3260715)) (node (node (lf 5436088337) (lf 8633895976193365557292) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 7674638242969750470664) (lf 4228243499) (lf 4228243499)) (lf 53332690051153) (lf 3424613)) (node (node (lf 1253401) (lf 1035926877858742324) (lf 1253401) (lf 1253401)) (node (lf 12752216234) (lf 7010483405318030360596) (lf 12752216234) (lf 12752216234)) (lf 62129454243881) (lf 11275427880)) (node (node (lf 4228112407) (lf 786518) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 8781532969282489057306) (lf 1679437) (lf 1679437)) (lf 958517) (lf 1026940571136852058)))) (node (node (node (node (lf 286731) (lf 92369177608216) (lf 286731) (lf 286731)) (node (lf 725166411895472272) (lf 8043735291414593568844) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5302214727) (lf 7674737335355692335136) (lf 5302214727) (lf 5302214727)) (lf 3252619)) (node (node (lf 42333143932933) (lf 8633995046589074866204) (lf 42333143932933) (lf 42333143932933)) (node (lf 7046766601) (lf 1053968763756265568) (lf 7046766601) (lf 7046766601)) (node (lf 52233044189259) (lf 8781623065464292442182) (lf 52233044189259) (lf 52233044189259)) (lf 3408193)) (node (node (lf 14161207443) (lf 94565516886060) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 7969660049559096819724) (lf 62125695672337) (lf 62125695672337)) (lf 15369789603) (lf 3457393)) (node (node (lf 119307817394325) (lf 8486457137089800208438) (lf 119307817394325) (lf 119307817394325)) (node (lf 516129) (lf 7231844335302459260950) (lf 516129) (lf 516129)) (lf 131407411765419) (lf 12080701492))) (node (node (node (lf 1089541) (lf 810731503327019032) (lf 1089541) (lf 1089541)) (node (lf 11611218083) (lf 1026932871938179148) (lf 11611218083) (lf 11611218083)) (node (lf 1712209) (lf 7674737338654227218470) (lf 1712209) (lf 1712209)) (lf 3293455)) (node (node (lf 385055) (lf 7527082322370501181480) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 5534689829625983565832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 120410617757850) (lf 3293515)) (node (node (lf 117108525703317) (lf 119858847760436) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387172460461703188) (lf 7305631306099873546252) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 57731273252903) (lf 3539325)) (node (node (lf 120407060603027) (lf 8634103147273783115830) (lf 120407060603027) (lf 120407060603027)) (node (lf 125358554316997) (lf 8191210135125922136086) (lf 125358554316997) (lf 125358554316997)) (lf 131407344877742) (lf 1035930178205564986))) (node (node (node (lf 73735) (lf 918817893310365720) (lf 73735) (lf 73735)) (node (lf 810742502202294404) (lf 116555749523540) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 14295916691) (lf 8781587021274110623786) (lf 14295916691) (lf 14295916691)) (lf 3178785)) (node (node (lf 1695903) (lf 8634031081983163662376) (lf 1695903) (lf 1695903)) (node (lf 164929965760554) (lf 7969714090555602108424) (lf 164929965760554) (lf 164929965760554)) (lf 53332690001951) (lf 3342681)) (node (node (lf 47832447000599) (lf 98962489655348) (lf 47832447000599) (lf 47832447000599)) (node (lf 450601) (lf 8781442889593360089100) (lf 450601) (lf 450601)) (lf 135805726941383) (lf 83572212629528)) (node (node (lf 720662262378037388) (lf 125358016593996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99739700883462732043010058) (lf 7305631313796454940698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974931) (lf 1106032))) (node (node (node (lf 6198790635083801870468) (lf 92369446043676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 1053967664244621398) (lf 127005875314855) (lf 127005875314855)) (node (lf 48934106488855) (lf 8781650074967428808752) (lf 48934106488855) (lf 48934106488855)) (lf 3391789)) (node (node (lf 11879456909) (lf 119858310889516) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8191246156226359771144) (lf 7449600047) (lf 7449600047)) (lf 53332689952801) (lf 3359079)) (node (node (lf 2214797335) (lf 112162400469046) (lf 2214797335) (lf 2214797335)) (node (lf 104466155389082) (lf 8781370836397368541204) (lf 104466155389082) (lf 104466155389082)) (lf 1621353597059760168) (lf 1035920282600914984)) (node (node (lf 10805829783) (lf 917590) (lf 10805829783) (lf 10805829783)) (node (lf 44535388872717) (lf 8781559990880253329434) (lf 44535388872717) (lf 44535388872717)) (lf 7986667575) (lf 119855828041818)))) (node (node (node (node (lf 548899) (lf 756688306724732952) (lf 548899) (lf 548899)) (node (lf 88521290481808) (lf 8634031101774372962380) (lf 88521290481808) (lf 88521290481808)) (node (lf 7449731143) (lf 8191291205416773091360) (lf 7449731143) (lf 7449731143)) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 954848890426392604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318121824393) (lf 666609718516678668) (lf 97318121824393) (lf 97318121824393)) (node (lf 12765570287955625001034) (lf 8781623070961850581072) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178821)) (node (node (lf 46732801122323) (lf 8634058105779951190060) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524526761) (lf 5903633720499123699724) (lf 97318524526761) (lf 97318524526761)) (lf 1876069) (lf 3391859)) (node (node (lf 972865490711134356) (lf 1026920777310191670) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4765294659) (lf 8191075027137100775446) (lf 4765294659) (lf 4765294659)) (lf 130857655943338) (lf 1035926879670681652))) (node (node (node (lf 4630618117) (lf 8633895965198249279512) (lf 4630618117) (lf 4630618117)) (node (lf 15369347235) (lf 1035940071998275660) (lf 15369347235) (lf 15369347235)) (node (lf 12396716473473078771728) (lf 8191327237512327004198) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3227927)) (node (node (lf 1187979) (lf 100066832859176) (lf 1187979) (lf 1187979)) (node (lf 102815948431523) (lf 6272568599774962565128) (lf 102815948431523) (lf 102815948431523)) (lf 6241869901) (lf 3211601)) (node (node (lf 99516339626117) (lf 128654940913716) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 8781370831999322030092) (lf 4228309015) (lf 4228309015)) (lf 108203214782563847118798886) (lf 3441023)) (node (node (lf 8043492070650799079562) (lf 116560715481146) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630279) (lf 7453367393773962166294) (lf 1630279) (lf 1630279)) (lf 1076488969238724782) (lf 14228217940))) (node (node (node (lf 1122439) (lf 83569326866456) (lf 1122439) (lf 1122439)) (node (lf 1026919682631024772) (lf 1035944470044786772) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 102762974726248130400632900) (lf 8191210149419573297200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3211559)) (node (node (lf 1140957193) (lf 981877085260431400) (lf 1140957193) (lf 1140957193)) (node (lf 11879686285) (lf 7305658325498614562824) (lf 11879686285) (lf 11879686285)) (lf 6376054863) (lf 3490139)) (node (node (lf 84023517546408279848181766) (lf 981883681256456244) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 335897) (lf 8191291194421656813580) (lf 335897) (lf 335897)) (lf 9076870068535266394310) (lf 954848892238331932)) (node (node (lf 87971467526284) (lf 14227783764) (lf 87971467526284) (lf 87971467526284)) (node (lf 120410416455883) (lf 6494019610548032061466) (lf 120410416455883) (lf 120410416455883)) (lf 679987) (lf 112159514951756))) (node (node (node (lf 756688309946753158) (lf 98966515908636) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8486285992611741450374) (lf 128650377510998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103367511432038939215151174) (lf 7969885257028256448574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178801)) (node (node (lf 14026940553) (lf 918828887755554860) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 8781650052977196253192) (lf 16040468655) (lf 16040468655)) (lf 12986944728738600517664) (lf 3342697)) (node (node (lf 5972893719) (lf 12214599734) (lf 5972893719) (lf 5972893719)) (node (lf 516151) (lf 7674638249566820237332) (lf 516151) (lf 516151)) (lf 15638257833) (lf 837764098019508268)) (node (node (lf 12819095707) (lf 128657491050586) (lf 12819095707) (lf 12819095707)) (node (lf 112713566560397) (lf 7231916398394055458848) (lf 112713566560397) (lf 112713566560397)) (lf 1908953) (lf 128652189450336)))) (node (node (node (node (lf 1335429) (lf 8043555118842196099096) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 1026932871938097228) (lf 3422871587) (lf 3422871587)) (node (lf 14966989007) (lf 8781415882289246978086) (lf 14966989007) (lf 14966989007)) (lf 3326217)) (node (node (lf 112711552966797) (lf 981870488190664732) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637815465) (lf 936853183950094398) (lf 15637815465) (lf 15637815465)) (lf 12765570287405265141786) (lf 3211591)) (node (node (lf 46732801187861) (lf 94565516967980) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457409680) (lf 7453160222693544607756) (lf 97318457409680) (lf 97318457409680)) (lf 1603345245998456900) (lf 3187075)) (node (node (lf 1269787) (lf 981884780768084022) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8781415873493153955862) (lf 1613893) (lf 1613893)) (lf 62129856929895) (lf 981884783653765174))) (node (node (node (lf 1122437) (lf 10201251864) (lf 1122437) (lf 1122437)) (node (lf 15369347241) (lf 116555749441620) (lf 15369347241) (lf 15369347241)) (node (lf 114912791199888) (lf 7305703380186586021930) (lf 114912791199888) (lf 114912791199888)) (lf 3162395)) (node (node (lf 1695889) (lf 11274993704) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 7969669054559328321544) (lf 129205167022243) (lf 129205167022243)) (lf 6510321693) (lf 3375445)) (node (node (lf 6641530511650192507012) (lf 8412634130898297126964) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 7010528436916257636364) (lf 135802505322663) (lf 135802505322663)) (lf 135805726957799) (lf 1105931)) (node (node (lf 18143888236557) (lf 954865383100809274) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504384708614) (lf 7674737329858134196246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 62129454063665) (lf 15301927012))) (node (node (node (lf 1122313) (lf 8412697165899917639704) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1035947767908483158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311307530437) (lf 7453376415266868084784) (lf 119311307530437) (lf 119311307530437)) (lf 3326247)) (node (node (lf 2214731785) (lf 100067101294636) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 7305676339897124077576) (lf 3288719399) (lf 3288719399)) (lf 122610177917086) (lf 3490145)) (node (node (lf 6715326495144419672198) (lf 1053941275965521972) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439015923739) (lf 6493929535256949604372) (lf 32439015923739) (lf 32439015923739)) (lf 9076870068535266164902) (lf 85771236016156)) (node (node (lf 6375612447) (lf 126458065109076) (lf 6375612447) (lf 6375612447)) (node (lf 1053955576194228362) (lf 8781442897289941483546) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1859795) (lf 119855827861590))) (node (node (node (lf 352267) (lf 112160655638556) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 119854284406874) (lf 26940786663433) (lf 26940786663433)) (node (lf 48934106603545) (lf 8781587032269226901566) (lf 48934106603545) (lf 48934106603545)) (lf 3424565)) (node (node (lf 7674638256168252833928) (lf 8043735273822407524396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 6124985642184786214924) (lf 12819226791) (lf 12819226791)) (lf 1859683) (lf 3457387)) (node (node (lf 5972959257) (lf 12214730806) (lf 5972959257) (lf 5972959257)) (node (lf 105015911309471) (lf 7674728321559367811092) (lf 105015911309471) (lf 105015911309471)) (lf 61030076801099) (lf 94567060471852)) (node (node (lf 14966841503) (lf 15704342624) (lf 14966841503) (lf 14966841503)) (node (lf 114362968260748) (lf 8781442900588476366880) (lf 114362968260748) (lf 114362968260748)) (lf 7449862207) (lf 126453166243942))))) (node (node (node (node (node (lf 548869) (lf 702645110525100056) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 128658296356966) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436465223) (lf 7969876233336327274528) (lf 5436465223) (lf 5436465223)) (lf 3162371)) (node (node (lf 1663115) (lf 128653330300956) (lf 1663115) (lf 1663115)) (node (lf 3288670217) (lf 1053962167089184858) (lf 3288670217) (lf 3288670217)) (node (lf 14564368537) (lf 8781560015069509140550) (lf 14564368537) (lf 14564368537)) (lf 3522875)) (node (node (lf 10403094675) (lf 981879282807259180) (lf 10403094675) (lf 10403094675)) (node (lf 26941055115281) (lf 7305577262904345001996) (lf 26941055115281) (lf 26941055115281)) (lf 6913024035) (lf 3342703)) (node (node (lf 88520954929289) (lf 8633995060882726027318) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015575691422) (lf 8781695095570539806740) (lf 105015575691422) (lf 105015575691422)) (lf 1630361895557480490) (lf 94567329038380))) (node (node (node (lf 1335435) (lf 7527082313574408159256) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 8486484170782192386124) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 8560145025396877279270) (lf 14966972615) (lf 14966972615)) (lf 3211535)) (node (node (lf 385041) (lf 94569274638376) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 5460866824533992112136) (lf 58827831877675) (lf 58827831877675)) (lf 122060489244874) (lf 3162443)) (node (node (lf 117108525670547) (lf 112162266251316) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 8781343810401557757964) (lf 3959873587) (lf 3959873587)) (lf 57731273482311) (lf 3441021)) (node (node (lf 85232590957989897410068490) (lf 1026920777310273590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 8781442895090918227990) (lf 117111747289221) (lf 117111747289221)) (lf 110620845065368920025317422) (lf 981886982677020730))) (node (node (node (lf 1220741) (lf 128653061865496) (lf 1220741) (lf 1220741)) (node (lf 15369412781) (lf 981901274516242516) (lf 15369412781) (lf 15369412781)) (node (lf 6107603027) (lf 8781505956480817807402) (lf 6107603027) (lf 6107603027)) (lf 3326235)) (node (node (lf 1433735) (lf 11275206696) (lf 1433735) (lf 1433735)) (node (lf 8633913991695749628042) (lf 8191047997842755108872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 53332690034775) (lf 3424599)) (node (node (lf 30238247673875) (lf 8634031088580233429044) (lf 30238247673875) (lf 30238247673875)) (node (lf 135252682399894) (lf 7305703363693911605260) (lf 135252682399894) (lf 135252682399894)) (lf 131407143526599) (lf 10201686040)) (node (node (lf 88521223397517) (lf 13690912844) (lf 88521223397517) (lf 88521223397517)) (node (lf 15436669062) (lf 8781587010278994346006) (lf 15436669062) (lf 15436669062)) (lf 974965) (lf 15704580202))) (node (node (node (lf 9740061028098951421958) (lf 8634112137980363456536) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127004935774371) (lf 128649974775894) (lf 127004935774371) (lf 127004935774371)) (node (lf 117112082825364) (lf 7969930285327948841008) (lf 117112082825364) (lf 117112082825364)) (lf 3309867)) (node (node (lf 5436219409) (lf 112161729380396) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 7969786148149640167432) (lf 7449468971) (lf 7449468971)) (lf 53332690051105) (lf 3457381)) (node (node (lf 18143619768341) (lf 102266795671606) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752216218) (lf 7231844334202947633172) (lf 12752216218) (lf 12752216218)) (lf 62129454227497) (lf 92368305569832)) (node (node (lf 6375596055) (lf 15301640278) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 7453376403172240179226) (lf 44535388921925) (lf 44535388921925)) (lf 974951) (lf 1035947770391609434)))) (node (node (node (node (lf 548875) (lf 7527028270378879615000) (lf 548875) (lf 548875)) (node (lf 725166411895472272) (lf 954875277631717452) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6375989323) (lf 7969885240535582031904) (lf 6375989323) (lf 6375989323)) (lf 3318163)) (node (node (lf 42334217805837) (lf 8043735265026314502172) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653543) (lf 126451354222688) (lf 11879653543) (lf 11879653543)) (node (lf 51133398212635) (lf 8781650087062056714310) (lf 51133398212635) (lf 51133398212635)) (lf 3440961)) (node (node (lf 14161240211) (lf 981879283209945132) (lf 14161240211) (lf 14161240211)) (node (lf 7583703081) (lf 8191020978444014092300) (lf 7583703081) (lf 7583703081)) (lf 15772475619) (lf 3482023)) (node (node (lf 119307280490633) (lf 8634031089679745056822) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228259873) (lf 7305631311597431685142) (lf 4228259873) (lf 4228259873)) (lf 129207851638955) (lf 12080734260))) (node (node (node (lf 872488965) (lf 6863008534118911098904) (lf 872488965) (lf 872488965)) (node (lf 12148088995) (lf 1035940071327137868) (lf 12148088995) (lf 12148088995)) (node (lf 62128917192781) (lf 8781541983078813581350) (lf 62128917192781) (lf 62128917192781)) (lf 3326223)) (node (node (lf 647199) (lf 7822230227550390878248) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 5903624711100845686792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 999919527894007962) (lf 3342667)) (node (node (lf 99516071190661) (lf 12080382004) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482900) (lf 7674566187574735667212) (lf 1482900) (lf 1482900)) (lf 56631493189671) (lf 3359103)) (node (node (lf 120409073885339) (lf 1026920778115612726) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561924366468) (lf 8560145016600784257046) (lf 116561924366468) (lf 116561924366468)) (lf 1076488969238724782) (lf 1053944576715079738))) (node (node (node (lf 188423) (lf 8412634115505134338072) (lf 188423) (lf 188423)) (node (lf 1026919682631073954) (lf 8634103163766457532500) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 14698569875) (lf 8781623050071129653290) (lf 14698569875) (lf 14698569875)) (lf 3211553)) (node (node (lf 1695919) (lf 1026913080728797224) (lf 1695919) (lf 1695919)) (node (lf 164929965760524) (lf 8191075019440519381000) (lf 164929965760524) (lf 164929965760524)) (lf 6510338079) (lf 3359067)) (node (node (lf 84022336846697872777953286) (lf 1026919677798563892) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 450585) (lf 8781505939988143390732) (lf 450585) (lf 450585)) (lf 135805726941351) (lf 1026904287253135384)) (node (node (lf 87971467575444) (lf 126457528238156) (lf 87971467575444) (lf 87971467575444)) (node (lf 99740291179273090748661770) (lf 7010510430214329516058) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974899) (lf 1138800))) (node (node (node (lf 684626317392527492) (lf 8043537106642709839900) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875298467) (lf 125351842578518) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232641470535) (lf 8560172060188781084734) (lf 52232641470535) (lf 52232641470535)) (lf 3440941)) (node (node (lf 14026940557) (lf 11543511084) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 8781541966586139164680) (lf 11879702699) (lf 11879702699)) (lf 53332555735073) (lf 3178857)) (node (node (lf 48930482233367) (lf 116560447045686) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 7010555462912068419604) (lf 1564735) (lf 1564735)) (lf 1621357445551800360) (lf 1053934681110429736)) (node (node (lf 12819112095) (lf 14630518874) (lf 12819112095) (lf 12819112095)) (node (lf 12249052440094493458444) (lf 8191327230915257237530) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2023655) (lf 119856096477274)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756688307798474776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521156264080) (lf 954875278705459276) (lf 88521156264080) (lf 88521156264080)) (node (lf 7449862223) (lf 8781587015776552484896) (lf 7449862223) (lf 7449862223)) (lf 3227913)) (node (node (lf 95118293082253) (lf 85768350122012) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289447) (lf 999887086058979360) (lf 128104984289447) (lf 128104984289447)) (node (lf 12765570287955625000986) (lf 8781650092559614853200) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195205)) (node (node (lf 29139004497941) (lf 981879284283686956) (lf 29139004497941) (lf 29139004497941)) (node (lf 797232803100295312) (lf 6493929530858903093260) (lf 797232803100295312) (lf 797232803100295312)) (lf 13134604255219359170628) (lf 3424627)) (node (node (lf 972861642219094152) (lf 1035927976699150390) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5033730115) (lf 8781370837496880168982) (lf 5033730115) (lf 5033730115)) (lf 129207784521898) (lf 837769595577647158))) (node (node (node (lf 4630683653) (lf 102264782405656) (lf 4630683653) (lf 4630683653)) (node (lf 15369412771) (lf 981901273039814740) (lf 15369412771) (lf 15369412771)) (node (lf 14027440332) (lf 8781650069469870669862) (lf 14027440332) (lf 14027440332)) (lf 3277079)) (node (node (lf 1187975) (lf 102265856147496) (lf 1187975) (lf 1187975)) (node (lf 129204227498147) (lf 7010438362724686807048) (lf 129204227498147) (lf 129204227498147)) (lf 6241869853) (lf 3244369)) (node (node (lf 117108525670533) (lf 12080513076) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 7305658327697637818380) (lf 3691307031) (lf 3691307031)) (lf 131407277777123) (lf 3473791)) (node (node (lf 8043618172539877081226) (lf 12482953274) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630687883331) (lf 7674728322658879438870) (lf 56630687883331) (lf 56630687883331)) (lf 62129856913489) (lf 14630871130))) (node (node (node (lf 1237127) (lf 1053925882802651160) (lf 1237127) (lf 1237127)) (node (lf 1026919682631073924) (lf 1053958868554301524) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 102762974726248130400632852) (lf 8781505959779352690736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227943)) (node (node (lf 2214731789) (lf 1026913080728879144) (lf 2214731789) (lf 2214731789)) (node (lf 96768634470540) (lf 7969741112153366380552) (lf 96768634470540) (lf 96768634470540)) (lf 14967062734) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 8412697181293080428596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1405152774043533336) (lf 8781587004781436207116) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 9076870068535266394278) (lf 981870490002604060)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (node (lf 129206509478091) (lf 7305676349792728727578) (lf 129206509478091) (lf 129206509478091)) (lf 13651122103079349665842) (lf 1026932874555457612))) (node (node (node (lf 1138699) (lf 8043591149838238384156) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 1026940568519573594) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215151126) (lf 8191246185913173721150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244337)) (node (node (lf 11879587985) (lf 8043699245025388494892) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 5534689831825006821388) (lf 11745452199) (lf 11745452199)) (lf 12986944728738600452128) (lf 3359083)) (node (node (lf 2214797333) (lf 125356540198966) (lf 2214797333) (lf 2214797333)) (node (lf 516127) (lf 7969786154746709934100) (lf 516127) (lf 516127)) (lf 15638241449) (lf 11543863340)) (node (node (lf 14966579355) (lf 14630649946) (lf 14966579355) (lf 14966579355)) (node (lf 114362968260804) (lf 7305703374689027883040) (lf 114362968260804) (lf 114362968260804)) (lf 16510681304) (lf 9329049696)))) (node (node (node (node (lf 1138823) (lf 774702705234247704) (lf 1138823) (lf 1138823)) (node (lf 6644097059) (lf 1053954470104973388) (lf 6644097059) (lf 6644097059)) (node (lf 16040730831) (lf 7305703377987562766374) (lf 16040730831) (lf 16040730831)) (lf 3178765)) (node (node (lf 6346382602072256233604) (lf 1053928081825988636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637749897) (lf 1071961172771455038) (lf 15637749897) (lf 15637749897)) (lf 122610245066955) (lf 3227975)) (node (node (lf 46732801122309) (lf 1026915280557473836) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318457376912) (lf 7674521151578461880332) (lf 97318457376912) (lf 97318457376912)) (lf 15369789637) (lf 3219847)) (node (node (lf 50031738724379) (lf 8412697182392592056374) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 7231916392896497319958) (lf 55531042086981) (lf 55531042086981)) (lf 7584211051) (lf 1035927979182309430))) (node (node (node (lf 13221568645) (lf 119856968712216) (lf 13221568645) (lf 13221568645)) (node (lf 12148088965) (lf 981901273442500692) (lf 12148088965) (lf 12148088965)) (node (lf 14027440272) (lf 7674638261661448142890) (lf 14027440272) (lf 14027440272)) (lf 3195163)) (node (node (lf 1302667) (lf 119858042454056) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 8191029983444245594120) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6241820749) (lf 3391829)) (node (node (lf 7822122132367603810436) (lf 918833287546896436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322647) (lf 7453250294686092181516) (lf 135802505322647) (lf 135802505322647)) (lf 131407277777095) (lf 702645114081869848)) (node (node (lf 15944730714125) (lf 1026922976333529146) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854511622) (lf 8191246163922941165590) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1657386792662138960) (lf 15301640203))) (node (node (node (lf 79790579942186610048679940) (lf 8634058094784834912280) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 1053962166686400598) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117112149942421) (lf 7674737344151785357360) (lf 117112149942421) (lf 117112149942421)) (lf 3162411)) (node (node (lf 3288473609) (lf 819749695953223724) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 7453250292487068925960) (lf 4228259887) (lf 4228259887)) (lf 14966964382) (lf 3514795)) (node (node (lf 711652314142883974) (lf 98963563479092) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1414164371814629418) (lf 7010456383720266088468) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9076870067985174806694) (lf 774711504212951080)) (node (node (lf 2080595991) (lf 128657088397396) (lf 2080595991) (lf 2080595991)) (node (lf 8634058124478226456714) (lf 7305766421785276301338) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16510632146) (lf 125353654517846))) (node (node (node (lf 614411) (lf 116558702215196) (lf 614411) (lf 614411)) (node (lf 57727649128487) (lf 8634103167064992415834) (lf 57727649128487) (lf 57727649128487)) (node (lf 53332287348761) (lf 8781650082664010203198) (lf 53332287348761) (lf 53332287348761)) (lf 3277113)) (node (node (lf 1204243) (lf 954857685445673004) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 6272559594774731063308) (lf 16040452263) (lf 16040452263)) (lf 6913040483) (lf 3162479)) (node (node (lf 5972893705) (lf 7822338321638029361206) (lf 5972893705) (lf 5972893705)) (node (lf 860289795624386718) (lf 7674737328758622568468) (lf 860289795624386718) (lf 860289795624386718)) (lf 61030076604459) (lf 94567328907308)) (node (node (lf 1318945) (lf 917600) (lf 1318945) (lf 1318945)) (node (lf 112713499443340) (lf 7969849211738563002400) (lf 112713499443340) (lf 112713499443340)) (lf 210014640652382) (lf 128652189499498))))))
set_option maxRecDepth 524288 in
private def p24343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x175a00bc607002d34560288d149a4f040c0278d269abf01646af4cff810a33fa680c0851a0132f602d8cbc87b7021c1ed40a38102028a050c0810141329e02c8ca684e7016413943dd810e0f721f0c08707c109de02c827684eb016413a42c7810a0b1a15fc085057d0b0604282c0858702141614cb5810a32d2162c0850589057602b815c82c3015c0b0416380ae058a03ac05500e9027e040809e82bf015c0af4ca1810632820dac083036906ce04181b2878f016c1e343c380b60f0a6d5c0f51999327602c8c9c9b530c046a946718e1e19c26b9c50b0b2d359e0f080510672359a1e2c0210789134e26884d31a9d35b613e80df1ae5196e6b6865a9b4f0cdc6904da58996241a357c6890d5d33d601e8cf48c7b1c7431e41678202059c0a7407180aa01c2667c03d199d19860f680d08c57088412844938cc20aca247c493091e32da059c62b0165368e07d841b01a1367e07d8635883a0342314c2a100e1189602680b3009a1894314871d0e32185431a805f1b3e053a6d0c5bb0865367e13c833104e5367634d86148c1f013403f860f1b09366e31f869c9b330e646bd46538ca602ca68ac2e31a29365e2618cb69b2b03ec6c84d938d3a1aa638f86a89b23021417780d087bf021c1ef4d8f809a02cc312871d0c2a018c0028d749a5f02cc69781508d3f02cc31286290e3a1c6430a869f00c2001c1dc4d8d86760e221f1c08707c5362e02c82f101a1361e0f0807b1b0d362619c8d209b0f040c19c8d4e9b0b101402683990775360e02683ba9aff35fc0594d818d6610ca68dcd1b016535fe314861700c518be31780b29afb01340b581509af715fc1e94d7989da332a306c04d0c1935de31280b29aeb095c12e4d7382e2348238ac7250e2a175a6b8c16b01ba09f416e8d209a73013401880609a4713b421a4d21809a348c36b865b04b600440028d209a47013430d86391a71194e3298260862f0b2418b460b802e02cc691860a8ccf1b5c3334d6f80ae07ec0af46998e321a62352c6890d4935b636b86449ad7088c12646278c4e02ca665c0b3086a332c3124d69844209326b3c103029d0ab61ad82ac9acb12c422484c7092d343e02c8d0e9ac70bcc1c24d6180fa0ab2341c7250d05357e17882729a1f0bc46874d5d8e661b4639286d08c5b18b405946c98d921b7c39c46bf8e4a1afa6adc26d068935662f484cb0c05355e0fa8388839703ac0e54d55830e01ca6a9c41f01a1010605c80bf008119860598d230cc1197e38e865e9aa3086c29882628caf1c6432b46178e32185a6a7c04f016634bc0ab46818e621a026a6c0f90429188638f86209a27344c1894cb78bae17e465b87129a87180c397c5f9196e1cba696c07d00a2086c6a182af0caa34a638f86608ca734b432b461180a2350a307c6a50166184431746098ca6196c304860f0c2a1a8c6944d4b8c5202ca306c0b30c4a18a4304860d0c2a1a7c694cd2900c5352605983bb0c52351e38c869e9a8b196c36b86a29a87086c12e4d41873211cc1e04d3f82e2344269ec1031a5534ee02780df050e05c405986250c52182430686150c6a34e602f8003029d333601e8ccc9a6f021c69ac41901a134ce69780b29a5734ac0594d318e3218d2697c6351a5b1c643144d2b8c5633b40a746798c1e19e2694c0070775072e04081cb008118c638e86309a23017c0598d110c29190e38186429a3b34743294d2783be053a037c05500dd349638e865280db0154036463f8e3e18fa34dc71d0d35348e38f86269a37346c31646378c6e1c0c32c4d21829e017c68fc6311a3b1c7430a4cdf810e337a68dc25b1a33183c32d4d178e661be639286f884af196c059860f0c59093e127801d04ad345610d825a9a2702cc33a8d118e3a1892020c041013d343e110827280e701540394cc380b20bf411082748e1b1704309c6130e190e0e01f8cc2836f020c0db43818706032c1c042298452177a686c1fd070a033c26f4d058bf213dc68287229a1733940154d098bd6180a683c12b065d341639286da9a0704cc19747178e2e175a324c6490d831c6c36046bd8d7a1b3e39886ce8cfb1c6c33e4d0185f20afa67fc2f7058133f61d283f699f70f641fb44418bfe16fc39787310e1110de21b80bd088133e6111836a99ef0d9c1b5808504460be41604cf580aa03cc14d806c99e7021c21083e299e30c4c329871d0ce933be3508ced8e0618da2a1c3c50a72150c2ef4ceb818603240154ce98bc21474673c5f90dca1c6c3934ce5844a177a671c05b08420f12670c05b08420f0a66fc42307c5337621580d099b704242284cd983e2136266bc5ef0bed33560788055032201ba10bc105027d084610b80b90421334e20e843e99a315e42f785de999f0154079829b00e1333602a829f00e1332e38e86b299930484119802a998f021c21083da998b106c26dc05b0789135e26d80cd09ad330e02a80f500e133060f88cbf883a137265ec41b078532ee1258237005532e62fc86cf196f1cc43904cb5844e0afa659c3cb0b091b8e39286e2996312d4657c2cd0bf219c43878728995b176c13683489957176c0f981f5068d32a625a83cb0935329e2a88c9c994b12c424b4ca38e621cba650c10f0369327e226802a98ff0c9c1b8835e98ef31fc63b85311849327611382f704ed326e25884c70892125264cc30b0599) (ReplayFast.packedGroup 6 0x2f8a745c4c9092d3a26040808303a138ce040808303a51e2e1a5878a839b0204041818503120732710ce210c0d2d7e7198454964b2d7c0e08b24837706ec0de8b029d0f13243d34e8585ee089c13a4d1f9a3e053a741c2f104420a3c13a4045808a0282740c5a30dfe1ccc7394681854e1c84340835e845708ac2ef4e7f8bbe08ac1b54e7d8da21b6c27a4e7b80fa0b6c3164e7984420a4c13a4d93881a0e641e08d9307a539de0818d2e9ceb0ba40f48d4a9907320c27484f11811320e64184ed180d06ce0fa8363036539ce2f386009ce303dc0f780d09cdf03dc0f880d0857f0bbc1688223057d39b607880749cd7140428d4e6980960eca733ce5f01a2020c1b54e6587d20f9c5824dfb9bf60ee20b9cb0d02e62bda6aecd5d092d398e07c80eb161538462a88276801310442bf82e701b60fa4049861f0cbe1a4c1e783d10012005470881a10565398636e87269cbf021417c80d09cbb164c6794e5b8202040c57c4d2f809e34ba72cc04b0055395e2f985de9cab02f405d85b09ca7105429483ba9ca309d400e80709a67076c69981549c9f0d8c6804e4d8b06392e1b782a506c91b4e36a87390da61bf42cf85810b9617fa190c0ed01410c6619080bb06313926153859f188d391e65185fe9c8b13fc28c46ed888a11ec22b45358a6a1bb43704e41888a3902721c6dd0e71390623d8d5908ae1b0439a4e3f86ea342271ec36f1ab138ee2ee85229c730be41c34e378896118a71ace3308b5171638986130b8938ce36287269c63112c232449d89a21272717c44b08cd373e2ee8dcf0a4538b61ec84ac9c570ae41b545858b3e1612714c50b0b21129e1ec84a69c4f192c3934e258db613ca711c1af0951126626484989c431b0422b4e1f85f20e1270ec13708cd386e286802a9c2b12cc70a4e1984460b0270bc5010b0d3856223849a9aaf0be41b18d569c2701443518d471a32352c006825c9c2301fc20886de9c1f006c1264e0d81f2084a705c6210d3938261cc8e07877636740314b4385c20bb45a144a1884e07ac25084d89c0b07c407c86349c07013c239871b19de055a048c033009e035c04881671c0318c430f4091838202426ffc50f0b2137f601883bb1bf736740304df98a1e16c26fbc5b70a52169a6fac29d063537ce19a814e8c9f024432782069be314841d84def81b600d41f680949a3701ec02882e903c2346a696c2e304360d6c19c8d2c8a9b144c01545478a8e15342ef4ded85e60c72249c07d05ca0d6c2494d1d9a3a09726b3c3391ace18dc12d4deb83de0e12696cd2d056537a621484da9bcf03ec18f4de5884e136a6f1c05703f203426f0c61d0d7610d26efc01900e135f6171821b00fa01446a5862d0cae199c6be4ddd86663452330c0570cc1376e1ad81e10345376617981fd1b3d33760fe8cdc9baf16cc2d88dd58a1e165a6e9c3950771374636f861500cd373e02583ae9b5307e402b8da89b9b081c049864f8c42193a6e5c03d00e1372600a83ba9b7310ac6dc4dc7866209826e2c2dd0a5616e42d34cdd860233726e1c3371a4d37061f680929b7f13c41034dbd8dbe18bc30a86a51b79339667282509b7b018c00383b899e30b7429585b919e209726ddc47302ad360636f8d809b730c042d94db7824a08bc0154db586620dfa6d9c5970a16144c12a4d7d84b635f41594db18a4a136a6d7cce504a934b669686629b5b0e541dd4da38d2217e26ccc3011b0f10a40684d8386020e1231ec0e900e1188e08181d90c46187c698863d029e068c6bec33106b20dfa6bdc331070d35de30b80629aeb017c68f8d269ae30c041c34d518e4e1b742794d41807a01ba696c6571a29348e0b58d269993059403347319a8a0eea312c0590c49134e0f484d28e5b01446ba465380a2194a2a1c05b0a85183e206860e8c13014c304472b825e3322156c07d05591ca62048d228e4b01fc6bd472380fe366238fc2e91b0d1c760298d508e37103c6a0416783b6059a314c05b0c511c6602d8da28e2f076c6be470f83b635c2383c4071b051c161718d2c80c70134031405f809a017a032c04d00c90186026806080cf0134033451b8bc2146a0d1c07b0345096e028825a812b01e404a42af80fa0aba0d2c07b0349069e03d81a6877b014c1de43bb80a60eea048c07901210f3e03f83ce8773014c1dc43c180a60f021dfc053077d097e028825e84c70144131425d80a20972130c05104c1055e027815682a3013c0a84153809e054a0aac04f02a9053e027814e879b01fc1e643d180fe0f42049c07901250cb62f2832c88b7178c22d44598bc6116222bc5e308ad0ace03e82b287a701fc1e944558bc61152158c07d056114762f0851c8a2f178428b45198bc21462381c71b0e2d1b1e38d86c68dcb1c6c37246ff8e4a1c8a336c7250cd91bc638c86f08dbf1c746bb40178e3a005a353c71d0dfd1a4e38e86a68d231a4c34846878d261a1a339c6930ce51b7636f86dc8dab1b7c36a46c58dbe1b12325c6df0c951bf638786fc8d631c3c35846e78e1e1b9a2ebc7310bad1bde39886f68ddb1cc437646898d121c1a37ac6890de91b3634486cc8d771a2435d46d78dae1c12379c6d70de51b2e38186ca8cff1c0c33f46518e06194234bc71f0d2d17e639685f88e4f1cac2fc47238e4617e2390c7210bf11c4e39485f88c0f1c9c2fc45d78e26)) (q (ReplayFast.packedGroup 6 0x3dce25e84c3141d222e25f84b90982222a7b8c37513153dbe1c383649edb113c0d884a8975b132c5d686ec9ed711147104f6989962f2a7b3c42107b93d960da836a9ec70d940fa836a9ec314047afcce70a313a962808ea49ebb0fcc20c846308960f8a7adc5ef0abd3d6664f84651eaf049c0154f5589a212527a9c5e909a2350a7a8c3e3083210027a7c08700553d362658a5a9c3b0e9c70e4f4b88c6119c243810702793d2602384669e7719f479d4f4783ea0e12712c6d11c493d162f583750c01082610480d09e87082c0a04f419c2a044c0ce81d28dd303241f146c58d8a1ba279fc42507c53cc62f983449283250479889469e7b07cc08581b49e77174c1964f39884a16c279bc36f033a0d9a795c5710a123caa533c4d114cd389e71381c49e6b27d42f28f269d7715c475d4f2799723c9a799c5e70b4217fa798c9491d32250a797c7270daa3cb679389f49e5717bc2aa48a5914a047452b4a098b3e168c5044f298b3e168c5474f0d8b3e168c52a448189023c324b2c59f12c93c9e2238e968d7b111c70a86bd08a93c962688a649e4704141a44f21899231da78fc0e71b01368e6d18392919b0d444664f1d86e60d7a776ceed14153c6e1e1855e9e3311ec4f54f1786920e1a78ac34b13313c4e2d08e729a67013c6994f1188f217da734ce690801070e10181c29e1f11ec4954b65844e0bdc1634b63823a080c5b1838b16c93c3623d883c92cb168c4b24eaf85f616c2324c4c10c9137c60258df08c9f035c3274db7847e36da249c1e1092514d62b185349b9b035c6e64ea781c23aba6d3c2811b4d0e861cb83a09ceb014473a4e0383ce380a6fbc4151bed359e1748d6699e309fc6784d6d85ba35b2307c0e10c1d3a662cf8e989b83078c75340db81b63702738c2f31ce13c2e0f884de9beb03ec6fa4df383ca37ca24ec449093912662588498855b0b94156472981ca1ca2392c4110e491c8e20687228e3b0b9c38e471b80a61c6a6b4c2911ad13b960258ee49e1306447364f0783ee3b52760c0331d8106060f681809b1b07e46c64f058ac63912708c2ff1c213c0e0fe8d708ddb12e43764e0d83e238320b3c04f02cd18a607986289d9f14ec767463d807218f265ac2f719693bee77d80a1003a3c0616080cf07b93bfe29886089dfb06bc1b54efb817a0f7277cc42b05f6034277bc42707851ac60d78ee087df1c4c35883ee9deb17a42ff469f8d3e00040078dfa8c17182c12f4ef382d61572778c3370f3135a601e8d689a1f0a3c6874eef872a0ef2304c60b0c1119a610d866881db03b416a831c9ddb16842cf8a069dd717cc28485549dd30dac1688cf69dcf00ec0828183027d3b9614e82d10a423b8e11182509dc3112c2544edf8bbe3b76288802a9db70dac1c44ed98a7e37a267fc22719fd3b5e17483330ca53b562118ed389461372768c0f7042916b60fc83868b5716ac06785ac8a6b13fc72285a10a693b3e2ec85dd052e08a4178827499970b7c07385bd19953b361918cb69aef14c46bb4e618966111c22a4dcd8066373227dce6109f53b2e24584d89d930cc46ab4ec799de0f02762c1e71d8711cc0a84ec18382035c0494dcd8382373275fc5230bba119a75ec3390e1d3aee284852298ff0a9c63f461181be09f416e86df1a5e1854001805e8baf086c396421f85c6184210ec21f043a175a73bc6a11a8e33b46a5800b02a1362635486548abb0ba46c445598aba17642ac4e078c62053a2c8c3d90b2137f60ef8e768287050c0c94bad8d7e1b6c25c84f48c1700540028e068293032406380c500b2015c75a83870f320dd426f8bac828f05240a3860a9bf3111422a4b5b872a37f2559c55b1bf21572557c17515652ab60b68aac82d32acc0b48aae82f305ec0bc817116b53ae6131863702ad3ade72386d89d6b016402b85f106913ace348873a9d63016c02c85090ab53abe30c86a10772001c0304ead85ba1cb26d3c1711b4d1826304825c9d570d9c1634d7785d6097234ccd770d6d0e8620283e7079a0e8434c86aa9853021c042859b0afe30a43d787ad0a1e1662754c5451cf1363617e8d8c9d4f12440d3475183be040c0ab41818302057a382c4a3198d19a61718262862301241d8430d83ca055a183c07f0afe086c183872d04ba1c1432e830d0d12169a183c307055e19a469486890c4e0c442d3430786120c1c3a885a69d4b1c4c37e85809d47015c0af802501a13a8602c8275004e034274fc5010a2d3a760f78e5e9d33132474c85d10b9a3a6e2c08d170bfd3a6626486d31d2d114e2e884530a35390625c8e4087e31c4c35883f09d2f12c426484949d2b167c73585010dc21bdc2c04e938b3a140c2c04e91813a0b5a324c1c50c9211626eac087010a375268ecd1d00c530a604380850b4616543d74c25866e30a25dbc087010a17642cb43278972178c1934b1f976e2c7c1f38b18976f0fa41f58bb6975b2eb419b8c249c13134426587e29aa310bc6a84bcb9cc213d23c8cca30c011a061bc8e48864f0c9c1bc86808eab166c30047518dae18b23a4c08701062f2a08cc75102321d0408e87488233046408b87908ea31cfc3a8811b0ea92f2e22584ac9657009405f81628a6f14dc2ef46858dfa1a12386c70d0e252c962068e08837f1cbc30041bb964a06ec5b281bf16552c965928bca9d1f10fc1fe4e8d8b3e) (q (ReplayFast.packedGroup 6 0x3cac24c868b09761c4c39086fd19463bec54289a114ba167c2f58f7c8d1728647d78a268b0b0e942c285230bea3d7423484010b0f072467b449989621c8436787130dfa132424c8e97033a17442e685871a860a947ce467d8d6233cc2f283c91e5a0dbc1bd8f391e5619f438987210dfa328c7ca8d590c9629ca33ec4b1097633cc79583c91f2a29745138a8509960e942c2859f061619be2918c6d0aee0c620e1c1c3022d125622484d10da612522e7c99d096a260a2c2c5dd1f31070e35883c90386243c1f083a51d7624247c9891a87df161432582a506de3dfc1f741c387921ac40e181c50bca1c84367834b0b9e26744c985d388923d522e7c5e50e261c8465186fd07923cb41b7864a838b179439086cf0e261bf453e8efb151e14240e2834b135507162f985df14d2110c7aa41c3879207140e1432d8b3e17a430041c58d62071419643ef86ea267424e8992865b0f241a5899d096a260c1d28ebb13263e4c4d441c58be20fbc7808cf307920dbc1bd8f391e56071433e832d0ba6173c2cf888a8cd7121c71e41c58df60714749812d06a6218a1f7c5f11e020c2c67983c906de0dec79c8f2b07de0e4c346868b0df2328c325c59f0b02172c30043ef82260c2c0ff81cf03aa067404482cf0cd61b3c37b8e9314f2127453241c5861619bc3478c99059e0a94044836503aa0dbc0ff839283871ac453e84b514620e9475d8a8f1f1e06062688a68822f06040e28117111a0fbc0e184b90bca21cc08e86070d821bb448541c3822e07140c0888d07de22942f284b90e2619c464c82a506d6179425c87270c960674443811d03850fbe2f28a91113e2a24260811d0c0e19f437286c1065a3c142e985d5151a146422b856107dd22362f28a571496240c4498a4f097a181c3728f0514a612f42f2820306160d2c6d1898f119a116e1b78f3087ab15d466b4181830227f408b845b111a06bc77e8f6d07aa0d9c43c836f05f200740118f171d3a399c0e7837d0226390478a488d822e27f422d83c9111922662b085f688b7179422d83c91f6e291439086cf193628ea22dc90314ae06bc77e8a3b054a0d9c1b78d590e6619b464c43ef88f2335a0e2c3ef038a045c4fe89df1e3212e42f286070d820e745af845b088a047444c488d89723cd21f7c1171ef60fbc7db89df0bca0f2479743ef822e07140c085e507dd06061f081811df90fbe525839d07920fd47bd8a7b1f0e111c30387210d821b3c7a08458838b3c9c08b85e5079227f47d383ef14163ddc2f286ff0e161c9c32586070d823d9c446811d0dda080c0e2890b011e287a446c873111a0c2c21785c30b36168479588a287df3ddc52b8903142a224c217808f07dd2eb623d8bac9f4f27f408b8f271f4e12e42f286ff0e161c9c32587211946181c36088a51d763eec376889904060714044840114e2242c21685a11f7b0c2c2e14fbb823a228c79984cb1131229625c85e5114a181c36086ed14e93e9e2f28a5711263aec25e872114a6328c79984cb14753c9e7bd81171e4e3e9a796c5f11e013c9e2f283c91d763c9c7db85e50e42328c3678f2d1f7329147d88a529e4f3edc52b8f27150d3ede25c84b114893e9e2f283c9149629ec7c387210d9e3854374c19d19ed045e37486b1089612a40ce89fd022e221a7bbc4bd09762232374cf77073a1ba41e489fd13ea12c42f28fa70c0e174422486e50a3629b27bbc9fd1f6e119c4fa8113079212c42f286070e4219f43678f769f6f0f244fa84430bca12c47d346e98dd20e941f046e98dd20f827dac7211c8f179c2d084cb1c8d3ec62648f328dd327f47d885e50dd22a1c7d9cebb15061c842f385a1194617fc2658a5e8dd33ec437484670226179439086cf0c0e19f41e48f779eee3a5a374c6e9010e177429183e3017a10642008043013e327c67c81c90bea11a27d8c4b113e93e8e2fa85229f330e9423386e90a1a21e41f18107019a3e8c0da4a29897612c45144e3d825a11a2718cca31c79045e25e85e50e4e192c0e18f99097a1794393864b0406070c5e58113022e132c718848710ad070e25e81c29e9b13247a64a25897612c4512419980e206627d7c4cb1f1d3c0678083649f5b132471f4fa58bd63e927d5c5f30a22177a7d4c93b096a25527d3ccb91d2d3e961ba8d429f47021c70e802a90f30dac1b382f9058121de43b8879096e255243bc4b1097a21da7d0c9a70962267a7cfc19d1f3b0dbc1b44a6389a2298a188c44b06213e6e49784bd10e90c4623183111c613e6623c81131c613e5e2f98ede9e93112c0258f489f2b168c77d8d171ce53e4e2688f8e912317c42ef488f911e12c425b8890911f28fc25e888e9f230d2c4c54f8f9df6345c7c24f8d8696268a44dc4c111353e2e1cf89d09f1313f42914f87896612e453d489b896612e444d4f858b46179c2ff4f83888e2d7a798c26d1e613e0625984b912a9288e25984bf0972288a7bfc19d06d1385e1528e169efb132c2ff4f7b835e33da7bcc5f306913dae2f18f6b13253dde2ea832c9eeb12942ef4b5f8bc62d7a7b9c089059d3d0e1b78d429e2f02640e88f4303a53c0667f834492033c0448040a38086028a780c7130dfa3bee28185a30b01222e3008d170b0106064458efb19fe0f740d781d1019e033425481d306ce176c0c08f16911700a4780488991163dcc44484bb1121) (ReplayFast.packedGroup 6 0x24ec2b98a8511a2167c22c477d8bca1df437f870b119224144548f0d061e1702464c7210dee1bfc385893b1e1a2954443c30b0b811df62588351119118067bd811b008a15dc2b888cd097217943be819d09c61fa41b3836f0dfe1ccc44385eb1dda1802443c9a313663ec44d847e990f2224401484508efb179425c87270daa12e42fdc57313e915f625f8a3088b30c142e0411b823633da0c0c5a10b81046e0d7819d0bca011408d87d10dfe1c9c39087330daa1bdc4fe818108b227bc2f28447195224ec51786bd0ae2373a22cc6e50bca1c9c36a86ff0e66111c70a8ca9092e1fa444385fb0af9071e1778364830328fc50785d11499046e0d785e51466285452586ff0e6606042cf811b038e3d144ce41c78b3e179439386d50bf219cc37f87330e16067470a83c91e8a071c471411b835e026c52581810bca1c9c36a86070d8217e433986ff0e160674041859f144e111c70a83c9023607242f8877d092a148c1ce8f111f0507262cf81c7861628d208dc5610aee17d42e085bf085a0fdc1fe839d0392071c31e84590336046c40a8305103d06062f281af0e4e1b540ce8a7d088e060424b457d8afa3b32525c1af033a179453d84470e4e1b545338496946b170c2168f7307f928ce50a84b3144f06bc4f74a238e161c2437c8ca30bfe18142e58e4c942b01144ec4a0d8b3e27de37f87330bfd274621183dc935324ec5134017802e1a541d1493b9d02168c2818e4c8fa3288c3e84939888e3292433c44719511f463e884bb096228323e8ca0f096a28fa35ec5091cad1ac64e284bb13b115ce2238e8a892b143444643a98ae63ac424a409b81360ea4433455f9ad60d9227bcfb914ad138e286887881d70504075449584622232231c081010e02d40618e8e875712cc35e42bb87562234010845105750eae014845108c50aee2318edf19d6016402d80c70b62157a0e7c1cf1119072e041802710f1026670c80c705762232022c13903960e9421b84e30756026426b8495126e240c3e88149154601144908c9308ba1184719888d08c617bc2d58c970b3e24d2022c8a3025a121c37f86db09ee07fc0ea804501d2066a271c44b0d6206bc256842309c51f4621789268b3b140c2ce858283971f440e5468f8d1e12b2345c42309bd072e0e5813982720cba0e5c68b0cd6026424a81cb1243209423f892a83971a2c04c8495126a072c49b4903899613244a541cb9146249c49581cb12591a2e481868a892b25544a6893b12ba3ea44af83cb0929073e06382c081d703ac1b381ef039d240e67b81c910cd229626485a307963242451c4bb096224e21b4c083010a0da244fc0b5017e0854744488d805606ac43c449b8e421b3c6b2849b10ae0f2c42540eb839e074c0758214839710bc1e581ca90cf3d441ff47e9933a173c4c187210d9e32a204cc0990fa3112c0d784ad0d621a3e21183df09bd19be25d8d5089c70e941ee44c787961262231c50d0bbd026626b809887e30f2c74c41cb898e389464d41c5809e34f204cc099038a17941f8846309c612ec3908ca313c6132c2f481cb0bfd161e21789f689c70e944e444638bca132425887130e42126437e8ca30d9e0f2c44683a513a50fc604c83a5038a28a44fa839d0bca132439086cf08c6138c1f88d05011207fc0e8819d092e1734273c38d1a85138e2178a0a88c70e944e841cb8b3e27da08bc4cb13c5026623181c50bca026408b81cb0b3e138c26585e90bfe1ccc37f84bb0fa61f4447b8ebb0d1616ac09b830b0d1e19ba271c5e50396167c50c89070976138a220c4410e25138e389842f0883184c7de41cb94523eca08bc5e514562a1c25d872114c2328c2658f851d762a1204cc11706520ffc040809b013205242c340998bca045c67e842d07fe020404d844106521fa42cf84cb01321c4c30985bf0ac2148c3ee868e8133045c67e83ff01321b4c04d808109c6139c34587dd03961a3c7d18c188fd3026c04087ed0b0f1a3c3458523039233e42bb824c88832a1c3f48ebb0d1e297c5418523099617a42204463838a045c26484b10bca1c4c39087270dfa328c36786dd0b0e118c24c8f850796219c446c59f0bfe18142e5888b8b9a0dbc2c18ca5054a3dfa433cebb1469118e25885e50e4e1b7439086cf194613244458f33111a10bc68284f308f205f423184690bb604b443388938ae217da446cebb1465222e53a88739aca3cdc6ac458799fa0ffc21684f308f2161c23448638be609b428485730aad11062b085a1088107160e289ee8dcb0d2c4ce468f8bba14347ab8466838b1a3c1d289fd0bca07142cf888b0b3e0e9443141c5874a0712347c9fd022e1a3c2f286e50b3e21cc445c7130e421bf465186cf0ba2286c325c4d11de917462cf83cb1966192c2c082a506de17441b4819d1951221e7a2898290e7167c431c4b51436134450d85e90bfe1cdc30988f9061617042b0834b06a6260c42686fb8be2121c2fb46e594620f2c25a872114d21b3c2e9468f87fe1a3c67b46d3883e10fa347c1c90d1711a423385f51c75071651883cb096a071233ec55b0aae161621483c2822f045c2118f0709ba0f7e0fe8366822f0ca408b41c386de3cb208bc11707921ac467981c30cfa16141ef84251e561a2c4838faf12251a2e2648e991f1e248233ec1c30d6233cc08b85e5079219f42c283df084a)))) (q (q (ReplayFast.packedGroup 6 0x14042cf8605111617fa1d0c035074102261e4830b0bc217e433982cf0112326438986e71cd615fc1ce83f90881045e67b819d1ef6011408b8f4d08862a0453785e91aca1b5439c8e3f0c06070c4d74443822e01147bd8cf7033a110c68384f9096201147a6857314da253c2cf85e509ee1bfc7968733122515ce25885e91aca1b5439c87270bfe17942cf896089f301147a6891114fe296c4ab830b0b3e17a42f284f70bfe3cb4399873b14460dbc2e886fe88873d3422184b1120222a42e385c9194a1b5439c8e3f0bfe180c2cf849586de3cb44d644439e9a244442e8a7f14b608142cf85e90bfe1ccc388873a822f33dc0ce8f7b0bc2125408b88c909de12c465c84b11aca15cc6528a3d08861df2277c8c91a0e17844ad8a8714c214042f4834b134a3cb41b78d431ab2161c399866b0dc60e7428d41178bc2045c3ee88ed09622394485859f0e5e237a08bc5e1022e12c426486ff0e421ccc3678d650ae6329422185cd0efa17fc2cf8a3a822f0c2c41184b9022e27d427785e90bd628dc27c890c9047178437f8733104638fc486c90d14be26442cf8f2d12270dbc302490d8bd235642ff836f0b3e3cb44d148238bc21c4c33886e70616132c52f859f059e39ac7528441103b02241ce83c907f113e63358733073a1b8c735449599ee06747bd84950fba13e4486891710463594258820508fe39f227cc7dd120212c440e8907122a081423f85e90a02167c27785ff0e661ce437186dd09f216f428c49018fba218447288ea91bf38fc30281c311bd23962f48d650daa1ce471f8d590bfe0dbc2cf88e19e5a2392430c7dd103a241c48a820508fe17a42cf88539d6e13d224ac5e119ee06747bd88e1096212542c3886102720d4c4ad449589620c2c272849514be214c2cf84ef040a17ac4c88f2d06de18147598392892b139418584b10bd2240424a84ef8962167c2ff87370e76184c34885c309de0e4c1b783751e5a25ca480c8fd02723eda47ec30b0b3e288c2ff85c30e661cec27787118cda1a4444644e5861612c426584e514be167c2e1870b0e2219b434888cc91c31bfc39087330d9e22a44648e3f11c23594652899b0b9a23ce7a18f2c91c3218453088d5840a11fc5e548c98992132c53048a98e421b3c37f87330d1a1c4c33888cd1c7e217c6b28ca50b9a350c2ff836f0b3e3cb44cc485f8dfe1ccc34687130ce2232442988a910bd233636188c9840a2232454c5e90b3e17fa446c30b0726392c64c48678b3e17a44fb44f78bca3d3443384f70dfe350c39983750bfe167c4d748678bd217ac4ca47e99ab2241a3eec4c91b491df6096870d890e1192361c4c90996214a347c59f061631b2300c5010b0517ee73f8878835f06bc3478e228ba3170c34884ef0725161e25c84b1148d157e25c84b113ad13de1a58fa087f310b41fc449980b6361a24ac95906a6217a1d5c3cb073e39841d586c3033a1bf470b836a88b3214c1a9894a875321e41b5802908a208aa125c5e11ec1073e4ea847f1075072e4f2847d1081072605e84de808b3dec02240eb91aa0d54430409b8e4233dc367819d10cd0266185870c808b03ac02281cb0136118c04c81cf12ba250c46d895512be178c7c08cf70e421bfc2fc819d0d9e1c2c3398e15079207220e7c1cb0136118c04c80eb008a24a40e5809b08c60264075892d0972178c67b84c9033a32e449c409981320d941b581f50356073a0e5c24b03950aee1028bca839703ac0e58926849703ac02282bb0397092c67b81a90356072c0e7ccbb00463ad40e5802b039e031c7b742bb87ca1f4415d895d128625542f1872119461b3c37b85d112bd0aee49682bb128e0f2c4a042bb926a0f2c2f1849881d70ca4075414989963cca08dc42f13c103ae7bd80eb0236011422c814905760ea43e885e5092a13dc2cf86ff0e661c2c7a288e113020c2c2c385c289ef0d2c4d244958bca1c9c36a86ff0e661ba427b414988b2046c0a485e5008a33dc0ce87d10e421bdc37f870b092a26a42c3893b150a244c2cf8fbc892b1c9c36a86ff0e661264264857307963e14509414988b2046c0a4804519ee067424a855f0bca1c8437b834b1276268224ac5e509621bfc39387330daa12c426485731f0a3c347a2898c82931164075811b19ee06740e5809b0bca01140a4855f0e421bdc2fd86010fba1252300c5f10a4622441ce84431e222d7a2fdc93b1485157e02284b913ad05260e584b109921c9c0a486d5092a125c221889089ef12642b984c9079638fc4bf445981d6046c02284f705761ba422c43a98bde3ac4284809b19ee118c0d483a9111a157c1108d710aad0aee2f780450576142444880451b9d0aee0e5850901360aea27bc5e519ee06740228fb70dfe1c9c39986d50bf613da22cc5e51f6e1c9c36a86ff0e6611642b98f8c88b329147d6898e81d73dec02280eb0fa218042b885770ac2046c2f286e90e4e1b543be845911991df6464890111e60f2c47e40eb9ef603aa2d6c36b1c720d9a271c5e713d103ae271877d013617d42bb804506ce0dac43c82f900520e1c2d68f1701d606660f781988efb046c30085710aee1584022819d0ef91f760a484cb0fb9138e30085710aee158408d80450efa067427187e88efb17943be84b90e4e1b5445488cd897215cc47648a98bca116625c87210dee1c9c36a86ff0e16) (q (ReplayFast.packedGroup 6 0x177a34fc373105d1a2e0fe83848ce737ac0c9464b8d6212e425f89ca8c2317cc2ad4601805606ac1b341d183aa07440928083005517fe041808506d511060d6844083e707cc0af40db806a036a162c223058917b60148e0e8ba715fc15745d186920d140fc815e8b9f177425643e181720f822e6c59b0b25172617e82748b8f1a2c25645c5860216d22e1c4731bf915ce0af834289f7274425644f9865e0932277c37312cd13961a4810d0bbd131e05d80b90709127665d8125065d126e092802a892f0bfc13a430785d60c1a24ac0510c2112367878928890302741fe447f86e60dd44b4447d87160e345fc44778d86216c2688854839f12040e74459920624ba224c44907160e44600444998aa0e345fd444780a61a7a221c1090bbd08262b885ef0ab5074e1058208831b07440c681d28883113c25443f9817602e41c343ef8a0216021d4c5e9075217fa1f0c0bd09c10eae2de8d1287531b2423b43a1845e08fc015432d870e0c0417e85588647159c12542cd81ce16ec1708d1283530a9416640eb873e274a044c39f139501160758045011227e204dc7910e11022607589fd1ef603ac04d808903523cb41b783231f521f4419684b5143617a426886030e661b8c735839d0cd60d4c426432d9ef603ac4f743238bc227bc7a989e4835303ac2f08f7b013602240d483ab08b21c841a586cf1306264c1e585d283532554492894d1f520dd47a9408981d6026c7bd808906463cb41b7832d075224bc47781a914d217a426886030e661b8c735839d0cd60d4c43241a98616167c0d48605091a13441d08e94865b178439087130752328c373832d1ea639ac1d0c39d0cd60e82196c94d065a257a1d4c90f14fa0f84185859f03510c8e28085e10752236c4878909123a238c2cf84491e8a0c8c39a43a988860c2c1d5859f03523d1432589928353140439987370dc619b437c86131cd60b3c2c0881d0b85022604d8f7b0a02178404480eb121e23fc48484d1088212cc2f488f2811303ac7bd809b035217c479683a906de067404489ef096628e452683ef09a20c2c2cf873314461b8c33686d10b8639ac167881d093902262f087270e421b5465183e107de111c70a849709a2022453443ef94720cb452643e194b20cb453e41a98bc20f8422183f90e4e1c8436a86f707560fbc0ce81a887df0ea41b585ef054a3ca430043ab8dca25521d0c35310a906a60448e14813704e40d48d071ef6178407587d10742026c2f88f610ac2070a1d0c90f11f20eac47f409b81d63dec68381a90bc21f4438986710dfe1a343908ca308fa223404d834f02fa05dc7b5898a81371f4442d8851013621320d4c1391ef603ac1d08cf70352067448788ff11c6242448e859f1e8a111c25984d11ab90e8668380450be23cb41be83a9065e06ac023815f069218ac14981c3891217da0d4c0eb1ef6341c67b81a908fe0d9415283ef03860e842598f7087430dd44ce41c3874212cc51c84d1038511fe26b838706020bcc1f783a1096628e452684d10d1d0fbe2f087270e261c8436a86fd194611f404483ee88fb26ac53e8a6909a238fa1d5c909103e11f41d544598696173a221c9ab0696257a220c8db121e238c48484b3088e0c8c30343f99f0212cc37243e19f22250a1d0c99d069e216a0e1ca4d0b3e070a191c3230bda1c0a0e1c6011a2e181208bc5e313b503ae7bd8045022e03ac51283a103863d341f083f90bca25841f8896287f31bfc263873314da38fc24a8d5887c3287449e85e90bca350c1b783751e5a26120e1c0451ef6045c0758a2509ae0e847a683f90386178c1f08139149d0f861e583e11541070e0228f7b022e03ac51283a11a0e3d341fc844303850fe66838a1d109e081423f8bcb0bc604e450843a194b63d342f483a112ae17946a1836f06ea3cb44cf43a19a0e2174102847f1796178c09c8a4081d7045c1d080eb0bc20fe42638a750bc211021fcc4b10992178437f87331c7e0fe2220c4b10e421b3c37f873310e50fe65108441131103ae07583a1022e3dec51584bb0bc213bc37f873311923e941fc8f2d06de356422c40eb8742045c0758d070bc2126c0e1c4e5099212c437f84c70e66215c71f8d59038620d2272c205099212c45e5847f098e29d224dc4c90962341c272884b0bd2112424d8f371a85139626484b1040a2f2c23f8a2081d73dec1d080ea87f320cc46a89908743045c1d084b10bc2132427283f9121617a46a1836f06ea2382272c4c90962178418583f90dfe1c8436d87330d9e38fc79984e5085e13cc2e284790ac232c415284f919ae29c227ccd651f3e3562272ca1f130e11060e18d5887433dec08b84e5088212ec25c8a29143223dc280859f0bd2132c18585ff0e661cdc371866d0df2184c73582cf0b020e842e144418bc211043ee890710ce2452220c5e10dfe1ccc220859f12b2297c265834b1219110637f873308823d14217890d09962862272c5e10887341c08b8f7b09ca12c426484f909f623ec4858821085e110c47244fb899212c42cf8e990796206c47a820508fe17a442944f99a0e1ba445444e589ca23dc25d886089cb13e425d8a2909ca28642f488fc89f3217c37f85f90d1a19cc46644f7885e13ea221c47f09e6067436c8e3106cd03ae3f787ed1a0e03ac6db832e87f312c42f086ff0e421ccc36786f70992) (ReplayFast.packedGroup 6 0x245e847838f0614ac2948c1a8f2f02141488ada8f0731242968c1c8eaf022c2d187568ecf14b457745a3818202d411e831c86d30da404585611dd6245406180c10b610da605a80c10b460c741b445a38b460da43abc0c1016a0c7a2d1c23d01150da63ab808b06d224543b387830182022c48a80c30b6a009c13b85a3122d1e0e06080c30b6a1ff43cf87fb0b3e0dd45744767922a030c06087598b623caa2d1c52d0ecd0da61b48759122a030c06080bf010e0204042802701060b5c26f85b109563cac13b83730b461e2c3bf87831e421dea2d1c0850f0e1ff42d187fe8f170dcc042830b1c9231543fa84c90fd51d661b487970f5609043c5408d984614b4632408b81161f6c0464757818202fc1c3408d816a0064046807087e3021c04185db09590236043808307e2176c3ab84ad01191d5e1f880870bb6020c2578bb70bde11fe23184498b561f5a1f8c0c3018202fc04380850106375c2ca84df08c612ac3eb80190106030405f8561070e0d9c061808709be12ac44c8463010a375c2ca80b50102184414a806f19aa063c0c687b308921d6c3ac875d07e21d5a224c0c1017e0e1c0408083037611fc70484488fbf0d2c1a987428fb7022c3d585f10186030405f8087010a020c2b08dd709be165425587df08c61f5e3f087e50fae158c3ed47e5810e1f943fb87ff114a1fba3f2c5630fe21fe41f887e48fc31ff43f987fb0fce0fc43ec47df84da18422d1c5a3188d1f1606080bf0bfe0e123d5c0b51bbd022e04587c50bfe022c47085290f56158c06080bf070a030c2d987b106e62ba23d5c0c3018202fc3d5838506e616cc57447678182009c13b80bf010a020c5688ac11db62b4c1b682ab86b60aa61ba8796828f021c04285968117030405f80850106051c04585f31db5022e196808d0552051c29288e1018202fc04380850106158430882ab0aaa143c76d833104da24ec0458af108e61f843b385670fbd022e0408077010624942bf8aab15ea022c5644925810a020c4928ac292771dbc3fc85670ffd184606180c115650cb604380830956030c05f84de8557030c0608087010a375a154c52511c2021c040801905520cb45548abb011a122c3a482ab07662ae2155c399081a0fac155432d828e158419645cf837a081a196c0c3017e021c012808302c6138419d85cf0c210aa60a38561055202fc19680c3018217cc19d8ab285531494470808701062ac455f8abb0922104c1cc82a905570f343558d4707750aa60438abb01022aa400c83e507d60ec455c414791c224ec49e408d818602fc26e408b83be040c1cc840d08e61244701871b1b261a74350863f0d5233b46e081a5079a054415482ab011602340a3493d8186149406080bf010e02040428027010615846ea8dd709be0d9c2ac84ab04e60a3c16b893d15b62ba457185b90f0d24f6595893d010e020c23f8e0915e22b1c57a835b185124f6043808501062b0c56f8ab515c2040c19a8e02927717bc06080b50102006404280271ab60c7c16b825092731c6c6cd8dc0924b040c7018ae08f0f1e1c3ff82a70f6123860418ac5010a2b740438aeb0186030405f8dd709be12ac577859511c215fc3f5491795de14ac56a4915810a021c6b94913897a1bfa488c4a319b1243e6ce80648d2b1a6c34a490d8bd60de40df490b8a1e164a221c443005524261a2834903f213940af4907803a0ec2372c42b0dc9240e21584231bfd0f7e0fb83de801330b46178c1f00122cda480c02f10c9028617382e305b6308a01cc039014123fe7ba836a91fb0ccc174826091f709846a28eee91f3176c1a248f78522088419d82fd04e523d620a8efe91e70bec16348ed91da30ac2948c3091db14b42958c8691cb15fc3e448e38516019a0bec16d02f605f455e48e195da124457548df83f605820bbc17703fe05e455648db881610545a8451f8a3e1ab246acb0315ee2be457e8d2d15fd23360728dbe9153089c17b827291470bc418f41f3821607ca44dce130776223e00780150e59222e2658807840a080c4034873880a10ca356c04b04a91a4e0158121065d13ee2ee84fb0951197e1b7825906890f3e4118f12856314043738518855f012c7a740f983d6020c07c8d34812b039c6d040098afe0b8420883e900120b2c0038005079e0abc33386ac80130fa4165857f05c2039c2088009012a187c32f86930562067c1e84865809a35fa430c29110bf0884139463581ea01540fe863490bb33cc72e850f09b5216e2068399077121560f38dba90a73b04700816690a31634757484f81be018a426c0d5005e35d2425c32506c120d602d805900ae2ec45cc8531175120ce2ec8348905f1afc6fc42098a12016c02c820890471ccc3718f0484570bec1158eaa892f154424b4821865e094a29ac5e70a69207e2038ea6903b0cdc6b6481b9136223a0a3c04f028d1fb60278d2a8fbb013c73b47318a621cc46bb471782d63a9c67687170026000c6fd47d180f637f23c8c03d1a151c462798e430c051c262f18e348e07178437f46f781f2354a374c30b07251b9617a8e6e8d83080c25e84f488af181c360845716be0cac1ce8f89196d1b6e2648d088db3020404383fe8dab05641a446cf8bb60442074c5f304da19f2050c0e901411b264518fa888fb11f4629839117fd1b0e2ec83468d63056c1c2454f8a9e))) (q (ReplayFast.packedGroup 6 0x21c31a42c1894633ca04ac0a50a5609fc10f865d0d1212942bf8095161105862dc852b04fe002416e80510432003400a800504362bfc17c82c1058e0b241b1831315f219dc6a386171ca6018c5838aa7059a2c3c20b81e302c10b3602d82f9084e07f431a8e5f161603c420582cd03b22bea252cdc5093f10542058b07197a2c2a161c5b90a5609fc16e816100fa01ec0068aff15f233c412e836305f20b2432e82c30d1215ec2d3416185ba0144396862d1a26086410d86d705922bfc2d38e4f1a0215ec43c409584fe32f42dc852b015e075c16e8b0b06ee2c1c02d8421093e129458181611cbe2bfc10f865d0d761a2404a85a707ca15ec1ee44a583d2078458784a315f1127e21085b9198e0f8c1f2857b0866371436b86b882c32c2c1bb8b070ac216e429580af03ae0b742528af903b2077c0f18afb15ee2c3c24f8ce3098e05841988e5704c2143c32e84fb0d760f9404a44c78312335a252c52b015e128c2528b0f03ce2bdc08584c703662bfc10f865d0d76133e2678434898f388c26347418002003468e47018a4a07c4213805b0aa214fc57e8b1105ba09fc004867b1c0a034458580f1154e1a64378cce116111a6603f84051b1d1a3e40e8af68cf70c0433ac38b1605184620386750e021a9c6a386b3077602541ca83e50c222c1233ac2e10b76101c2d3857b03ae337c2518af903c2077c5818af705fa0cec1c3461186ee168e6f88b108a4f0e54582800f06ee2c4417085bb01ce101c0298d8107ca37c21bbc2890a5216ec20383770a4e0eea1bbc5bb0a52101c1bb83bf0a4f13dc3514377801e16ec17080e7080e014c54a85270d6e352c04a8435097613342f483771a85149e1ca8b05002a001c2dd82e101ce149c18982c90a52185c32b86f100c609742b58aa715fa145401f853d852218aa293c52905c216ec07384070cee19d433d8d470d4e1aec72983bf1bee025421a8399099615ec1f28b0913a22c3a277cb010b7609e407384ef1622149c29bc6a30c36394c00380628a4f14a427bc6f30add13be17080e704f223d41498afc89c70e4458044ab87222bea247c5fd160511fe00485b70b722c2c58082f30e31115e2fe8b0e8893102c07082870b763784033443d8a7a14da04bc09703a90fc61978047027d0fa61f48acd02e22e4a1f4c17f155d0f2e7328b7c87570eac5c183eb16150eae1f683e716110aae070869905550d9e0ed846d02a90b3e08087ec85570f9c43942a9807e01c20e8cd2f0fba004c1dc41cd83a20732100c50f1eb50746102820110e1073640a8203100105e61ba84ee82ef17a4271416982f205dc0b441418e2619c4167412b825638ca06ac4bb09ed0236222845681170a9c0438081010a020c0478b3f16460f2c0cf87ae80ef01dc3ea84b10fa501de25a84bb0fc500be0af8346803f1d2400f8081004a0064013813f03a20502004c00901860f0a004c077011a002406180c1017e021c0428083048216cc26f8595095611fa004c0770bfe023413c80090186030405f8087010615842928241011609b41c38dd509be16c425582391a1e00bc3d787850f161ffa017c02f0f4a1ea43d8877509961a3a017c0c1017e0e1c154802f054e1e043bd877f0ef217842588f52805f02040428b3d005e03540438085188a2c94621414384da0a8a03bc009011a01dc2b08b2b00ba07342f781430755073606080bf00ee0e1c2ff81cd004e020c13b82ab06ce0aa61b982a886cf2f7c2968bce85570fa43ca4077839a030c06080bf010e021404185f10f8a17fc6ad8dd709be165425582ab00ee1eb43fd83731d190aae04187ef0f621fdc264837317c101de13c8087010201dc04280830b422f645f18beb164e2fb41728377081a035448041cd8f1e030405f856106ce17fc1c2805d0186021c0428083055617c41b48d5b0286375c24384df031207340c2859508c612ac22485a30f721d4c5b187b48557030405f85610bfe0e140618087010a009c59581430bde2edc1f882770b6a13841f4878311da0aac1a58c7709221e721f4c34b0f3d050e05f80b50102009400c80830bee121c0c6821302850eae3ef8741069e1e221b4c5f10bed0d9e3a383530f1d0236046800881b3030405a8081010a028618f82d6811b1f1406180c1017e02d40438081010a020c6eb836709be0c7c2ca84ab05ae0a3405a80c1063e1d843af878b0ee5022e2f7861080130da4046875701161eac06180c1122a16bc2318027018209d406180b5087a00243b687fd0fe61f64187842f15c90026004876715b102363ab83690116245406180bf010e020c26f84ab0bfe118c3f08915047a118c06180b5087a030405f8385011a16bc1208085075602843cb80d90a520a4456e40d9810e020403b8085010631045ec8b411892312c62682df03c20364029840d0b7a0fa46c040a18106021c25589150f0e1ddc2f385a101410eae2938d6911c1028604080830756028459382cb17b90eae3d382a70fd5028606080bf070a021c05087af0f52132434740a186b60d7454f848f18f1023604180870956030c06085af04f202d40408077010a118c21e87e111da1e0c0508009011a1f5c029852d081a2f4c59c8c371866036416581e307551f5e0408077010630bc5f58b53191e322c02880d90596078c20783aa801302143c1808711da0204041852b0a52) (q (ReplayFast.packedGroup 6 0x2bec0f687f982e22bda3fbcaf703da05ec57d479d88e60efa073c0e703de2bec3ce816b0feb18d455340e79606039c3fa47db8fb62bea3facaa702e22c0c3fa8afb03e2115a3facb03088e2c4414b87da8f3b18d40fe8b0f082e07d457c807b019a2a9c06e879d0b861dfa3f9c3310fe3032c42f47ef84f21f623f1c1d705da10543f18473161e07dc57c8e5b00f61fb23f1c7dd1a6601f40078aff0782149474247d9888e2c4455380dd019608847548e79160e14942a08b13082a2d6c582804b0a422082223caa7051a2c0c19a87d916262a9c06e8b030fc62c1c2238067161e18540fb86310fd7348c57c47e7871e2c0a3eccaa701ba1f6457c81f70fcb115c58147e39606154474187da888f03740eb80b9019611cc209844705be0b945808aff051e0c6e168831a8fb32c0c3ce87df160e10543ec47df819a0f0a3edc38f16011f66081807b03ae0cd43f6479d85ce0bb41708aff16062c041becd0f06fa0afa04ac05b0012034472f82fd05e62bfc57e8b0100fa086c3ce80df012a3ab2267c2eb050a100c213841b08422c3c5858b0901c2133c34c47d78a52243c1df47d580e22a9a3d7cd0f16011e9600487a5160602c405382d901f6362c38c841f08322c1c5898b090a520e643778aa71a1e1eae19d8af702e21e0a3d2c2df05da2c0458980fb083e362a3cfc2850a5a182a377c0f3052a372a353c38d1605114602c85df021a327c2284299852a0a645808377162112ae0b084aa8c6b0a54271438385fa03d40b08afb03b61eac1c180710c6a2c1400e8b0f072a09d423985251d8e05522b4c1610ad22bea33dc1610ee515be19a8af6894b17f458941618f5e00fa073c2950f4900fe078803f161a06446a0403f81ce1e7c5888161161600fc0c3c585160d058607380f10da5039e3cf8b1115fa2c4c29582eb030e09e433d829b160215bc3778d250d4e23f412e80e7160605842bd84a48cf71e7c58881870b720a6c580418795fa19ec58981870f4f333c58041878f3e2c4429582eb04fe16e4736818715ee0cdc130865d0dea15ba33dcafd0faa2c043eb8b0708521e7c588800901e201543d3867b01a11f5e3cf8b1104fe3c2458682dd007e14b45858383160a39b40c38af708da0cdc47d47d585ea03c418f47d38a823a0a3d8c0f11b951ebe078803d052201c23d6cce316111e9e0f786748f4b0e2c580479f81e233323cec0090a5a14ac5838d991625039e0718afb04f6039c58580a701a6015410f826115fe0214199833716062bdc74e8da908362c4c33b8b068f2f0e3c57d400d8016003475c475184c618dc3a847958b763c7a183c411060d1e2e57b833b16051e260b2816b02ba2bda3c3c4730a4d1e1634d86310f0a0cc419d8af702e205523c2cca7193a2c1c29283be8eeb10246bc475783fa1b2e2c684ad09c119466d38afc8c9315ec1634151802600540a8863704b9120e35086a319da34640a8801104b911c629285b28737015407980d084bf0cc419d875715ed0876587839b08d62c340c48afb03ba11bc2388d250ef60cc40b2804d01a60e34581833b15fa0a0403386190c3a194435d821d0dbe003412d421d83ba034c05e80b9016e2a5416e877505d62c2c2768729040e10c426186ff0e421c2c10e85c10a5a097a1cdcb0f0ef61a6c1cd8afb09062c2c07d84e2890713b44f2439b82ca07fc731820b03122c34274846b112e207c6e983b90d960e6c32484828f070a341dd8d9d00cd1e0603e82e51a951b9605480af080e1014204840b160e2c245878b13010e338c372870116011dfe1e18b068ef7100c0ad83c3160e104c3bcc4df161d1dd616e82e31602365457f4773871a2bea366c1891add19860168221005518460b28d6e8ad3138c0798ccc899b133421a452782c62bda242c4e315f50b36110829104e90a0e20982cd161d05d60708062807f00fc5828395007a15a201fc00901e201542038053007e15a4007801507322c241418527084a184429683b715fa0bfc33080d115ee075c0f881ef161e2c0c2748ccb16021dd431d81750d9a1212308c0f100aa101c1df846d08d62bdc58781ed030e35540f98ea30dca337413c8af905fe2c0458181e115fa039c7564283807e11e42b08407162614a414183bf08da11ac57b8b0f030e0da446f428386ee2c042db85290ad2004c07886a10d4633b4379856f04f20a0c0368d5515fa059457b8d0f08da0cc40a945698c222c4c2948e530b6e1a8c379856f04f20a0c2b48afd0a2a0884410461181e2101c29383bb077214b4236846b15fa2bdc58782ff03da061c2158ea28a4f00240788055080e1a843518d4719da346435b87730eea2c0429386108eeb03c402a82f50dca39c40688661161e2c0c0f58af71cb60cd442a47739a8e1adc35086cb080e10ac587846b09d21844580848502ca33d2308c0e70b7a10d2293c4e9161e07c406882d905f60bfc57f8afd043614b413f825c899b10543838d85077e149c58484cd0c222c3a3b3c28d00c91d861cc87230d56351c729475f99c22c1a3abc16d1a4d1d1e1cb82a916091ae6028862f0e5a1abc00a83d28baf01f42eb46779b562c442dc86890a6210542b786ef0d36349433b468984fe09f45888aa709f636ac5854677877600546bb44fb86ee2c442638aa7199a03c425544c781ce0bac13e88f4859b10342038b091616) (ReplayFast.packedGroup 6 0xb7458082e9160602c407f835906c62be42488dc10c8e1abc1e9857b1dd1149e0ee8774899f14ac175828504ba197435d84ce87bb166c10c8029003a00fc292851107ba0cc42f9826f0aae2bf40af862905d6098c0b28aa71a4a185465e8b0b00ea34e45828521120e33841fe43dd805200fc0b14023805200fc293840b00ea149402780230fb22bf4113854515fe2c4403e82e70b6e18b436f86d70d66169c2bd857f161210841ee83e508651f6601187d900fa088c57f47d985d6013c20580750432352c32b833704c5008e013802303ce076c0f28b0f15f62c0c2138e708ea30bac23985310ea11f46205841508222c2c5838b09010e1c6238bc2e515fd004e0f2804f00ea185434d800b00261b7c17482df15fa2c043778aa70e2e3a0a3b9c38d01ee2bea38bc5250aa21c1c58346a780ea018233dc1e5009e01d400080070006053c31d8d311d061a942928707160e1544589840b05da352a308c051043601f403a82810666346c68a8af90cae39d43c08b0f03ca2bdc085861100cd174e17787e48b8709f442744ed885200fc17a839b003200243148b10892b0bd46a942a182c22a9c57e82810b360ed42ac8afd0a4a0584553841502fe07f447e821f16062bfc17987e483fb197469286a50c2a0eec003806483eb06246a641ef85420a542ac41ed85ce174a0f5c7dd0771039e76c8b1081c3019c30a86311b8500fe01f87df160d01d607080e50c6900fe03a8afd007e2bdc0fc8b0305d2039c58581ed15f603940f58aa7080e07c429881ef162507c6140860883df0334065847083d700fc57b81eb031607ba0f5c0e7161600fc57b81ed15f607ec58784ed161a075e23589e4807f039c585840700ea2bf40eb803f15f603940f58473161e07f40fb8b0315f2396c174833900f61fb40b2816b154e07be05c8d4083d7039c585803f15f6039420381eb160607d457c81ef02da1f420f7c07515fa0b7458080e7161600fc57d840701ca1c5c31c41eb81ce2c2c01f8afb080e039438b85c2807f039c585840700ea2bf401f81eb03e207bc5538af9161e2c0c07084730e3d039e24a8b0101ce18e66678aa68b8719ec553449581ce105e2558aa681cf01d457e8639160607e40fa86a715ee2be40738ced1b85039e0738b110c722c0c0fe8b0f03ea07bc57d80dd092a2c1c20b8af900f601d457e805103ae170c0594417882e3b6458945c380ea2bf406582e305ba1fc224ac639160607d457c807b03de2bec06e81fd161e07e457b86a701ce2c4403a8afd03ae032c2098473092a170c58082e30fca2bfa31cc63915ee07b43b946398ff601d457e833905d2075c31c87d915f603746d3463980ea2bf431c8d19050201d457e833901ce2c440eb80cb0aba345406f87f195fe2c043f2c2d11be9039e03a8afd050a039c06e8afb03da07ac0f78af715f22c0c19c87fb0fb2359c67680050c320192073c0e700ea2bf414281d70fbe2c1c296889b05d22c0c35383bd0fc91a9e0f781f915f605ac57b40e780ea2bf414280a901ce2c3c20986a7160d039e03a8afd03ae07ec0fe81f115ee039c58146a7881e1bc2073cef315f501d6073807515f605840f687f9154d01d603a87f502f6039e353863101ce2c0c3b981ed0ade1f623f7c0e301be18d657d8161154d039e35386310c6a01d40fc87e515ee2c1c0738b13044238423f5c4a5161d1f960eb81f903ea07f457b8e5b1d862c3a353c0750c2a1a9c271c4e3154d1a9e03a86a705262c42353c0750d4e0a3c58046a781be238a31ac0750c6a2a9c147829316022c4406f86a70c2a238a353c63500ea2a9c1478b0106621a9a3ecc1ed03d62bdc6938af88d4f18c433a81ef03f207d457d87eb15ed18d603a84e382c218d457d407580ea07b457d81f90d4d01d63ff80748513151413a407595ee2a9c3fd828900e90ef6676861900cd0e0e0b88aa686fb05b457d407595f607bc58181f1161e01d41be83bd09490df657d81ef160607ac57c8075019a032c06280bf152a089c57f836d06b6202c0e988b910d612f47134289954e01d40b58289162608841de4289954e05ac06e81d7093e1fcc144800100061fb417082e70fb22c041be8afe851305ac03a87f301ba075c144805f0016347a144c7fb009a01d40eb80dd0fe635d46888af905da07d4581407584f20a2457b80750ffa138a03ac279017205941c18075154d0e0e3fb828984f20e0c1448aa702e2138a3f1c63b0d4a0efa1c1c2790172032c139801d0706059403687fb154d0e0e13c80cb04e6007405c807109c50a263f2852504f202e414485410a8a2c4c583838302ca01d21c1c41501720aa4582833102c22bec3f18b0b070619ec58147e3882a0e5407287e307762c0c35081f503fa33b472d8855161d0a2658886ef05122c023f2c2790172032c72844e38196138c5888e7909c62c442a08b130fde2bdc0fc81fb0fc91fbe2718b110a822c4c2a28b07082a1fc440e8b0f03fa07c43f78afa903b2c1c239852503ae0cc40aa88158c761a943ce44e3851a2a9a1dec0cb04ea150424b8b07077a2032223ccef02a90ef658880cb04e6056c57b83bd08e62c3c0fe81f115f6111c37784e2877b032c139815b15ee0cc413a852503ae055431d8ced0d4a18643ff8aa700ca001c1de47ff82c21bbc24247fd81961ff40ad88608ffb02e403a47fb82f6))))) (q (q (q (ReplayFast.packedGroup 6 0x7645878afb0856109c0b08b13160e2a9c29881f0802b100c05e818715fa01440858af900f601ac059862d1a9618bc3218d191a8e1abc16c8b130b52108458385310c8e00546bb82790d120c7c580464788060eea2d4c10b15f201ec0358403030e2bf402880b30c8618bc35782d91626352c6a380ff00522c2431c82c706b237042d4463996122c4c201807b00d6014431786af1a96351c2bd8e29072e12442d4cb0f084e2c1c298855387320eea1cbc40300360f4c1e8839707ca0ec458242d9880603fc0148429085610945838b0f161212446e0839905b10d060c38afd00a2042c57c807b00d603fc014836f03c20d041b685a90c8618e42018429085610943178b07161e2c2435784911b820e641ad855307a518e62d4864306820db40858af903c20dbc0c38afd00f604340358025005200fc31c85250a8e10f45838b110c92199457f8eab0c8e15ec2c68b0f1612104c24886b88ccb078403580ff04360d6c2eb821f034e103432a848b161234a41f1857b0565192601f827f050a2c041cd8aa68c8f1b2c75546398b660d022fecde9160d16a61a0836d02162be40f0818715fa014403d810d00d602cc2d48407080a2c1c584854719c516a6086834102162be40f0807b00d6061c57e805106da02cc0128021007e100c06885a9161e2c2c7318d9f0fb516a62098b070a8e37a21b6c021004a00fc069807501a2107c58543418042009401f8b1306da034c03a834101a1154e2bd8eab15fd0db6589836d08ae061c57e810b15f201ec0f085531bca2c1c2988ed70ad31a2414086391601154e20a84110f5a2c1a1b6cb13030e2bf4028810b0a4a154c2f9836d093e2c4c57c81e100f601ac05986430bfa2c3c48181e101fe00fc270848b06e6069a1b6c10b15f20dbc0c38afd00d600a47558aff06660db22a9cb1302162be40f0836f030e2bf4028807b021a01ac07f80290bbe143c7558aff04360d6c2a982b30afe2c2424f80b30c86069c2458cdf08ad154e03d806b01fe199469486430c4e069c20a841109162c1c6798b0886db07841b7805100f60a941ad866906da25ac32b85a51a95061e01f818702b20cec581838b071a2c047688afa877b398c07d848486832c2c20e84568457105413c8299154e13bc14b860d0a522c420c3c10d005209dc0c38b0703df152c2a985de830f043401482770a9e2c4c292827302162be4035818703de2a9c1a0822b03c62c3c20e8b0b1a1e13ba1a0c41501fe00a403a80df16162c0420c841d052e2c245878b11073212441dd87610d3a2bfc31f86a91b820b661e983590c9108ae2a781ef154e2c4c20a82790a4a01ec30641ef876a05840f78484830f043401482770a9e2c4c1398021004a00fc0688187154e0a6407a8b0a830f0094010803f01a2034c086802904ee153c589841504e609e4292810b15f201ec035860d004a008401f80d103c607645878afb1cc639bc277406b80520b640c3856916260ef413b806b15ee04342a7406b804a0b64010803f045615a45898029030e0ef413b85a901a21504588827306822c1c07f864700d62a9c0b88295807e3b143bc406b82c20a5407a806b15f62c04585816d0b7a21223abc03f10aa1de2323c2d90052061c1de827704e609e42928341160e02c4053863b19da1a9430c83bb000e018c4308aa689c72c2c73180fb01ea2bec5808aa702d6238a1dec56916260d04583822b030e02c407f803f06620ef429285a90a9e04342278af709c22c3c40a8854877b0cc40c380ad014e0b6407f802904ea09e47418b0105be2c0c19d8af709c605c41de814e8ad30d04583822b030e02c405382d90052166c17682e116062c042b48b090732343c19d8af71bfe09d414a8297154e2c440b885290f0515a61768b0305b200fc1c3822b05ce2bfc2c782e116020bb4581859b06822c1c0c380b1014e0cec19e8af71d0614942aa86470ad22a9a323c17116b63b9458243418de2061c1a0864716260b9c1708aff057e2c021a0c187065e0f241a087179626191e2a88de8868308ac00d80290b360b9c7148aff05720952115c18704562c4c17382e115fe2c041688cfe85cb2c3c6e08b0882af0d040ab422b830e0b6407f80290c8e10a42158425160e2c3c58482e504ee0cc41158af708e621541a0ccef10b508ae014818705b20b9413b810b021a0d0419d8b0304561c5a172c64708522c1c2128b09073210ac5878187016203fc29283bb0d3a18fc17283591b82153c0878af885cb191c2928425161210ac5878429160e061c16c80ff005200fc1638aff05ca2c0c1c48d8d0662380c57b4647830e02c405382d900420094014803f01a2191c1638aff05b60b945808b03073603dc5538afb0b5e14942a085490aa22c445838d0f0662395c19d87ab02f60a340878af7000e35d457c464785b2061c32385b50a9f15242a7464786b2061c16c80ff007e0434227810f15ee0f8c57c8b090b6a14942a88b07127218a62708b0e830f0b6457e82eb162618a42d88afd05c62bfc1748b030eea0d8c31482eb162600fc0c38b0f0eae113c270418795fa0b8c57f82eb16261634584857b05d22c0c3ba836315f20d6405880ff0922370432386af07a60e640c3477595fa00fc1748b0305c6387c57f462995fa0ba458182d9007e0e141758b13084a2c242148b07073210ac58782e315fe) (q (ReplayFast.packedGroup 6 0x1ac07f80b319da078406fc855161e10ac3ab40958d9e15542ee811080df01bc04a81e11605025600a8af7009e025418683c515fa0dc457c81df00d601ec207862d0dae189c31f85451622154458980df04d61494037833101fe00fc23f838906b207bc22781a70b4e0a6c2bd8cf309c20b92207c0df061a0f1457e826b0042009401f80d300ea034420d8b0a86e3043c0f74307802a0cdc57b40df80de005457b80df060d0be617982f916022bfc3f7827d0bad037e03783310052357c454827316022bfc17e87ef16060dc406f43c5802a2bdc19b806e872f0a0457e4383802a2bdc0108025007e0e0a186c30d09b50e0e6ec80fb1606362c19c8afc86bb16ec6dc8b12868300c403a82ab08662c241f28704867f0d8c57f430d80de0cc400a8af70052033c13b8307866e2bf2037c3c3084e2c3c00a8af70806079c20d8b0b00ea03fc0358421161201fc3f68165017a006c037838285870b0c031430584fa170c161c00504b509fe14287410ca5042e31b866881bf01f400a8af700d603fc012803f03ca037c580810b15fa0bc41618d8b073603dc5538afb02d607843f687d10e2d078600a856e82170b0c00a8af70672086c06f8b0103ca01f4027806b0042009401f810b0cc6352c159857b0b4a2c4c17a84ed01a216d455380f70a7e2bec588816b0c92348206fc01515ee079403e804f00d6037c57c81e1161209fc57e83390586042c6a5838f080a103c57d8b0b161e38340d68cc084ff09fc161c42708521faa13fc0df15f2043c0f783c483c3037c57c810f0842078457e81ef09b5078621080df15f2005457b81e500fa013c03580ff04360ce408586631a960acc6b0857b060a0b0468a8b0f0cb21354676830c8217195c6d8866881bf005457b81e506de0a9402780ff033a037c0d3848b0536078457e821b05862c24679857b11aa124c13f80e702150b0e07f801515ee079406f81a700d601f4245829b03c22bf419c84d3161e013c26d8525060e2c4c38087968537109c2108b0f09222c220f0c06b002a2bdc0f2804f054a078473d86d7034a2c4c26d85250a96151472e8b11161216e42bf85a683c3100c08581a58aa2136a085c4031626104442e8b0881bf005457b81e500fa013c03586430166025620183c280a3191433386410cae086c19c82ad060a096a00ac095162607842fe8015012a2c4c17a8b0105fe2bf413d830116060bec57f8ddd002a025458982ff15fa01440858af906022c0c17d8aff06b6086c17a8b010fde037c067807b00d603fc32a86571a5218fc6a582b3034e10342bd81a483c3005404a8b1305fe2bf417d8aff04360bd458087ef06022c0c067810b15f2043403585250a8e10f45838b1104fe199432d825c812b005404a8b0105e60bbc1788b0315fe2bf40f086550536149419986688537078432a8015012a2c041788afd05e62c0c1778aff05362c1c199871c8537005406783c483c3042c57c8015012a2c041798b0305de2bfc1ad82f115fa086c06f80cf00d603fc694863f0566069c2bd857f034b122c1f18b08812b005404a8afd05fa19d204ac0150176006c04a827904fa1f520c3c4fb0cee2c2a071cdb11b1d025624f80510fde037c00a810b15f201ec086806b0c5a346404a8b0301be042c57c807b002a033c1e18b070a623b5a04ac7ef019e02ec17c82c315fe2c4410d8ccd1aee2a9c04a8b0681bf005406780bb02162be4086806b0042009405280af03c607640f08b0f15f62c0c66e81611ce20bf45898aa716022bf413e809511ea2c1a04ac03f012a150c5884015802a1dfc06f8b1301c60094010803f002a0344069818715fa042c57c806b0a6210540d28afb03b2226a0d2c0d302c223d455340df802a16cc01f810b021a0d04581829b01be2c242928547034a2c1a06fc5890b1a037c2ef429b802a16c20d2c0e3004a008401f801501a2034c0c38afd02162be4035840d1136076457d81610c122a9a071c025002a061c57e810d0c922c440718543160d038e012803f002a061c57e80e316261a24580839b0541038e0868015004a061c57e8649162210f42d940df867e3b6a00ac18715fa01440858af900f601ac07f8a950806037c00a8aff01c60e5c5838569162610ac2128b0f1612078c24883990166352c31786431a8e1abc6e081a50c8e216c1e6835d0a5e14cc14d439781c609e40c38afd01be005457f8403017a01440858af900f601ac213842108522c3c5848b1303c6124431786af0e4a1d1c150c281154d038e0c38afd01be005457f821b080601440858af900f6043403580e3160e109c2108429161e12bc5848b1303c612442bf862f0e5a18e4357852b11a60e5c2bb8b1081c7061c57e80df002a2bfc10d840300a2042c57c807b00d603fc54a80e3162610ac2128b0f1612078c24883990166352c317872d0c86351c357852f0a6637040d2885b079a0d7414dc46f1b2d038e10d840302162be40358d770a6219742eb86a503c6191c587839908462c2206fc18715fa042c57c810d007e01d41b68b0b1626106c20e8419160e2c3c2578b090a6212442b480e3154e037c06e8b0115f607d458682a113e5038e57c807516161064584841d161e124420d8b1301c636ac2ac40e382c22bec0718b0115fa01d4585841b160e14c414d88d0802b100c0c38afd02162be4035801503c6) (ReplayFast.packedGroup 6 0x3e40f28b0309ae07860d88384835710ac785418788462442085c00d161e014457c803f00fe3b5458440f9809e1fb4317862506621a9400382770a4a1c1a06fc00d161e02540288af900de2c1c00a8af7009e01ac07f8021004a00a401f8b0b1c0a107457d80d103b603d4553816b09b2122c2518b0900fe0e6431386df0c4a1aa430a8031079a138c58283e50b4502560108025007e034c03a80d1083a2c2a006c00d15fa037c19880950fde1eba04ac05115f2025406f83310052003457e82fd04ee043c2a78d5715fe01f4589852504e6005457b81e700de2c1c239804f00d603fc0108d2f0c5e08ac3528b0b0e362c240b680f915f5037e0068afd012a0bf400a8af703ce01bc583847300a22be4087806b01fe00a442a863b0d4a037c6a7807d00fe003c57f8b0907820d8c2928b6504ee163c19e85de81bf01bc58380290fde0db406f8b0102162c4a04ac00d15fa01bc5838021004a00a401f8b0303c2025406980750fde2c2c580849505e22c4c06f810b8a521494588829704e90256581806f160e03fc00a8af703c22154698800d15fa079c239804f00d6353c3c08aff05ee068c252400d860e0254580806f160e061c58985310216005457b81e708e601ac07f80df001a353a085c06f160e005457b80ff05de0bcc57f8b030672042c42a4187812a2c0400a8af703ce01bc583847300a22be403580ff007e0bd41b681a31a5e353c0c3816506620ce457d8b0301ee0dfc0d5820c8347014457c802900fa01fc57f81a31611061e04a8b0105ea0db400a8af703ce01bc583847300d603fc1354095802a2bdc0f3806f160e11cc03580ff0fde061c553816115f60254589826304d705b46974263805201f403f8aff1612098c2c688f2812b1fbc00a8af703ce01bc583847300d614c4344809484c7014457c83630fcd061e3f78186834710942c682c703620f8a0c3c01515ee01ac0f38da6812b384c44783c080a301440c38b13012a2bf400a8af703be01ac012803f05ea0db40d1839b1b4e2a9a0d1c1871626005457b81df00f601bc583804f00d6100c212842b0c5e2c2458786a5073211cc1dc4051802a2bdc04a8afd066e2c04028809515fa01bc583801515ee0084012803f03462c0c1318403080e0a0c0688e63154e1c3c57d426396021fbc0c38b13002a2bdc0ef807b00de2c1c03580ff007e353c2398b0f0856137a0d1c0510fde061c589809515fa005457b81df00f601bc583804f00d600840128029007e098c313871f05ca068c31f86a908e62bfc1ac8b0f05b20b1c068857b0b1a2c241cc83d309160f82131c06f160e005457b8021004a00fc201840701a22c2c07a8e63154e3af457d40518fde061c589809515fa005457b81df00de2c1c03580ff007e033c18082fb16062bfc19c835b00a20b940d38413091618a20c3c09515fa005457b81df00de2c1c0358531082a09ac14a8b010fde061c1318aa706720be4581429584d6033c0378b07012a2bf400a8af703be03fc01f82ef05e62bfc581821b06b60ce43a8871d161e195431f8ecb034d09ae0378b07012a2bf4298801515ee09ac19b80de84d7005457b809515fa0cdc131c06f160e105400a8af703be01ac03d804f0c5e1a943168d19012a2bf4298825f9b92098a06fc06f160e005457b80ff0042009401f80d300ea0344585841d08322c3c7018b08812b01bc583801515ee03fc0108025005200fc04a80df01a601d43f78b0b16020bc46c584951b3e09dc13a841916262c3c198829716122c442948e0281bf067412f801515ee037c17b82fd05e22bfc5818b01066a0b9206fc0df162601ec00a8af703be01ac027819d012a097c0598ced00de2c1c07f8029007e09dc13a8331045621540888b0b161e113c65f40df80f6005457b81df00d6013c0ce809504be02cc676806f160e03fc01482ff04ee0cc406f425f80de2c1c00a8021004a00fc201841508262c4c58782ff01a2044422783e0812b06740378b07002a00840128029007e09ac17e830d04be2c0404a82730662044422782950806104c06883e1161d0a5600a8af703be01ec03580ff0fda34ec0b68634812b067400a806f052a0a4c04a429586e22c2c0ce826b05fa0c3400a8af700de2c1c07f8021004a00fc2a0841f0dee2c440688afb09c603d430a8aa70c6205ac14a437184da067413582fd061a149400a8af703be01ec0378b07009e01ac203822b0c5e2c4c352879d1e062c3a12fcd0f00f6005457b81df00d6067413582fd061a013c0378b0706e22c2c20380b319da03fc01f833104be1fb457d81651da10dc60ce826b05fa01bc00a8021004a00fc07d8495012a0a5c6f3430d8a4a01bc583801515ee03fc0108025005200fc06980750fde0db40688b0b1602025420e8419052e357c5878b090662380a135c015033a1b3c014826b16220c343f78370861b09ac5888015033a1b3c014830d06e32c0414b83471abd0c36581826b1622150458981e100de2c1c20a83730347005457b807b03be03fc03587ed02ca013c313863f071e068c57d81b904210b9600a8af700f6077c07f806b0fda059402786270c7e376c0dc838f04222bea135cb03033a01bc58380150042009401f8561012a0bfc1358403080e03445858e6301f62bec3f38b0084d70054037819d0ac2025417f836d15ee077c03d8b07009e))) (q (ReplayFast.packedGroup 6 0x186c30e8b050de61aec2b584350866145427483e5075a2c3422e81ee812b025403141d1845209d204ac021162600240db8aa7007e0bac02e80d100ca136c58384150c1101761758009036e2a9c01f80cf080601743048b070e32109c2108b0b161e2c242db8699099e078c0f4821b15f22c0c57f8363057d01760db8aa7001a00fc052809500ba1a8c0b28d191b8e0572010c009007e0bd401080d080c73a0c57e4021807e00240108b0b036e2a9c2128b0908522c1c6c286a50c3a1a8c68c8d4700fe10ac587840300ea0bd40e88afd03d605cc03141eb801a19820f0c2211cb107460db8aa7007e39d43cf8d7b1605058617a831e801f101c0ed816f08da058400781d082c305bc0b041b789561e9a0b0c1db08da07aa0a8c4071b5902ce5838afd05ba014c03a8403017a003401f84fb162610942158b09161e01fc1cc80b3113618b436f8d4b0a5a346430a8d4716220ee43c383310586333455340b3801a00fc0ee81e715f62bdc0b080b3154e216c35186a51a32187403382c302ca05420d1cb01044210845848427161e10a458987ef001a09dc13a8279030e05fc20b418783ce07a43c5417f80fe0b842018865005a33aa0b9c28d0fa62c420a9c27d05ba1fbc006803f0c2e195c033830502ca05cc0a8c33102b9042e588853f162503fe17f85411d41037606e86d3085a398c24240df8d1e2a9a06ec41f01f610fa054c5d315fd029e19d848e80bb015c06e8afb00ba1fbc5808075161602a405380d3007e002403284950e32367c04a8b13160e2c3c35185291a321bcc059828d0fae15b401680050a2a097457e8221051e2082059c00d007e11ac0af81891619029600487ef160201d4585803f00ba019438c8b070152029c57b87f9014a11cc5878d9f00b20a3457e852d066e07f413040a58ff22bdc00487ef160201d4585803f00ba019438c8b070152029405380b3161e367c20e805915fa1924296815109060eea059c7f915ee00243f78b0100ea2c2c01f805d00ca1c6458380a9016602543ce80590a5a2bf2059c6a10d4a33b430e8ec500061d9a032caa70fde2c0403a8b0b01a6033c17a82f105de2c4c57e8aff0a560a1410f865d0d4a01945838e5307320e545848b0500df0fcc21c4065954e1fbc58082f115fa0a1417a8b130a560bbc57f821f1a4a185432e86f50cb219fc1798b0300ea2c2c06f80f902ca0ccc03783570ada01941948515005a02cc12940f9801a00fc0af40df95ee1fbc58082f115fa0a1417a8b130a560bbc57f821f1a4a185432c8ced05e62c0c0b88df300060192037caa701ba2bec0378afd066600243f78b0100ea2c2c05480d304f200fc02b8495162614ac47e86590cba349433f86a50dea185404a831503ea2c340bf806506ae15b40fe802d06521454583825501670f746624095807e034c03a8b0b00121fbc580849516261c640688b070832394c1cc8b0880df00243f78b0100ea2c2c069803f00b20bc424a8d9f0fd501b6178827306762bdc0b8806d160e09d4292803f072a01bc58987d116b601d46f38b0a80df149402c803f0a822c44037800900422c2a037c075080e1eaa036c2f104e60cec57b82750a4a0164006803f092e0a245898b110dde002423f8aa70e3200ac0b8828d161600b435384f70c3501ae20882fd1cf21a6c29285450aa62c1a028c1b715f1008607d8494802b100c01f84de801b01bc583805115f20034209840d161e3c1c584400d81662bf40068b0f00de2c1c01f801500ea1fbc04a8b0b1602033c1c182f505de13645898aff0a6219a46c480de802b01bc583801515ee02cc57e800d161e01ac01081db15f605840d58aa716260a0447a4021802a2bdc0598afd066e005457b800d161e01ac07f806d00422c4c0d181ab06fa1fb2010c06d01662bf40378b07002a2bdc027806b0a6200846a58d470cae097a010c00d161e014457c8021004a00fc03f8b090846128c1f080d080db0034587805115f200fc067806d00fe3b4c584406d81f22c0405d80b315fa005457b804f00d603fc00d8d4b0fda195c0b2810b16260bec57f8d1504f209f40368aa6821701bc583806b0a621a2413040f981662bf40378b07002a2bdc027806b05ea0bbc5898aff0a6201f412b86688167003458780b305ee2bfc17f8b1300fa01ac1788b010fde005457b804f05fa2c0c0f2862f0d5e037c067803f09c1037e0288af900de2c1c24584a30e462c22059c00d161e014457c810f002a2bdc03580ff00420094014803f012a02cc06f8b130a9e068c215827701a20cc46a781e5160607841f040df8166037c0068b0f012a01bc583801515ee03fc014810b154e03e429283bf0d421a94676861d030e09cc198817102a5061e00a8af704f2052e0b8806681f3042c553806f160e00a413a8e8309dd02ce06f800d161e02540288af900de2c1c00a8af700d600a407c814b01662c4c0858aa702d62bec0c38b0900fe183c115852504e902ce00a8af701f2052c0a6800d161e02540378b07009e01ac07f81a3085602cc676875681f3037c0068b0f012a014457c810f002a2bdc03580ff005203e4553816115f6076c0858b130a9e068c13b83310fd9042e0288af9021e01bc5838029053209cc13a8e570a762c443778377160103e60378b07002a2bdc06f800d161e02540288af900d603fc014803f0216) (q (ReplayFast.packedGroup 6 0x18e0038005160e008c2138b0f03ce2bdc006803f00d5008e002877e800f018c0028b070042001c57e82dd036e2a9c3f7804d0046352c03f86f08047001458383c30cae06dc553804d00421fbc031800715fa0b740028b0708422c2403f86270c7e09f406780a715fe00fc0118b03070e387c198835906c6096c57c80110536069a053c063000a2c1c010800715fa0b740db8aa704fa1fbc026803f0436175c73d85250cce338c6f484db16122c4c067857f05660dcc6be8b02806300c40ba405181ba0014583841b1b62014203ac1db15f5014603a8b0916260014583841b007e016c05480a71cbe2bfc2bf800715fa086c031802105ba06dc553827d001a087c32a8d290d520acc1ac843b07ca0f4424581a100a102a6010800715fa0b743f78075161201fc0db8aa700c60014583841b04fa038a053cb03083600fc0f4877880eb00143af40638806018c5878409087e2c2a031c0051dee2c1a002c00d007e0014057806302be1dec0b14005800e2bf40028b0b00ea008416e81b7154e09f43f78608814b06240af40758a6201be06e8b1280c700840038afd036e037a002c3b50042001c57e82dd036e2a9c13e87ef007e131c059840716261824292806315fe021417d80d100ae2bdc037873d009a1b7c6a588651b7a185432b800500ce053412d406f83ca01d45814063800e2bf40db8aa7004209f416e84070fde182429284c716260ed4059800d0436018c581830100de01d457b8de30106021c57c8b0903c607641cc8b0f15f61b342e281530af6198c35582b303420f4a03ac1e71b722c3a037c00715fa086c03e8407036e2a9c01082dd04fa1fbc026800d007e1b7c6a58dbd0c2a195c033825b02ca05340374063800e2bf410d807d080e06dc553802105ba09f43f7804d001a00fc03186df1a96185432b806704b6059419c806f82be2bda031c1b7154e00840038afd05ba09f43f7800d007e079457b806304b6349430a806700d705940af4063800e0ccc57e4007800e0bf4581802387160082003c059004206dc553803f000e2c2c69b8b0900c62c1c143802280c7001c5858059007e106c0688009162215146624023800e2c2c02c803f00462c3c20e80d100122c4414987648047103403f80071616016401087ef036e2a9c0118b1101ba2c4c17080630c1a149473c4063836e2a9c006803f030e07a40f38b0315ee01ac0ae86151991008e01087ef036e2a9c01f800901a2107c58985290b7213dc29b400780b2008418181b7154e00fc0038b1100120a2c068802303462c1c1bb8b13044210ac2128277161e2c24198818700c62bdc032c33b0ce9018e239815710b6000c0f54023836e2a9c58880210b7a0a2c3f7800d007e008c5838551084e10845898b0f1612231c136826702c6018c0bf40238a4a06dc55380210b7a1fbc01f8377162610ac2128b0f161236146a386a50d6e187439488e315f6059410a400780420c0c0db8aa71d522c1c73c85250a822c4c27782e10b76008c14387ef036e2a9c0ba802d000e00c43838b050d461484110867904a20b2418940238b76101c0db8aa70fde185430e869b0d761332010cb0100422c44032802315fa1514741406383ce2bda011c1b7154e0a040378b0b1602019402d8023036e2a9c01f807515fe087c32a8d251a52185405280631612021c06882f505e62c4c581840b0c21018e03a8aff1602008c10f86551a52349430a80a500c601bc585806500b6008458881b7154e00fc1e484050c222c0c17980d10eda14e429f8599162615fc3b740a58436018c5808065019e10842148b0916260c5c0f6407580c6029c580406396020084031406f96020084588829d007e00845888065083601bc57e805b1b222bfc10d80dd1626008c18f831905e60b2458180750caa34a40f682ad16122be46718b1312160b0422b4075836e03e4553406f852e0bc42a28ea080cb0084588806515fa0a5c4514065960e0084588806500ea02a4584806f160a0e5406e8b13012a0292054cb07004201d406e8b13082a2c44011839907761a740528d2904f20c7c18c82ef05922bfc10d81ec814b1054398821b015101d603a80a515fd01d6152807516122c1c585806500422c4401f816115fa0a5c76780ff1b1616644728b1282c3008c0db8aa71b0a1a8c68c80f98502087a03ac0751615029617782d1063901d6032803f010e362c57e8b0700460294589807510a22bfa03ac407036e2a9c03a82e303e1029e177831a814b06dc55382eb050206dc553807511e902560db82a080cb008403180cf063d018e14e8b1080470084588829d004501763c48afa80470584589802315fa14c45838525078d008e2928e828043008429280630042002401f852b0a5a2c4c58382f50931008601087c30042016402b8f790042016457e80571de22bda010c1b7154e0a340108b13001206dc553803f00462bf4175805d1b22034457f806505e6087c5818d250c2a019c0b280f915ee079419c849f04fd008e04a80211626002401f8d8b0806008c58381f51616106420e87a516122c3c68781b7154e01fc0c3860d014e02920fac1b7154e002400682211cb22c140a8803103d71a9430e81748047100c1788009001a00fc38c842708422c2c5878b0903d600b4675826f004507ae0db8aa705e2002401f8719161616dc03a81750556) (ReplayFast.packedGroup 6 0xdcc4254141824604c401540d783b2035a08bc4130f39003e072800e821705bc1b340ff8bd23df207ec4071ba503e601e853c81ef089428f40ef80aa1e42075c9e3099627ba073cce1197a0ff2071c0471a15035e06b85ce80bf176c1a4402189fe00842b186c500bd0386265871081bf390c360401789fe141c00b40dd8d4a0542068c44b0ef902de2f18e20814b029464e836481671a4c097832e811f023c2618140815f178408b40ab839e072c4ec40a988c20122053c34706920bf40e840a585fa09da04fc32f025e18aa04ac4fd0b961d542c9407f800e155a010c47b004101f61b98d5880eb03ac4f04073963e2ed2037c355069a20c2036c01d005204fa024c049076501ae153859c80cf160c342835e80cb041c0da401b8052006c1284063807a01ca030c42f0b7d017e1cf851680bb29742658a7880a3232453e404d819e164c1f1403f807e2e540b88ace807f05ec0b68abe8063032c13a402d80b20782011c17d07d10086222839f097e115200ac02b0a260af4009c3d90b2d00361fb83ff01de027a003c5d9068900161ba869e800716ac2d984250b2d0006001833100422bf468781b7002a00040038004800706dc00a8001000a000c003cb0101fa0b84037400380422bf400280b7016a06dc553800d00062c0c110828f0045000e00280fb1616008457e8003000e2bdc0db8aa7002a2bec0b58001016202b406982ed0cf62c4c02f86150026381a010c0150002003417482e316062bfc0108af903aa06ca010c00715ee001400181b7154e005457d816b01a60382001c1b7154e0e5c00081b7154e000c58182df05da2c040b98b12802b000400280f716020b7416f8afd1606000c000800501ee2c0416f8b0305b62bfc1708b1305ba2bf405880ad000e2bdc0db8aa7002a2c1c01086150f0a11cc0d58b0e804300140db8aa7000e2bdc069814a802b00041708b1305ba2bf400280bd034900060038af7000a034c0db8aa7000202bc00a80211cc5005657d802d16020054002838f07f22c0a016c001015e001c57b800501a606dc55380fb161600860108650802b000400a8b07015e001c57b800501a602f405d80b5036e2a9c198802d15fa00c42058b13007e03dc57d816b1a421924073403f80020cc40168afd006210b400280b7036e1b9407e4031800e2bdc00281b7154e2c2c73180fb15f61c3c580402d800a00841de8b0a80430054583840908162c3c58985511bc900562098015161d000e002822104f202dc05a81b7154e003472c8287160a01b45804001800a02dc05a81b7154e0034001802115fa000413c828716020884011c1e100da2c12000c00715ee06dc5538171000e2bdc0168075005a017430a869b000e2bdc0f38b0f0006008457e8001004600c458380051cc602ec05b80b5036e2a9c006822103c22c140a8852504ea13bc0d58b128063001c57b81e7161e077c57c8de5094207ba016c00300422bf4000800501a606dc553804d005a3442000c00715ee001406980bb036e2a9c01f807d00f602ac000800b15fe2be402f83630c2a18c46da814e804306dc553800715ee05c40188b01012a000c0038af7000a02ec0db8aa7007e014401081df03ce076c57c8b0f15f6398c02e86150c3a349435d8061160e131c5898f0306620e1468a833e80c300140038af703b62bec73181e7161e077c57c8095000602f405b80b5036e2a9c0068061160a0d042de85bb02160d72030c04b005608646d8825c80bb001406981b700ce2a9a010c09500420012028c00715ee001406981b7154e01f403d80ab15fe2be47648d208063001c57b800501a606dc55380f715f6076c6d34023800e2bdc00280f715f6076c010c0d3036e2a9c0268dd08007001c57b800501a606dc553804d160607940118b0101ee2bec0b5802115fa0ce42ae828500062c42010c023160200846874023804206dc553802304fa00c41108afc8047001406981b7154e01340038af7160607940118d4b0cae1b7c30a805115fa0ce4182405180a200b60168221000a02dc05a800d005501460038af7160607940db8aa7009a00140698d3f00470084581800715ee001405b81b7154e003403e807f0002002c57f8b0904460abc58280310046185431881711be500c600280bb036e2a9c13c827d04e62bf2011c00501a606dc553800d007e00c402f8e6300b900865818005016e00340118afd004201f403f8aff1612089c02882af16090146010800b00020cc40038af703ca001406981b7154e014458080f715f605ac68f806080a30084005800715ee079400280511cc61e5a028c331000e2bdc0db8aa700a218c40b8814e80a306dc5538615050e00c2010c00715ee07940db8aa70662008469d8b008007014436f87ed0c2a000c0304051800a001c57b80d3036e2a9c03e800b15fe053c7728ced160a186469c4023800e09641a14007801a00fc0b180231602001c0328afc800f008c5808007160e003401f816302be059400280d3017a06dc553827d00ce185426f821c8047001c583800d007e058c0af877b02ca0cc400280d3036e2a9c0108b0306762bf414080670c2a34943058005017a02ec2988471162500863b98004800f001405e83c2800b06dc553800d007e00840028b0700a22c2c0038023084e10a45878b1303ba079c57d8af700c6029458684e90891)))) (q (q (ReplayFast.packedGroup 6 0x2d241c88b2e80970a4401e807101760b3402a8063016a08840b981ab0f62333c06980f5066217cc29d8033015a012c03980db02ca01e406e8b69182e040420a87ed03ce02c460a40dd80f20a440318165044200f40b9833100e203d40698ccf03b60e446348b75082a0b3a06dc18f18ce0e4460940ad844214840b0825280e7012c0198055007a0a4403880bb059a018c05a822102e606ac29280d3199e1ec431e8073015a07c40c78391166102b611082910c7a00f40b980630f62333c03880d301760b342928033009601cc2038055016a06ac29d85f302ca0cc403c8091015a063c1c88b6702021fb40f38c09016306d41f040ad8722301a048c15101621a7428a86210c560b246f74073807a01cc0c78c6b17f22d2c62d81db00f2073a039c1650662208428a807300022ca45a280dd02cd01ce203807901622fd45b881db059d012e02a803d052201c405d82cd00c602d411081730356149407a8ccf0f6218f4048804b00e62e2458b8ba3174a063c4108b5d0a4207045cf80db1c160542039c055007a0a4403880bb059a018c05a822102e606ac048804b0a4a03d431e80ad031e208428a852100e62f1c5908bbb01630fb401a839502a21a541d14073807a0a44038804b01ea1ec40398391172101ce05685bb00aa00f4148807101760b3403180b5044205cc0d5818f10421484025853b0be603d405e863d036a10041ed807313a502b602582910f620e445c94091999e0a4403180911742062c630409185221ec40258391171d012e1488063199e1ec447b818b08f900ce148803d00e202ec166805500c602d41108173035614ec1988ccf0f6218f4019810300760b240258091021623dc0c58c7505be3182048c0ad05c22d4c6468c110122063c5c040ad98c22fdc5a3818f0365012e667803302060a4401e807101760b3402a8063016a08840b981ab0a7600ec07a80bd017218f40a785710442040c16480b1015a06ac29d85f30a4a059419882530096341c0db81b50bbe3284270815501fa322a0aac2e117b63174631849101d5053e0198055007a0a4403880bb059a018c05a822102e606ac66785711042060c085cbc105c22e8207cc221007a0a440b9807101760b342f987b100c623dc0f5819480670a4401e807101760b3402a8063016a08840b981ab0a7600cc07c803b0342333c148806303de07f40c5810a81f3015401e8221052201c405d82cd00c602d40b981ab0a7617cc0198d69036a341c07c852102ca03d405c8ccf0f6218f40a281cb0bbe328401d81a1029e0b9c1708bd5167630fc5f88c3b037a188c06d414f8216063c197410b98d60b6c627403b852200f4038822102e603e405d82cd0be613e467f81eb1c5100ce05880ad00aa00f4148807101760b3403180b5044205cc0d5852502ca0cc407a8ccf0f6218f416480330076042c0aa81a3072230640c7882116da14840808c0b029e037606e863a8347325460b8b57031e02445c24155816202b40b2815482172ff4085820c807700cc01e829100e202ec1668063044205cc056852502ca0cc401d846d034500ee170803300aa00f4148807101760b3403180b5044205cc0d582c90a7617cc1988ccf0f6218f410c803b03a10866148803d00e202d4110805501760b340318173043606aa019c29100c6333c10c82ed05c200cc10e88f70316314a10ec291007a01c405d82cd00aa018c05a822102e606ac6678ba50437063c0f840338432015401e829100e202ec1668063016a08840b981ab059214ec2f987b108f2086c17082ed015a0a440318165007a01c407a8ccf0f6218f447b8183168631445f98b6f09e200cc0e0864e84330a4466787b104322e9c5fe88f7071a315a10cc29100c61ec416f8219043a23dc1c88c02843b0a4401e807101760b3402a8063016a08840b981ab0a7617cc3d8821b8076065210cc18b07222e5a106cc6b169a2ff40c7809116f107f666781ef03f90686148803d00e202ec166822102e614940318165199e06840f781f503fb2e7416d8ba683eb0a4401e807101760b341108063030607c62b8882083df333c17682e705c22e6c47b8c38834302c40568155866211b43f181548207040c63282e71879040e16d82e1189103f607e81031a4e06843198c8116a618846f740fd97d62f9407e8b26838b077c2ef41a38346055208bc1e708e6111c08b407b80f607120f5c087007507a664083ed16a5079660583ed1669077e0418cab036a0192072c40b009e01ec0ef810302c61fb40728bf683c71d6c2cf875c83c318cc34b83a283b3327c23341cf872a073a0e8cb4b17f202445bb41a7834e2ff207ec46d01f9073e02984151a91072e2f98346836f021c05941b58bbe113c0154073963e01cc58e83ed178505be0ed816f029d06ce0488b72834306840a740d798c22fdc5ed8b4709e2035a0d5c2211dd602cc12941a7801e31920d2c40b0b7610d20d1c4150fc5042e08581a188da1f8a0c3c45f19b505fe28982b70b250446227811081fb03f47058dee82fb021477c417587ce16020b9c071017609ca0b5c337175d00ee02a803b0885058e205879482c30cbc2ef845f0765012e025822104a60164042832f1cb204a41d9415d8d061b441b085d51949055e1a9880882a708b411d802a829b053440b8353116505361a883551059037e06f8e3e8297) (q (ReplayFast.packedGroup 6 0x1be403540978416025a03bc74900ed019615a836b1ec601920d4c1a906c90746508842f149102ee09b8127017501fe178807e839f0b5419041cb8396225425e8a4c839712e426088a082fb3d340c1405d80ba1324792415182a205f451641c982aa0cba05bc4c1016d071606485568383088413a4093812607520dcc5090cf906de25d872f01fd06d60da8a4d0976285a0dac4b90af906ce1188243005506ae72a86d2834f2d645798bc9109a2fba0d2c45d0bbd01c6090807083470d2466183468343132c360419f874a003c291811d8a1a034a066c0bd019a084a05bc11d016d062611780b28307298c53b417d897e29220b9c0b9039105be0318e5682d720bc399416583120d220b1c34902be04141974155827605520aec15d00c6034c1d3846882c314442ee815d81a611920a9c44b02a50556094802a818f17cc13686d5047e031a03fc5f305e60bd403f4111835a044203cc079065d054e7a48dae82a312ec25c8a10829f0564015407380e60cba08dc9cf073e2772081c23f19ee0cbc083813e80b3016408d887e8203040c08088808097012c4e2414586f21b6c264819f02ba1cca0a0c6e708a5046e02c84bd13b103ae07584c909a2279208bc35506a2209202ac05511560d54412410b86a224c2081c4b709862722080c4b510f903f607e834b06a620c207ec923069e209207cc92f0976249a07ac9fb096227ca074c5dd01d103962ee8f1a802f005c0ec40e3802e05f206ec0170369036e00b80e281af005c0a940d3802e0502059c0170165032600b8edc818f005c7cb40c5802e396205dc0171c3502c600b8692815b005c3004093802e074a048c017093901ee00b8f5880f3005c6db4073802e1caa038c0171975018e00b8c9e80b70d4c4974059898212e4441405786a624a202ac35306a22032029c6710dce326428c82a509fa164a027c3511259012e08d89d8802b0e9c00a402b802e00aa00ac017076238b40d88014807b005c2a6403b802e0e8201ac017026a126a019c10502bd005e75a80330f32005c2b087cd0f7a00d47a287370c26170418787630aea208c3e1403580b601642cd85a10b3e1f0c10087c680671e6406380c5070e005c0648577041200cc2d9837500b20d343b585a1184a20d2019c7a1069a1dc200bc0c7018a0e1c00b87990f7a0d2c1a6878d04821d8a00bc7cd00661e643e183750ac6005a019c0c9018e016c02c85ef1565005e02c805702d6309a008c505002d003e1d28ebe801700f41488071017a0f0c110803d052201c403180b500aa02cc6678291007a01c405e800b01760b342a4822102e617cc05c80b50c7a0154126800f0b620b5c15c8e1f068d003e0da84508017088401e829102e601c405d82cd0be61494031816501ea034c05e80b9016a333c3d8863d00aa06ac29d8033015a012c0fa800b00a60044007803b009e2e7c5c68b190b7601e429380351771013e0a880911a8e2c5c58a86b709e2069201dcb2101222eea007c4070662003c2368117077e351c35b804f086200ec0f2404f88f2137c5998091190500ee0d2843117ea0fb459440118a4a059419880bd017200445c8811709be3052008c1650662034c05e80b90076137c0eb801080770cc427584df00232f1464b8b5508da105403c8d32801700f41488071009603d405e80b90f62002c606801109d6137c6444011852200f403880f50016322c3d88c0d199e317c02a80bb059a018c05a822102e606ac02584790a7600442088c8501f20e3c639401180aa00f4148807101760b3403180b5044205cc0d581f501ea002c5de87b1181a076c31e8b5100f2013c019853b0be6059419880d30dbe1fb403d864d02022fa41038b7f03720712005c055007a0a4403880bb059a018c05a822102e606ac02581f50c7a333c019833101ea034c3d8801116362cb45a98b47009e076c27888db034a1adc3598d310dbe002c0b7401180aa00f4148807101760b3403180b5044205cc0d5804b03ea333c2f9853b015a00cc3d8801117660fb45c78bc1007601e427880730b761f2c0b1407382ca2e8462c818307da37345b9403b802200f4148822102e6018c03880bb059a015405a81ab03e200f4148822102e6018c03880bb059a17cc02a80b5035614ec05e80b90f62060c5c781dd177e00d60da84e08023012c23c803d052208840b98063199e01c405d82cd0be6015405a81ab0a7602b401981650662034c3d88145002230445fb8c05081616ec1f680350866039435a8bcd0c42024c2ef81b903be0652008c04b0522333c01987b100220e440d34011852218f401e807101a608840b9833100c605940198ccf01760b342f98055016a06ac29d80ad00e6012c27881db028a013c03c840b0fda01ec36f862d0022187c32686b30cce23340dc803b034a2dca01dc03d052208840b98063199e01c405d82cd0be6015405a81ab0a7602b4058803b059237bc1c88c5881630a44031804b08f200f403880bb059a015405a822102e606ac29d85f302ca333c3d8863d0396071407c8bd701ae2f9c16581ec80970a440318ccf0f62012c058818f18c20e4460740b1807a0a44110817300c601c405d82cd00aa02d40f881aa80e7076c03c810110a61fb420581e880970a4401e807101760b3402a8063016a08840b981ab0c7a1ec466780f50be614ec05680730096) (ReplayFast.packedGroup 6 0x57413283450692056c79e803d19f20894111845f070a360c026800c81e3005c08080e501e2121c37d84690ac204fa078c0f10be203ec07a4101800614542f8815281cb121c1ea40ad8a2a005c00185e1090e1bec1ea8561015a044c09880e502021c4c3738e45020624ca072c3b11c6d02b6243851500060394234405d889607f200bc05d002e024e243822d02b9005e02e822d047604b400b85150761017602e85610df501760a580030a2a017404980d10efa176c22681630cd60e740168ce90a3a23e4370836f194602b448e80fb123502b625887e880bb052c001851500ba024e022866b025a0e9c056811d06f60f5c1fa809280bb0344096877d0bb611340b184870cd60da41ce802d053e147447c819b0dc21bac1b781ff19461a4402e86030bce17a43748a7280bb014407d805c82c717742ed826d195a3cc40a7c0cf0d61052e28a800301ca19aa0a3c38d1ab1040e2f08102820b3de408285d0813f000c04f40538b36014a0a2c3cf126505064b28934805f030405f80250f8a15cc0e085f3005d04fe1ce8ce8827717cc1a2834704de053a050c0a1032d00be012802e817302e40ad8198821317cc0ee83f11ef2042429d85de8257009c00c8252812f04b404b40cf819e0c0478d412984da3de2014c02904ca174208ec255044636ca081c6071e760822056c0ad057a0d9200ac44b002a33ea078c0f1096212dc45040f194fa12f444e40e5920e1ab206cc00301b1024e7198092807b00f46d740e18bd20382047c309011d031e2ef811d08c902ee0ce814a8167177405d846681570ad40b74039831e00e2052c1fb1dc1028615480f10329012e2d081d31ce500d6119803480930d240c2832e8087020405a80a0807b000c672403b8086073a002c2330391000e001803d0bfe00141368f79065e041401d403d800600142f9826d1ef20d140fc87c5070a033c180803d01ca031a01ecf790be60d140fc81628007012c1208003000a0cbc055803d047e0484024822f014900f6002832f007a02ae2f88003025204ec09985d104ca0a4c2fb8461014b1b64015403f8e663c4a001c04b007e001400185ff065e00ec090803c807f02ac001c00500060cbc01f803d02420cb401d403f82520292001c0030b56135c08080eb03c62a94011c17713ed000e1978023000a08e4117823f007a04840598269196a00fc00140b38be20d143e280b2807b17c40ee8349052612241b44023865e04ec00281330252040c01e822f00462242083c2691e8e1a2c2544103817e1f140a3815f0d8503ee1e7865f0a6903ce09081590daa002c0cb40ab865e08bc055402f817e1f1401740df91121bfa055c5ff02a9028e07d8ded038e0c7201fc513007a00fc04281e6800b012c00240798972276a025c0790256227a020c7130e1205045af403f8b5600f42c58040807300e40c881d4800b001401f85ff031100fe11c800501e6090401f80ab11120e0405182c500960f5421b85ab02f2037c2d583ad1112178438986fd03c607d45a78c7107de092c1f580750ac6273a025c479007e0b1412080ab11120e0421b8179009616ac08180df83de07c406f872119463c4c0eb41038b5622240bc8437075a0e042f087270e26078c0fa86dd0dfa31f4638850102ea0682025c0ab048200fc4448179086e0e0402581ef01be17e43438a0312ee26ec63f88f081bf178c0e88a9c809715d40558241007e22240bc8005047e08bc1d6838100960024058404b886e31bc63d824b1f16012a01fc00501e6001401f83d5045e08fc0588085004a01060608200807f05e412080ab11120014117823f01620cb46ea8479007e03ac4fc897701be221201fc03f0b960102079c23f045e118c05840ab9a060012052c749007501062f08d43007e13fc02e403f8bc2082437f81830e66350c68485e90bce265a011c5dd028e018a00fc4ff041100161088023016a17fc3e28d41000a007c59580c3017e084426e80a5008200fc1b98e870f5102963a1874d0e8a1cfc0a2874a800b2cac040808302d200140dd873e804708e401182070206081c011820b014a35040798381042202ac23e40a583ba09041c0821102f20164057804103d221242cf8846804708e40114041808205ec0b68ab680832e2c0b88aca804708fc0ed832f040e04fc08481071c5a0774117821104f212241ea81eb0b5a029405c83df008235040558023034d07ae40d81ea83b7081c4448241047e08bc108820b07aa0774015832f020e07ac2d680b91a82008c05781da83d702ac1ea824104220e040bc80af17562ffc0b681ea8417081c24442098bc23d7a103c22f0391060e0c180508403079c67585b283fb171c2544183830601742b18f4c830701742b1818283eb280c50383cf1415022604489d883df247c0f78a8a83e3269c4df8a890d0224620f7c9af14a22a4c19389c283db0eac1e58b7a83c7282477641bd837a078a0edc8451092076c42141eb909221142d081e8834f03ac5e48c35066e069a0f4c837121a20c2001c00303cf164c2ca80870079022e3e487b30f461ddc3a9808b0f6d07960f2827b05022b9a0f2cad7050e30820b1c5f302c50146464805083bf25e42b1897680a329a4268805083bb0cbc023821683b7339c78241d993d6277c23d89fc8343272c4e381a110f9075e535807d1381074e1c585c080d7))) (q (ReplayFast.packedGroup 6 0x1c02f808708f622f202fc007117500ce2f88049000a121c28a8007003a17dc2bc805702c204b4019813102dd00ce2f8826f1f56019402f814f0689007624385f10bee15e40b080570e1a11a422680a102b600cc00e826f120e0d14067838501563d9404b831f1d2100ce22680c4800b001c0248005006608cc19785f10912007c2fb8035021101ee1a98810800b00cc002804880970d544144049809601ec0248d071a060162024c04b00f61454024804b00f6025407180070632145406f85611a06341c2f880f3013e0cbc06d8345069204bc66d85dd01723b9c77180cf03ca0e1447f859704960762071c51501be001c2bc40498be2012206fc5f10bee012604f8048812b340c2f880070a2a037c23c85f70ac2027c197824b0e060d1409781d90e660dbc77180950411037e04388c081af0d4424640cb91820d4449740bd897202ee1a88928815b159c054c351126d029625c88ba810f178401f88bc809b0134722407b8a2a001c1274057890e058422588908037006c2e88cc303820d1c065815e80a70cbc09a81250c561742025c04b00ae01ec1aa88490bc2159c41d88190972014a02bc04b000e23042f0880d040a231c45388bb09721c0c389868d0ce21ba44468373116d012e00380330096015c03dc355108101b615284fd0b99015e003804b027217841aa8849100a20642b384bd00a70c8c389809900a6211a025c8c10bc204e40e688c7114e21b4489830b097a1a346578393054a0dbc1b98365116d00ce08b8007101a0d4c455403186aa0d44401402380da007e00f85c91e46174200fc347068a00c40194007800e007c0128003003202fc05a82151d1204f428a80c3010e020421f8023076604641fd81ed00f9008e025801f0e92008a025c01f010e030c06080851baa16cc2ca40298e161ccc025401f80f6007c02b8023800e000c2f0802901de03ac0f18022805317c400380290006145413683d50aea11e407480a5015217841a9893508b20aec0718867129902a61a980030d9221dc70e8255013a039c2ac81ab1e7e1202052c00701da001c23b83d508f221042f086ff0e662f2c081838d007e18142cf8858803f007c02bc00709120f540568056803f001c02e8129017601ec001801f00b602941a98920814b178405480a50dfe1ccc385804b01bd02a607a809b8bc200fa00fc00300b6000c28a80070be200a400f805d0252029404d8353126a01fc49540a58ac602f202ec1f3014a017203fc59f01fe1ccc3718f9b1d3e0e74080401f8896038c25d84bd01e201fc00f8e1d020202a401581ad088204440fd805c8177001c05d848907aa035c02b40bb800e01ec2f080fb0176211c420883d0bd2132c5064103807e215a05dc44b000e000c4238841107a2094280859f097a17a426580ff100a3a6c39981af07921a0c41b80bb09590406717844b1c3a049c01540fb800e212207ac35312a503c61a9893e80ff0d4c43d407b80fe001c03d80ac81bf0d4c01f8950815b001c00180d701be02b402d40e386a6257a06fc353126d035e42480ad108101fe003807b0006015c07180d701de01fc001800701ae037c077c0ed01de12c402d40ef86a624b2076c83f0962210202bc0070006015c41d40e3800e01ec2f880030a2a005404d80d701be01fe1a9892b126e01fc49740df907a210403f884880fb01f449340d7908a02f61a98932813703e403e84bb06a6210203ec3531071005622584a71c5a05cc0f98cd3068e0054686407b8be209b4287890880ef17a426884b313ed007e03d83a7026e11a2003c00700fa1f3c00f87b9015a1ed200fc00700fa002406180c1010e02143a48dd708c6165403b801f0fc101f606180c1010e021413685750786375c2ac40418136221a00bc16b01fd001e00b8007008217c403e80ad01f627ea056c5e109721c4c3738f05014712e44f4808988f600fa03ec017000e276403e804080ff17847da407d93ba27547828e470dc101062f089e113da27fc010c47b00d1001e01080170a2a17cc13686d50aea035c020867d0bba20cc00380ef02b6358c0a14075947a25245268905137a295c03e8325054e1ccc3418f1c80d312e401f404d8dc21b8c651870b009501062ba83d504da3cc47bc837b0316050c07680a31cd100fe2f484cb09ce3da201dc5a1036d008600b85f1004201d401d80fb023500f638987210c26328c025403b8bc20f5423c864b01121c84651803b073e271c0a38f68807717844e289d5099619ba010c017004200e43258ce9007611e402040398be209b42ba86d5047603240e285850ab5008600b8039004100ee2b0836880430f542f0803b00ea046c2b1864b01121c4c3098181061623ac474802111cd00ee1b48561007500e600b803904da00fc03a811b09fe158c01e403f88f2192c020403d8c96082201dc64b19d100e628a8017007200fc2f8803d0be2222423c85e1068a0dbc38986e70076010403a8563023501062f087130dce010428d84ff13b900ee01d851c807b0134034818b00be00f2026c2a300fe0c7405e83c3156500fe00b85750ac200e44448ce9003e046a01dc11b00ea178406f803e807300e42fa82a3007617c41a48165030a075200bc017009a048c06b404d802e1c3422680d68027129c2c880131c5a05cc0fb80e2802f02b400b8515020203c409884870be2) (q (ReplayFast.packedGroup 6 0x360008003117a0d344b8400b8bc2012a004c66d0351001e22285e70972132c23d80ff002e0ea439987350e721afc36386dd0dda11d427a803702ce0edc0f04005890e1df42ed85f68003000400380c3018200141e187c1122a1d62000c007018602fc00087c50006030405a8ea10be20d12000c0070002002c060808500860022005c00b000e245404080830aee0da4231832d0bfe063411e808a8017001c00287c08003001c0008003005d0006003800b122a030c0608019010a009c00085b110c6010c126400180aa001c00589150182030c2d78025003215dc44f8369065a04f40008479001e014a004c019004e0932000c009017e02d40408083041e04645b58001170e06f45b0400b800e00143a7835306aa1e4c0018768800f002c003801500e20032003c0110be600342848015000e09bc009804701ba1af40c385228027002c0088015000e0034137815501220422006c013001601cc0058003002600540908011025e032409981131a0e17cc00280df003600747bc834502b6334477183b3019e336c1c288ff001a221450288f1015e023c4e6401d8016027c009c00b0026004419785f300060072009c00b002217cc00a80130212070a009c0110016001c13781548023002c0098d0701220042009c0130016005400185f1003e01c4011401f8be2000c681832f046e007a00dc8cf11ae021c4654015865e002a009c00b002217c40018095065d004600185f10029002e01680110be600e4009800b1d76224c1248487075e142404e818d0056043c72b4011805a004c124802d002617c411a8011006600e2005c013005a08d4018802d007a00e40098ebb04920ebc2f985710372002c13882490a12395c015813b01ba336c087810d003638ac1b5819305a6033407387588063004c0168031007100f60098011005a00e42f88249006500c601880d30e1900e60088054805708d4124802a806700ac0ac86d50b920d1a018c24900c500b600280450023004c11e8005140a00144f3800513f200b4008803107aa11e40194031899600140088031005a054450089db08f60172019c00502a200c422d80e0806310bc4e6402d802200b407286fb090e15840028311140a28040be85a11e661cdc30989f900c22732008c005140a00144f3800513f2004c016809300720f9400280310bd224c43df87bb1402276c2d08149097211ec2228087002e1ccc08a811f06560042016c013047a0122009c013019600b405488c6805b004c01985f100a200b425884b9007a02ec243803f009d00f62f888bb117e121c01f402d802601440168057006a01641a889330aca00f202cc8c51f6a22f202bc05100260c6401985f1090e17dc0168561007e03ac26b805700ca0d44187893315323ed202bc8c500b222aa028c013000a011608588c2805b17c42b88ebb0bda00b40dc403f8896031a009c0330be201442bb80570df617dc23c803f13ca23bc4ec892f13f600d44ff85e9088a168405b8077110627bc046864b002601144fe805b137101662f2803c807f00cc02885770df6015c01f84b900be0164325855f13aa23a44ee80130292277c022873300d626d202fc4b9039606d42c38013008a01d201fc5f100a215dc2fb847900661bec01a805f007e27b2008c0110e29017e01980510aee1bec01a85f10bee11e402b806702ee017a033c0a313b9017e2d08fb513ee06fc075836f071a0dcc06a89b7138e3c04009c50b0026113c0d9405d89e6390c7994051800a01444fc800500f2001401889db0112279a028c00513f200cc0028051096212f44f880d11109014601980e5000a24c45028a0113ce17947da403380aa014402480330be215dc0e1405b8a060a9c192837300cd00ce01980f7016501462f8804900a2142475d80570bda00b448440578be2142413684e503650146028805380b62102028c055009215dc1b4848900a201242bb836908f217c401985dd0a1617ec00781b103650146024857706d212242bb836908f200cc2858053001f003c43b84b1097a055a007c4d70b56003c44580510bca05045524051807e201a007c4d70422003c2f28459152d003e5e5800f00a1014e2ee805d0d86041c41940338aee0da40198522801f2f2c26280d500fa03ac1d2800f08963b840238f4a809717944984049800a24c41a98842806b178c2f28928806717c40d240318bc617944a2401d806a014a00dc271067619ca003c5f3020900160028019004e001c28a801b01b2094200dc515000e04ac002401580360cbc119801e800b005402480730009005602f80330972005405d8033000e029200ac5f1006217dc00380490066005428a8057003a00cc003851506a2012c43b4057897a12c402b801d825a007202bc86f0097015c2bc40318066001c00a8487017a029200ac0330972001c03d8007029a026c01984b1097617c401880ad06a2012c04b844b1f5600541aa8826802b145400a807f1269025e1aa882a8063001c01984bd0062026c25884bb0a2a02842258fab012e203c1a988ac8143204c1a988b0813700cc25c8007013601ee08b807b115d026e2f88007006603bc225805d014d025e70e8252806300c4400835310d100ce024800500e600ca04ac1a3030a15e42fb40879c820e345d6405f800e032a019c033000e032c02f80d7013601961a8892a80bf) (ReplayFast.packedGroup 4 0xf0006001400485e5000203f41a5897500160034003801112f1001e2d0803b12ee1e6c4b68007033e25ba005c001000a0d2c00480fd12ea179428a801112f2077c0264009800a1584000834b06a222d42bb857512ee01344bc40058002248c1a688ab06ea0014498800b001215d40a240098002248c1ba80fd125e002424380131251002666b8144800b24bc0008923069a22ac2bb80fd0f1e001425c80f9033e24a2002c00112460d3445580fd06ea00346ac873b0d22132c2bb85eb000a08f446c40058dd2350c1018035000a21d2001c001002a000c45a806f12ea003c187800912ee340c4b784b9002e23740008003116a159c2f0879b0e26184c15885c112f6166c0bf82450161005e2b385e1061e0c8c04c8209195e01b44bd401380420032008c00119ae11e424380168013000400a8975000622d4037800f048e00242b289790022121c006801312dd0026000801512ea003c00188b5061e01bc46e8319001225e4008857108f2121c54d801792de01a40064009800216842f3804100520dbc0048178802b000c1a688c100060d341a7880d1a060d3445d800d002712e42f18088802317bc449400f800225f4007834b126d003e00188c700020d344be400d801a24ac000834b12e1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24343 : (runProg 6 (evenMask 217) (s24343,get4 s24343 0) p24343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h54 h63 h64 h82 h89 h94 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24343 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z770 32),(R (R Z5693 u36 36) u100 100),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7458,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4994 u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z978 28),(R Z5825 u120 120),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2255,Z7802,Z2255,Z2255⟩,Z3589⟩,⟨⟨(R u1 Z389 1),Z5272,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z6890,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2512 57),Z3821⟩,⟨⟨Z573,Z5456,Z573,Z573⟩,⟨(R (R Z1601 u96 96) u127 127),Z7157,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R Z2740 u54 54) u61 61),Z4232⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z5722 u107 107) u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z2016 71),Z7584,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3373⟩,⟨⟨Z296,(R (R Z5039 u112 112) u120 120),Z296,Z296⟩,⟨Z1015,Z6661,Z1015,Z1015⟩,Z2334,Z3647⟩,⟨⟨Z469,(R Z5304 u120 120),Z469,Z469⟩,⟨(R (R Z1234 u96 96) u120 120),Z6916,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R u82 Z2602 82),Z3873⟩,⟨⟨Z615,Z5483,Z615,Z615⟩,⟨(R Z1734 u36 36),Z7241,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u63 Z2830 63),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4842 u36 36) u100 100) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z905 82),Z5762,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7642,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3445⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5131 u36 36) u100 100) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,Z6766,Z1072,Z1072⟩,(R u62 Z2367 62),Z3710⟩,⟨⟨Z490,Z5374,Z490,Z490⟩,⟨Z1387,Z6981,Z1387,Z1387⟩,Z2646,Z3988⟩,⟨⟨Z663,Z5572,Z663,Z663⟩,⟨Z1791,Z7277,Z1791,Z1791⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4492 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4880 u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z942,(R (R Z5793 u107 107) u120 120),Z942,Z942⟩,⟨Z2177,Z7714,Z2177,Z2177⟩,Z3519⟩,⟨⟨(R u7 Z341 7),Z5214,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z6826,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2453 u107 107) u127 127),Z3775⟩,⟨⟨(R Z544 u107 107),Z5404,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7066,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2666,Z4136⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5669 u36 36) u100 100) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1922 u97 97),Z7367,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4612 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4743,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z785,(R (R (R Z5699 u36 36) u100 100) u120 120),Z785,Z785⟩,⟨(R u7 Z1986 7),Z7465,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3318⟩,⟨⟨Z247,Z5002,Z247,Z247⟩,⟨(R u28 Z988 28),(R Z5839 u112 112),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R (R Z2290 u100 100) u107 107) u112 112),Z7824,(R (R (R Z2290 u100 100) u107 107) u112 112),(R (R (R Z2290 u100 100) u107 107) u112 112)⟩,Z3613⟩,⟨⟨(R u65 Z422 65),(R (R Z5278 u107 107) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,Z6895,Z1195,Z1195⟩,(R u121 Z2535 121),Z3826⟩,⟨⟨Z579,(R Z5461 u120 120),Z579,Z579⟩,⟨(R Z1605 u127 127),Z7191,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2757,Z4256⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4790 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z5728,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2022 71),Z7604,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385⟩,⟨⟨(R u7 Z306 7),Z5063,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1038,Z6714,Z1038,Z1038⟩,(R (R Z2344 u110 110) u125 125),Z3663⟩,⟨⟨Z476,(R (R Z5353 u36 36) u100 100),Z476,Z476⟩,⟨Z1288,Z6935,Z1288,Z1288⟩,Z2619,Z3877⟩,⟨⟨Z628,(R Z5489 u112 112),Z628,Z628⟩,⟨Z1757,Z7258,Z1757,Z1757⟩,Z2863,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4846 u36 36) u100 100) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z909 82),(R Z5768 u112 112),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u57 Z2095 57),Z7672,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3454⟩,⟨⟨(R u71 Z329 71),Z5149,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z6778,Z1076,Z1076⟩,(R u63 Z2404 63),Z3722⟩,⟨⟨Z499,(R Z5379 u120 120),Z499,Z499⟩,⟨(R (R Z1391 u89 89) u92 92),Z6987,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2652,Z4012⟩,⟨⟨Z683,(R (R Z5655 u36 36) u100 100),Z683,Z683⟩,⟨Z1871,Z7287,Z1871,Z1871⟩,(R u57 Z2936 57),(R (R Z4500 u36 36) u100 100)⟩⟩,⟨⟨⟨Z181,Z4905,Z181,Z181⟩,⟨Z948,(R (R (R Z5799 u107 107) u112 112) u120 120),Z948,Z948⟩,⟨(R (R Z2188 u110 110) u122 122),Z7726,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3525⟩,⟨⟨(R u71 Z361 71),(R (R Z5248 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z6855,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2459,Z3782⟩,⟨⟨(R u28 Z549 28),(R Z5422 u107 107),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7077,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2687 u36 36) u60 60),Z4168⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,Z7378,Z1928,Z1928⟩,(R u63 (R u57 Z3030 57) 63),Z4634⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z807 u96 96) u112 112),Z5711,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u7 Z1993 7),Z7473,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3328⟩,⟨⟨Z268,(R Z5014 u112 112),Z268,Z268⟩,⟨(R u82 Z999 82),(R (R Z5847 u112 112) u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2310,Z7841,Z2310,Z2310⟩,Z3619⟩,⟨⟨(R Z436 u89 89),Z5286,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1201,Z6899,Z1201,Z1201⟩,(R u121 Z2548 121),Z3832⟩,⟨⟨Z590,(R Z5473 u107 107),Z590,Z590⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7197,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R Z2766 u118 118) u125 125),Z4276⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4801 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z894 82),(R (R Z5735 u112 112) u120 120),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R Z2052 u36 36),Z7622,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3422⟩,⟨⟨(R u7 Z316 7),Z5080,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1047,Z6748,Z1047,Z1047⟩,(R u62 Z2351 62),Z3675⟩,⟨⟨Z481,(R (R Z5357 u36 36) u100 100),Z481,Z481⟩,⟨Z1341,Z6942,Z1341,Z1341⟩,Z2632,Z3881⟩,⟨⟨Z644,Z5499,Z644,Z644⟩,⟨(R (R Z1761 u97 97) u100 100),Z7264,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,(R (R Z2875 u120 120) u127 127),(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4861 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z913 82),(R Z5776 u120 120),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R Z2131 u97 97) u107 107),Z7700,(R (R Z2131 u97 97) u107 107),(R (R Z2131 u97 97) u107 107)⟩,Z3472⟩,⟨⟨(R u71 Z333 71),Z5167,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u82 Z1103 82),Z6806,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u63 Z2413 63),Z3735⟩,⟨⟨Z515,(R Z5385 u107 107),Z515,Z515⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7017,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2658,Z4060⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5659 u36 36) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1895,Z7325,Z1895,Z1895⟩,(R u57 Z2945 57),Z4522⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4914 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z961,(R Z5807 u107 107),Z961,Z961⟩,⟨Z2206,Z7775,Z2206,Z2206⟩,Z3531⟩,⟨⟨(R u71 Z365 71),(R (R Z5252 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z6871,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2472,Z3795⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 Z1554 32),Z7120,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u124 Z2694 124),(R Z4178 u120 120)⟩,⟨⟨(R u71 Z740 71),(R (R Z5681 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1950 u54 54),Z7423,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u124 (R u121 Z3048 121) 124),(R Z4652 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4772 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z5717 u107 107),Z811,Z811⟩,⟨(R u71 Z2007 71),Z7485,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3355⟩,⟨⟨Z288,(R Z5025 u107 107),Z288,Z288⟩,⟨Z1006,Z6521,Z1006,Z1006⟩,(R Z2319 u61 61),Z3635⟩,⟨⟨Z453,(R Z5292 u112 112),Z453,Z453⟩,⟨(R (R Z1230 u96 96) u120 120),Z6909,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R (R Z2582 u18 18) u54 54),Z3854⟩,⟨⟨(R Z597 u92 92),(R Z5477 u107 107),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u1 Z1672 1),Z7218,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2771 u125 125),(R (R Z4322 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4838 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z901 82),(R (R Z5754 u107 107) u112 112),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7634,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3428⟩,⟨⟨(R u71 Z320 71),(R Z5108 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,Z6756,Z1058,Z1058⟩,(R u62 Z2360 62),Z3694⟩,⟨⟨Z485,Z5365,Z485,Z485⟩,⟨Z1358,Z6970,Z1358,Z1358⟩,Z2642,Z3885⟩,⟨⟨Z652,(R (R (R Z5525 u36 36) u100 100) u112 112),Z652,Z652⟩,⟨(R Z1787 u36 36),Z7269,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2885,(R (R (R Z4488 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4873 u107 107) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R (R Z5789 u107 107) u112 112),Z917,Z917⟩,⟨Z2161,Z7705,Z2161,Z2161⟩,Z3503⟩,⟨⟨(R u7 Z337 7),(R (R Z5196 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z6817,Z1129,Z1129⟩,(R (R Z2449 u107 107) u112 112),Z3758⟩,⟨⟨Z522,Z5393,Z522,Z522⟩,⟨Z1447,Z7031,Z1447,Z1447⟩,Z2662,(R Z4096 u112 112)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5665 u36 36) u100 100) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1905,Z7342,Z1905,Z1905⟩,(R u121 Z2955 121),Z4536⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4945 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z970,(R Z5818 u112 112),Z970,Z970⟩,⟨Z2242,Z7786,Z2242,Z2242⟩,Z3550⟩,⟨⟨(R u71 Z369 71),(R Z5261 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z6885,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2479 u64 64),Z3803⟩,⟨⟨(R u28 Z560 28),(R (R Z5449 u36 36) u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u63 Z1566 63),Z7127,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2715 u100 100) u120 120),(R Z4220 u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5687 u36 36) u100 100) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1972 u110 110),Z7440,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),Z4680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z774 32),(R (R Z5694 u36 36) u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1977,Z7460,Z1977,Z1977⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4995 u36 36) u100 100) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z979 28),Z5828,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2264 u36 36),Z7812,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3591⟩,⟨⟨(R u1 Z398 1),Z5273,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z6892,Z1182,Z1182⟩,(R u57 Z2518 57),Z3823⟩,⟨⟨Z574,(R Z5457 u112 112),Z574,Z574⟩,⟨(R (R Z1602 u96 96) u127 127),Z7158,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R (R Z2741 u54 54) u61 61),Z4236⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4781 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5725 u112 112),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u71 Z2018 71),Z7587,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3375⟩,⟨⟨Z298,Z5047,Z298,Z298⟩,⟨(R Z1021 u92 92),Z6677,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2336,Z3649⟩,⟨⟨Z470,(R (R Z5315 u36 36) u100 100),Z470,Z470⟩,⟨(R u57 Z1239 57),Z6920,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2607 u118 118) u122 122),Z3874⟩,⟨⟨Z620,Z5484,Z620,Z620⟩,⟨(R Z1735 u36 36),Z7243,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u63 Z2836 63),(R (R Z4376 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4843 u36 36) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z906 82),Z5763,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2083,Z7653,Z2083,Z2083⟩,Z3446⟩,⟨⟨(R u71 Z326 71),(R (R Z5132 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,Z6767,Z1073,Z1073⟩,(R u62 Z2368 62),Z3712⟩,⟨⟨Z491,(R Z5375 u112 112),Z491,Z491⟩,⟨(R (R Z1388 u89 89) u92 92),Z6983,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2647,Z3992⟩,⟨⟨(R Z675 u30 30),(R Z5574 u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),Z7278,(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4494 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4884 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z943,(R (R Z5796 u107 107) u112 112),Z943,Z943⟩,⟨(R (R Z2183 u110 110) u122 122),Z7715,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3521⟩,⟨⟨(R u7 Z342 7),(R Z5215 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z6830,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2455,Z3776⟩,⟨⟨(R Z545 u107 107),(R Z5405 u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1487,Z7071,Z1487,Z1487⟩,Z2667,(R (R Z4142 u36 36) u100 100)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1923 u97 97),Z7369,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4624 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4754,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z795,(R (R (R Z5702 u36 36) u100 100) u120 120),Z795,Z795⟩,⟨(R u7 Z1987 7),Z7467,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3319⟩,⟨⟨Z262,(R Z5005 u112 112),Z262,Z262⟩,⟨Z989,(R (R Z5840 u112 112) u120 120),Z989,Z989⟩,⟨Z2295,Z7826,Z2295,Z2295⟩,Z3614⟩,⟨⟨(R u65 Z424 65),(R Z5281 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1197 32),Z6896,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u121 Z2538 121),Z3827⟩,⟨⟨Z581,(R Z5466 u112 112),Z581,Z581⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7193,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2758,Z4260⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4791,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u65 Z856 65),(R Z5729 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),Z7612,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386⟩,⟨⟨(R u7 Z308 7),(R (R Z5076 u36 36) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1041,Z6730,Z1041,Z1041⟩,(R (R Z2345 u110 110) u125 125),Z3665⟩,⟨⟨Z478,(R (R (R Z5354 u36 36) u100 100) u107 107),Z478,Z478⟩,⟨(R u28 Z1291 28),Z6937,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2620,Z3878⟩,⟨⟨Z631,(R (R Z5491 u112 112) u120 120),Z631,Z631⟩,⟨Z1758,Z7261,Z1758,Z1758⟩,(R (R Z2872 u120 120) u127 127),Z4400⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4850 u107 107),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z910 82),(R Z5770 u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u121 Z2115 121),Z7677,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3456⟩,⟨⟨(R u71 Z330 71),Z5151,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,Z6784,Z1079,Z1079⟩,(R u63 Z2407 63),Z3729⟩,⟨⟨Z500,(R Z5382 u107 107),Z500,Z500⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6988,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2655,Z4020⟩,⟨⟨Z689,(R (R (R Z5656 u36 36) u100 100) u112 112),Z689,Z689⟩,⟨Z1879,Z7298,Z1879,Z1879⟩,(R u57 Z2939 57),(R (R (R Z4501 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨Z184,Z4907,Z184,Z184⟩,⟨Z950,(R Z5802 u107 107),Z950,Z950⟩,⟨Z2194,Z7729,Z2194,Z2194⟩,Z3527⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5249 u36 36) u100 100) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z6863,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2461,Z3783⟩,⟨⟨Z551,Z5427,Z551,Z551⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7080,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R Z2689 u36 36),Z4170⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1931,Z7382,Z1931,Z1931⟩,(R u63 (R u57 Z3031 57) 63),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z808 u96 96) u112 112),Z5712,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u7 Z1995 7),Z7479,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3335⟩,⟨⟨Z269,Z5017,Z269,Z269⟩,⟨(R u82 Z1000 82),(R Z5857 u120 120),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2313,Z7843,Z2313,Z2313⟩,Z3620⟩,⟨⟨Z440,Z5287,Z440,Z440⟩,⟨Z1205,Z6900,Z1205,Z1205⟩,(R u121 Z2551 121),Z3833⟩,⟨⟨(R Z593 u92 92),(R (R Z5474 u107 107) u112 112),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7198,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R (R Z2767 u118 118) u125 125),Z4292⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z895 82),Z5743,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R Z2053 u36 36),Z7626,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3424⟩,⟨⟨(R u7 Z317 7),(R Z5085 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,Z6749,Z1049,Z1049⟩,(R u62 Z2354 62),Z3689⟩,⟨⟨Z482,(R (R Z5358 u36 36) u100 100),Z482,Z482⟩,⟨(R u28 Z1346 28),Z6943,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2633,Z3882⟩,⟨⟨Z646,(R Z5503 u120 120),Z646,Z646⟩,⟨(R (R Z1762 u97 97) u100 100),Z7265,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4472 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4868 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z914 82),Z5779,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z2145,Z7701,Z2145,Z2145⟩,Z3498⟩,⟨⟨Z334,Z5168,Z334,Z334⟩,⟨(R u82 Z1108 82),Z6809,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u63 Z2415 63),Z3738⟩,⟨⟨Z517,(R (R Z5387 u107 107) u120 120),Z517,Z517⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7021,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2659,(R (R Z4076 u36 36) u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5660 u36 36) u100 100) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1897,Z7331,Z1897,Z1897⟩,(R u57 Z2946 57),Z4524⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4933,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z964,(R (R Z5808 u107 107) u120 120),Z964,Z964⟩,⟨Z2207,Z7777,Z2207,Z2207⟩,Z3534⟩,⟨⟨(R u71 Z366 71),Z5258,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z6878,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2475 u64 64),Z3799⟩,⟨⟨Z555,(R (R Z5446 u36 36) u100 100),Z555,Z555⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7121,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2696,(R Z4180 u120 120)⟩,⟨⟨(R u71 Z742 71),(R (R Z5682 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1951,Z7435,Z1951,Z1951⟩,(R u121 Z3059 121),(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z5718 u107 107) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),Z7571,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3357⟩,⟨⟨Z291,(R Z5029 u112 112),Z291,Z291⟩,⟨(R u82 Z1008 82),Z6525,(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R Z2320 u61 61),Z3642⟩,⟨⟨Z456,(R Z5293 u112 112),Z456,Z456⟩,⟨(R Z1231 u120 120),Z6910,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R (R Z2585 u18 18) u54 54),Z3861⟩,⟨⟨(R Z598 u92 92),(R (R Z5478 u107 107) u120 120),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1674 1),Z7227,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2825,(R (R Z4324 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4839 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z902 82),(R Z5757 u107 107),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7635,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3430⟩,⟨⟨(R u71 Z321 71),(R (R Z5128 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,Z6758,Z1060,Z1060⟩,(R u62 Z2362 62),Z3696⟩,⟨⟨Z486,(R Z5366 u112 112),Z486,Z486⟩,⟨Z1384,Z6971,Z1384,Z1384⟩,Z2643,Z3886⟩,⟨⟨Z653,(R (R Z5526 u36 36) u100 100),Z653,Z653⟩,⟨(R Z1788 u36 36),Z7271,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2888,(R (R Z4489 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4876 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R Z5790 u107 107),Z938,Z938⟩,⟨Z2162,Z7708,Z2162,Z2162⟩,Z3505⟩,⟨⟨(R u7 Z338 7),(R Z5201 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z6820,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3759⟩,⟨⟨Z525,(R Z5394 u120 120),Z525,Z525⟩,⟨Z1461,Z7038,Z1461,Z1461⟩,Z2663,Z4108⟩,⟨⟨(R u7 Z710 7),(R (R Z5666 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1919 u97 97),Z7346,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u121 Z2956 121),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4949 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z975 28),(R Z5819 u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2243,Z7789,Z2243,Z2243⟩,Z3551⟩,⟨⟨(R u71 Z370 71),Z5264,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z6886,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2480 u64 64),Z3805⟩,⟨⟨(R u28 Z563 28),(R (R Z5450 u36 36) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1590,Z7146,Z1590,Z1590⟩,Z2719,Z4224⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5688 u36 36) u100 100) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1973 u118 118),Z7441,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u63 Z3228 63),Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4739 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z777 32),(R (R (R Z5695 u36 36) u100 100) u120 120),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u7 Z1981 7),Z7461,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4996 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,(R Z5829 u120 120),Z980,Z980⟩,⟨(R (R Z2267 u36 36) u60 60),Z7818,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3594⟩,⟨⟨(R u65 Z415 65),(R Z5274 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1193 32),Z6893,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u57 Z2521 57),Z3824⟩,⟨⟨Z576,Z5458,Z576,Z576⟩,⟨(R (R Z1603 u96 96) u127 127),Z7166,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R (R Z2743 u54 54) u61 61),Z4240⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4787 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5726,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u71 Z2019 71),Z7602,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382⟩,⟨⟨(R u7 Z304 7),(R Z5051 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z6705,Z1023,Z1023⟩,Z2339,Z3651⟩,⟨⟨Z472,(R Z5320 u112 112),Z472,Z472⟩,⟨(R u57 Z1242 57),Z6923,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2613,Z3875⟩,⟨⟨Z621,(R Z5485 u120 120),Z621,Z621⟩,⟨Z1755,Z7244,Z1755,Z1755⟩,(R u63 Z2839 63),(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4844 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z907 82),Z5764,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u57 Z2086 57),Z7654,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3447⟩,⟨⟨(R u71 Z327 71),(R (R Z5133 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1074,Z6772,Z1074,Z1074⟩,Z2401,Z3713⟩,⟨⟨Z493,Z5376,Z493,Z493⟩,⟨(R (R Z1389 u89 89) u92 92),Z6984,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2649,Z3996⟩,⟨⟨(R Z678 u30 30),(R (R Z5653 u36 36) u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7284,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4496 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4886 u112 112) u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z945,(R (R Z5797 u107 107) u112 112),Z945,Z945⟩,⟨(R (R Z2185 u110 110) u122 122),Z7717,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3522⟩,⟨⟨(R u7 Z343 7),Z5218,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z6834,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2456,Z3778⟩,⟨⟨Z546,(R Z5409 u120 120),Z546,Z546⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7073,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2673,(R (R Z4144 u36 36) u100 100)⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5673 u36 36) u100 100) u107 107) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,Z7376,Z1924,Z1924⟩,(R u62 (R u57 Z2972 57) 62),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4756 u36 36) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z805 u96 96),Z5709,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u7 Z1990 7),Z7469,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3322⟩,⟨⟨Z265,Z5008,Z265,Z265⟩,⟨(R u28 Z990 28),(R Z5843 u112 112),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2297,Z7829,Z2297,Z2297⟩,Z3615⟩,⟨⟨(R u65 Z428 65),(R (R Z5282 u107 107) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,Z6897,Z1198,Z1198⟩,(R u121 Z2542 121),Z3829⟩,⟨⟨Z585,Z5468,Z585,Z585⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7194,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2761,(R (R Z4266 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4796 u120 120),Z35,Z35⟩,⟨(R u82 Z891 82),(R Z5732 u112 112),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z2030,Z7613,Z2030,Z2030⟩,Z3388⟩,⟨⟨(R u7 Z314 7),Z5077,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,Z6731,Z1044,Z1044⟩,(R (R Z2346 u110 110) u125 125),Z3668⟩,⟨⟨Z479,(R (R Z5355 u36 36) u100 100),Z479,Z479⟩,⟨(R (R Z1313 u18 18) u30 30),Z6939,(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,Z2623,Z3879⟩,⟨⟨Z632,Z5495,Z632,Z632⟩,⟨(R (R Z1759 u97 97) u100 100),Z7262,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R (R Z2873 u120 120) u127 127),Z4404⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4852 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z911 82),(R (R Z5771 u112 112) u120 120),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u121 Z2119 121),Z7681,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3469⟩,⟨⟨(R u71 Z331 71),Z5153,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z6789,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,Z2408,Z3732⟩,⟨⟨Z503,(R (R Z5383 u107 107) u112 112),Z503,Z503⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6991,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2656,(R Z4024 u112 112)⟩,⟨⟨(R Z699 u94 94),(R (R Z5657 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1893,Z7300,Z1893,Z1893⟩,(R u57 Z2940 57),(R (R (R Z4502 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨Z188,(R (R Z4909 u36 36) u100 100),Z188,Z188⟩,⟨Z952,(R Z5803 u107 107),Z952,Z952⟩,⟨Z2198,Z7731,Z2198,Z2198⟩,Z3528⟩,⟨⟨(R u71 Z363 71),(R (R Z5250 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z6866,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2463,Z3784⟩,⟨⟨(R u28 Z552 28),(R (R Z5443 u36 36) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7081,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R (R Z2690 u36 36) u60 60),Z4172⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5677 u36 36) u100 100) u107 107) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1937,Z7387,Z1937,Z1937⟩,(R u57 Z3034 57),(R Z4638 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4761 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z5713,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u7 Z1996 7),Z7480,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3351⟩,⟨⟨Z270,(R Z5018 u120 120),Z270,Z270⟩,⟨Z1002,Z6029,Z1002,Z1002⟩,⟨(R Z2316 u61 61),Z7845,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3632⟩,⟨⟨Z450,Z5288,Z450,Z450⟩,⟨Z1209,Z6902,Z1209,Z1209⟩,Z2560,Z3835⟩,⟨⟨(R Z595 u92 92),(R Z5475 u107 107),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u1 Z1663 1),Z7199,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2769 u118 118) u125 125),Z4296⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z897 82),(R Z5744 u120 120),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z2055 u36 36),Z7627,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3425⟩,⟨⟨(R u71 Z318 71),(R (R Z5090 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1054,Z6752,Z1054,Z1054⟩,(R u62 Z2356 62),Z3690⟩,⟨⟨Z483,(R (R Z5359 u36 36) u100 100),Z483,Z483⟩,⟨(R u28 Z1347 28),Z6945,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2635,Z3883⟩,⟨⟨Z647,(R (R Z5522 u36 36) u100 100),Z647,Z647⟩,⟨Z1765,Z7266,Z1765,Z1765⟩,(R Z2877 u127 127),(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4869 u107 107) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z915 82),(R Z5780 u120 120),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z2157,Z7702,Z2157,Z2157⟩,Z3500⟩,⟨⟨(R u7 Z335 7),(R Z5169 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u82 Z1114 82),Z6811,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u63 Z2418 63),Z3739⟩,⟨⟨Z518,(R Z5390 u112 112),Z518,Z518⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7028,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2660,Z4084⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5663 u36 36) u100 100) u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1899,Z7332,Z1899,Z1899⟩,(R u57 Z2947 57),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4940 u36 36) u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z966,(R (R Z5811 u107 107) u120 120),Z966,Z966⟩,⟨Z2210,Z7778,Z2210,Z2210⟩,Z3545⟩,⟨⟨(R u71 Z367 71),(R Z5259 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z6882,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2477 u64 64),Z3800⟩,⟨⟨(R u28 Z556 28),(R (R (R Z5447 u36 36) u100 100) u112 112),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7123,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u124 Z2701 124),Z4200⟩,⟨⟨(R u71 Z745 71),(R (R Z5683 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1957,Z7436,Z1957,Z1957⟩,(R u128 (R u124 Z3114 124) 128),(R Z4660 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R Z5719 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2012 71),Z7577,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3359⟩,⟨⟨Z293,(R Z5033 u120 120),Z293,Z293⟩,⟨(R u82 Z1009 82),Z6581,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R Z2321 u61 61),Z3644⟩,⟨⟨Z459,(R (R Z5295 u112 112) u120 120),Z459,Z459⟩,⟨(R (R Z1232 u96 96) u120 120),Z6911,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R (R Z2586 u18 18) u54 54),Z3866⟩,⟨⟨Z599,(R Z5481 u112 112),Z599,Z599⟩,⟨Z1712,Z7237,Z1712,Z1712⟩,Z2826,Z4340⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4840 u36 36) u100 100) u107 107),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z903 82),(R (R Z5758 u107 107) u120 120),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7636,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3441⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5129 u36 36) u100 100) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,Z6760,Z1067,Z1067⟩,(R u62 Z2364 62),Z3707⟩,⟨⟨Z487,Z5367,Z487,Z487⟩,⟨Z1385,Z6973,Z1385,Z1385⟩,Z2644,(R (R Z3927 u36 36) u100 100)⟩,⟨⟨Z654,(R Z5548 u120 120),Z654,Z654⟩,⟨(R Z1789 u36 36),Z7273,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2897,(R (R Z4490 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z4877,Z141,Z141⟩,⟨Z940,(R Z5791 u107 107),Z940,Z940⟩,⟨Z2164,Z7712,Z2164,Z2164⟩,Z3506⟩,⟨⟨(R u7 Z339 7),(R (R Z5210 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z6822,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2451 u112 112) u127 127),Z3762⟩,⟨⟨Z540,(R Z5399 u112 112),Z540,Z540⟩,⟨Z1464,Z7042,Z1464,Z1464⟩,Z2664,(R Z4112 u120 120)⟩,⟨⟨(R u7 Z714 7),(R (R Z5667 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1920 u97 97),Z7352,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u121 Z2961 121),(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4991 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R (R Z5820 u112 112) u120 120),Z976,Z976⟩,⟨Z2246,Z7790,Z2246,Z2246⟩,Z3566⟩,⟨⟨Z386,Z5269,Z386,Z386⟩,⟨(R u71 Z1172 71),Z6888,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2507,Z3806⟩,⟨⟨(R u28 Z565 28),(R (R (R Z5451 u36 36) u100 100) u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1591,Z7147,Z1591,Z1591⟩,Z2731,(R Z4226 u112 112)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5689 u36 36) u100 100) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7443,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u63 Z3231 63),(R Z4700 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4742 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,(R (R Z5698 u36 36) u100 100),Z780,Z780⟩,⟨(R u7 Z1984 7),Z7464,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4998 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z987 28),(R Z5832 u120 120),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u124 Z2284 124),Z7822,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R Z5277 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1194,Z6894,Z1194,Z1194⟩,(R u57 Z2522 57),Z3825⟩,⟨⟨Z577,Z5460,Z577,Z577⟩,⟨(R (R Z1604 u96 96) u127 127),Z7172,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R (R Z2744 u54 54) u61 61),(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4788,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z5727,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),Z7603,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384⟩,⟨⟨(R u7 Z305 7),(R (R Z5061 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,Z6713,Z1032,Z1032⟩,(R (R Z2342 u110 110) u125 125),Z3661⟩,⟨⟨Z473,(R (R Z5352 u36 36) u100 100),Z473,Z473⟩,⟨(R u57 Z1248 57),Z6931,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2616,Z3876⟩,⟨⟨Z625,(R Z5488 u112 112),Z625,Z625⟩,⟨Z1756,Z7247,Z1756,Z1756⟩,Z2848,Z4392⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4845 u36 36) u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z908 82),(R Z5765 u120 120),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u57 Z2089 57),Z7659,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3449⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5135 u36 36) u100 100) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1075,Z6776,Z1075,Z1075⟩,Z2402,Z3719⟩,⟨⟨Z496,Z5378,Z496,Z496⟩,⟨(R (R Z1390 u89 89) u92 92),Z6985,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2651,(R (R Z4004 u36 36) u100 100)⟩,⟨⟨Z680,(R (R (R Z5654 u36 36) u100 100) u107 107),Z680,Z680⟩,⟨(R (R (R Z1815 u97 97) u100 100) u107 107),Z7286,(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R (R Z1815 u97 97) u100 100) u107 107)⟩,(R u57 Z2933 57),(R (R Z4498 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4894,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z947,(R (R Z5798 u107 107) u112 112),Z947,Z947⟩,⟨(R (R Z2187 u110 110) u122 122),Z7723,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3524⟩,⟨⟨(R u7 Z344 7),(R (R Z5247 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z6835,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2458,Z3780⟩,⟨⟨Z547,(R (R Z5419 u36 36) u100 100),Z547,Z547⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7074,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,Z2679,(R Z4156 u107 107)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,Z7377,Z1925,Z1925⟩,(R u63 (R u57 Z3029 57) 63),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4757,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z806 u112 112),(R Z5710 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u7 Z1992 7),Z7470,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3326⟩,⟨⟨Z267,Z5013,Z267,Z267⟩,⟨(R u82 Z997 82),(R (R Z5844 u112 112) u120 120),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2304,Z7831,Z2304,Z2304⟩,Z3616⟩,⟨⟨(R u65 Z431 65),(R Z5285 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1200 32),Z6898,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u121 Z2544 121),Z3830⟩,⟨⟨Z587,Z5469,Z587,Z587⟩,⟨(R u32 Z1614 32),Z7195,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2764,(R (R Z4268 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z892 82),(R Z5733 u112 112),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z2044,Z7617,Z2044,Z2044⟩,Z3390⟩,⟨⟨(R u7 Z315 7),Z5078,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,Z6733,Z1046,Z1046⟩,(R Z2347 u125 125),Z3670⟩,⟨⟨Z480,(R (R (R Z5356 u36 36) u100 100) u112 112),Z480,Z480⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z6941,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,Z2629,Z3880⟩,⟨⟨Z635,(R Z5496 u120 120),Z635,Z635⟩,⟨(R (R Z1760 u97 97) u100 100),Z7263,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,(R Z2874 u120 120),Z4408⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4853,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z912 82),Z5775,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u121 Z2128 121),Z7684,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470⟩,⟨⟨(R u71 Z332 71),(R Z5159 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z6790,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,(R u63 Z2411 63),Z3733⟩,⟨⟨Z514,(R Z5384 u107 107),Z514,Z514⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7008,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2657,Z4028⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5658 u36 36) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1894,Z7323,Z1894,Z1894⟩,(R u57 Z2941 57),(R (R (R Z4504 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4913,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z958,(R (R Z5804 u107 107) u120 120),Z958,Z958⟩,⟨Z2200,Z7774,Z2200,Z2200⟩,Z3530⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5251 u36 36) u100 100) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z6868,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2469,Z3793⟩,⟨⟨Z553,(R (R Z5444 u36 36) u100 100),Z553,Z553⟩,⟨Z1553,Z7119,Z1553,Z1553⟩,(R (R Z2691 u36 36) u60 60),Z4176⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5680 u36 36) u100 100) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1948 u54 54),Z7392,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u124 (R u121 Z3046 121) 124),(R Z4640 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4765 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5714 u120 120),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u7 Z1997 7),Z7482,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353⟩,⟨⟨Z287,(R (R Z5022 u107 107) u112 112),Z287,Z287⟩,⟨Z1003,Z6337,Z1003,Z1003⟩,⟨(R Z2318 u61 61),Z7847,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3633⟩,⟨⟨Z452,(R Z5289 u120 120),Z452,Z452⟩,⟨(R Z1229 u96 96),Z6906,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2581 u54 54),Z3837⟩,⟨⟨(R Z596 u92 92),(R Z5476 u107 107),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1666 1),Z7201,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2770 u118 118) u125 125),Z4316⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4814 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z899 82),(R Z5753 u107 107),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7631,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3427⟩,⟨⟨(R u71 Z319 71),(R (R Z5103 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1056,Z6755,Z1056,Z1056⟩,(R u62 Z2358 62),Z3691⟩,⟨⟨Z484,(R (R (R Z5360 u36 36) u100 100) u120 120),Z484,Z484⟩,⟨(R u28 Z1349 28),Z6964,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2640,Z3884⟩,⟨⟨Z651,(R (R (R Z5523 u36 36) u100 100) u107 107),Z651,Z651⟩,⟨Z1779,Z7267,Z1779,Z1779⟩,Z2884,(R (R Z4484 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4872 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z916 82),(R Z5783 u120 120),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z2159,Z7704,Z2159,Z2159⟩,Z3501⟩,⟨⟨(R u7 Z336 7),(R Z5172 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6814,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3756⟩,⟨⟨Z519,Z5391,Z519,Z519⟩,⟨(R (R u28 Z1418 28) u60 60),Z7030,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,Z2661,Z4092⟩,⟨⟨Z705,(R (R Z5664 u36 36) u100 100),Z705,Z705⟩,⟨Z1900,Z7336,Z1900,Z1900⟩,(R (R u57 Z2948 57) u61 61),Z4532⟩⟩,⟨⟨⟨Z194,Z4944,Z194,Z194⟩,⟨Z969,(R Z5817 u112 112),Z969,Z969⟩,⟨Z2212,Z7779,Z2212,Z2212⟩,Z3547⟩,⟨⟨(R u71 Z368 71),Z5260,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z6884,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2478 u64 64),Z3801⟩,⟨⟨(R u28 Z558 28),(R (R Z5448 u36 36) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z7124,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R u124 Z2707 124),(R (R Z4208 u36 36) u100 100)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5684 u36 36) u100 100) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7437,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R Z4664 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4777 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),(R Z5721 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2013 71),Z7581,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3372⟩,⟨⟨Z294,(R Z5038 u112 112),Z294,Z294⟩,⟨(R u82 Z1012 82),Z6597,(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z2332,Z3645⟩,⟨⟨Z460,(R Z5300 u120 120),Z460,Z460⟩,⟨(R (R Z1233 u96 96) u120 120),Z6912,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u82 Z2596 82),Z3868⟩,⟨⟨Z609,Z5482,Z609,Z609⟩,⟨Z1729,Z7240,Z1729,Z1729⟩,(R u63 Z2827 63),Z4352⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4841 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z904 82),(R Z5761 u112 112),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7638,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3443⟩,⟨⟨(R u71 Z324 71),(R (R Z5130 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,Z6761,Z1070,Z1070⟩,(R u62 Z2365 62),Z3708⟩,⟨⟨Z488,(R Z5370 u120 120),Z488,Z488⟩,⟨Z1386,Z6976,Z1386,Z1386⟩,Z2645,Z3976⟩,⟨⟨Z657,(R Z5566 u112 112),Z657,Z657⟩,⟨(R Z1790 u36 36),Z7275,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4491 u36 36) u100 100)⟩⟩,⟨⟨⟨Z162,Z4879,Z162,Z162⟩,⟨Z941,(R Z5792 u107 107),Z941,Z941⟩,⟨Z2171,Z7713,Z2171,Z2171⟩,Z3517⟩,⟨⟨(R u7 Z340 7),(R Z5213 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z6823,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3763⟩,⟨⟨(R Z541 u107 107),(R (R Z5400 u112 112) u120 120),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7059,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2665,Z4124⟩,⟨⟨(R u7 Z716 7),(R (R Z5668 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1921,Z7363,Z1921,Z1921⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4992 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,Z5824,Z977,Z977⟩,⟨Z2249,Z7795,Z2249,Z2249⟩,Z3585⟩,⟨⟨Z387,(R Z5270 u112 112),Z387,Z387⟩,⟨(R u71 Z1174 71),Z6889,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2509 57),Z3818⟩,⟨⟨(R u28 Z566 28),Z5454,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1600 u96 96),Z7153,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2735,(R Z4228 u112 112)⟩,⟨⟨Z758,(R (R (R (R Z5690 u36 36) u100 100) u112 112) u120 120),Z758,Z758⟩,⟨(R (R Z1975 u110 110) u118 118),Z7457,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4712 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24343 ok24343)
