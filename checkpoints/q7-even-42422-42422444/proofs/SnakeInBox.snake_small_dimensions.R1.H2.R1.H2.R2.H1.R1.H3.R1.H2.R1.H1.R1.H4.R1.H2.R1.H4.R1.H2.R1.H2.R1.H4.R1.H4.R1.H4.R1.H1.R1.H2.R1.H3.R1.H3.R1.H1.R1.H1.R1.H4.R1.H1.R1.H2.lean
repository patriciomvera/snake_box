import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s37236 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473717) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 9150666010240467468316) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 134701583761450) (lf 15503843527) (lf 15503843527)) (lf 7181475939)) (node (node (lf 112711552966797) (lf 3424613) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654370) (lf 8633995059783214399540) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449731143) (lf 7674611223571009454092) (lf 7449731143) (lf 7449731143)) (lf 1630361895557480490)) (node (node (lf 10182836931262867980292) (lf 1080958476085461003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959840803) (lf 8634040096878999814198) (lf 3959840803) (lf 3959840803)) (lf 9003002018649834291348) (lf 2007157)) (node (node (lf 981871590655615122) (lf 1026943869403299936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11732412989545260630046) (lf 8855464092651374805076) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 999920078253801626) (lf 3260675))) (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 8486322023603420708908) (lf 15369281699) (lf 15369281699)) (node (lf 58829979639883) (lf 134704670769240) (lf 58829979639883) (lf 58829979639883)) (lf 1876069)) (node (node (lf 81605370723245044590002182) (lf 3244399) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 9150548929844295155764) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 7231871356900223533078) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 15906676909)) (node (node (lf 117110136283269) (lf 1026919677798285323) (lf 117110136283269) (lf 117110136283269)) (node (lf 11363716796102272647188) (lf 9150611981338590085174) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 122609976631447) (lf 2040055)) (node (node (lf 720662262378037388) (lf 1080990361923141643) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570601027) (lf 9150611998930776129622) (lf 5570601027) (lf 5570601027)) (lf 53332690034767) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3440973) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 8412724198492798189612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173263995074) (lf 7382827016) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1099008066820014244)) (node (node (lf 3288473609) (lf 3424633) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 8634112153373526245428) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 999890383721447462) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1657386792662138928)) (node (node (lf 7896026205551422750854) (lf 1035927976698888203) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 9150593969139103825978) (lf 105015642742935) (lf 105015642742935)) (lf 66526963769429) (lf 140754200477940)) (node (node (lf 10805829783) (lf 8486313007608072929308) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 8855464099248444571744) (lf 55531042086981) (lf 55531042086981)) (lf 14967070927) (lf 3440925))) (node (node (node (lf 145136608681990) (lf 3424599) (lf 145136608681990) (lf 145136608681990)) (node (lf 1400875) (lf 8855256909476329340980) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 666609718046916620) (lf 121509793800333) (lf 121509793800333)) (lf 127008761233574)) (node (node (lf 10134659219) (lf 126452897726475) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 8412634131997808754742) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14698569875) (lf 974899)) (node (node (lf 50031738740763) (lf 1080980466318344203) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 8855464088253328293964) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 2040025) (lf 17181884638)) (node (node (lf 10805829789) (lf 8412670146501176623132) (lf 10805829789) (lf 10805829789)) (node (lf 14295801989) (lf 134703328296968) (lf 14295801989) (lf 14295801989)) (lf 123710025179345) (lf 3244331)))) (node (node (node (node (lf 155659) (lf 3227961) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 7896017206044386557996) (lf 12013887651) (lf 12013887651)) (node (lf 14027382981) (lf 134701986414640) (lf 14027382981) (lf 14027382981)) (lf 7181459523)) (node (node (lf 918828892453732493) (lf 3359079) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944579064422562) (lf 8043735278220454035508) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14966989007) (lf 7453277316283856453644) (lf 14966989007) (lf 14966989007)) (lf 129758144512170)) (node (node (lf 99516339626131) (lf 837768495797583924) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 8486484158687564480566) (lf 12148170915) (lf 12148170915)) (lf 52232775720983) (lf 958517)) (node (node (lf 1286173) (lf 1053965465221333003) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 9150621005030519259220) (lf 12819325103) (lf 12819325103)) (lf 14832853205) (lf 3482023))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 9150422824656682041388) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 666609712007053320) (lf 120410416455883) (lf 120410416455883)) (lf 13134604255219359170628)) (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 8634058110177997701172) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 747680008897871894) (lf 15101206735) (lf 15101206735)) (lf 62129856897103)) (node (node (lf 10256777031044682629126) (lf 1080962874132037643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098977826827436180) (lf 8855491097756464660534) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 135804653068439) (lf 2023655)) (node (node (lf 990879889489035404) (lf 1080992560946429963) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161584323) (lf 9150666042126304673878) (lf 14161584323) (lf 14161584323)) (lf 52232909938719) (lf 3162391))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 9150620983040286703660) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 6051198665889813790732) (lf 44535388921869) (lf 44535388921869)) (lf 61029942616135)) (node (node (lf 10805715085) (lf 3539321) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 9150639001836842729524) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 7674755355251759988778) (lf 6107619411) (lf 6107619411)) (lf 141303419117745)) (node (node (lf 14563942549) (lf 1116992771199516683) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974220161190) (lf 9150620990736868098106) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14564384981) (lf 3113076)) (node (node (lf 12819095707) (lf 7822239228152575868956) (lf 12819095707) (lf 12819095707)) (node (lf 11953868503918561476612) (lf 9150621011627589025888) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 8265145767599913156766) (lf 3277089))) (node (node (node (lf 614411) (lf 3440987) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 8264979113515059462196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 7231817308207136849932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129454243941)) (node (node (lf 10403111059) (lf 1026906483658555403) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 7896161326730020814902) (lf 11879686289) (lf 11879686289)) (lf 46734814781461) (lf 13651122103079349665842)) (node (node (lf 85232590957989897410068490) (lf 1008923973335646294) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 9150639015030982262860) (lf 105015911276699) (lf 105015911276699)) (lf 1558297154224275482) (lf 16510599358)) (node (node (lf 15100813469) (lf 8412679153700431380508) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311429) (lf 1103463281961631756) (lf 125907840311429) (lf 125907840311429)) (lf 123709890961569) (lf 3375405)))) (node (node (node (node (lf 548883) (lf 3506491) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 8633886968994110799916) (lf 55528357404707) (lf 55528357404707)) (node (lf 118761216065732) (lf 134703328641092) (lf 118761216065732) (lf 118761216065732)) (lf 15369789635)) (node (node (lf 385041) (lf 3309929) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 8634031088580233429044) (lf 24741897609229) (lf 24741897609229)) (node (lf 999913480378728646) (lf 882782499758440460) (lf 999913480378728646) (lf 999913480378728646)) (lf 16175177963)) (node (node (lf 12147990677) (lf 963869285364187188) (lf 12147990677) (lf 12147990677)) (node (lf 12282388627) (lf 8412724203990356328502) (lf 12282388627) (lf 12282388627)) (lf 103366625961301253300994070) (lf 2007221)) (node (node (lf 1279039888305635348) (lf 1053967664244621323) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 860289795624386718) (lf 9150566962934502342742) (lf 860289795624386718) (lf 860289795624386718)) (lf 15101305037) (lf 3260681))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 9150503889449974857772) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314784459) (lf 765696601867108360) (lf 129207314784459) (lf 129207314784459)) (lf 130307497681093)) (node (node (lf 1433759) (lf 3539313) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 8486511179185817124916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 7969903254934091546656) (lf 14027432081) (lf 14027432081)) (lf 13503521126143398363182)) (node (node (lf 12282159251) (lf 954863182198259719) (lf 12282159251) (lf 12282159251)) (node (lf 4228309031) (lf 8486457139288823463994) (lf 4228309031) (lf 4228309031)) (lf 9076798002144061571222) (lf 16577781943)) (node (node (lf 6375612447) (lf 8855211860285916020764) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 8855464095949909688410) (lf 15235342531) (lf 15235342531)) (lf 123710025195735) (lf 3293463))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 7527091336166825705524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 7010429357724455305228) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 61029808136231)) (node (node (lf 14027071633) (lf 3391869) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 8264979114614571089974) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 909835983359918150) (lf 14430150867) (lf 14430150867)) (lf 1153054011597390000)) (node (node (lf 14496743572) (lf 1035940071326973963) (lf 14496743572) (lf 14496743572)) (node (lf 9076653868811560468630) (lf 8265096220299510841420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1777879) (lf 2007277)) (node (node (lf 14966841503) (lf 8633895967397272535068) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 8855473108646722584676) (lf 15369543875) (lf 15369543875)) (lf 53332689952801) (lf 3162407))) (node (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 8855274923874838855732) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 6272613637970259607564) (lf 5436465227) (lf 5436465227)) (lf 1621357445551800420)) (node (node (lf 14161240211) (lf 918828891043889196) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026328720) (lf 8486457137089800208438) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12544308434414017740820) (lf 2007219)) (node (node (lf 102814874558611) (lf 1117010364392734806) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454618) (lf 8855401042256591503444) (lf 104466155454618) (lf 104466155454618)) (lf 122610379350219) (lf 17249018097)) (node (node (lf 1335331) (lf 8486529180390187106332) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 134700107366420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9445746397716005191888) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 7822239236948668891180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14497218758) (lf 1103503968455868496) (lf 14497218758) (lf 14497218758)) (lf 15504007331)) (node (node (lf 647179) (lf 3457387) (lf 647179) (lf 647179)) (node (lf 1351104630041640972) (lf 8412679166894570913844) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843418129) (lf 972854492306014220) (lf 62127843418129) (lf 62127843418129)) (lf 16175177957)) (node (node (lf 14295670933) (lf 1008905279020367879) (lf 14295670933) (lf 14295670933)) (node (lf 1482805) (lf 9150593966940080570422) (lf 1482805) (lf 1482805)) (lf 122610110881991) (lf 8121147447)) (node (node (lf 88521223397525) (lf 1117018060974129252) (lf 88521223397525) (lf 88521223397525)) (node (lf 401441) (lf 9150593984532266614870) (lf 401441) (lf 401441)) (lf 14832738461) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3260747) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 9150539918246993887276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314768067) (lf 909820588183601160) (lf 129207314768067) (lf 129207314768067)) (lf 1099008066820260036)) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8486529193584326639668) (lf 3288719399) (lf 3288719399)) (node (lf 16175079633) (lf 7969786163542802956324) (lf 16175079633) (lf 16175079633)) (lf 62129856913457)) (node (node (lf 14429905047) (lf 1008906381149601846) (lf 14429905047) (lf 14429905047)) (node (lf 34638307581975) (lf 9150548933142830039098) (lf 34638307581975) (lf 34638307581975)) (lf 1777753) (lf 8121147481)) (node (node (lf 4228112407) (lf 7822230220953321111580) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 9150639022727563657306) (lf 1613893) (lf 1613893)) (lf 15101321423) (lf 3244315))) (node (node (node (lf 1188959098322862084) (lf 3490133) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11812520100) (lf 8264961099116549947444) (lf 11812520100) (lf 11812520100)) (node (lf 114912724082829) (lf 7674512144379207122956) (lf 114912724082829) (lf 114912724082829)) (lf 127008828350631)) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 3288719405) (lf 9150422830154240180278) (lf 3288719405) (lf 3288719405)) (lf 14698602707) (lf 958563)) (node (node (lf 50029859676187) (lf 1008922873824018516) (lf 50029859676187) (lf 50029859676187)) (node (lf 991285) (lf 9150566957436944203852) (lf 991285) (lf 991285)) (lf 1777877) (lf 17249001695)) (node (node (lf 53328528777233) (lf 8855274910680699322396) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295867589) (lf 8855491124144743727206) (lf 14295867589) (lf 14295867589)) (lf 1585320401457250336) (lf 3309863))) (node (node (node (lf 112711552868493) (lf 3490145) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 8043699249423435006004) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 7969732107153134878732) (lf 5302214727) (lf 5302214727)) (lf 61030076604459)) (node (node (lf 46732801122323) (lf 1008900880973791243) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187603) (lf 8043744286519220420662) (lf 3557187603) (lf 3557187603)) (lf 9003002018649834406084) (lf 1859795)) (node (node (lf 120407194820755) (lf 1035947767908483083) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 8486511196778003169364) (lf 1564735) (lf 1564735)) (lf 122610245001371) (lf 3187075)) (node (node (lf 2886000675) (lf 8855473069064303984668) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 1103503965234642976) (lf 13893165251) (lf 13893165251)) (lf 9445746397715736690848) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 6715425585324827770924) (lf 11476983971) (lf 11476983971)) (node (lf 15503909063) (lf 1103489672657010736) (lf 15503909063) (lf 15503909063)) (lf 7181492323)) (node (node (lf 774704907479523460) (lf 3457381) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053937981860438178) (lf 8855355988668131672116) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449862223) (lf 7969759128750899150860) (lf 7449862223) (lf 7449862223)) (lf 130307900137643)) (node (node (lf 10537312403) (lf 1116987274648551468) (lf 10537312403) (lf 10537312403)) (node (lf 92484965266054652776169490) (lf 8855401025763917086774) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1761367) (lf 991349)) (node (node (lf 981886983952629915) (lf 1026943867054456843) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911309487) (lf 9150611997831264501844) (lf 105015911309487) (lf 105015911309487)) (lf 990912328639266970) (lf 3293443))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 8633895976193365557292) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 134704670818392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 57731139264581)) (node (node (lf 1187975) (lf 3260783) (lf 1187975) (lf 1187975)) (node (lf 130303739125925) (lf 8265123228703135580212) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448525) (lf 7305658333195195957270) (lf 14027448525) (lf 14027448525)) (lf 15906480301)) (node (node (lf 7822230220957683957892) (lf 1035926877187244043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 8634112154473037873206) (lf 99517816152213) (lf 99517816152213)) (lf 118211661586583) (lf 16712130791)) (node (node (lf 990879889489084564) (lf 1117019159478976519) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033746499) (lf 8855473100950141190230) (lf 5033746499) (lf 5033746499)) (lf 53332690034719) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 12282290339) (lf 9150593961442522431532) (lf 12282290339) (lf 12282290339)) (node (lf 1053962173398212802) (lf 5534689831825006821388) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1892455)) (node (node (lf 5435957257) (lf 3449251) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 8855473082258443518004) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 7969786166841337839658) (lf 1728595) (lf 1728595)) (lf 1657386792661942320)) (node (node (lf 10805764245) (lf 1053942377423388726) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322663) (lf 8486529196882861523002) (lf 135802505322663) (lf 135802505322663)) (lf 123709622509781) (lf 1153058410315284696)) (node (node (lf 12819112095) (lf 8633886960198017777692) (lf 12819112095) (lf 12819112095)) (node (lf 46734412128261) (lf 9150612004428334268512) (lf 46734412128261) (lf 46734412128261)) (lf 14967070879) (lf 3473693))) (node (node (node (lf 106507) (lf 3490135) (lf 106507) (lf 106507)) (node (lf 32438613270563) (lf 9150404814656219037748) (lf 32438613270563) (lf 32438613270563)) (node (lf 8707854109071898132676) (lf 6272568601973985820684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1108012517094375590)) (node (node (lf 10403094675) (lf 810733703893778460) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 8486421108292781178934) (lf 11879702701) (lf 11879702701)) (lf 8043744303020015894674) (lf 811091)) (node (node (lf 50031738707987) (lf 1117009263874179079) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629402) (lf 9150611993433217990732) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1794139) (lf 17181884606)) (node (node (lf 123705863954589) (lf 8486457122796149047324) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369543813) (lf 134704133701640) (lf 15369543813) (lf 15369543813)) (lf 123710025179297) (lf 3260715)))) (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 8264952087519248678956) (lf 15235113123) (lf 15235113123)) (node (lf 14564253893) (lf 134701986463792) (lf 14564253893) (lf 14564253893)) (lf 7181459491)) (node (node (lf 918828892453707908) (lf 3408231) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 8265096207105371308084) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 7969786150348663422988) (lf 13893198023) (lf 13893198023)) (lf 129758144315562)) (node (node (lf 117108525670547) (lf 918833285130780683) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 8634058111277509328950) (lf 12148170899) (lf 12148170899)) (lf 48934106488855) (lf 2040053)) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 9150639019429028773972) (lf 12819325087) (lf 12819325087)) (lf 14832853197) (lf 3514795))) (node (node (node (lf 873787397950718084) (lf 3227975) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056197) (lf 8412634126500250615852) (lf 12148056197) (lf 12148056197)) (node (lf 129206509478091) (lf 765688905285599240) (lf 129206509478091) (lf 129206509478091)) (lf 13134604255219359170596)) (node (node (lf 1302663) (lf 3408241) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 8855419039062914973748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948559) (lf 7305676349792728727578) (lf 16174948559) (lf 16174948559)) (lf 62129856897071)) (node (node (lf 10256777044238822162438) (lf 1116991671687872519) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134152566636692) (lf 9150639002936354357302) (lf 134152566636692) (lf 134152566636692)) (lf 135804116066455) (lf 2023639)) (node (node (lf 1302559) (lf 1117021358502264839) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 8486511200076538052698) (lf 15235326147) (lf 15235326147)) (lf 12913153249393756454942) (lf 3211543))) (node (node (node (lf 73735) (lf 3244369) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 9150638997438796218412) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 6124985642184786214924) (lf 44535388872717) (lf 44535388872717)) (lf 61029942616103)) (node (node (lf 11879456909) (lf 3187075) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 9150666023434607001652) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 8191264189316566958122) (lf 5839151171) (lf 5839151171)) (lf 140753663525072)) (node (node (lf 10738647188) (lf 1035930175722176523) (lf 10738647188) (lf 10738647188)) (node (lf 1107989974220161174) (lf 9150639005135377612858) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101272279) (lf 2105589)) (node (node (lf 14966579355) (lf 7896026204447548293148) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512599404548) (lf 9150639026026098540640) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1843297) (lf 3178789))) (node (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 8412553066105004310580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 7305604284502109274124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 66527500755045)) (node (node (lf 12013723795) (lf 1035913683047514123) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 8043735279319965663286) (lf 16174686381) (lf 16174686381)) (lf 48933972254741) (lf 2023669)) (node (node (lf 87421711769747) (lf 1035945568885194763) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 9150666036628746534988) (lf 105015911211163) (lf 105015911211163)) (lf 1558297154224209946) (lf 2105593)) (node (node (lf 123705863938193) (lf 8486466129995403804700) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 720652914045222924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 123709890896033) (lf 3440941)))) (node (node (node (node (lf 548899) (lf 3522875) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 8855247897879028072492) (lf 55528894275619) (lf 55528894275619)) (node (lf 118761216065732) (lf 999907976779907142) (lf 118761216065732) (lf 118761216065732)) (lf 15369789603)) (node (node (lf 647185) (lf 3359083) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 8855392017465150701620) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 7453376395475658784780) (lf 1712209) (lf 1712209)) (lf 15906726117)) (node (node (lf 14295474325) (lf 963869282075574283) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 8486511180285328752694) (lf 12550824099) (lf 12550824099)) (lf 103367511432038939215151126) (lf 2023543)) (node (node (lf 1279039888305635340) (lf 1080989262411497479) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 516145) (lf 8412724221582542372950) (lf 516145) (lf 516145)) (lf 15101304989) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 7896161321232462676012) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439491) (lf 891803990382395400) (lf 120410416439491) (lf 120410416439491)) (lf 130307497681061)) (node (node (lf 1695903) (lf 3359091) (lf 1695903) (lf 1695903)) (node (lf 1062946280693858444) (lf 8634085131775761973300) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353741) (lf 8191264183819008819232) (lf 132506252353741) (lf 132506252353741)) (lf 13503516619794991923246)) (node (node (lf 14429642899) (lf 954863185621057590) (lf 14429642899) (lf 14429642899)) (node (lf 4228309015) (lf 8855392020763685584954) (lf 4228309015) (lf 4228309015)) (lf 9076770979996205891734) (lf 16577650871)) (node (node (lf 2080595991) (lf 9150359765465805717532) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 9150612001129799385178) (lf 14161633475) (lf 14161633475)) (lf 123710025195727) (lf 3326231))) (node (node (node (lf 1237127) (lf 3391829) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 7822239241346715402292) (lf 11879637157) (lf 11879637157)) (node (lf 1495239061920055308) (lf 7231790286609372577804) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 108203214782563847118798886)) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 8412553067204515938358) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 909835983762571334) (lf 14698586323) (lf 14698586323)) (lf 140753663295664)) (node (node (lf 14496825494) (lf 1053954470104891403) (lf 14496825494) (lf 14496825494)) (node (lf 450613) (lf 9150539935839179931724) (lf 450613) (lf 450613)) (lf 15101272277) (lf 2007261)) (node (node (lf 1318945) (lf 8855256896282189807644) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 9150621013826612281444) (lf 117111747289283) (lf 117111747289283)) (lf 53332287299617) (lf 3211559))) (node (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 9150422829054728552500) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 7674566187574735667212) (lf 5436465223) (lf 5436465223)) (lf 1621361844068098150)) (node (node (lf 7748434236364146507923) (lf 918828887084204043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8634031089679745056822) (lf 1466419) (lf 1466419)) (lf 12544308436063486509076) (lf 2023651)) (node (node (lf 120407060603027) (lf 1117010363385823243) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155389082) (lf 9150548947436481200212) (lf 104466155389082) (lf 104466155389082)) (lf 121510733373595) (lf 17249018081)) (node (node (lf 2617548835) (lf 8634103132980131954716) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504384708614) (lf 792721503199559712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8302034753247350751392) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 7896026213243641315372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14497218756) (lf 134704133898320) (lf 14497218756) (lf 14497218756)) (lf 15772442819)) (node (node (lf 385055) (lf 3506539) (lf 385055) (lf 385055)) (node (lf 1351106279510409228) (lf 8486466143189543338036) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192721) (lf 6124994653782087483412) (lf 62128917192721) (lf 62128917192721)) (lf 16175177933)) (node (node (lf 99516339626117) (lf 1008905281637974068) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187621) (lf 8486529194683838267446) (lf 3557187621) (lf 3557187621)) (lf 122610110881943) (lf 7986798679)) (node (node (lf 88521223397517) (lf 1117018059967332363) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926021586976) (lf 8486529212276024311894) (lf 175926021586976) (lf 175926021586976)) (lf 8265136760400524181660) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 8265105209906579554348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300482) (lf 108858631045128) (lf 981897982156300482) (lf 981897982156300482)) (lf 1099008066820260004)) (node (node (lf 1140957193) (lf 3539315) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8634103146174271488052) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 7453376409769309945894) (lf 15101206673) (lf 15101206673)) (lf 62129856716849)) (node (node (lf 100615985488019) (lf 1026920779659116598) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841255) (lf 9150566947541339553850) (lf 105015642841255) (lf 105015642841255)) (lf 53332287348821) (lf 8121032793)) (node (node (lf 6375596055) (lf 7896017197248293535772) (lf 6375596055) (lf 6375596055)) (node (lf 46734412128323) (lf 9150666044325327929434) (lf 46734412128323) (lf 46734412128323)) (lf 15101321375) (lf 3277083))) (node (node (node (lf 1188959098322862084) (lf 3539285) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1360036) (lf 8412535051706494795828) (lf 1360036) (lf 1360036)) (node (lf 112713566560397) (lf 7969660049559096819724) (lf 112713566560397) (lf 112713566560397)) (lf 135805189808295)) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 7583703087) (lf 7822338321638029361206) (lf 7583703087) (lf 7583703087)) (lf 14430134467) (lf 958547)) (node (node (lf 32437539397651) (lf 1008922871206674443) (lf 32437539397651) (lf 32437539397651)) (node (lf 171531867439156) (lf 8486511192379956658252) (lf 171531867439156) (lf 171531867439156)) (lf 16711950553) (lf 17249001663)) (node (node (lf 6509830173) (lf 9150503880653881835548) (lf 6509830173) (lf 6509830173)) (node (lf 15369609413) (lf 9150639029324633423974) (lf 15369609413) (lf 15369609413)) (lf 1585320401054597152) (lf 3326247))) (node (node (node (lf 95118293049477) (lf 3514795) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361715875) (lf 8265060178308352278580) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989323) (lf 7453232280287582666764) (lf 6375989323) (lf 6375989323)) (lf 1630363545429098570)) (node (node (lf 46731190509573) (lf 1026915279751708683) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959873587) (lf 8265105215404137693238) (lf 3959873587) (lf 3959873587)) (lf 9003002018649834406036) (lf 1859763)) (node (node (lf 120409073901723) (lf 1053962166686400523) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 8855446078252865290324) (lf 4228341815) (lf 4228341815)) (lf 120410684874907) (lf 3195139)) (node (node (lf 11208532131) (lf 9150620974244193681436) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 134701181108260) (lf 14430036163) (lf 14430036163)) (lf 9445746396616225063072) (lf 3277107))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 7527082324569524437036) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1103496269726875696) (lf 127008023044291) (lf 127008023044291)) (lf 6913024067)) (node (node (lf 918820095555379332) (lf 3506533) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064430763) (lf 9150503893848021368884) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027448523) (lf 8191120057635816423436) (lf 14027448523) (lf 14027448523)) (lf 129207851638955)) (node (node (lf 12147925139) (lf 819754097288069172) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 9150548930943806783542) (lf 12282405043) (lf 12282405043)) (lf 52232775721043) (lf 958565)) (node (node (lf 981886983818403986) (lf 1035951068658057312) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911309471) (lf 8634112170965712289876) (lf 105015911309471) (lf 105015911309471)) (lf 999919527894007962) (lf 3318163))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 8855256905078282829868) (lf 12148121765) (lf 12148121765)) (node (lf 99740291179273090748661770) (lf 122053643321438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 57731139264549)) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 130303739125901) (lf 8412697181293080428596) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 7969741119849947774998) (lf 123709085573325) (lf 123709085573325)) (lf 8855504637150434525356)) (node (node (lf 1237015) (lf 1053941277911760948) (lf 1237015) (lf 1237015)) (node (lf 134152566751396) (lf 8855473083357955145782) (lf 134152566751396) (lf 134152566751396)) (lf 135804653068487) (lf 16712130775)) (node (node (lf 990879889489084556) (lf 1117019160485757030) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13356277955) (lf 9150621006130030886998) (lf 13356277955) (lf 13356277955)) (lf 53332690001951) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3490125) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 8486529189186280128556) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 5682263784414951669772) (lf 1679437) (lf 1679437)) (lf 61029942616163)) (node (node (lf 5436088337) (lf 3473785) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 9150620987438333214772) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 792726999885283370) (lf 5839167571) (lf 5839167571)) (lf 1657386792259289136)) (node (node (lf 14563860629) (lf 1116992771199516679) (lf 14563860629) (lf 14563860629)) (node (lf 135802505322647) (lf 8855464078357723643962) (lf 135802505322647) (lf 135802505322647)) (lf 14564384981) (lf 136905708437720)) (node (node (lf 14966595743) (lf 9150395794262824747036) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150469) (lf 8634112177562782056544) (lf 55530505150469) (lf 55530505150469)) (lf 14967038159) (lf 3490077))) (node (node (node (lf 221195) (lf 3359067) (lf 221195) (lf 221195)) (node (lf 58826892337187) (lf 7822257255745224917044) (lf 58826892337187) (lf 58826892337187)) (node (lf 8117504253868195217548) (lf 7453160222693544607756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 135255433986214)) (node (node (lf 12013707411) (lf 819740903148535836) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 8633995060882726027318) (lf 132503030849709) (lf 132503030849709)) (lf 1744981) (lf 811059)) (node (node (lf 85231410240267290920763402) (lf 1117009264881107028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 8855473095452583051340) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 52232909840411) (lf 140753998954686)) (node (node (lf 15100813471) (lf 9150539909450900865052) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 16442523656) (lf 125908377247941) (lf 125908377247941)) (lf 141302345490641) (lf 3309867)))) (node (node (node (node (lf 548875) (lf 3391803) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 8412526040109193527340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335815) (lf 1103500669115629636) (lf 14564335815) (lf 14564335815)) (lf 15504023779)) (node (node (lf 139275) (lf 3178857) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 8412670159695316156468) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7453340366678639755276) (lf 14966972619) (lf 14966972619)) (lf 1062978719843958954)) (node (node (lf 117110136283283) (lf 954862086109429812) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 8855419040162426601526) (lf 12550856883) (lf 12550856883)) (lf 52232641372183) (lf 2007269)) (node (node (lf 18143888236557) (lf 1035953265466703879) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 9150666041026793046100) (lf 12819292335) (lf 12819292335)) (lf 14832853149) (lf 3178761))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 8486421102795223040044) (lf 15369412773) (lf 15369412773)) (node (lf 120410282221763) (lf 909804095508938760) (lf 120410282221763) (lf 120410282221763)) (lf 13134604253569890156580)) (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907620) (lf 9150566944242804670516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206733) (lf 7453250302382673575962) (lf 15101206733) (lf 15101206733)) (lf 13503521126143666995278)) (node (node (lf 10256777044239291965446) (lf 1116991672695062580) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (lf 9076798002144061571270) (lf 2023607)) (node (node (lf 2214846491) (lf 1117024658043895920) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 9150593986731289870426) (lf 13624729795) (lf 13624729795)) (lf 12913153249393488019486) (lf 3227927))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 9150666019036560490540) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104516) (lf 6272559594774731063308) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 57731273252903)) (node (node (lf 14026940557) (lf 3219847) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 7527109351664846848054) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 909820590197129258) (lf 5839151123) (lf 5839151123)) (lf 140753663525040)) (node (node (lf 118757994446996) (lf 1116994971229945914) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107986125593821334) (lf 9150666026733141884986) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101272279) (lf 2105581)) (node (node (lf 12819095703) (lf 8412535038512355262492) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 9150666047623862812768) (lf 13758931139) (lf 13758931139)) (lf 53332690018385) (lf 3227941))) (node (node (node (lf 42333143932933) (lf 3490139) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884532267569981440010) (lf 8486340042399976734772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898083468) (lf 7453178237092054122508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528037642343)) (node (node (lf 14161207443) (lf 1116978478555529244) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 8265096208204882935862) (lf 132503030833297) (lf 132503030833297)) (lf 12544308436063486623812) (lf 2007267)) (node (node (lf 102815008792731) (lf 1053959967663112203) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 8412679184486756958292) (lf 102816351084699) (lf 102816351084699)) (lf 1558295504352788506) (lf 2105585)) (node (node (lf 15100813457) (lf 9150548916650155622428) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 792710508083281932) (lf 1630279) (lf 1630279)) (lf 123709622460577) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 9150395803058917769260) (lf 55528894341157) (lf 55528894341157)) (node (lf 13960265924) (lf 134703462809670) (lf 13960265924) (lf 13960265924)) (lf 15772475619)) (node (node (lf 253963) (lf 3391851) (lf 253963) (lf 253963)) (node (lf 1351106279510458404) (lf 9150539922645040398388) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192783) (lf 909804097522712588) (lf 62128917192783) (lf 62128917192783)) (lf 15906726093)) (node (node (lf 12147925125) (lf 981883683873701940) (lf 12147925125) (lf 12147925125)) (node (lf 12550824083) (lf 8634085132875273601078) (lf 12550824083) (lf 12550824083)) (lf 103367511405016791359471638) (lf 8121147495)) (node (node (lf 1279038238836817932) (lf 1080989262411497483) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 516129) (lf 8486511197877514797142) (lf 516129) (lf 516129)) (lf 14832804045) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 8265096202707324796972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206509461699) (lf 91266444738568) (lf 129206509461699) (lf 129206509461699)) (lf 125909316706469)) (node (node (lf 1695919) (lf 3391859) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 8855446060660679245876) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 7453250307880231714852) (lf 123709085556881) (lf 123709085556881)) (lf 1974385)) (node (node (lf 12282224791) (lf 963870384875814966) (lf 12282224791) (lf 12282224791)) (node (lf 7986470967) (lf 9150539925943575281722) (lf 7986470967) (lf 7986470967)) (lf 9076798002144061472918) (lf 2039929)) (node (node (lf 4228112411) (lf 6715425576528734748700) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 8855473103149164445786) (lf 15235375299) (lf 15235375299)) (lf 15101321435) (lf 3162395))) (node (node (node (lf 1368199) (lf 3424597) (lf 1368199) (lf 1368199)) (node (lf 11812520100) (lf 7896026217641687826484) (lf 11812520100) (lf 11812520100)) (node (lf 114912724082885) (lf 7305577262904345001996) (lf 114912724082885) (lf 114912724082885)) (lf 108203214755541699262988326)) (node (node (lf 936845490254913676) (lf 3441021) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 855780697969082534) (lf 8633913996089433210934) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14295916739) (lf 8191327257303536304202) (lf 14295916739) (lf 14295916739)) (lf 1153054011597390000)) (node (node (lf 14496825492) (lf 1080976068271767563) (lf 14496825492) (lf 14496825492)) (node (lf 8120623157) (lf 8265105227498765598796) (lf 8120623157) (lf 8120623157)) (lf 15101272277) (lf 1941725)) (node (node (lf 6509830175) (lf 9150404801462079504412) (lf 6509830175) (lf 6509830175)) (node (lf 125907840311491) (lf 9150639028225121796196) (lf 125907840311491) (lf 125907840311491)) (lf 1585320401457315920) (lf 3227943))) (node (node (node (lf 95118293082253) (lf 3408225) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 7822338320538517733428) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 720652913172807692) (lf 6376005711) (lf 6376005711)) (lf 1621361844068098148)) (node (node (lf 1220629) (lf 954857684640038923) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 8855392018564662329398) (lf 3691421747) (lf 3691421747)) (lf 117112149942421) (lf 2023635)) (node (node (lf 120409073885339) (lf 1008926169741606923) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816283967642) (lf 9150566961834990714964) (lf 102816283967642) (lf 102816283967642)) (lf 122610245066955) (lf 17248952545)) (node (node (lf 2885984291) (lf 8855464061865049227292) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511622) (lf 1103496268653133856) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9445746397716005191840) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 8264961094718503436332) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 134704133947472) (lf 1663051) (lf 1663051)) (lf 15772442787)) (node (node (lf 647199) (lf 3539307) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 8634040095779488186420) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 7453250299084138692628) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16175177901)) (node (node (lf 117108525670533) (lf 1008905279020367883) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187605) (lf 8634103147273783115830) (lf 3557187605) (lf 3557187605)) (lf 119311441649815) (lf 7986798647)) (node (node (lf 86322065875085) (lf 1053968765702455398) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 8634103164865969160278) (lf 4765294659) (lf 4765294659)) (lf 1826911) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3375437) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 9150548925446248644652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053955576194228418) (lf 108859033698312) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1099004218327990436)) (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 8855464075059188760628) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 909818391173873702) (lf 16174948497) (lf 16174948497)) (lf 62129454063665)) (node (node (lf 118208171532435) (lf 1035927976698888199) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642841239) (lf 8412724206189379584058) (lf 105015642841239) (lf 105015642841239)) (lf 66526426882133) (lf 13872496543863466164312)) (node (node (lf 6375858207) (lf 8264952078723155656732) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 8486529217773582450784) (lf 55530505150531) (lf 55530505150531)) (lf 122610245099727) (lf 3375389))) (node (node (node (lf 1188959098322862084) (lf 3359063) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1441958) (lf 8486322028001467220020) (lf 1441958) (lf 1441958)) (node (lf 114912724033677) (lf 8191020978444014092300) (lf 114912724033677) (lf 114912724033677)) (lf 135255434215622)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 7583703085) (lf 7896125297933001785398) (lf 7583703085) (lf 7583703085)) (lf 14430134419) (lf 974947)) (node (node (lf 50029725442067) (lf 1035944469373550603) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 9150593979034708475980) (lf 1531963) (lf 1531963)) (lf 1843417) (lf 17248805055)) (node (node (lf 6509830161) (lf 7896161312436369653788) (lf 6509830161) (lf 6509830161)) (node (lf 13758931077) (lf 9150666050922397696102) (lf 13758931077) (lf 13758931077)) (lf 123710025212113) (lf 3162411))) (node (node (node (lf 112710479093893) (lf 3375461) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167055019) (lf 8412634130898297126964) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 7305676342096147333132) (lf 7449731147) (lf 7449731147)) (lf 1630363545429098538)) (node (node (lf 46732801187861) (lf 1035922479140667403) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 8412679167994082541622) (lf 3691405347) (lf 3691405347)) (lf 9002984002601856041108) (lf 1728691)) (node (node (lf 120409073868947) (lf 1080983764853276683) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341807) (lf 9150593983432754987092) (lf 4228341807) (lf 4228341807)) (lf 999920078253867210) (lf 3227907)) (node (node (lf 11476967587) (lf 8855491083462813499420) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 999890384593862694) (lf 15503777987) (lf 15503777987)) (lf 1859683) (lf 3375413))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 7822230229749414133804) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 1103500667773452336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 6913024035)) (node (node (lf 918828891648401540) (lf 3539301) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 7896161325630509187124) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027448519) (lf 765688909446594572) (lf 14027448519) (lf 14027448519)) (lf 129758144512202)) (node (node (lf 14295408787) (lf 819754091852234763) (lf 14295408787) (lf 14295408787)) (node (lf 12550840499) (lf 8412697182392592056374) (lf 12550840499) (lf 12550840499)) (lf 52232775721031) (lf 958549)) (node (node (lf 981886983952621714) (lf 1035951066443415563) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325111) (lf 8855473099850629562452) (lf 12819325111) (lf 12819325111)) (lf 15101305051) (lf 3326211))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 9150404810258172526636) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 16442572904) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 57731139018789)) (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 8486484157588052852788) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595533) (lf 747680008495218710) (lf 132505178595533) (lf 132505178595533)) (lf 62129856929895)) (node (node (lf 10256632915856606773254) (lf 1053941275965161483) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134152566751380) (lf 9150620988537844842550) (lf 134152566751380) (lf 134152566751380)) (lf 122609976533143) (lf 16712130743)) (node (node (lf 990878240020267148) (lf 1117019159478976523) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 9150639020528540401750) (lf 13624713411) (lf 13624713411)) (lf 52232909938767) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3539277) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 9150611975841031946284) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921925) (lf 5903624713299868942348) (lf 44535388921925) (lf 44535388921925)) (lf 57731273482311)) (node (node (lf 5436219409) (lf 3506553) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 8855491096656953032756) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 792727000287936554) (lf 6107603027) (lf 6107603027)) (lf 132507057660081)) (node (node (lf 14563942551) (lf 1116992772206690358) (lf 14563942551) (lf 14563942551)) (node (lf 855784546461073558) (lf 9150611983537613340730) (lf 855784546461073558) (lf 855784546461073558)) (lf 136903762043093) (lf 140754200461528)) (node (node (lf 10671579287) (lf 7527091322972686172188) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 8855473106447699329120) (lf 55531042021381) (lf 55531042021381)) (lf 14967038111) (lf 3522845))) (node (node (node (lf 352267) (lf 3391835) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 7896044232040197341236) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707800064226900869260) (lf 6125012663782550487052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1108012517094375590)) (node (node (lf 14161191059) (lf 1026906483658555399) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 9150503894947532996662) (lf 16174686383) (lf 16174686383)) (lf 48933972369477) (lf 679987)) (node (node (lf 85232590831888008332066826) (lf 1117009263874179083) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 9150621000632472748108) (lf 105015911276715) (lf 105015911276715)) (lf 1558297154224275530) (lf 17181687998)) (node (node (lf 10805813393) (lf 8265105201110486532124) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289221) (lf 666609718516678668) (lf 117111747289221) (lf 117111747289221)) (lf 123710025113761) (lf 3326251)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 8486313016404165951532) (lf 1351717) (lf 1351717)) (node (lf 14564335813) (lf 134703328591940) (lf 14564335813) (lf 14564335813)) (lf 15772459235)) (node (node (lf 253969) (lf 3228009) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 8486457135990288580660) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 7453367388276404027404) (lf 14966972615) (lf 14966972615)) (lf 129207784521898)) (node (node (lf 10537312389) (lf 954862082686615563) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 9150566945342316298294) (lf 12282388643) (lf 12282388643)) (lf 103367511432038939215151174) (lf 2007253)) (node (node (lf 15944730714125) (lf 1035953265466703883) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 8486484176279750525014) (lf 12819292319) (lf 12819292319)) (lf 15101305045) (lf 3227913))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 8855355984270085161004) (lf 15369281669) (lf 15369281669)) (node (lf 129206375243971) (lf 747680004065902600) (lf 129206375243971) (lf 129206375243971)) (lf 13134604255219358924836)) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907596) (lf 8412724202890844700724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948557) (lf 7453250305681208459296) (lf 16174948557) (lf 16174948557)) (lf 110620845065368920025317422)) (node (node (lf 84023517546408279781031942) (lf 1116991671687872523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309043) (lf 9150503897146556252218) (lf 4228309043) (lf 4228309043)) (lf 8191327264458147414166) (lf 16577781975)) (node (node (lf 2214846487) (lf 8412490002516081475612) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (lf 12913148743045081579550) (lf 3277079))) (node (node (node (lf 319495) (lf 3342675) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 6863008549512073887796) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061920104460) (lf 6493920523659648335884) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 56631493189671)) (node (node (lf 11879587985) (lf 3375485) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 7822257256844736544822) (lf 11745452199) (lf 11745452199)) (node (lf 102157552558725185994768402) (lf 972870984980430890) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 132506990543024)) (node (node (lf 118757994446996) (lf 1026932871938015243) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107989974220062870) (lf 7896161338824648720460) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16711885015) (lf 2105565)) (node (node (lf 14966579351) (lf 8486322014807327686684) (lf 14966579351) (lf 14966579351)) (node (lf 14295802051) (lf 8634112179761805312100) (lf 14295802051) (lf 14295802051)) (lf 53332690018337) (lf 3309861))) (node (node (node (lf 42334217805837) (lf 3277151) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 8633913994989921583156) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 693631315811188748) (lf 1695823) (lf 1695823)) (lf 66528037642341)) (node (node (lf 12013756563) (lf 810742494416699403) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 8412670160794827784246) (lf 16174686353) (lf 16174686353)) (lf 12544308436063486623764) (lf 2007251)) (node (node (lf 120407194837147) (lf 1117010363385823239) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155454634) (lf 8486466160781729382484) (lf 104466155454634) (lf 104466155454634)) (lf 12765570287405265141786) (lf 2105569)) (node (node (lf 1008894837821505680) (lf 9150593952646429409308) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027664488512300269574) (lf 134699570495500) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 141302345375905) (lf 3506477)))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (node (lf 55528357404677) (lf 7527091331768779194412) (lf 55528357404677) (lf 55528357404677)) (node (lf 14497136836) (lf 134703731245130) (lf 14497136836) (lf 14497136836)) (lf 15504007363)) (node (node (lf 385035) (lf 3441003) (lf 385035) (lf 385035)) (node (lf 1351106279510458380) (lf 8265105214304626065460) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192781) (lf 909804097925365772) (lf 62128917192781) (lf 62128917192781)) (lf 15906726061)) (node (node (lf 14295408773) (lf 981883680853491723) (lf 14295408773) (lf 14295408773)) (node (lf 6863008549520194945170) (lf 8855446061760190873654) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 103367511432038389123694614) (lf 8121147479)) (node (node (lf 1279039888305586188) (lf 1117018059967332359) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4228259873) (lf 8855446079352376918102) (lf 4228259873) (lf 4228259873)) (lf 14832803997) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3244363) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 8486457131592242069548) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 91266847391752) (lf 129207314800843) (lf 129207314800843)) (lf 130307497435301)) (node (node (lf 927837191354318982) (lf 3424627) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 9150593965840568942644) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 7969759141945038684196) (lf 132505178579089) (lf 132505178579089)) (lf 62129856913489)) (node (node (lf 14429708439) (lf 981884783385329718) (lf 14429708439) (lf 14429708439)) (node (lf 3691307031) (lf 8412679170193105797178) (lf 3691307031) (lf 3691307031)) (lf 9076798001593970114710) (lf 8121147497)) (node (node (lf 6375596059) (lf 7527082315773431414812) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 9150621008329054142554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15101321431) (lf 3195163))) (node (node (node (lf 1630343) (lf 3473749) (lf 1630343) (lf 1630343)) (node (lf 11812520100) (lf 8043600170231632674868) (lf 11812520100) (lf 11812520100)) (node (lf 121510062301387) (lf 7453151215494289850380) (lf 121510062301387) (lf 121510062301387)) (lf 108203214782563297027211302)) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 8855274924974350483510) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 111058057232458) (lf 14295916691) (lf 14295916691)) (lf 974965)) (node (node (lf 1269787) (lf 963886877550231636) (lf 1269787) (lf 1269787)) (node (lf 991287) (lf 9150548943038434689100) (lf 991287) (lf 991287)) (lf 16711885013) (lf 140753864851676)) (node (node (lf 2214830097) (lf 8412553052910864777244) (lf 2214830097) (lf 2214830097)) (node (lf 125908377182403) (lf 9150666049822886068324) (lf 125908377182403) (lf 125908377182403)) (lf 1585320401457315872) (lf 3260711))) (node (node (node (lf 112710479126669) (lf 3440993) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 7896125296833490157620) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 7453223273088327909388) (lf 7449747535) (lf 7449747535)) (lf 1925227)) (node (node (lf 46731190509587) (lf 981879282806915083) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959857203) (lf 9150539923744552026166) (lf 3959857203) (lf 3959857203)) (lf 121510330671253) (lf 2023603)) (node (node (lf 102815008776339) (lf 1026940568519524363) (lf 102815008776339) (lf 102815008776339)) (node (lf 855786745484361882) (lf 8412724220483030745172) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610245066907) (lf 3162371)) (node (node (lf 3422855203) (lf 9150611967044938924060) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768159698950) (lf 1103500666699710496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9445746397716005126304) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 8412535047308448284716) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 1103503968992739416) (lf 58829979623499) (lf 58829979623499)) (lf 8634112179769926238370)) (node (node (lf 647215) (lf 3162479) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 8855401024664405458996) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540220432) (lf 6125039690877872898070) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 15906676941)) (node (node (lf 117110136348821) (lf 1026919677798285319) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557072917) (lf 8855464076158700388406) (lf 3557072917) (lf 3557072917)) (lf 122609976631495) (lf 7986667575)) (node (node (lf 88521223348365) (lf 1053968763756265483) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 8855464093750886432854) (lf 5033730115) (lf 5033730115)) (lf 53332690034775) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3391821) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 9150566939844758159404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053962173398221003) (lf 118754235842568) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9003074083391570215076)) (node (node (lf 2214731785) (lf 3408249) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 9150611980239078457396) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353681) (lf 909818391576526886) (lf 132506252353681) (lf 132506252353681)) (lf 1657386792662138960)) (node (node (lf 118209782145171) (lf 1035927978913873974) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 8486511182484352008250) (lf 100617327796375) (lf 100617327796375)) (lf 66526963769431) (lf 1153058410315284696)) (node (node (lf 10805829787) (lf 8412526031313100505116) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 8634103170363527299168) (lf 55531042021443) (lf 55531042021443)) (lf 14967070935) (lf 3391773))) (node (node (node (lf 145136138895364) (lf 3408215) (lf 145136138895364) (lf 145136138895364)) (node (lf 1441956) (lf 8633895980591412068404) (lf 1441956) (lf 1441956)) (node (lf 130306155323533) (lf 666609717644263436) (lf 130306155323533) (lf 130306155323533)) (lf 135255434215590)) (node (node (lf 1812127763) (lf 98965106622475) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 8265060179407863906358) (lf 62125695672337) (lf 62125695672337)) (lf 14698569923) (lf 974931)) (node (node (lf 50031738724379) (lf 1053958868151468043) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 8486529206778466173004) (lf 34638576050203) (lf 34638576050203)) (lf 16711950553) (lf 16577716415)) (node (node (lf 10625756950164884652048) (lf 8265096193911231774748) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369674949) (lf 9150666053121420951658) (lf 15369674949) (lf 15369674949)) (lf 123710025212065) (lf 3195179))) (node (node (node (lf 112711552835717) (lf 3391845) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 8486421107193269551156) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989319) (lf 7453250294686092181516) (lf 6375989319) (lf 6375989319)) (lf 1630363545428901930)) (node (node (lf 46732801122309) (lf 1053936877918584843) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691405331) (lf 8486466144289054965814) (lf 3691405331) (lf 3691405331)) (lf 9003002017000365523092) (lf 1108019663920054450)) (node (node (lf 837756402579759250) (lf 1117012563415990362) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341791) (lf 8486529211176512684116) (lf 4228341791) (lf 4228341791)) (lf 999920078253867162) (lf 3252619)) (node (node (lf 12013838499) (lf 9150638988642703196188) (lf 12013838499) (lf 12013838499)) (node (lf 14430101703) (lf 134701315325990) (lf 14430101703) (lf 14430101703)) (lf 6913040483) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p37236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1406387850089fb1c3c27e44f98e1e13e227fc70f09fd0c9e388832686571c4419543258e220c923a0c70b0e81348e3888d2299bb015466e4e2d8b2238ae3b787569c53186c01547ed915e1fb239fc60f0d19153e2a787250e7d389e35184629ba306d402783391ba138963d888190701101e02b84069c471db43b3481990e22062710c33700b120ee40d883a9c3f12bc23147b591961ed270ec02707d5386e0e58e049c3300940c34e1781c600aa70ac2f719ed384e0e080b69c2300a41f54e0f826203ca706c4030a651e8624786668f37013c3cd40a18f420282705c55d0bf538260698e07890e02da702c0d31c07122405b4e01897217ea3d3c8a50f4d37fe0258d9c9bfb12e436a4dfb904e1e326fcc55d0be137de05480829beb03340414ddb8746376a415c82b0141361e15e8d86919b20a441ac8cd106937ce16480b68f370cc4120405d809602843cd88cb0f1a01740028d889be30bb405b4def808602126f6c0d31bd536a60508da9025137ae02a82cb016d37a6020808a9bcf0ce402c4de5896202da039c02f00e5378e06084790efd36c6238804b1b612126050879b1196212424f405b8096001c02d47a58f4a02826f0c0430105377e02581289bbb0e9c2214ddb8cf2109a3bfc04b0efd37663cd80a080c3012c0304d899b1208ea45ac8d3116a1ba26ebc78f0fed360e6c180609b2f012c02d4d95809600d402d47d98ba2128202cc04b00b221c43ec8239001e00146ca405980961e4c3d88058905720ac11f4817914a205a3bdc0150142365c3bd47e590e21f926eac1fd055d20c640d88308f3b1e740504dd38f1e1e5a6e8c0df024d373e264859f0ad137365d7841f16bd09a603382689b970acc15882c905112036469880c8f33213440d87989b6f032c1538db69b93080c16782889b8f1d2445f88d311a11e2e3c5885890cf234c4334dc58f5a1f82460c8c311811e8e3d180a090a7234c4294dc3848e0d226d0c0c91b41370622e80869b7f131c67b47dd91961f726dec1d1016d36ee0fc865104811f5645e87d48f1f22f43c7480b809a02846d4812e8feb237440547df8fbe1fd417047f38fe60b8267bc6e90e9233dc4594db98c56363e3748d8f10f936de02080829b67087412b4da780ce013c0fc8db304d61f4c6d1c8cd0fbd20ae6d387d48fa3013c6d947858086021a3bcc7d10fb21de43c2878d105e368a3cfc79f01411dfe050879b0f3e1de43bf878d1056368e6d1805c9b6b22f44154db383f208ea6d8c3a307e136be1d1850d07ed36b6168828880b3016400181268feb23343fa4dab890a02da6d2cda501411eb645e87ac9b531eb46d3c8bd0f3d36963d08d25024d1fe63c287f89b47001c1f84da1833e36023d4c8cb0f51367e0268033017e367602c8d838142360c3c647bb914a1eea6c8cd910fa1366e0d981269b33232c3e847b7919a1eda413c8cb104d365e466879c8f5f1ebc45287d69b2b049c02c8d938f523646465878c9b1f23744594d8d8f0a1f626c5c2d30699225646988949b131f6405087850f45361e0fc82389b0b03a40c347f381421fcc6c1c8cb0f35360601f8082915b1b043c4c78911591d0e3b687628a8f1c3c1ec859509f1081e38785470e85081610282070dfd1e2e3c588c6919f233c3a44d7f82720d326bec07708d935ee0af81909af304446b9c7111ae535de25e80b69aeb03440f74d73860a0c9a3a2c70b0a9e1d126b2c7490bb235944684d718e4e35aa6b7c70b0ee21cfa6b6c359141935ae38587449ad334740154d678bae1c1c262887710aa13ba6b2c8d310e9358e0f38d618226068a6afc70f09a215242cb811309f5357624986ca9ab71c3c1838119064d22de45b86e89ab312dc3684d578f822156461885490cb219446e87bc8e471c2c39187409aab21b443d88109aa721446a8c8dd10c9353e385873e9a9b1ba443488c3116d352e2878d4990a2217646e885c9a8f0dc41b9831305051ffe46187fe9a8b0094013861e9a87166403b81eb0349350616882809a7f0b3c14143c98792005441288cb0eed34f634a858b0862118a69dc73d0baa34e646088c310ed34de38686390eaa13e269ac76b0e8134ce0ff81fd06e934c61b8837503fa34be16882829a5b149c28f80f28a6b0eb429a4b6589160eb42214b6196c22d94334866f16cd2d965b5866b16c92d865b18b610cda2d7a3a3c7730e8d34ae17087d111961fca694c48f039e149c2e44d27905a349645287ae9a470c1c19240af815e00aa690c7050c5e347e3a488811186235268ec1ff04021bfa68dc48d0885346607384e29a2f16442344d158de61be42984d13838a1722688c59108d9343e05180ab03dd343638587210e85342e05881ee9a13033c1784535891610ea297c5350dea14ba2f7c5ef0bd61d5a2f2c5e50bba1d5a683c711045a1902682c4090a5d340e1d384551a03121421d4cff8b321d5a67ec41f19f7159c67cc74910ca33de46e88ce99eb080c1404cf3883e19fa43fc8d310fd33c614a8cef8e921fb445788d699db1a8c2c8875699d71bf437a824b069933a620f856c99cf039c07881a299cb12a425d80b6972f03c40c04b7b8df21bd432e4b7196e22dec29e8b9696e314fc2a08b7099c7135426b802a99c30b743624cdf85f60dec1b04cdd84060b3c1284cdb8b3e13242b34cd985ba0a5239ec7030e79) (ReplayFast.packedGroup 6 0xb5c75e8763059a02dc176829711f9078e0f581e3016d3bd608984fa9de70b7414b4edf9dbe25e43e189870b6a3baa778c0fd03293bbe3f882989ddb124c6fc4eeb9d7a1d82774c22d06493b9e37a87609dcb154c2f84ee38b6a1d8276fc7c3130e3b7c03280691d5e15ac2b6895d0b3a130c264896b0e56150c29685f11dc3102427c4edf80ca01a42c3858f12f23abc4ae4edd8fea1ef276dc2770d113b161b2894a8f873b143e187570e221c2c4918359134d3b6646782f70fea0d9276bcdc70e793b5613b836e9d7f21b4475c7570e0222ea3e1cec500ca01a403187c311d6165c2c685991daa25744bc895113423abc43588431aba113a3e1c06500d23afc3e187bd0f8e210c6a88ed712f215b436d87489daf3b1403480630b162544767844f1aba268276ac06500d2165c2c6859912ba25e44a88eaf1d9e210c4354ed385ee0d92762cec513423acc34c8889131e3b4638288ce9d9b07f41414ec59d8a3b3476789510d2a1a7c4cf8ecb131d3b3e03480631d853b36034806710863b344c78693133e1a0436c88b29d9b211438288ba9d9701a40338eb09d8b01a4031889b11262114762869f131e3b2638288b29d8f047c1954ec592a23b0e24b844e9d831d7c1b84ebf80ca018c75c4ebd8e42269c3968ebb86ae250275cc1db03253ade42a84ed07720f0431c898e9d6b122425f80b69d6701a403386990d22263c4cf8eb18c021a02757c4c70ad93ab639587689d57013c4178db51b1a1e7c005823a9d53032405b4ea78b16160a752c35f0701179e06885e69d470e8c746ce9907e1380e24781bf0a3e3a342bb81eb0b91349e0e280d11c0511ee026850d08f6349c0974ea1806a3a7e0608d969d3b18543434e9b8b2606a274ccdfb1b2d3a5e64b865119253a562dc85b5016e007c0c045bd8b7a3a4e26c857c9d23071c074817e9d1f1a8c2354e8d8aee2e5a745c333024d17e62ae85f38bf21d3c2f94e8983720ce40934e8789b2161c2d8857c8a37050428d81549d0b038c0df819902fd3a0e39d86728e7f1a4c39f4e8182fe060c078857c8fbf0a340fa87de869f0af40fc835f06720d3a73fc627192938a630e8e289cfb165c3ab4e7b880e105273cc2cd05e139de39687609ceb0ec41d786fe9b23364411d4dd1867237443d782389ce71e3402f4e718066017a737c4a70d9539b644f88690acd39ae3ba86ca9b8b3714136434f869e09b2734c4c70acd399e18283249ccb123c2034e6380a6073405b4e618f2a21342504e5f8d2a1a3272ec6911cb7183c31c4e598d221a2a709c0531c251b2636486c70ead395e2ff862c9cab158c0b445e78bce07ba729c1d10721394616681d11c09393e2a284d10a8d39363b687569c9703840a04e4980260fc2723c345067a1bfa722c2f706c1390e225807085530aa43ab4d2b8572192c35c8d2b04753906286812e9c7f204c3744e3d865a0e423d3c7a70f0138ee346860f0c3a08d271cc3a5080d38de2818643080d38d668e82348fc336343c98060869f0d3c3f04e33890e101a718c72b0ec138be41087489c130f6c31c4de3895e1b523efc2b70fbe09aa6efcd1f0c59376e01280eb064e08d26ecc35d072137060668dc09b771a5c1574daf9b26365a6d3c3ab07521bfa6cfc1b710f536266cb8d931b3523763b58d0c91b71dbc39585b70ec11f3610c87cd0fc1236645d88790ba9235e22688d5908a22ea1a7c7d51b0d0d1e1a386f7069d234e3c78d9691a3013c6c4482b809e20aa3bcc0691bc501460288778919706bc6cf47d988ea1f62461c0691bb522f624185ae917301446dd447b88f636ba45bc0571c1122be0d78dde80e7018c03948a9857a369a02fc04b00bd18b6382862c82cb01940b24239809e08e2135c06704d5059e032816682d301940b443f380a20fca1f8c05107e11096034842487df01441f743f780a20fda1fac05107e908f6027823c8483013c120423b809e08ea11fc04f047d04be026812e82530134094412b809a04aa096c04d0259049e0268126884701a4211407180c601c2453c49708990c86384832089e71c1c27944f18e0e13c2277c70709dd09b6033826c884f01a421344ed8e0e13b2317c7050c5d18a638286288c571c14315454f8e16153a44fc8c3116d218646188609103230c440489991a622e241fc8d3107d1efe46987be8efb22f43be488f917a223a404c8bd10111f3645e87cc90f7232c6ec477791961dda419c8cb113d208e46588329043208c41048139046204a402c82310091fc641187f08f8f208c3e3487990f621e2436c87b10d9218e43d886290b321ec42c484590f621123e2c87b0f89224e4578898908722bc4214883915e220a3c3c8dd0f0d222646e88929037237444444cf9036133a452c81b1151213640d884c90e321c4453489190e222423e7c8710f9d0c0e452830290df229443747c9914a1f223a4c8db0e9122ee46c8748917323443a448b391ae1d22427c8d50e911ba645d86e88ff722e4374478791661ba2267c84f099d0c0e3fd8302802b1e1c00a47838f0600523c0c78100291df63be80148eef1ddc00a4d87809e361a6cdc0df009a366a6b1c5971ac5081e39282069a6b1c2c69a47478e161d1a31dc70d0c750ca6388832884a3015412844fb8e1e13ea0a0c053028118e638686388c831c34320463d8e1a18f231fc70d0c7d)) (q (ReplayFast.packedGroup 6 0x41363508756a09713142764dd79bae0b82824c2410f5e04ba823c05700aa1992822c58d0ead410e02a8053070e0c341a850418e4234d281fc05500a60c141a6503d80ae01543068662a0771a1432e503985722342028c051047540de37c86fd041940d61868370a06716340d4503183e640be162823aa05b165c27c48d391a6212a815c76d0ec140a630a865ca04f0e9c21d50258e5a1d8a811c56502d140860de901f858e0e0280ec1b301be04ba80dc4db20330ed437f50178af214d280ac2bd04811b3e367874d0da522a60dc812e8b7b162c21485bc85bf01a433c81f911a208ec45487db05be22943575013808a18fa770c5b70ede150c2f884d11dc214b2808c8b3112619ea408c81110da15a2807c76f0ec54036449886aa017014c05b4b5f8c02180c5af50098e521d82803c7150e79401626890038e661bfa719c4171c66106a800c5570a8d3ffe30086289ffb070c7b844e98dc613a43164ffb8eaa06940d1803f010d3fe6218846a9fef183431c4ff5908a22127f9c06f08a722cc42184529fe31ccc2964f3b8c023cec33d48d591aa229a7f7c6a70c0619ea7f6c6a301020aba7f5c3d107c600aa70ec0191c393fa6021808a9fcf36446cb4fe58b3a17627f1c71d1fc3180c67b4fdf8e521d0a7eec3790ec53f6e2ff870519ed3f6624b88d89faf3dcc2eb4fd58ff63f4e42c84ec9fa31a643ab4fcf8b3211a27e6c55909f53f2e2a88fc98806105a7e3c59d0b09200644188009f8b03d40d34fc38e5e38327e0c58f0a863c2a7dfc47d0d6221c43d14fbd8e921f1c0ca4fbb8c0218aa7dcc41f0cf53ede20f85669f6b131c2774d499a9213ba7d9c60104ce107c3404fb189a6160a7d7c8b30f121afa7d6c893101d22b645688b29f5722cc7d4c8830c513e9e449867c9d4711e47514fa59d6e19f27d1c8b30f121b0a6e9c5b70be901ce0178d971ba601ca3c5c78b09dd3e86263895d92ba213a7cfcf3109d93e763818ed69f37099c46787f506c10826104820b0dfd3e663a583131f2f1bfc10583749f2b019c15b87a2919b11e41d183f7119a109a7c9c0d309813e4623e83a30ca20fda7c7c0df1b51335608a832a9967148c1d784068b5b17342d64cb1996633542e88cb0996717342e98cb29f1b032c14f80869f17033c0e180b69f13033c7c3c1c5016d3e16164829d1f0707f41404f8183863dda7bfc3fb0055261e26c89869efb180431644498892111c6294f7b8bfe180c58e4f7981a2032462c4e9988e63a641fa47df8cf21f7a3f3c8a50fcd3dde16683909eeb131c67e4f7390f222ea7b8c2d1016d3dbe5b285351edb1a5434440d981b2037c622445f88be021c34e84c09b5301346d44f6b809200aa7b4c1f5052209a27b3c76f0ec13d9630b87310dfd3d8e240864907e13d860e380e902813d7e0e4836b1ebb0b441c84f5b86d635027acc0cb010d3d5e2cc808103511d1e22385d48abf157c3a34d678a76359a7aac5ff0c553d4e262853b09dd36e62ff8db89ea304441934f4f8b1e13e27a6c7271e971dc43a04f4989b215fa7a3c0e302fd3d1630783df0c713d0e31c83b909d93d0626984f89e7f1a443ab4f3d89f21bd46a74f3b8c52220444b4f398d321b5279bc8b30f121b1279ac0cd010d3cce37d863e9e63216445d47738ee6353a797c58909a613ea796c20f06553cae429887f0c521b8c2764f2989a613fa793c30706513c9618383269e47162c0408f2182ea069a78fc8cf111219fa78ec22d06513c6e1828f029e331ccc1a54f1787be3c5626884fc9e270f7c2804f11845a0caa787c7750ead38063ba8e009e1b22cc44986809e17134427d4f09860a0ca2783c55309f13c161f2863e9e071ccc09c834a9e0308c46914eff84ee0dd277ec60f0d0d3bee2c584310af93be62c689869def154420d4edf8c2218e2762c42d0af93aee3998139134f154429849a190ea17524cfc3b909f1263e39981390a9214c24c3c1750afd25e61ef8d3692d7184c015495d90aa13ba3e1c7c70e910bb617687c30fea1dac4d38703119d1f0e17687c311821dac4d3894b8e06213a4a0c11d09fd248e309861100551f0e176876b134e1f0c4a589790b7e25ac38b876f130e14fc3b689a106ae1cf44a0866f06b2267c4c78ee91245252e17687c30b3a1dac4d3870300ca01a467c856a8f871f0c4bc82ed0ed6269c1ab89410e5a25744a583870ed13ade44488ce92bb1c0c032806900ce0d94373895c933f019403382f3061a3b124aeccf90ad925462a084ef09da03d41dc81a908da074c24985da8f870bb43b789870e9a1f0c4cf8ebb09861be426c84d312d6257429d8eb712a23af621886869d6f0bb43b689a10ede261c3a6806900c6125c75b8841089d3aee176876b134e1c0c3b689a10ede261c3a7806900c615f42188951092e23f646a844e91d7134c2be47c385da1dac4d3870300ca01a403388cf11121a04372836512963af43b483871d750bb63e182ed13423b7c435889311d6267c765898f0e1a1d5c3508ef711f91f0e76f886d0f86261c2c7895d0e0e22ea475cedf05da268443688eb1dee1a5c47e4ef79dbe21ac3f68eeb80c6019c7794ebf80d2019c33f4eb389661b2a6f8c2e51be10bb61768eea91c31bac3ab42ed85da3b7c43588931d663afa176c7c3130e16e42dd8edf10d6224c75987ed11c2018c03385dd0da2) (q (ReplayFast.packedGroup 6 0x1c2444a867f088a02340068001013201940348067091a10f421f8029003a0ed41d6857912a632ac6188d970f1a209c1f889618c063c324a9c06500c634fc1438283014e0b44043837118de31ac63386f70ca2199c17648fb8e12225433f844511ef240435288b300d2018c03387ed1086224c14c84510d02083c1dc85fd0c7919fe350869d0cfe265247ac8950eaa0194034806312c2240434c88fb1d96226c422886d08a215ac1dc83c111ee254c47a4961912a1d54032806900c61a8434e89951d96226c422886d08a215ac1dc83c112fa25844a9c4d3129f044c27f48ff93521a7447f48b18ade22c44bb48f3892e1752458c8f30b3a2254384806500d2018c4588697129e22cc46788431aa23b3c228856b124e0ee41e0897b0aba42e44af48b191e6167444a870900ca01a40318c871dd6254c45988cf1086354476784510ad6249c1dc83c111ee22c447a4c878e1233ba4bbc56f11e622543aa874d00d2018c4bb89899086256a4bbcecf089e3bb4493496d80d225b466d897a92eb1bdc1b7495b8e1222ca4aac2150531254e4a788fb0d2623fa4a7c6a10d2e2642493c8950eaa01a4031806713121a5c34988f91306085414c87e90fde3544422845107720f044ad89271253156427c492780ca01a426184d30ada25d248bc175212123ce44a88f30e121d34034806712263b2c7f7868105da1b8c80489170b3a22cc67e884312ee3b3c2da8982922f1d34804859d0d4222cc67e884311ee3b3c2da88f892271c2475b48f38e1201a40338f1f00d2018c0338cef052e1aec47e48958e12018c03388950d421a6434f8955121623ca487ccef052d225644a870900c6019c4a786a30d3623ec4ca890b99de3bca44ececb042a3bbc44e48958e12242c44a86970d4619fc4a9490b8e12018c033821511df33bc14c48958e1223cc34a867f11fd21ae18683488ac31584686456f91de2484382856f12161a54493867f9d6e3b2a2b7c56f11de248444a89290cfe01a4031844f107a2224662456f91de24842b78895125201a403189131216125c48e886b108611441dc83c11162243a489c67f112a24a435d870500d2019c34a8f1f124d21ae462867f112a24a435e84930ade1d543a6886a91df2254494867f0d4223ba435c5b50be214e42ad854b125e244c38b873c8adf2254494867f00d2018c03389170ade242c643886b1086113c35d8d0511263cf2682c67f112a24a485d889b198b3b2c493869711df0b744774c87922e331448e8c87121e154c3aa874d00ca01a42b6856b098613242ce8f4f2136244c2f885f50286341285dc56f1216331448e875500d2018c422886d217515be662891d122e321c48785530eaa1d3403280690d3e1a542a384ad1242249c26185f11d96167444d886d0add321e03280691d5e21ac4498c8700ca01a4757886b1126210c44a89290cfe018c0338451089e0f0435d8f3d924233cc3498926998b245c0328069198a21ac66d89130e5615ac2ce8ec98e9a1d82662c8951252210c4498ecf190f242c34f869512423b2c49348df8a8a13e2458c5532171225634c89210d22249c76588891da119fe03180670cfe24a434e86910d3223bc49389211d9622743f882968cff237c3a6806900c6019c45889270cfe22541768ec91d961a0449085fd0e524024350865f0cba1d8c1248d3f091e074405b8cc50196321a764c89d0fe2224c0318067052e23bc3508ec91241225633f88b1124e01a435388951fdd19fe458892700c6019c79e89210d421a7c477890b052e01a403180670fd21fbc44488450cfe1adc2274f3d8e9a19a433782ed0e4624ba458c06300ce1a5c47782970d2a242c34989210eaa01a403187e90fde1fc46a8884511623cf4497866f0d8a125c48e90bb88a2019403483b90782243c2a990bb09f13cf63f588810d2a242c34989210eaa1d3439182ed0bfe19a431483b90782243c2ab8f3ca177130c269856d122d42e62698f4e912b225445586c09d1b1544297423d9d1a08f285bc731069a42d637d8662a167183c349863a927f0cdc49f50b18a6642be37e834ca15b0c1c1b850ab9c960552028ce8d00a140560fc9014a1531cac26c85bf0a593d262df8f48a14f1dbc3b250a5808a048a6a4c4c50a2a14f46a450a385c608d2850c66f0cda2d0a84fc66f0cda2f3a84ec3c11ef9145629e84c50a29426e2c784faa133034c06785f2a12f032c15382f0a12b183432e509397120f045b3509189a615fa847c1cb1e8d423637f8da72117186401550898a823e72211c39f088e108a69fc2031a7d20ae1618331105539de73b8390a10f1a5430d842f0d0d42160fd8250a10709dc1564957a106256429f8956a107150429e8968a1030bd467b502f8ca240ba83fc599035141f60cd8084a0f7131c276507990a621d42ed503983e640e283bcf730bb541d62f090738ac61722838c57903011f9613487e51f2941be1968f5e98f7018c0348c7aa0db06ec2868128a0d7162c234506983e608e2833c26719bd419602b80530df21bcc29b506383f223423e8c2bd0fa1418634e8756a06b05d481a50438e5a410a82fc60d0c75417637c86f30a65416e3888cfea0b3076c4765057906a1f4a82ac5ff0c51414e1618de68ccb19943798660a0a31a8c040846ca08f1ca48234f8f83663e3a746c013000a3a32827c6990c71) (ReplayFast.packedGroup 6 0x1a04806856c8f93233c7868d510f91435667c8eaea1a70ed41d38638a1a30b2436650cf89ba00aa866c66d200d432e397865ca1931be4379852ca18f0f6c7fb50c5845218ea861c34b2183071c0748180a17f1b9c2774d5399b6354c7a950bd86a62cb285dc35714b942e61ab8a5894c30d5c53050ab8e521972841c59f1fad41e61868ccaa0e30e1c6655051861a31aa818c5390a59408e1c3872d0ed1407e80d8442a00b1b8c7864ff982ae0dc27dec1db032d3e2e3e181969e7b17fc3348faa9e3f08a43204f079e6213c277ec25104b53bbe1c2834a9ddb1c843b587609dd700ac18a8ee189ba1bfa76cc72120552386815876d11c13b3e3b286f706e1331666289fe9d4b076c7eb4e9986b23a5e1a98b049093031c42448739aa221ca74aceaf06b22eca745c7091db139fe20190a89c8742ac0a94e3f86a6251a717ce2f073537f63018e3e9bc707f431f4ddb8dde1d5a6e9c53b01fa076c83c8f529ba302b40154d918b161d5a6a4c04908d934161ac8cf586a62c82666c35919970d4c5954cc986ae2732662c35713a132d61ab8a5a995f0fa4119863e995b0d645eb4cab940203f45c64c9d913e225a64bc7030e0e2a5264ac35916f9324e1f4846c991f076c83b4c8d86b22e2a644c157190f1f0c6324c85917e1cf2640ca8d152231fe3828c6298fb271463dc357136931de206866498e3038c0914c6f86aa274a636cac918d70d5c52f4c6794c20d5c5654c6583b606425fcc3dd08d92fde5fb85cd0ba62fe2631c6011e1930e638380fd1f79307e2a0853b15412fde5fb85d1183d30c60df81ee8a37073c28d4c2d81c2376a615c7171a9116b623a85ac9353030c74c447b837611ea4c8c2bf1d4926260e58e9485870b0c6e845158e2e14524c3c6972105260e0db902292fb162c7fc497b8e1e401222fc0cd08bd25b605e8e4292bf0b347c549178ede374a489c1b91d1524063ba8dfc91871a6c6f147d9818a1f6223cc479118522f60de88bc91730b0445c48fd8b1e3c1a47bc58d12f523d62c48916884711c421148b1839641c244ac59920a11fa63958ee08da719a47aa467f8b1a261a2f3c1c50bcd1986183836e8adf1a4c77e43ef8eda4022151c2cf19e9077e34e86910d3602340ef80a90112021c4a9801d0881077e34e86910d36023421f843d12a60074045408d91ea22740434063811a1a444588693132a15bc34b8901042a018a04bc0410469018e03180671202321c14c408d916215bc44a84450e12025c3f481df011a0fbc47b806300ce01a463f88950d420a8c4ca8c771d96226c4228e7f08a10fbe0ef806500c601a40468c6d00ce31fc04b874d0d3a0fbc05a828506d61d9a1f7c1df011a018c034856f112a19841f784931312113a330c06303be019c034808d18fe1a7469f866087df018c03483ef19261a740338c7f0e9a19fc63b81fd05060b24369467f80ae018c033806918fe1a7469f8c7b00ca31b43a68095192e3254369864b059237cc8188285038e07243eb835d18ca323440b8339203d0fbe031806700d231fc34e8d3f07da31ec03480631d2e19941764099887e10f426983a709fd02362b788950e1201a4031867f011a124c47e408d83be018c0338c810ade22c404b8c85112a11144b6848b18fa30ac04680011b2e0234006809900c6019c3c68795104e21341f787d90a1a141c6388c63028e320a44ec01b003a0a0c05a843c8cff15bc45880970cfe34fc3f48895088a244c05a843d075a2272489cd3f112a11141418029087a122c44ec06900ce19941768913113923e63aa874d0ec21d9c37a836b0afd227630186808553194402841df8ade22c404b87e9112a1114384895f055223dc0ef80cd0eaa1d3406485f701961fa4154806900c6019c34c897d1996332465785d111f222744c1497d814e34fc4bbc28303fa09623e4c6e30ad9077e3f482a9112a111404481890e120234000809500ca01a4031806712ee332c6568c39033632bc6cb87910f92077c2e888fc92ef11140438041003634fc4bb497b82ea1602154c8950eaa1d443a6806900c6019c350869d05520a944ca8cb51d96226c42284510c4e33324afc56f1162025c44a844512be02a4066896d887a0e9c1d6841492bf2254222867f0f0a021c00e843d090a122c20a49538eaa249e0ba88ff8afe1fbe37e83748cff1fa4384867e8fd322543aa806900c6019c4d488ff0d32264410a82990fd21fbc6a8884508a2113c1dc83c10926257c47d89270ab213e426884d312d923ee3aa874d1dc923d605380a9050600a421e4097916215bc44a875500ca01a403180670b3a025c4d488ff0d32264410a82990fd21fbc6a888450ad611444bd83b90782257c2698928812f15bc458859d112a1114384806900c6019c33f8953012e31fc47d820f0082022c3a48eef11e923ee0338069196a018c63f8709112a19fc222897d011600fc47d497d80d2019c0328cad00c631fc0ce88fb863e327204bc56f116223ec384867f1a7e025c330c0a7050607f41778258812f15bc38488b10cfe34fc4a988fb0d32002c04b806900c625f463d8661191209640fe8235192a01246168c8f192e3a843258d908cc30194031806918da072c69f8c7b0592325464b82830c96008410582ed1be6123c330497d9a7e22542228087003601044bbc283059209624a9c56f1162)))) (q (q (ReplayFast.packedGroup 6 0x23e6259843e91bb434c8828442913b01bc0cb45738a822c422adc6eb0dda19722a7c6f70df61972036c55b0e9a01b489c913b138e438a062c8811ea901b62ad869b0d321a743aa874d083a0fbc89c913b11ba01b40628cc506b22da45ea8573149503162a789c280db156c46e874d227601b4062889d0d361a6420e835913ee40644ed48dd91f2254a44ec3ef0e0e1a7420e8359136629244a981df84c22582062c74d0d3644ec89c83ef0d321a7420e9173018a2a1480c8abe818b031480c9146818b26fc4a98261226d01b60c4855b0e9a44e41f787070d361a640ef80630d3a1d5420e806d01fa22ec42788590ffe22740628b5f1e1a098447f876102ae1c8461c88dd0522454419082f515cd227689c87610e423332036c74d22721a6c34c889d00da40648a3915a80db44e41ae806d22b9227634e874d113a44ec50a489d8d3a1d3489c9144818b01bc07e8707227a107445988bb18721fb442187c502ae113c0cb857f11fe06b406283b304c234fc44e843d12c20a5c14c812308de40e462551818dce0c82279c4f3110945fe38388b2a2fb0d644ea4ccd86a60d64513455b9422156a2b0c76d227233343b68560a2f70bd438e8786a2f30bbc36a4a118eda28428bbc76d0d9545d62a08ab0a2e7451450a496b8c8218ec1f4896aa2e314e48b7c49320ed45b62c5842902ea249c2bf86f90dfa34c41b8863f05a2116c14181a521b200847fe516b8df634c28b4c7310699459e107863aa2cb13647f84f9f8e0e3e7a8b1c06b0535458617780b6a1b301dc86c50bfa17e0c828afc4d922ab1ccc09c85309feb0bbc17380b69adf1cbc201852c9abb34fc4354a11895e1b2a423c1db1d720a3c1cd455b8eda45642ad88470eda44e44e3c3590ec21c8488f48478eda45642ad913914a60d5c89d8a948ab7156c508841d0eda44e442383590eda35748aa8353138d357689d89f694231c1c423876d083a26dc6ae89be908f1634470484188a23fd43164573878201bc423455b8ae621043b69139083a0d64383876d0e921f1c2ad91550ec21c848a4455b81fa2374508806f032e076c1a98b2116221c842ad8d6e94230d4c50f48dd86a62b82420c3ef0eda10748af854f9502284455d8ac1078201bc2ff84511082220442a86290cd62b2446e854f0a72412c54e515f8eda44e41ae841d00da1db48ad915522bb44ec55f515ba2762a12036d14700da32d28acd0d3220a10f280cc3c10e0e22ec4278c63108a220422882912139249e2c689269de30ecc80c484781fa1144420884710aa1f1c2788ef10986455e0ab857ea2ab1c1c6ae51538a7a15045c951518e0e085488983210dce1cec2774d5d878235728a2c3571405357645d88451aba1132036c70700da318a3e6c4b90d9501b61e087071176213c808884511020b04228909d00de01b40fa87cd1ed14506440909ca2530bd4190511d8e6221aa868d0d1050523be03788eea20b12143654c95992a2a2a2b9ced90ae61db489c8c8d9902447c54a4c8186b24382400c801064131f68a283208ae732043b68975227215cc8828c6c8ae74484894876d191a15cc89c8c7d22330d6488e4c8d8b0e23822b9cc8122421db489c83ef083a323438687570ae64462646cc8d06b24504838c353163132363839071191a150444c8357117e296c52e914f8cd6401a8a6c7c71042076c1ba836f02ae0de475c839b00d60b5c15751458dce13c2646c707155e323453d51418e0e076c838874901fa20843e38c65032e055c0358373055e3b3e1bc8ecea0e31c1c55f8a85191b22ec45983c1108a220c2288c8d1ef93b3e16b839a89e721642794c8d841e01ac1584c8184c21074640870d0eda0fbc76c87570ae63b3c8a28c8c9d9f1db47679141229a41c4564514d8eda44e48a0914b86b231aa8a4c35315cd4506130841d2281451e1ab8a50991b32345485145a28a1c241ac89611711451664b8961151d450e24286d0a2831c1c78685fd218944fe7f58638a27b13840be857ea26b121421e4c8184c210743b691391db20fbc640913518fe333289ac3ef190244d487f4c81990244ac89bc707226e31fc635513b8e421d8289cc3870e5a1d9289bcabb12c22ae289ac70912c20d645e951339e6213ca898c3c1209544be1d6848b087944b637e8370a2572afc63f8ac8a25316340ba857f11fe13841d98273087a02bc893c07b021e069a892c35322470d6457b512191c21d3c22b86caa23f0d4c57b511d86a6275288dc353161d446681586f706e925d64ba8764a22f132467b49e78a7a279a88ac36f03920602889c6012223347c31550118c0240426abcd571ea5443e5a589ff02be2ee2886c72b0dfd442e45f886719b544262fe8638a107076c841510791023df2882c35920e1440e221848508d934e62eb8d390e79385e27c84fb074e385a880c357162143fe1ac8bd4928316541f38940a1fb0d5458f499f8a72267a87dc7030e0a2afa87cc7030e1224b287bc5590a8d35566aa83649343219c4d050f586ae2c7a879c4c5113d43c61ed8894a1df0d5c58e50ed86ae2ca2875c6f90cb943a626d802aa1cf13cc276831f09d1439609c8e8ca1c72a54870c35714a5437e1ab8a56a1bb078405b50db8496199286cc1e7034925462cc88bf118e214c43c8950a1af1dbc80447c98e5e14b236cc85911091a063e486d90db6) (ReplayFast.packedGroup 6 0x324e2cc869f00fa324a8c9c5990d3e007403e83e9220545b637d86131a5d404e5d684c716f91d6689d85990d3e464c0ba916d0eba0dc437e86fb062a160c3ac807d07d2404c0d351c7891210a4231516d8d3e45b447b519387b6464a8e2c4c51f3d470e8d5836ea3833d840a951bf80a605428dec0d116b1464e34f91ad1dbe464c34f859900a6008476f9103237e066c8de5193a276166434f9103232601f437b875b11ba0dba8dfc14b033a46f631c86fb1a5d464e2cc869f220646f403e9193235d237646e80ad04f246ba8dec6f90dfa138c31f81711a61358e2cb81131ac61e140d34ed98b2e14e476c51bb8c061a9c33e51b98e321c5c52a51b7823e0c9a8dacaa314f633a455951b39ec2052a8d8d1ab06e146be8d5802b02e234ba8d6c3df231d46ae1898315005546a61868d5d870e1cb46ae51a786a6468a8d2cce91b9e2d5a8d1cb0f160a2b9c59591a18b3e33f28cfc69f0c71440e881846aa3070b241414f99845e18f26e8c7170e322bea3acc175227610b43ac875d1f3237446a34351861a0e1c396918306a146763a68762a33702d42e45199919e354467451978dfa1bd41c3834a9c9b1c3434c8e4ca32b0e9c21e51938e1a0c4c30986fe91bf134446f51918b3e268466d518f8b2e044c2ac8500a31b1cc48c4c24b0c1a197a8c3c15719d145ae31c916b0c8145ce0ab82610d01457626184f8a2b30d6483850c78d3e431a89dc70d0d3e33fa89bc1570ad944861868d5c85331c2442788b30ffe1fb419082991f8b01ac7e24d0d83a6068a636c15711f30c341c383708ac30c341c3836e887f125c037844e832b06640c0406d80da343447c81950ac234348c38441074e10fc2428b6500da31b45648557082131b62b081951a1a461c2208de315660ed4036841d0e6a2aec3828aa9119e354466d8a9d22e631b22b0c1950ac13b6608985009a1b01b42c48d0d0eea134c2bf913b226d343676c8d0ca20b14e47974d0d832a3434564876d227231aa686c06d11ea065488285890e1e1db489c8d0d20c20fbc2c484d30afe055c1ac8bd516d227fc5e58a4b17b62cac10a915b0bfe0bd489087c09a1b1a648ac494f8d3219023b8c21522b9065603681950ee2155c686419580da06544a788f98b1e1dd447c8ee4929f253c0ca9187088240ac3959189155a2a1455b8aa10b3e13246f190fb19f946260ca918708821db489c902b0e561bdc1f7894f076600a4036870f083a46342cb87570d3a1a6469781570e12213c4678d51231e1804838911b0ada336c37391891479463e5d98bc319b62e828c6c709088210fc1d383b5004e1214059841d0302463c34e83750da2098414e863f2319463e0148d2ea31b31fc786860317a5462e3ff86e50641462610a91209abb35741b74c638e62186437f494f832a01b41ac91870eda44e481586f708820e9c1d98027087e46246318597129d318e0598703083a06041ba826118c546266f18cb4a30f01b48c2c70f0d36165472651839a7e0dba697c3751a5e0dc28b9c30d12f5457642791218ffe220419091210c5923ee25c88faa2b701bc75c511d8c26088431d5105a1ee01b20cac06d032a43de26990f691c31a647fb4847863e0a6a0cac1950d321db48ac48418c26088c31d419580da134c87b88e100da23d488284d30b1215fc0ca911d0e1221044d98215109e22048a88f7c908301b4269858911ea15fc89b88e10c0244140ca911d083a211c5218b5d042a01bc4209151877224a2423c70909a616242bf81571176226463f876d22721f1440e8e2306f2211c895c353144d238603688f5220a134c2c4857f032a44743848a4722561a6c2c488e0a25727dc0ab913716c63da45e1511d82ae107487d8a15223a44ac3ba913b89663b92895c9c5157e43ec55b884f117644ac0ed88810f8a06440c980f5052213fc1dc8f7ca23b27140ab9137150a2adc7b4c06f11761f1475c47e78e5e1bfa0cac359032a01b447a8357136a1db489c4195a20a01b426985890afe0d7487b870302ae1ad420e9137109e22ec46088810f8a21140ca8eb918ca447407a901118fe13ec27f8099058214e41dc846f229e3df435887e71ed144de89b843d0052008c00e85551c2d44de3ba84851dc906565058a7b00de11440ca9121877203d427f511d94fa01bc50651058d3a01b42c4870f1c994236398908ca1ff14e427d50eb8b12134c024804509fd378e34c90d280db3b6403648dd9bc60a0a036c8dd00da1db489c9124a1ab43ac2964a7985d60aca46ec06d152a1db489c90e080db01b43b688dd1db201b41f7876d227229e4636870721fe43545ed8b2b177217fc38e84c72101435653c876d2272452a7e9cfff110b3f4c4424e958d3645da6bec4c7187313145c848dd8d32237253cca790d321db403688dc96b316646be4a7994f21a6c8904a798eda44e4036841d087e110405a902b1db200a437b8a7918721a74141837502ae3a541ac870721aa2d6274ac707117621b474a4c3980da1db461c4a79888200a421f80b50e0e1074882828322e622ec436837502ae3abc53c90191549442e85c8ab6a20b1214871c69d0d9540e6885873c96b32d6480c8a3e9bc7184c6f146238c4633da666c3c11f3d33161ac8aba91f3121447c4c39a20a10fa2f9c1d30be52d7e130837493b7131c7cf49c7849644724a9c31d19ed)) (q (ReplayFast.packedGroup 6 0x107c4aa8cd916a601ac5c685990d3611aa3d3c76d244910a68ea8429208232543d38359235241048ea8429192a42e43d3d04117962e6455b87a723522c623d3c4c50c021c1438f9080885310a41ac91d519f210a48d48c6b228a46e43d385410e0a22ec1ab8f9d10da241452b8a550cde40646e78a61228e055c73747a786b215040ba88f923720d5c7ce8a550cde13145308f9f223e0f048a3442999f2475482084290f4e343429d835323522c12686d0410f4e46a438288bb10b2446c26384ef01ea0d4c58292232346167c0ab85991a1a3f5a3d3c705142a2a845568c1f159222ec2cf901910b221b47eb91d1150a3d4c0e981570b321e9a214ccf923aa41040ba88f921b2332c82091d519f243640ba88f90e0a180442788810852085451e90f3144d10a6820817511f2163467c909d06a62b9c4a384290dfa48342c150d982ea23e43828a631542307c564871f098a18047cf8cf707820bcc2148a849cdf1db491286f10d3616641ba8371071643647378f70a2831c148a0522785de12f4367511f8eda4894378842899f341048ea8cf923523202214c175085133e63828b73152a447c0ab817519f22dd288fc8f9223d489634d8cfea4472c1467c8b0ea44305d485683070e223e5c3af8ef88ff71c7c17a87faa41f165c0ba84d30852160c4a0920ea43f100c332520d8b1a05d4216920d23550a6610a82f50531227e17a871f113d43ce17a871f21e5406620f9018a34313248d0521d841e0ca290dc40321b5486624b9076a417083c19251fd883a0b7438287490fe20a6c0358cd91166220c7be86790772482c8e9490b80d6242a69ac7271a69198616e839b0cc247f466c5217842a0a6290ac6010cf93e5e7cb8d2e9ad71bd46b552139a3e3ffa908c7f1110d483e21691aaa41b043c03e81a6840f1dac103520b892611927d3c8b30c023e9a67cccf91b9d48261ec918e885316642148d2f06ea0dc401082d10716436405b44298b8210a42c052078b8a0ffc2975205891a17226f2c4a31bc9480e806867aa40300a427151ff82ae373a7d8c59702ea3ec2226c41f089945068a0884ea3fb083c69151c5878247128fdc2f5099247e638f8cf6a3ef10548face75080d47ce3829112a3e31c7c28951ef86ae24e2046d1d5011947b67c980d3016a0bc28f5c7290ec547a61168d228cc30de41308660a3c7136c88651df89b60fec1db51d5860e3d428e9c2dd1f4526864d08566a39f08b431e51b589b61bfa8c9c41d1d5d45b642a90e109dd22b616e88aca2d735442b450e181ea0c9a046d04101193d0e8d78edf8086069a47fc4970d851d6616e86c08e8b0f8c31e47258e4a1d121e1d16719b10be634f8e0882cb0f6c231408da35a1d640b2858d02ea0be447f8c9707862a1454a8ab71596125c7a48c1f01190f0e8d6816502ea1d6417c88ff192e0f0c47c90e10a8229848a3849701190f0e0b28175078623fe3ac816502ea46b417c83591dbe16343848f4911f2447c85e9149092e023429d8e96811b226443a81750b1a41dc2ea81d30b3a069447f808d0b013b7e1ac816502ea47a217cc1750b1a0be23f7c48d08791e9e07a81a285f345b434c904f1dbe0f8c1e886fd06260c54057843d0b0505960b282f9155a0d5c8d48a5685f346b40b287a7152a1d645428ab7192e131c564841f125a22ec4678cfd10da22242cf8eaf1542055c8b682f915963fbc8658ac48f4f1d640b291ad192e1fbc8d687a722d6464c67c841f0a823abc0ab916d098e22ec4ed8859077213bc7a1863d045e03d48e951a7892616742ea51a58772276a8c9c35723c629428b5ca75121a107c45d88cf10da222466d8a870e5645ac5498fef151e461e30690caa2d7107c3b682f902ae15ac412c59d0ec11e9e8d68a9106ae478c52f41018f4e04023f7d1ad1516131c45d886d236a055c1e1c8f921710be634c8edf22d60c4c18a8fea84cb12ac36541658eb20d640b291a92235059638488bb108a21b441284c704ca14e48c391cf23264524674841f19fa055c2ce85cd089a113c27591a50fde0d4c51383c3083e1c2442787ff02ca2c9c17c896105220c828d2c709234d464e47c815706a246928c3cbcb0a762e9c4a2cccb06a304e41a84265904a131c38488bb10da21644ed84ef077203d407c80ff2326473c8f1918704ca28c45138ce9083e33f47f1815719b6167452491df14790996384835302cb131c45d886d03120d7457389451292468c67483bb083e33f42a881570b3a168c3f78165164e1ee44b082650ef9461e17982f523aa461c57351cf8e1246b445d886d239e055c8f4c8f920e1464e412870923c6332a412d1ad2326447a1e5c777104a0f2a8f3c20f23cb183431e51e391f2055c45d886d23a2167481150cb8806432a8f0c59d0ec9477e2a887efa2da100c39786630a5a34fc3f751db8e62476a8eecce115e9476e2018662a3b311348ebc84310ad401620f844d08a2173414890050acd47568b68d311a5e18fc00d91d38eaa46ba8e8c4c70ad1473e5ae9013175a33a45e551af8346069c0648086a3272dd45c58b53083e45ce47c91730ac144ee2638ce8a0cb1b7c7cf4edfa2da34c431d48dd845e19023acc75911ba19fe2df867e91bb1a7c1ed8edf22761d648c988dd0c721bec309836f235e1d7483251cd87aa18fa8e5c7190e2a2bc28e4cb650a59) (q (ReplayFast.packedGroup 6 0x213424f4ac38cd619bc561515d82ea160a88dc6f509f1442e5248215158943ce0f485fa83c717c42fd85b903c5422e10a8a84a0f3180433d505189721062502c3591409285e1ab8a169d6b0fbc7ef905107123ad2828c3ef1fbe16e4367838922c140368b983249ff30d5c5784e018aba380248bc5930a9a07a448b4fcd949a08545654e0ba2d6233a6aec55d083533d66c786d299d3220c3694cb5811a1dbc2c981e9192b12b47054955898e13245b944a58cd21a9c64a429987121d8a04cc4b5094a02da046c099011a0a6482090f317851dc68068ce88853454c19ac53f16d90a6619a808d01320a64186830721bd0cd619a835905310cd66ae8299013202349068cb48533023404c904105322afc19a830d19e90cd604c9041011a0a642148bb3157e0cd43b88d5f17411dc638488cf1aa2373c4aa8ff88853023404c904108522afa14cc3072419026604c8299061a41048ac8299061a0c1c820910b01331dc41ac87710132410483c82989db3044c7e6477181320a64183904120a22b22212c83b084902668b1877106b21dc414c830d060e451419a80990ee20a641868307128a3b6488d409985321bf40ba858d066a3be42c185c1022602623b8c3351abe41048458299061a44ac84583350b2e180414c82f30dfa116e38287708133165c27f81a708b60262845c3350b2e0a6418386fd208224b49108aad11ea05d42c185c1241e044c04c4299a2ba0a627cbc6172115387e34d83d91c3d0a6682082991f2e46a483851a38c320914331515d86b23e5a8a3cc630055444e121825aa00b0ee48ae4f97866a0a6482091b72352442a14cd113053131b66af8a9085330a649068c6d0a7e15048028f97066a357c54e50059412357c5034f97853231b47cb920d066a357c76cc6010a7e1c1476c9209077222ec4278a77108a21b444090050c5931b67cb8299241a1c148a388bb10da0cd46af835714be31b454e5147a28e458e6af8334a28f46a47cb8299241a0cd488dc70f23721c141ab8a550b3e13247ce8cfd0cde451c3d38a60946714fc2a08a32a2270d6414c4f97a3520cd414c920d1f2e251214cc3351abe46a414c4c6d98da373a14cd11b20824834910911302ae0a62889c5630e0a0d4c9114299a082483488d9221066a165c382837504c20a643009113042a289c8fd8a3c8533292c14c8b2aa22748842b183350b2e1c3c82086010e0a233c88988890cfa44ac38287490fe2485c14a86e705ea1ae48d187a722c5488619a90410e0a2b24550859f099233f49048a84a23746a49069221066a41047cb911aa4430cd48208aad1f2f05d41b8870f09a623d43af8f96a41b46dc19a474790ee1d1a8ffcd510ad547f62a28f0aa2e7087c115802aa23f1cc4125861707fa198a6bfc7331afd33e626d86170fcd0d461e084f321390cd619a808d19f20d44879d1d51a1b0d645574cf986a2023419a8d0d19f246a486fc35714b70d6452d4cf98a8202348d48703109e0d5c18390df19f22c1a86fc3072442130c8b6501986b22a32686c35723522bba1a8c335208202345c1808d2082475455f8bc30e0e22ec4368429176633d41a888f923fe2e824aac38719e910a60ba88f919e90cd619a91d512aa3434214867f0e56437c38283591546131c80c90b8a1bf0cd468691d5070e0d6485c4d0d885219fc19a872b20822eb48098d0d20821c1486f8ab70e0a41c480cd01911f1437e856901982ae22ec4368a5794ae15a2686c33520820e1c8ea890ba0e22ada19ac42923aa242c19a8d0d0e560d641ab9121140534361c38ccb86b2451219ac955121610a48ea8ccb06b219fc3958d0d224215044ed83c10e0a226445f914f06ae297c85d91471fbe298419a91731fad3436890894499972554485842923aa19fc1bc8387128a0d642a089db07820d5c52f8a51199628445304ccb8e0a226440e82dd066a0e6a4a2c35921bd242e21491d52082242c50a83512255242e6659041085225548ea911f128a4064485835121b2458c508c69b142125164a28ac892171c1445987ed098e1cac80c890b042a3364130856121b216648fe490ba032180416e8705098e2a1419a832f2242298a19ac59905ba1c1445d886d11661fb44278855113222ac26381d3121613bc87980f51a1a3382197c899103a0e6c197833519ed47f638288bb10da47f42b391738b3a3ab288fd0410cfe475439591211cdd332e82091d5070e332c8958a1499970e1c82084290cfe25548ea8e6f19960e1c33f837907160e2488f8705109e458c44086012032436434d876d22e608541a9862d128e0ee46f2826516b202da8b9c69b0eda24b4461826522c1458e85e8acaa2930f0484e86d920f5448e3b683ef0d9a3944365511f9cde447c665cccb1591447e263870505ba22ec44c88b320322164436881d0fda0e6c0e990d90b32242c27790f301ea3cdc686c1a30ba23432485c1d3117621b426385cf0ba647442b391d302ae19e448581a4a1e713bc27680f50c4e458c83f50d9a2922a12737d11b155934360ab91d099f3131c8b64c958e0a2264467911311562224360828d24292556214904112aa475467c872b2242325267cc387192b0d5c8918a5294af16743b447e5856e1f924aac4290cfe410451c8b8b16ea475454a82150e0a213c45988810fda0d4c7be8af7077215848b98261083a) (ReplayFast.packedGroup 6 0x24b43968e3e98570d641ab872d1209262e2cb8ef4930b057c6e749818b2e3b624b4c2f706c5255e2ac8f2e92731314287491b87be413a40dc12302a100c6395805700a613640184021804225a440d89390e6640fc64d40318b7e14da010c031123600844c2881b254500c6010898500ae01544ab8c2b127100864c0802112720154018825a930341044c580550cd62604617891b194f08b412d4c2f804224e44abd04106aa262a010d041131602b4051805504ba096c01082f1044a255a010c05504b6097400b802105d630bc6508234985f41041168c2e994b015402986fb0de60d32651c2f70f0d328602a8053060a327e396834c903741041ab898a8063083c018904113161c5c19b8355123608b44c085ff0c5621f4441881b118a1954285914e9857014c85b495985e61e1a018d0411316255c64f9041131600c40a48ca123dd00c66158c9f0a7200c4820898b0e2e0154029814b01ea04644ac84c509de2164463825b06ae1cf419189390c9a0d343988984985741044c583572082262c49c8c2b12ae3286029814b1af2343a615d041131603d41ac891b023230ac4ac4c9f80a6054c0a88c9b0222343a64dd041185f262c4abc359123500c62819041131601540298031193630bc0a98ca512ae044c6874c2f80aa014c0188c9b0ab205244ac8c9f098a014c02a8c2f017e14e402b8ca7254e014c02a8c2f00c21e3441380571942328a018c05500a6015c6518c2f01ea00c40a885390ab2017c4ac878d098a209c65392a91943103c650839d1ec632a2954c057254f10541dc8f9e8f171e2c39e52a58eda409290ad215041e098415652a392721cc481f52a187724a7e2498414a53b0f7c7fb529b8a06255c4b2853b131526460da8990a5331a44344520f8eda0a628fdc081241d45762c6915c9c3f165470f4caf8d4632ba78fc6a11e3d3c1634f8f0492fb1a544be50fb8b1a47ea420c6a110813d062c48f40a1031c2487d47e98b1e1fa27dfc709210136960348fbe88cf01346d2446588ce1d5423252979b26017a7c7c0651f1d4a4e787808ca523100c2a88418a51f0bac112825ea51b1c1444c52898ede161c9464f7b844a0c92726c2490cbd2b568918fde928718e488e8fea8bd3236c2f4876f0aba390c0a985bb039a1d9a3b9c14106160c9a2f4c5e91ece1dcc59587030b6e2c042da8b0b099216e42dd894306b2297c0f481ed13a202dc726815702be2b541c490ac9c9b2c2c6a7c59d1c151dce2f185e90ee517ae0af8ad48bd3250c2f485eb165207a40f281ed1c4616e405b82e70bd62ca42f386ce9193155484d45eb8dea1c4c395872116561ca4591866d1a9e22fc43f86f706b2297c192820f045a1b4c58e45e98ebe0de43908b2b0e522c8c39587130dd61bd42f481d30ede1d5c46485eb1651232633688c91a9f1cf429c928906b2426c08c8a5e919319b445f88c910fe208447d8a230d421a8c58e8f7b15ca18a41dc83c111fa2bca47dc2dd073517ae7268b1d0cd63e7447d92888bd3163c57987070bd2177c2f5875503a61dbc948929306f2070c1c8928f20562ca43a4882107360b746a78a2316560d6452f9295844a348a947c7130e521cac3908b2316022cac29e928f0d962ca2949c5df25254a463b79293059a236c776876120121b445808b2b0e264a42949c76f0ecd4a4629e8b2316524a3e3368f9ca51b16d42fb528b83b6175a944caf30a7a2c02884c1390aa2054281ec84f10aa13bc7cf831d0772442467b4f9986220c3c398903d0c1a447c7f58f9924693b8691a8ee0a50f04c41a652858272455437e8f18a5070b9c367528185ce1b3293fc6f50dee03ca932d1ab0056040c0b884dd24c90f5e30883d70c71327617b8c9c98f302940f38c78a4fb456485c51b3a366068293dc7330a6549e61a382530c7649de37d86f3069549d6121820ca4e7131c27852718e62198a924d1ab249149be09b8152a4db134c26b8186a493165c6719249005549ae07381a6a4d3184c6455267805605c48d85265826603ca8dac7332369498e0b88e198206383a661cf9b174d32e61828f64996f099c14a4c8b8d3218ea641ce19050131e60c381a4852707441b842918526330c645829119710a4e63c828d0526320a63ccc79051e32da8fdc17323f5400e26c9002a4c30b24344525f85920a024b6c0490c7100e601c896ca4bb07f4143525b84ce33c292cc1c9030d495e1d3802aa4ab48f450a426b8cf209aa929c3b30875494637e8326992f1c2464b524f8a1a3e3a926c42d08c548362c684e102e648343f78582a41b1634906857f087a05cc0574c3992aa30e45ba524b82de15fa924d231021605c407981470345491e39892350dfd49161d2923aa4870bdc7cd5241869a48fe07686fea47b29cc1338ac89dc31ccc7704109821200aa91dc309061600aa91ac30f246937060218dc0a473073c0a952378262053291ac31100550b7e16282de8337066c074814a82d705ac08181e1034148ce39984dd06221bfa918c59719c600ac08584fa9e1f164c787522f8352069c0f08186a45b02047e7522b86a62b62914c139068d4896088832aa4471bf41a440e581ca039c37f522186220d2286ec1e721b9485e0d28149034d483e2cc8e8ea41b16342be51fb89c215fa8dcc60f1db71a5c76d51b7891e10628b5c4c71c15458e1fd8418a2c3))))) (q (q (q (ReplayFast.packedGroup 6 0x3e729d2c59908c54e8e3b692fe91a7030c4698ee4a743424c5e9539f8b7240aa05dc04907d501ce05d8072a73b20bc9cdc8710d614e6602381229dcb111c7725397858a01729cac79100bd1e663cc849ea7270dd40e4836ea72307942fa538f841e261a9c6c4310d154e2e077817ea713076c6bd53878d3239aa470c60d0e52238432e4e018b2607a470053858df60dd2973c3db25cd4e0e17d837b1f354e06257906aa6ff125c2ed503d898a40f29bec4c50a7a13ba9bdc8bb0f8a06429bcc5931c554dde1ef88dea407107c901856691c31db4470869908121b2a808c70520214dd63518cfea6e7092c12e53718fea337a9b7cf5310a621d4945536d899215a261ec64d187942d637b90b48c4f31243138c52a6d71bec1a453698e5240a24b5c69f12d54d9e1129224912f1c24264841f113e225c33d5365820e04cc2a48150a5b3009c26f8ea725b215f29b1c29f059a0dd40e480b6a6c34d7c13991c2a6bf00ac0be91b0a6bb09dc4c3935b8562032c0425359844a0ab2718c5bf1c614d5e2f887550d954d5607a935299df33bc14d53538aa205529a8c3c11ffd347e68f86d2a6874d0c54a534f841e097a9a6c42b0d0d4d2e1aa8b1aa693364c09553478e1a1c449a2cac3157219b455e534387822a129a0c3ff0a654cfe2bc8d129b1f030c0608c04818b0c7c062884e9a530bac46144cf899e00525fbcd8f0c512fd66fd805e8ba714e45fb85d317e930663a986ef0a4e34a47b092d10b05174e2e785d31831117622e8deea67b1024607533b81fa2a1299cc25104a94cde2ff8faaa66b0d5c4e953338b8a40aa998c0fd13dd4cbe3a587510d954cb63a587512657122436553278e1a1c2c3879326a6531bac37781c5038214c2993cb83171a4c963348b88a6471c3438793230cda19bc5bf53238e1a1c3c990cb810cd62e1a8bcc74b0ea212f48bc531f8dd61bbc1ff852d0912106298ec2e7048e09723e6c74b0ea21f32735c4b91cd54c6e25e86d4a6331bb437584030cb94c5e3a9874b09764c560f685faa6270bdc1338364a6231a5c98752b18d4e4ac47f7530f8c2a1a22986c1d10b9148563008fbea11f0b5c90a4e7d8e1e39f24e3c387138d3cae753908f0af932167958c84a6171854865530984e60dd2983c03f01154c1611493038d4218ea980c59507ca13e2770cee100554bfe39585c70ec94bf634c86ca8527072c14952fb8e52197a846d23521194be65078a6d04ce2b0297bc75503494bd633789f0a5e7134439981390a6534ee38b859f1a754bc62c3859303014bbe3aa82aea5db010479a498f89a2263a6a5d04b098a352a975c4c91f6d4ba630a9298a5cf1a7c320522381c6039c2bf4cd78b2e13fa669c6f52445334624082a8997f16542804cbd8e0e226265dccbb197a33443288cd69977334c65d8649197d334e326864b19a54b960198d96a4c3183c34992611c094b8e1048280a5c307241b58e80a5bf08246a052dd81da05028cac48523294b6e17d8362a5b3072c0bf52d78c6a285a1a7cc5118863114625834f18994b566db829f04194b4e5de8b7f0a822f4a968c48b075a101a967c00d00262342966c3a70fdd3d163498f44a597120c35952c98d7e108c83c46558cd61952963c4311d4d4b162c385b50afd4b0e1ab835914a14ae609c8152a50704641954dd78182375c6cb4f4b8b3e175a708c0491c2208d2502c663246a35fa393d04114621c9c5024ee588e2127a50bc04904691c9e393904114611c9e3938a16945f4a0c1c84a2d8cca092405b4a2ba47600ac082832691e3163c25c87751dc91c9e95c8a310e4e399c6b980451e9628bc18288f11dd228ac3348a2d223e092c8b98c2d06994ae61828ee9145619bc95c8a2e8cc7185c2028662a58319bc95fc7051f3a1b7488852bd8972357295dc1190ab213f295ccf4d14620c144788d07145619ac51687310496447c1a6825b026245ca683c699045a4474683863b06520eac023810500554ade08f8d72a56b083c73343b58df215fc2c183b50fdd4ace246843a99731c4465c52b1888e1afa957c24b0e624ab630a865ea287450c3434dbd896e36f2955c22d1ccd4aa621c857ca54f337412b52158c02220c44992150c554a8e17d8eb906f61ef43fa8362a393346c8e4529f8092495a7d3c7051f4d475e29d88a723ae412a94dcb2706a62b128f7c27d04de02328f0c1bf01a236aa8abc1bf02fd1e061cf803d0f0143161d68b651ede185420350b7859e02da848c2850502082c34348b181d222c2720c1bb1c811166066848508b2021400e843a9ee71a5c30790c49e8b183c3444c9b892e3592488c6931e892436848890d2082326c4888c2b00aa014c1a98f73128d42461ac890c9ee70d3437e8f72a08716248484911a0822434615802125360154029835906a625944a39043068e0d344a683790dfa0bcc488870900a603d407e814b11da074c7eb87490b3a167c409897f12d216348ab491180aa3d4c42d88050642083c12d490d921a24141ab904112592436615805500a60d3437e8911121a3dce2ac90b6922324440109041125a14fc87c80531e623d4c82580f50772052c7b981d3004214fc02b929f0bb542de02981531316343a77ac37923c13b663c88d969d83185476d4e3f82ae25a2654c1752259326e1ac8970985f1bdc37a81751d823be2615cc2b0e42) (ReplayFast.packedGroup 6 0x1ed6a08809b0122035c3da832d282631441a093fd1886318416082bb189a313c7c28c49185200cc6d78126a8270b1c63053fd870e1ed620e829d28220ad40138019003e009406c8be904a2185474e865b18c215bc34786950d2e317c16382bb0502314462791ab277622dc12986ff18b231246148ce30066234c1f58c52853b504415a80d7003e036463082c705820aec6288c4d189e372469f836b06ba0a746228c4905d2317c05b8c2927fa00cc62c839d279e31543c6848f09161ed462e898318ad504662582c518c14ffe3b086f30d0d229632582c504761f6c45293fe9bb30b1428686511bb1503e23b848118b222dc62a540d824a052aa05c395019e311aa04c1b9009a06aca05940d0f1a1e3c3d4812700125022a06c1ab1b2d502e0dc804d0356000400181270f5a5026630940788ee0b1c3cf53958d763182927d3c318bd39561f68664800f1f6c6cc88310f1a0fc4003805e84d70b041354d959b1a4052161cd9518a506ae0618c2881b330a462f80d9189606ac05f8c47038206fc0e18c43188a314419c924f058634940029394835703646258e5503563f9e63082c51fcd500e10482889cab3184049809f01b2312c0d5848318ba073c0e88de718a1361e144844306ba395206cd4030f5203646288d8703824fbc9275405818230a206cc1cd1886036463054038f1a30a49f68c4f1ce3094c7388c48a7db0304030524f838206fca018c429f1f21bc4164913890211dc9f68c548c4f14341fa40d981b2070c3138c46872f0e5c62340df8f1a1ea448940d9985231441638823188e06fc0e28c4518ba120c06c80331892094c06f80c1189d03660df80d9252e244a313c1d118ba120c0e48c4500ca06ac61480bf0c4e493c7c78c548c4f189c62f54039b363112457c40918a50e5e1cb8c4e81bf037c03281ab0666119a313c0b3014a02c40558c2901220b0416382bb189a314462782031ffa07340e481d1188e310c62280d918ba094c62480331b2e36243c68793065a1ea44488251115e41b4321850918aa316c20586270ce2103435b8c589f1f01947c78dff0a1200d462d840b18a5500602b80b705a60b3462593cba796313a9ffc2c508de1ac25fac64917ea0fd29fec09f01220ad40698deb116e121462a8c6118ae19241d1936b18514fe662f93f927f7094c62453f9873a30a26d8c34110451ab60678e12873b11cc01993cf0f2a21343c988910f1a20cc41380c318c21adc3248f63093e19c46d8839d08a220f444486ad0d620b0475853f7828e311a9fac34127a14fce02a833f0dfe369c0768ce309c54fc635b8c5ea7df0ccc62153ed881a3162972c64b18c141261cb8c46801f06e4026833900161e7c40587d5001e0902005c00900164122817c2d3205e312a91fc2b505960b346258c5103f20ce46ecc2410f5e4072424c6bb10910b7e23e82de8a3f310c1a08c5088e30d040a080eb247d0af62058c5a825b30a401980cf188e034c62c80b9014e06bc15e8c4b1bb211c4239851f18ae315412892d1065a140c6cb8d93025937660678c47185206bc033804b01724b943c6887b0582318228fcbe908e211cc23a8c5718aa317428f92d0857b06bc15e8e20856f0adc1468dd904d14fae3248c5ea7d302e49e053e78c860fd27aec36b03a23d729f1c67705110046008801302521ebc11d48b1905a20bc6928d8d0252003c11d423da7be08f2411c39518a1127674d88b08847034c62c80cf188e02e405480a518a611246ca878d0f2a208c4268423093a158c2e585d10b9231729b5c3f11bf737ec03042bf80ce0afc3cf424fa7c604e412792d118ae0d1623e8c60849f014c9b5815527b23164630847d0906315c62e83451a4e093c625536ba6d64f969ec8c58a6d710349f14345846e04e49e98c5525a210243988c7718a6197c1a2936aa7c74f4c62a53e1a7b23de26c3c395188d0d1609c832d06820cf41a28c4b02aa014c049809f08de2fa461480351b2e1e346cc8d87047e31343218ffd23ea3de42398c549ed7369c7b553df8c9a317a9eec14718b54f6e0198ea2a7b311dc63053d7988e0e6462753d5857631829e9c48118c14f461c98c50a79f030c6cb53c3818e1af425053bf874611e441b8db51ec54e5e09a834aa0c7019c831502f8d760b143288481278619442408db50faa0fc4009902ea32b031c1628cd09a5711548ca48d18d720ae40f8800503f23134168828305160b849df87f68fe71f8461442858d72192c15c87f300ce01940058c4d188a34ac11d836b05a20a2c3ed8285114a19dc35747f38572013c46887a30fe607c40fc8871051631343578f5b1a8219dc1b38d2e9fcf192c7f39396a79b314c7508c28a7970b5c11b825ca79322943584fe78002002c7f353c780d211c402e53c58f1a01829e0c0611851379e6f38c42a73b192415d86bb08e64f049ce83f0a7831aec15d864908e64f049e1c8a10d614f0600380c7277f1e3c9cdcd971851016e62782bb0d7611cc0638c5f273620bc3c9805b1ec54e6e324939aa77b0e6462353bb8d6e1ae462c8c4f059a22da9dcc651073a12041fb53b782263d1a9dac4fb13163d1a9d9c2ef04bd4ec6396876d070e1d8a9acc69d05d64d629d7c55102a5147e28f8525040919562ff8654a75b421412f4f19a46a3c629d5c13702a14ea63998530a497163492553a78cd6)) (q (ReplayFast.packedGroup 6 0x3ac237848f014231746308817204101760278c430372013404d80d7004e01746258339013e11bc2478f9518ba06d4630405d80ba311407880ef009e310c0dc804d004a2fa414e80e9016a11bc24782511f2a3174630832d036b206481040e997d2017462280ef01e20a740da8c5700ce0d1407441b580ba311407880ef009e310c0138be9091606d4625829d080e140c199804f188606e404d80d71c4a22a20dac48b01d7013c62181b90136035c0138339013f027c40a8380813f1eb43ea812f1c6e405202ec04f188606e41bc826101ae055c02e81690ac603ac04f81b518ae2d9433b834e836b035c0278c43037201740b4809b00ce158c075809f18960ce40fc8027036a101c281880b203a10846e241b58c860b7c63040eb891e122c62e856518ad027e033809b009e310c0dc804d04c2055c04f8f9510e2318407486430cb23dbc62f8c570d7219e435740e9809e310c0dc809b01ae009c20385030666202a04fc46f18c2120c23e8c5d18ae43147b786fb1a5901760278c430372019c026809b0f721eec3c780a118c211dc62c84092799013e630804f00ba313c16682c9059631446268c4b013e1f4c074864306624052074c09f0fa6013c02e8c4f0596312c1668c51059231340748c55066222e2074c04f00ba313c07482cd01d602d401384071a5a3ab204fc0e9188a013c02e8c4f059a31441648c4d06be0b2c62581f9013e02d404d80d7004e368c3db826d02d219dc33c85630886315a02ec04f00ba312c0b3c2d327a1017604f804f01d23114032809b00ba317424187e3280a418c62682d11056314202ec05d08ee244c24087b518b2316c62a86430812314c6148c5f0d723a843c988911d050176a02809f02ce3144614809f01d23114032809b009e02d4013805d18aa1944415405d8a4e101c321805c82cf50141428c5e813f013c05a80a701d2311404d808f036a31441698c611852312c04f8cd118a9027e06c9400809f027c62582a9009e311c35693ca809f059c62b8c61013e013c3da879d0b57185497d404f81d231140d685ab02ce315c630801f01b20aa405b80b9013e312c02780650136035c013802501421e8c3dd887120c61acc62686771b0d16ae630809f0fc6312a0b3cc61003e036415480b7013e312c04d816718aa02e4238ccd11851059e630847d003e036415480b70172059c628809f1896013c0748c4501da03ac04d802717d211c420386430e521bfc30a8c5f2776369435881ad1142311c3ea86ad04762344627447198c211f400f80d9055202dc05c809f1896013c0748c4500ca03ac04d85031a5a31740db8565014221bc2d742a98552027c62580e9188a03b40d58c5918c2121c244848518aa31742c28c570ca2159461480bf188e051c62d85071caa04cc5c742a988de027c62580e9188a026c23881b718ba123c6308c55055230a2238c0e9188a027c625846f00ca026c02781d98f3e1e3c9e0416781d231140da8379013e312c075809b01ae007c01280d918c211c405c81ab016e31642438489090a315462e8c570ca215942d6850718b6059c4518839259611e433b865b1899059e0d58c59091231742428c570aca024c3dd886f02ce16ac0ec93f68b5b3e447c788bc88e331840748c45036a027c625804f00ca026c3bf87b50f4602843cf8d8d10de36d423885030b5a315432883f700261e6a2d6c50301d231140da801f01b2149c28e8c5d18b622f42d685630aca316462b8de50a6911c60748c4500ca026c0da809f1896013c3da87a310e21f5c62e84710fc7192c62f447181364b2c33b84708faf027c625804f01d23114032809b036a1ed43cf8db50f4636340138e6518aa194419882419c9209023dac0eb01d2120c240847d18ba315462b8d2d25a11dfe394877e88e303a46228379013e312c07580250cb6313419884708eff31840748c45036a0de404f8c4b009e019407680eb0136035c013802517d21bfc30a865b189a07e41af877f04da19e462b879d01421eec0b485631a361da23cec027003e03642378477087a379462c477f80ca026c06b87e31b461eec3ce8169090211f42b18c5516ca315a32dc371051111c680a87d7102e264204fc131013d109e7bc80d327ad0ad62408c2927d61dfa04fc0ed01d600945f48251013e315414ec6590cb61bfa04fc02504a2318432180e9188a026c1f6809f1852109c14e81b718ba12342448c5718b20ad402d44278902035c01281ab18b212142448c5718ba317c1d1856507e24efc4148c4d0f6e20d44c1842706ba4f8a14ecc2918c2120432180650efd027e614801f01b202dc05c802504a23184240864301d23114032809b0efe007c06c80b7036e06b462e8c471ef23e2402d409b98c2026c62a809f01220a7462b83a31852317c324936a856b315412882530c8631249ed8c28853b026c14e9411056a0094238936904a111c614e82c1189a1a1415d8c4f058e3144a08809117d20cb4188834106861bfc62180f1188a094c6248c290066362204dcc61058e314415a801f01b21ed462b848b016e0a74a088027003200945f482c105763134627868512be026c128865b05d20a0477584710295026e15a80d90576313c45b8c590f6a315c14e82c1189a1a14a08809f0136024406b8be9065a0c441a083430dfe310c27081270a6a1ecc9f8844522c1) (q (ReplayFast.packedGroup 6 0x2c62e805d18aa013c62180d7011e06aca028c59189e03a4164812f18c231343d886511b29027663080a1013a31140058c5d0af2315c2b180eb009a312c02e8c55009e310c04d8651001e2334628867905a23132050c0b501d6002c62e804f1886035c04781ab280a316462780e9059204bc6308c4d0f5620d405040eb809a312c0058c5d00ba31540278c4301b2140c2858c5b01d606aca02800d18b2313c05a85e101d20b242e48c61189a194480a9057014103ae02e8c55009a312c04d8c29013f3344630404d813e0b2c62782d318a2013482440a1813a311402e8c550ac615e423c8c56809b027c1678c4d00ce026c1658c4f280a013c621804d05a631440dc87a51076318405a800b18ba0274622805d18aa0284281850b18b6178c0758d1318ae158c23c40a1813e0b2c6279405009e310c1698c5103720b3c62680670141027e6148c61013e017462a93f900b503ae246933e813f002c62e800d013a311402e8c55009e310c026809b003e036462c8d270912311c0d78c2901d6140c2858c5b0bc217242bc8c5700d20762006c01f01b202e40d580b709123162005c05d18aa013c621850d0016312c630800d280a313c1298c4918be30a40198bf4801b0274622809f001a0cb47af8c4d00ce013c62181bb00ba315428680a18136035c6d4400d8016312c04f82d3009e310c0dd805d18aa143404e8c4501e203bc04d80d7004a2fa472087b310620284405806700d200346268c5707ee0dac3218dc904a21a141a186fe814301740948c54813f002c625805d18aa3144050809f280a313c165812998c24fac094409f98a2017462a80d7009e310c0508e410f6620c43d6800b189606ec286809d188a03bc026809b004a202c15f800d189a0fdc167864304a21cb41a5400b836a027c627805d18aa3184328812b009e310c0dd850d0136035c094800b101504ae02e8c55009e310c06b82c9059a3134628833904da390204fcc61280a013c62181bb00ba3154286809b0ca23aac96783f6813b318404e8c4b009e310c0d9805d18aa026c3288481013e05a4627940504820ce40958c5082d3027c05a805d18aa02746258651009e310c0d980d701b20b241668c4d18a207e491f835f06723764281850b1172090462e8c5b0fa606ac3db8c5920ea05a204fc05d18aa02746258651009e310c04f83370251090602e8c550902013c62181b30136019402687a510621e8c6c6809d18961944120412980ba31540278c4301ae007c06c80b9035602dc62c8489090a317423d8c56813b017462a804f1886035c00f802501b2027409480b90356501462c8c4f059637ac7028251090a318462e832d18ae317c324847a8253318404fc065009e310c0d9809b00ba0ad462a409d82ae0174027927f0a9e197437c80f280bb027c02e80a118a101760278c43009a01745f4809d0252312c1468c450366026c03283310f4621c462f8c610c8603649dd86b0866302740948c4b0492007c06c80b9035602dc16fc48718b10a3607780f1053906d60278337188504ae16682d1189e3134a0290628253013c6218337013d0176614805d0126018202ed3e5009e103402e93e1029901763c68d99012611bc04f801f01b202dc0948c4b05a642dc6288c4d06f60172094c09d0c86027c0278c43003e036419c87d118a23dc462640e9809e310c00f80d905bd02760278c4301ae009c07484070a060a3462c8c290256027404981291b2606d2095c02701d20a3462c8c290812314c01a804f080e140c62180d7025631740dd9297025104ae1468c5901d2027c0278c43003e03640958c4f05bf39440698c511bd60ce4625412b81d20a34614804f18860364a02812b035e06e4623833118a10a3601380e9080e137404f832d009e310c04d801f17d20b7c62e85190a4a0d140d781b90366311c6288c4512be03bc62786ff1eba17f41468c4c869f00d40d588d3093e315c2229016851b30a462d81ab09262f9c62f841b00c21af41dc87930ff22244170828d109e220439d862d0ce90d1661481ab27b204aa16fc1ab009e310c0dd8475185204ae01380e9080e140c075c04f1886026c06b812901d636a2074c09f065a013c6218025016a094419b8c4a813f013c621804d0136035c04f846f091e122c2438c5d18ae316463081bb00d206ac3d2880b109a142462d840b18a6317c35b8ee4813f027c6928791185204ac62580e90587313c154d40500c106d620482c281d303640da82cb01d104ae614809f1a4a1e443d88d8d01360a140958c4f012606d2095c09b0256365a142ce9f0257001411c409f809e310c06c828518a20aa404e81af188e027c625812b05be0cc67bc94008257013c62180d70a0604aa16fc1b5189e026c01384070c8608fc63087db0d764f2204fc08f05a6027a154c04f1886035c0934285809e310c06b81b9024d06d60278c4301ae06d416582cd059231846258c51189a317c32590151b1a1ec4744426d8f5e40520dac04f1886026c06b801f01b202dc05c80cf1852311c0d7812708ce03ae69280011db1027e00f80d9016e013c62180d7004e2fa40dd81af036631746238c451c0603bc614829d080e140c9a4806080bb019c0278c430136035c06c81b900ba313c04f8c4b0596028423380e9a81e3182050c04f27dd027e0278c430372019c026809b0672) (ReplayFast.packedGroup 6 0x1e7c3ea887b0f1a00446258339050900460088007188631440dc8c290096001405c808f10f61e3402e8c53012200b40198c49012707ec00280a7014630a400582510c8600ac92b83a518ae1de462a4091800e310c62881b91852012c00280b9011e367202ecc29006a0172047cc51000e310c000800901be017600280b9273500460088c5080a3017400240118022001462c8f7901a60e5a027c1fb1ed50046614800718860cb4a044007800e023c6254007800a001c067801100a2013c4138005000e034c62c80110a0611cc9ef83f4811f001c6148253189200cc0028c29000e023c32180d318b2033c0088503135201460aa851d18a9013e3c68013a7d20012003c011000e31542938c5d0a3a316c6148c4f009e212c0098c5908ea17349274013989e001406893bc800f313c0038c4b0572004428180510f1a209c6cc93df0476004c1f94051858630a2003cc4f0022001405c80a7014630a40058be90272014462a851d0a4614ac2938c5b040a3174128840518c200ac62f8483005a1ae4003809080a3001405c8c29278a209c00881390a06014462e8005014e024c32193ac812711fc41383f480a300442818005014e002c5f485210a52146c1028f7904a211cc9f34011801603640a08093189e00449fa8c4a8023004462a93df0126313c15c8c290022315400580d90282093c00280b900a1024e0088c55001603640a0824f065a001405c8c29012631441a08c4b00c21e346cc823c8127502c00240118022051c6238823001603640088c290282093c002840b028e024c06a842318ae317c04e80b906823f9c6254093881a0046002801101233de40aa401198c2024462782bb0021024600280cf02a90046614800b01b205041278005017202a45f486bb00c21e34419872d07261ac46288643067a47d2007c1af188d00166308011000a003c62582b91852013c62f88a10d72192c35840118122315402b8005001e312c15c8c29280a03642378093002231447b88c4d27b23164630840918a600d46cb878d18be366432587d08127024462a800b01b2093c0a0852718ba120c6304091800a003c62582b91852501404f400f801e059c002400f80aa03640078c591b56315c049809118a9024e0078c5900aa0364703409198be0e8c0029405185231846fd8f62801f015400282d701b2317c05b80910136003c62a409198be02442008c5481230014007d39d18c10016627800518bd001e2e68e61279d001661480050c86001c6258091001e31543248c60801f30a404982de800f4b94002c00500a601546218c4b000e24fc002800700a6036482089a50e76316c0a591090aba07bc6bc890c800f001402b8055216a014c06c814b02a215740f785511ea22432002cc61185203640028c4b000e37cc05b8c4d001e1f843e84005800a318461480d91bd6100462a80a118b2121462b83a31ec620c43ca8e70814306ac05f93fa800b30a406c80a11896024416582531892001405f8c55116e024c62c40bf985200cc7518c57090a0e7462c40a198c203640038df3016e313400787f30fa1001e1628c2901b202d4237800500a2315445b848f0916316462e8c570d6e4f1c45281b7037a07e46228c51189a0dac7c281f3189100166148005000d027662380d9036206b462e8c45091a12742bc85c88137313c35e94050916318462b809b03f6080c62487df1899026e2458c57091e317463094050016094404e809b185102760dd81bd0a3d026e0258069057611bc4248dff089200b41d280ae8127017c62e84750356094c62480330122122c6308c5718be1adc6cb88d30f2a314c42684a10b9a0af202fc48f0122024c62d848f00aa012c06c8c4f0136101c2938c4305521e3c04e805f016d02760d582d3059e31446268c610372019ca03409b874a314c01a83ad18ae4e544694093891e102c28c8c5325a200d462b8c5f0122313c35e88d2812303646f5808f84a6312401980cf188e034c62c80b90016023c66e8c4d1b2e3184096879527e2310c42687d90a363172047c0cf188e023c6d88c42811f02e41298c4900c21e343d480cf188e0cb40968d9b189a31141ca820318a20ba47ad405f989e14e405393ad072631441a0815080bb02e46cb404fa80a01363c780608023310c0dc8de6801b183c31f400580a602fc6239405189e06ac62c80930122036400788b71c0a00346308c5518ba20bc3248d8d00222fd40028033047631241298c4a8023141c9ee4007a80a313c0d58c5901b2003c45b8c550126024462180110a1a317470280551896193419b8007047d00466219405189e06ac62c80d9001e22dc62a8093011e02440268c5d1c0a0154625864d002222c41f8404d9886501462781ab18b2036400788b718aa024c026800d0c4e01543268c4a809b20b44188d250f2a41b4001805e801f30a4a028c4f01260b2c1648c611896313432587d1001e001c62a400f9852501462782cb1896318432582c9189a1f446cc878d0356316402f8035115d003606c80b903563164a028c4f18c222dc05b8c55090a3d8c1d18c568017017462a93d318c2003c0058c5d00ba31540268c4b001a026c238400f81d60134625805d18aa013c621809b013a02846308651001e314416682d1189e313481787d118b21f6c4188f912772315c6818c52814302d4075804d1896)))) (q (q (ReplayFast.packedGroup 6 0x214c46083570e7a297c36f871709da2a741dc823b23c91e6e3e98ac120822b242948ab30f762a442a0937f0f351f4e8208ac9013614a455987bb15221f4638a908885b70b6c35586c081371ad48208ac90cde2aec04d8357231a297a3ddc6b520822b2449287bb013619bc55d860d07be4794110822f19c6156469b47bba0822b24381852915661eec54e84d10a92357c4e181db1c9e2a0424b8d650b3a455463547c38b7e1624854912f11d51eee8208ac90a522acc3dcc53f0f6f1c5c7ce47b585ae124c36246d98bfe0e5c33486d902591ece34e8e7c8f63165c6b043cb8bfe181c1e547af919e1eb63fa92da8f571a6498d47a98e1a3f423d2c715274d1e762e0902a8f37431c540451395222a7426287170a522acc2a08703119e3f5c4ae885d03a603d4a0685128f2b12f43c8c41b1c7210623c7c4d313011dfe08b83e109f91de69468aba8a5314a42af8ac88ee31c1c4ae474587c2140233cc3cf09f114a633c81e90a522a442aa86e982260552294c5290cf216d40f48aa90b6e2a7426487030a7a257407a86b38aba0552358c555131519e61ab8a5f0e5a14a42da86790a5216d455489c30b6e2a7426487030b3a19d453746af8e5a19e647c830d070e430a33ac15f1c15196e1c483728cb31834782464d8e5e189e20190d48a531dbc29445f984524b9a2f0c4030e5e134429645af9e8234ac47545ad892617e22a5c6a30ead14ae386904c8a5314947768ac88a4b14943b041b9844206e2292c72d18d5148e1c690248a4311c466e836e8a3f03f40c8451d98ce14361a983591659142e1aa8b248a130c340779156894328ac24ec1151ae5121e2e184870b0215f40e486f50ed1120e05b85c10906121e3aa874f27fd120e2c0857d1d021bd437c90230ed23d7c347448180de33ba23fce9d0d1e1a5c151447b87b6413a23cc59509f111ce17b832088e30b4c128446f883e1dc433d444982be4b6a213c5ff0259108e34a8cfe881704440aa43f78b7e457a006c69300190fd635d8fe50ed10fce107922487e316fc26c8efa8747016437c92c6873b002c32f43978a7644c21c0c6fb06220c3c7f5904e86c30b7c332434f8bfe1c6c374434589a610c479584fe86871ca42dc8760867b4ea47f8813f1efd0ce62468ddc866f015c92243318e0e44ca0bfc17f030a072c2be42df85a6394a167c0c901110b16236858b08861192161c1cd05a60e4215fc44711b10af60d2803f03450ae60228041034d0ade0e181ef014e0e4215ac26723750aa607390e8851b163c08c84fb0dfa135426b917306510a1e33e8fad06c10a161828cb9228d09b61fd873309a21c3c1f0923526ca35fc102802a849f248c118808e84831f0c6bd423f81c6060211ec0c9010b00fc042423b84961cc41178a048473154470642038e561d0a0fcd27d121507ce34a8ebc83e300a4843828683b310c472c41bd8d361db421893fe837707447ef41b9924618f20dbc69704ee0ac20dac4970d7d06ce9788e2a8363154420b41af8d3a089c53c41ad8d223a749748535207506ae7ef83ef15aa07443aa85c909f610045bd41958eda4a020b4c943223a248c7f588dc82cf04d41868eee828f48ec194412f8df60ca2096c3c10c5104ae306874482531d3c23641278dbe2572075c617080a1972074c04502a1037e1828d7e81b30c147bd40d78a9614ba06aca4d1486125c51840bf891a3e1a05cc4ad1a2102860e59204813f1bd437e834a813b2fac7c5409b958219b4563404f80aa013a04ac4d12601024e388875681230f6465f408f8d4218fa033c6f30dea25e202fc1571da501761dc805b841e3df202cc4311cbd014605191bd01a24a7c234404b8d2a1a8c046402d8e9e1d342318df508d5004e0df8c831e4a038c0ca40118e0e45aa007c6a32459002e37d86f306910026350822920bd001e3a781a8800b10ac001c6951d3900060038c43281a000400280cf27aa313a000c001000a4f642138c588003001c6218003001e000c008800b1896000404780090676004c62a80051ef230a402d8c60802700147bc8007188606ec62e81b3188a30a45f4805f1c060a72004c0051ef2074c00180130f2a21343c988910f1a1f740038c43036631140dd80110016312c000808f189e029c06c8be71ebe31340048c49210a190c62f86bd27863a0c7eb400983ea0ada001c0110016312c000808f189e001c6218005017230a40258d9d005a000c01a803308ce314c624832d012500060038c43000a02e40538c2901b2019c0328095000200246268c451b2e0dac3c687a91c7a049a005c0071886002c62481f300a21e346cc8337047101460058c49185200cc028400b8122313c008800718860014614805900ba06bc6238f7900261e343ca8d99109a002c62a919518c1002e0028007188606bc6238f79037631740d98c450152028c614800b17d2380c04d8c53272a0d3a04dc049074a00ac0f88d1d047614943218e3880bb01740024059800e310c00280b91852019c0328095189a311483780588123001c6218005017230a40678c47035e3882047c007188600140678c47035e017605c8c290096360a008c0071886001405c8c2918a206e40089053189500460038c43185200140088c4f019e311c62880b904a6312401988cb1b2e002406f4011800a02e4614804b000e310c62881b9011e) (q (ReplayFast.packedGroup 6 0x216c410839a994f1c4405580a300a646fc0a98119022217bc0f74ca580ae24342ae90509237329c4a38ca51942246c486855d003d329e02a8353194e24b24c4c5ff1f5118de02b881d10a613c41dc8416806302ac02a805306f20d1c4a3837b129a3c9485680f50222055c11f88ed006225c431b80211aae319231bc0ad01461dbc4c487668bdf015c01180170832105c25685ef0c6e0faa6c3c053275d007e029801f02a5361608f925119ad007e0f4801e9b071a9c35f4d7783e61be477d4d698e9a1a1a1e5c6050795358629e904a9a5b17fc33486289a4b09fc1ba4cff808e3b7a677c7051e7933462698b96997f1c5c38c893499731d543434cad841e4b9a64ac0f1235d32162cb850099071a9c59986be98db1c3c07284f50fc128ee1c793a2946b1cac907876d04061b2c366876107163812519ca33147614f451a4a0b941615045034c6b83a2402259ecbbf04ce2cf2633cdc905590006037800098c71a7c82f4c61867e04e462793f28aeb15d4246925298bf1ccc299905d0dfa316262ec7050e0e2e0a480c69d1201316e1e0845298b346d47704c5790e213f262ac18301e5314e80785c898a31dbc8f54c4f8dfe31362708c4c847308e426d90ce989b137c0154c4b965a0dec5a640b98d4602e2073c0e72149312630186a72405311e85293990c7d11862308dee988b0b5c9c74c43956e11cc5a044bf897e1b42616cb71179a2ea429d8b8c98530d645584bf5848609525f5c6970c3a09d43444be9844a0caa5f3c17d09c203ca5c7c0651b3d2dee0e4836927152cce223867a95ab34f48d38efa959301b411e4ac789b214c2560cac1034120561e68814958340cc0e34abb8eaa1d3487944698daa11a40658a9c95671db4366481b8d42206c4208fea89e70f04279812c95531bdc37d865e953b11a46f084629523020435191028b5f15642d7446f82be11ba540c2750c3a49d253cc59d19f929be13a820c94bf4c0437c8f04945b0c4470740918ab20242502c61d0419270e38e8fda936b057c468495d8e0a484a2e7c4c702be00444ae85cf048126a624b86c4934b0f6c41843a589a247f42a4883910e20e9427c49918a823ed24c5c139275d260e20e8e9c90e74744439928a92f7070c97f4979a46a00ac30e897a9287167475d493f84520bac4a78f3908ba0aca40dc93f0c71048e013801d0245027e399809e803f005c00f881a927f248c11986409023204496d49258a6a494c299409f8a66027c169852891d748d44754913a2fa26d245cc8b9149e0d6456c490b843a089c01548eb8e66362c78c48dd89a23d3a469cb330cda2cc2468c37b25b5233637d8311227d232e55781db137d22f61ac8a7c91730d4c1ab8a72916f13642df8f490e563a4429848b1a5864362457cdef055522a65e681db1401229666e8f44914732b455e48a18dee1bc437e9402913f43f455e487b8df61bdc6e4865e82ff05fc2c1487786ae2bf2438c107022e00aa437c131211911fe30a847e8b5f16242d742398e5e08e242ec42d25b1195638a8654909b1a448a14827804a209a40cc8191fbd1dfe2ac877e85870d0416140eb8e5e03aa424c20125ad20ee99193269073152497948358aba4c5a331c72f0cc520ce2a28f1686871dbc1a1423d8b1223aa0cfc19f047920c63498e5a905f1cac99941c7838e361222ec0cd08b920b63838fd490571c24717482986224902413c0192419066e071819a90471c2444f4819a08e448a40bc019185920562c5924c9017164464a47f98b16471a132c76d04c91fce1878c628fc7251473740c9819241f2050c57901411f860228d688fbf0b2c7c4479b8af2346a294c6f5215d042e08e810b1f2d14962c8869f095a0592289c3ef05be3f7a1b0d21d0c5d0afe1e08541190908ee08c91fc835722ec4ed886d057e159a04dc92520822b2404d8ac7047606ac395933306c21a6455d866b1582100c1f785c7244e28b21b0c09b158e06ac39593330eda08ec8208ac9124a2b54560866b157605a40ca84dd0266269c2e38d770d9506ae8208ac906c216742948ab3153a14fc0d587031fad0d868208ac901362b1c3b68524847714a45599041159208ec3dc8a9c847715448208ac90a522acc11d8a910a821c0c1ab8a5f07ee442455480f51f4108ee11d837920822b243818e4f09a215143e18aa91abe270c1ab8a5f22aa0e1c2ce8a6f02be1d2433a88130dce0d8a11dc09b04062b1a0d5c1ab04762aec2948ab303b6270c04d8ac720822b24492879b0cd62b041f78ad51fbe167434e8513011a486c20183608f3714a455981ab152208ec55d879b01362b1c8208ac9124a1f6c1e08a810d36422456a871515811f6e8329088835714a455981db1386026c56390411592357c54e8717022608ec55d879b124a15643c781ab274e2b023ecc5591e251f5e38188988fa717542b387bb892610749d2479b8a522acc0ed89c320822b2429f854118da2a7211dd04115920d5c52f809b158e1a642948ab303b6270c0e9892502d2040c098814a81371de411d81d3013508ee11d879a8137026c8208ac90a522acc3dd8a910a821c0c7ce8717024e4d5454e47798fa62b0404d9041159214a455987bb152215041ab8a5f0e621de439e8717153a04e467582388ef31de445f423b8fa62b0404d9041159214a455987bb15221504492887510ee) (ReplayFast.packedGroup 6 0x3cae98a80b69e530ee46904f19922a448278bc5fd189d3c2617182e9016d342e0538d0a9cef1d9c0e18e769e0b1ca43b44f038b8a02da77cc5971e5e13ec777c4d7245d3bb692c81870b76429a775c59f1ac93b9608985970ede07a42aa81a90bf6370464247b58f6a2252770c38d18a13b7e21880029db305540a881e102813ad6040922e9d570bc416687689d53001c3b04ea3848600aa750c24304693a7e70783269d1f164c0f14e1787de16ec70b4089819602220efc41f03bd31861078f54802f005c6304c6d802e31b262fc01718bd313e00b8c4e989b005c6264a35802e28d262cc01718b1315e00b8c568473005c11c43a5802e0e924bcc01712f11f8600b87e08fbf005c3ef490b802e242a438c01710e1206e00b881a91d7005c475486f802e21ba466c0171199042e00b810a8943005c2504e89802e3fd2136c01704d90a3600b828c8703005c1c04147802e051a127c017049d02fe00b80be8553005c1544e83802e3e5a19ec01706790a1600b82849d03005c7b54e71802e4a7a737c0171e31398600b93629cb7005c9b04e59802e491a72ac01726bd248e00b89229ca3005c7754e49802e4982720c017238538fe00b91e09a0f005c6834a2b802e28aa0b4c01702d138f600b92669c6f005c9324e29802e4372712c0172491388600b92569c37005c9184e17802e3ad2707c0172475026600b80989c1b005c91a4de5802e3792703c01722e5381600b91aa9c07005c8d8496b802e25aa6ffc0171c2d37ee00b8fea9be7005c7fe4df1802e37ca6f3c0171f11378600b8f7092bf005c4af4ddd802e37c26ecc0171d51349e00b8d269b8b005c7284dbd802e386a05bc017016d339600b8ce48057005c0154ce3802e338a6dac69d103136c634888189b5f167489c4dab8c36478a6d4c6bb0ed20de41cd4da58d46024a6d1c30d070e3c0a6cfc9371db53566262853d22d924262da8efa83c7005c3b781e28847152c2118cb4890f160426f91348907005c34d876d086207644848d9d090e09c46f88d590905367634d843103b207cc84886f305a21d0a484c017016a02a405989089b371db471187610dea1bcc396857f1ebe4a6267ac5ff0e3633d26cccf57112a074c8b74d979c7e068a442c6dd1f390afe1e082bf0dba1b7c44286289b2b083c07a8f0890e7167c4394d938dee1bec18487431a824a62376c76d26ea1bac17580211fda07f4376884d85120b443b146ed802e1db49ba82eb1fda1bb4375869b0e86213413886d11b7a1d826c6c08123f6069c20e91369b17167467d47ad82be1eb26c4c6a301020ac2360c789211e1b026c3c26719b1355e04081a69a1f0b448488ca125bd32fe06581a4920b396448292989953107c79d4163802e1a443b686cb12064ffc3438e510de61d0a0b0c16102c61dea653cec301ea074c03581a0994b0094900447fa6d216ac29a847e99431bd42ba8760993f185434749ad8e52467474e499d8bfe445a4ccc6fb0d11022e0458fe9008200324c4cca922b925fe37e915c92e325c41b592c692e31a549c640598b1610c402c92e10b01259600b8c4d255200aa4a6c6f3124d251e49b86fe92770d6404d4937802e38a249ac5491e5d24ce082891a925b07b494449278b6a3d9a48dc0172019245600b821f22e6186c627490d83de390a484c437090502860508686920b186c95949038d222aca476c5b50ede17d2472c6970ead06e600b81b8875309cc2cc808111ca0ea41d98e8e91cb005c933802b06d649aa471c017124e3be41398c4c8d631854344874d201118de1e984788213005c08d81088bdf13143b845299aa22612284cf3f011906f6387858f1c5502b638686930ead02ae2c48f2881471a9c3ac40578ac610ea029c22d216500c6353809a8043020435182b2803f215c3348988802f014c018870306ae0d6400f89050a5224cc00b88e502223d44912814b02a20bcc11681e90a72154449d8021126a32fc8448055898a008e3118f9e802f007c018835706b224142948933015a028c02b805500a6008c00b8189015614e42ae85510042343c49a8cbf03b6052c26280f509de215c42c88531106231c43a873d2516176c7a5859d092624dc12d825d082a083c116822507720fac49d82f11efa19ac82381bd133902ae0188357003e0d644828529031202ac05180530a1114a62ac8119237d14260a981ef0e2201542f7825a803f015402985290c6e007c2ae8ca11219007e02980550a5218dc01883590e0602ac8df815301ea074c396903f069a2434186801f03d224249db88e3258a090448a4031a0820154029803121f224b41a989470a5218dc486855d003e46fc0a986b101ea327c47681d3061a14244a692c5048225fa31bc05700a6154493d4031a082015c029803112e215447468d87133246fa018d041123626b402986370a7215642ae896500421c1c26280311aae015416b82dd04aa08944814637a082246c4d6805500a646fc0a980f50232074c4b284c5006218dc47d839b12060b5c615c22504a9246e8208c2b123625c2615d04100ae01540298551194a24b41a98c2b2162251a652c551237e361c02b80531d1a266608885e70831246e8208503194a0154029891b13321c1412d825d05ae329c29c85590aba259401084c50062355e6ab814b03a638ba6abd041006203d408884ef20b2))) (q (ReplayFast.packedGroup 6 0x40a44f18b9520a62ac45d5871716b613244678ca319fa36bc59f4baf8cd62f1c01b89eb178a0d645588a1116b64ad48a049eb8d22418a250c4a10cd62f1c3818f892052278c1ac8a9b13822a9c29f908293c71c3c39684d31e32090c68e825a894300dc1d58bc7006e0d6433590570e0612844f189c11f5627aa250c72d20921c441828bb11ae6128482c8baea0c71cb43b6874320461b2a82cc49d060a1c443968145020a0d2c01590231b4e39d420a504983b61db45478a9b098a33348248a7ea0af14fc2a08b6e87574c743b68a3b105e154495c81ef202a3a248bc841b208e097c46183ab1c213c662ac8f2f1e323d02829c4af20a30f6420d504d86b22a6a824c8c305ae3bd67eb8ef51c5d411e34e8ddd0da940fe2ac8418a077410c246903589a616240bf80e30b0540ce37c857ca05f1a443655029823235ca811c38f071a4052810c70f09a61bfa80ec10d064d405e0af91989ffb1c3c6718e58849b3ff480b824ca01b0fb428a4ffd8e62403432f424d849a1cc47fe865ca02f09341fe84a0a02b12ac25e80b6866b0cd45bb4347826a0d1a807c38d016d0e1613982ac87070e0c1c280b6888311041ee807f2205403630c8ffd8c2e12827facdc50d953fc63ba87550bba1b2a086c12102193fae2ca8fe987ce13ec27c83d310e10f9e2ca84d519c621c41f385008217165c37c810b09f53ace3ba869b1d653f9e0f281529fcb1d543a786cc978f1e8c01b490185d624021bfc4d306fd1e8e7ef838d244e1e8a5bfc10f1c191e8e33e83ef1fbe074405b403796fe1e8c5e380369f13151426888391abe263c9b2877f25720ffc1fd802b1a16379c121825c978f0d645619347075704e42a8849d07562ec41fd8c5e8cc70f3c015413f8496100c85a86630e660d3409f8fd0970f3e7c95090768f4700dc33787a30cd62f1c7c48b87051a3f92374c1e90dd13e8607a87709f1300dc335866f0f462e8c262853d178e1cd42ae8f9f199a0ee45b08dff895a106a0c2c0e303091e8e5e387a3178e1dbc7708f88978f00dc335866f16fe2f1c5d18fe713f214fc38181db06b22b0c182849d17623f5c7d0859d0b3e2e1c5da855919c616248218dff0af93e86335866f17461c0c7d04fe79af23f961ac8ac29fab055420d84f50fc13f46125825a96ff00dc398824b1d8a447c12d890b1c0e083c9b982d7255e271c337870306b2284c04d925b14e100de01b88db16fd3e561ff84188b6316c48b24b7f8e6a3e545bf80370aba1cb41ac88a3268e0c145e0c3ab175f369c5e043ab976212741d58baf00553ea6762825b1d0200ac5e0ce75082d2ebe0828150821b04340154b7f806e19b47ca872d17362f044f88703124e2ebc2648fa916fe0d6455c8fab860a3e827d4c76f0e06163c7b3859d0b7219d4795829921413e866ac884e9f2b00dc770876f17823e22795c55d0ede3d746728f2a9f131574398824b223e3b149b9825b12160bc46848e070976055420d85fb09ee4292142c73104963b14388849d05093c661e78870873b1cc4166839c9d8b0c449434bc197823b146bc8f8e9d8b19b4747cd791f0d2f0601b87a39dc21de2287c59d0a1d1de63b785930aba3a3c7ae8ce484370e1c81a4037843635e401b421b9f1e00dc6bc821a86ff1c3c8758e348437086c336837f1f0e1cc4125825b26e6083c957867d073a0b5c381838f071a02dc17483590ef2496c506466186b22a6201bc0370cc22f043368bbd0f463432330c661006e0d6455e8d23045603647928711061a041462cc72d070e3c643574661806e19b433089f10f462d161ac89be8cc3198401b48739d06313a330c21b01b2348c115821f0f4619823e7c4df1d8919863368a451e4a03d46918711061a076c6ad810516fe1f3c49b8c59173635643f5881f0cc11f3e3818c891a611e8e691822b01b21c44186873104960d3440b891b1d0639d4938421b8cda271c7c3413f827e381a01bc03704361cc41258305069a036412d911f102e381a33ec40121b50eae24e8872843700dc88f824b0e623e249b9825b05ae086c1bfc35914d5086e107870306b2026c46588b31c5e1fb41bc8cb72442242c5064037875619b439d8f890e06427c5de898d05da27c485088cf116622243f68f8706b2076c64780d90d7a1adc24a849b148a38bc1338cb706fa0dfc14b867d0f4600dc30587cf04350eae4fa8b451f120eac398824b223e0d6455e8305093a0d34439cbb1026200aa1d5cbc10e761c0c3968359157a4d1c182849d1762323c43984930c3e0eac1d884149f1f0d6455e4f899f1e3e547c44f978496476a7cac66d0e761c0c39692af13e20d640ed8ab901b2291416e8fd71c5e16747c8c3790ed13e3e7c4873b06b22af45d8849d060a1c444fa8b450e5a21cc30d84a09763090c10f825a90e71bfc6718c59189e2e045cf8bb102be21ca7c4cbc10cda4abc5de4f8786b22ae23f3c2a90fcd3dfe3aa84f891bb125c7f9428d8aaa0a322a1c54311b92b1e2d88ac69ef302042cc81a49ee31a6c82d4da58b2236926c6c5991b19071e2c981e90346071c0a74f6fa052122c74e4d5584ce355204ec06f01393dae3828faa9a1f1db43488d0f0e853d8e2e48760920b0b4448240a18d22080c3a18e230dee1bcc05083709aab107c264815f1aaa15b2284c7b30e1e165c2844f5d8b764e42687cd0f1209) (q (ReplayFast.packedGroup 6 0x1c3434f8e2c8e6f3b8c7764641845a318a319c35914a918c617d8d5488bf089494a935910f60c921b1c711060e348c792821f0456041474187e6806f02c48cd4017802e117c39680370e1a0f7c53685590c82092c7cc822f04423ea219dc699094104ee1ef8640802f00dc00b860f0d2642cc4189305223a183c386872d02760c4437f81310696465c6a08f4482771a4c30789e2802f00dc955801681e304ec1a540179052117c39680370e1a03c43b78475002e08842ae9025071a0e1c672841b083218d46fd83d11cca039473b923681e320a439680370e1a1c0c00b820f045208bc110863106760c44098834b070e03c41dc863501ca1bfc0a884c30a720d6404d8f9f0e92234c5038a930fe2361a078c33b06221cb4098834b070e0e3c7628247004e00dc4148017045e0884318822908be1c3438180f10df217f43198a410e6e03cc0a5835901360d8c413893886c70d8c6184737806e20a400b822f044218c4114870d0e5a117c19d83111d8a091c098834b071e03c43198a410bfa009c1c3870301ea038c1ac809b109e215439b888f1273279c78692f90cda29c4509488f8df238cc29c83b50e9e223c20a89239cca1d82447c493226a3f1c46c4737952e4df454540f1804e1c3431c80e50dfe467c3aa814b01e246bc0f783638076034473d433b806e20a400b822f044218c4114845f0e5a1c3438189df02d237ec3a68755204a0de41c6838f070e0cec12e82f10152034c20d84150ec214e41f692d123ea0ebc2ce85c905e6160c0ab835911321d2439b885f10260d8c533893914c90cee4918b931bf61c341a0833b189e39d492c8415082e3cd490b90a51aea052a318c72d0d321db41c0888f02623b141a5825320463ce200bc03725ce1cb422f89f3002e1be4414825f04b6091c1218611175e27c409892770e1a0e1ca018bab0c622e3c5bb8bbd0032052c07980c905612ef6081808505612e3e1dc8b8f1a1214e40a580f506b20cc4547866d15252eae78f8baa975f05a46fd86a117570bc405480d31cf5005e12d824313e2091c12f870d260a18f437f83e3002e369c6268d191a12052a5c9c3d5233d2e3e12f8d0902a52dde174825e96b70e3c9cb48299fa200dc396824b0c1a1c34414911f13bd2d5629c8416968b010402281a8954f3cac2dc8f6693e71a64831445f806e27cc5a283df08bd29c61338a7093cf026c4f3866d14fe107c55349f3806e4aac5a289f3006d2d1601b876d147620bc98e8b3f9d121eac05b49f38e1a04e4884855102a6481c22f83e307a239bc475895f1c52097c9cc86352465117e2a88139240e054c88488db0362106c1fd80d109824b9c4f9845f071e07ba06bc13901ad127e34f849e967b16fc7494aab87be2aaa541c9af150613e2555c55311fa26bc541c4d514fb135c4ef4a6d87be1564719861109aa34da320c63d0c821be430886130eaa21c427f4a419bca27a2507c53d172927ce34f919f02d204c493b49f18df60c446fd863c93d3105496891f5274a37dc23245b19d0e44bc2d849e79506026c20f8aaa923f183c34990b31062247c88e89e39ce21a1a4f0c60d1f2d277e11782210055275e349929c935f18f432086f91efd117e418870d008a040c70689230056400c31c919f10821d5422f84c1011a31e2287cde50a1e10524c6c0a7016a13024b5c33f02a1248643888c8923f1c34307923291d3150429e8b5491cf0a0c16486ce911f37ec491863889430f7c2ac84a0911b15449a0484b820648da3d9c9e713bd14665b2851921f5143e96884648a131fbc03644a187ae18e437c861318ad127e32083d512d502562a48094885312dc25380b6807702a405981ee806f00dc5e3803b0852040223ac72d071e16ec3b2442991b600ea1ddc58f0e1e1dd408981e90aaa32142fd90611b8206a2080c4b90eea157420c841b1c72123c9ab40c787820cc201dc03b018e04046bc8d0c82032f1c01d80c70cd635e4614403b818e00dc4f5876d178e00ec95b8509230a0404662876d0f661c0c7c3860306b229ac5068a7d04ce3c343c7841f15490406335810112750c061ac8a7e82031db43d98703119e22245088359141e29fc5368fb30f1e2a9a01dc0c7006e27ac6bc893b0a1e180c01b80c708ea4ec425084290e2a0624381849f06b22a645468921123e29f453584c50ee23e7c67b803b0776036c18081008a1f12840638bc71d1d12865e3866b093e031c23a8703109e21541ac8d7914fe2a6c1cb8a8e893f284401b4475818e00dc4178551263a38a495c40c78942031c23a835920522aba23ac4750942031c8148b4488eb1cec0ed872d006e1db438188251fad0eae6e68bce818f128439680370eda2f1c38180c7177a2ddc38a89eb177e180c1d58b9322a60d642628aaf01b229049d888bb167a218c7d286490a1e1d82063c4a1006e1c0c063871513d611d44f088e911ce27cc2a08603075627a42628359137e03649d889af13ae099c7cf877119ee3c3401d830101b60e7c0804475806e128438181db075610a43968fd70b3a40aa1d5c3ab006d0b6607e8770818f128439680370eda2f1c35a87350e0626344f892d31f0e076c06c8a450ce22234447884b11763f5c83b8ef50f8a031c16c8475093e2e3c8ad44a1978e00dc33589eb09422f143008baf16f22f1c01b89eb178a1db43818f890ab2) (ReplayFast.packedGroup 6 0x29642a08a5298df0d6400b8c7b06b2005c38183570926323c52c4bd9802e2c7c3358b2497570d544e7870315e23a4c5d54bb598de0d543818b1715ea15045d54ba38b3a4baa5cfc54113c714f454b48d7802e05944f1489f95862af222ecb170a7e2c0a11cc72f04710eae49f8db70fd212b424981650e6a1c0c5b0845d0772227c336866f0756235a44fc165002e1fa4538889f0cd62e7c561493f8ede163c3948f670b7633948f582d3127e199437c840911f92e7e5ec8bb5164a2e7c5d14e018b3a1bd47b34db78b6a16ba11cc4030362468c1e683dd005604cc11c4daf831e113a694caef0a7a2bf25cfc4c924292e065c0853d173d334655a85411525320600b8b790a822c5a63bc7170e322bf2633c7170e322c0a615c3df1e3d11762a98e3309aa23f20b7c16f002e2cc442082291e3e117461582e31df930ae95382aa985333441ba4b8582aa03840a9416f82ca00240b74b79802e2bd43378aee966305940b743bb96e219bc19a416f802e1cd428e866f21bd05960b781651ce20eea57dcdc50ec10ede2a28f1482cb05941db801704b23bb2554c3e114cf156420d493f8cca31dc32f840922351ea61f080450a0119e6671855909f6156433c887082df05940b784878eda34a21dbcdb502c905be0b283b702de0bac11293591b92095a1dbc16f23aa0eea1a8c1cf039a1d920b7c165002e09643d4816e84b30bac34e8009045209620b7c16505d61b3c0b78eec85432abc2a08a8c84b3095c66e82ac82df1cec0b741af8a7a2bea0b7c16505d606bc255816f016e092412e416f802e059439a869d05d60eec09e820f016209642c6848702de07140d180f521be32349618351229509660b2869d05d6005c09e820f04b106be2558165077606bc17580b7049209bc6d78aa904ae0ff41ba8171121506be0b283bb035e0bac0b6893f039a07440e1806d14ce0edc9c982a11fca06921dbc6fd0df638141fe83b7081e054a533c16505d6097a49fc3bb02da05940d783711c06206637b86fb07fa19720d7c07b035d1ea605280a9097a1db482347858832106c1fe83ea8777005c0b2869d10321e1417583bb26b11e160b2893f0d3a206477643bb99ba30aa12cc73521be3234961914b229225120bbc17b0b0504f6633825881e70c5426e813d02ee03ca0b2c1650f520eec04687850152099434d918f0226156473b47858f0a12f461481650f52463c6af8e39207d1e160b287a90b2e463c1dd8113130248243c78785011a3bba3d4c1651852299c19d87a894cf1fa408047a982ca3c343d480a919891ea600b8c2902ca1ea478641798e5605e23d4cd5b0f523312507c2ef12c34eb412e47a9897a15647d5879082f302dc73185c70a6105ae25586ce82cb05949c3896082cb258434c82650eda30a40bc8169032a00640b28519016e021c0b5451985de1eaa0b2c699095e16641ed8165082a106c28c92d082f31db44b0869904ca283c0b48195004e10f43d4859b167e13842e181790b09283e34c84af25ce0f6c23d88c31b6e1844162496192c238046148961141e2cc47768f5105e6005c538870311762164533835715fa2bbc58e8b1b098a3f82533c0170cd63a3c7438a67072e3fe2598cc2912c21db434d905b1dd9283e4b0808d002e3eaa4b0cc2912c2236c08049619852005c786896116623eac19a866b20ae283c5bc49619e1a30a400b896116630c1c7928d23020a34c410f891b0a4209741738c8107163a2411f90150b8210ce21983f909212586614801714223eac4b04a378dbe1c6438a91cb1f2e2b8a4b0c0170e0625843358a671f521d241e0881316622e145789067146d258600b870306ae3bd45708b1b15fa2bbc4e68a1f163a2b4c26281db04ce25847cf844720ed3eae3b6872b105e25ec744876104ba0b7c1014fa98e063a1c427885520963fe24bdc55112f649ba19ad15306693e5e6668b1a94e31c5453849e9883615444f44f89823e47f27bfc4c71f6d3bd600b8ef49e6b15448b14d2ba25e34ac20b4f0d98523bb277acb130cd62c42776c01721be19ac52ec35706b22972771d175151d3a4e589854115e12f9e18a8be69a0f1a640b4830b1a0d3a3e1ab8b129d0f0d5c57f4b7b96f607247a383269cf7321473bc7851df139c608f8d851ccb0c9c70bc3e1079e383a6fbcd5f1b9b044c2ac898109ae3b626e0c11106163b62084cdc10456087c0844487a02a05bc243924a985330a47008c29002e02346ba4dc1864a0cac08d8e0e9b5f19943678249202914be0e881cd0a5d04267078109064d30a6614801707de3f7c0e892270e5235d4183920f1a463c9405b8d310f3a08fa6bac3ef1fbe07442898d55872234de166825c998b04642ac815502a207040f74c81860e348c766836e8c9b167432649578232255a618c1db1c5d30a61ac801718f60d6461446638e5e134420193650efe06c48d1866298531c0c45d8879002e1cec1f78a2f0b3a4a2c85c4bc7880217225e2c0e904692efe2ac8f40977b005c6404a2f9fbe0fbc0e884b91c2e28ba5d7d0150d9d2eae07e884f05b21ffc8c04b8f86b2280a538c7170e322bfa533c35715c524fe3b6869d127d290600b934a9427065412849f1a06a3cba4f3c0f5032d24e62da893893c71cd428e493996f6429a469c22d2449223e2a484d10b2a18dc414c87123f9209e0af93128fcf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1c3c1861707fa42aa075c76f06863cac1248d3723d5020e04184a100461c0c1a1855d113222ac14784931aba106407583fd07ba153e70789b0851f1dbc39486c505ae09742a990d681d73874394871101d61e14115804704be096c0aa80cf0fbe3aaa075c49308121b148d182d704be153c74040838e52128401187031132207443a88ab01d6189c46b83b9010614e47ce87170e3237444e58a1b0eb24a2c64781db0b3a36a2041c4450046106c24984b10d8a0b5c12f822b24ba020c4ec8c3f1932333c147807293b30b7451946278e52154494884930d8a0b5c12e86270492171c6f240eb8942008c07585390aa224fe7ce87170e3237445748add057e2bf2075c4a100461c0c44c88ab01d6235c1dc841b082e100426080a501a2390a46bc703109e220444c88bf0c121cf436e86df0e2e18a47cf8b6c8c130d5c0d740eba5223f2424986c505ae097c075822b07d5154e16f8762894339c41468337823215640a8815503821c4466280cf01a24dcc12e8aa914ce4a4481f92dd066e0a72205c553095a4142086c3e1079e043467188c886fb087c0b2416f8eaa1bfc0728c9482cb091412d410b87723632011c017004619b408581650a2a29720b2c16f0216102c1be8917002e07a4863855d001205920b7c0230cda005c0b784a114b905be00b840b06ae042c250816f230e06bc004808d00462ef48a58703002e0d6445987ed109e21540048a0314aa293c82582670772479c66c44a18a2a042a205c10b235a1284304816e82170d5c011866d0cde005c58d88d70aba042c1be81e90816437a085c8d706ae008c00b866f0cda2c6c146810b02dd235e1ab8023002e19bc3368b1b0e062c4446b837d11661fb486f8b1d02224d9c9128f25143e083c6c38ad291af235c011801706ae19bc58e866d16361c0c49f8afd14b604644ab8091160e468457048d786ae008c33780170a8214fc57788d715f924fe2688e4f0a8a35bc570859d1fb1235e6af84d102de1dfc95d8119079e3a7a0f1c5971f11042e2a9810b0b1e24fc3948e4d03c5198e3948c4e8c13156408c87551e250596304810302d22aec25d91c11ff5008e0b280170e6a14740b2835713b22f6401185299ea22064084402382ca0d5c4ec801717b2235c58b870313a6008c4ab8d5b0cc6233c5868ad70a522c0a4ecc165002e1cd428a851c936328ac012891a932b15442518f9481f71c0c07d48d791ae0d5c2ae8165002e14545ec828d06fa3d4446d8dc093271d34156493382323f0243bc41b1e6a0faa304c1e90d65178617889608a2b08b428a832481f7131407d884e8a2b1bec184830b1bf6473a153c2a71eb1119e2a285e086fb05bc1dd837d11b6119c2ae816511b61c0c427885510c2182433780170e76145443b446786fa1574233489f93a627f44d8906713b11e0e4998f2488cf1c0c427885510c2119a338ce43039a054a233c73b02ca005c23386090a2b4df482580f50772054420b81252019119e1ab8b0286fb05bc1be83bb8c1a04ac8e78ee907a2383a1bec0230cde005c66480230cde005c1be929109261cec338437d804605941dd866f002e43bc304866f02de005c3818749109e22ec467882110aa218443c88890ce21adc35e8ebf06ae1c0c5888afd093612542628f5303b64a2c07a80f7170e0e6c2d28f2507da2b4c28a837d08cd19c63818357191e2c42305c54f07fa383a011c165002e008c99a40fb9ab20bcc67b402382ca03ec9488b710c1205bc9488165002e43b41ab8165002e319c3218023160518261ab8b7881f7124c0b28017113e0d5c64040238e06213c42a8165098a35649be82f301ee03ec67b80230c1618244ca89930ce222443c1489f8e060d5c6478b1682df05bc00b88d70cda29720b7c16f113e2cc41ac8aab002e1c0c42788551aba4a441dc835714a6358452a450b8a1619b497a412b845e04aa4fac729124d270620f88d4913f235c336801714ba282c46b8359002e1cec63d83570e06005c52c8a510b5f125c64741af8b5e06bc57645af8a8214fc57443ab962e150457a416f82de270455583ab1381142e4fc866b13e905be4e08165140e05bc561850b0cda298455c450b82ca2704530889e82df1cec50389c102de005c285866d148216bc7278a6c8b5f124c38183551176273c5898ae314422c8c42288d9087e167420f85af16112906337866d1481142e503850b138229861ef855909421d54541450b82ca005c285866b21f9281e4e08b3107be4a748f28755045e088433c49c182ca281c2568bab1382282c771866d19a127065d58a07095a124c3818c6f14c219b45588c8f138129860b2801714c12eae50384ad18de005c5da866d0cde0d545d58cad16352ed60b280170a162ed41aa866b041e4b9c58f4c6f940e282e8638b30940f005c1ac8c7b06b2282c46d88d70cda36bc5038a8f0a7a2a6a503c8db02de1c0c5988c6f041e3bb429e8a751d0e281a776ca7714123a1e16e84809b5f0d6404d80171416235c33690bb09261cd43818729109e233c45d88551aa2211464692c3124e25147da841f1b5e44ea71ccaf10a7a2bfa637c60d0e524794204865c9417235c336816f09260d6404d8c6f1dc6282c71c89b90a8226f271cc7031176211471c8a7b15163fcc5cf8e7787723f2a71cc5390a8214fc53a8a87087e39fc20f8a889b6f) (ReplayFast.packedGroup 6 0x3741ab80230e06117c2678b110c02257423c88cf09ce1ce44ac8f7a899f0d5c06e80950432008c22f854108f22bc45f49367252a3dec45f80f5022a273456987bf2712383c3328b0688f347cc7ce820f0dbe3e84195445f8e062bb445d8be926ce4a547bd87c501ea04544e48acf2712383c3328aea8433025450380dc812b03740118735012a08640fc8abb191a3e7422f871507722974306919e843302541ab80230e6a437c0fc8c8d12ba42241dc87150e2e29747e58632812b03741ab80230e6a086404a81f90f7218ca12cc53f1f39086606e83570e6a07e412c853f0431096686f80dd06ae008c4ae8f9d07721c5c23c86328433393c31940dd81ba096410c851515750866011835701ba096410c80231f3a1b7c229877101ea3c42229c0832395086639a870303f24b0c646908908be22cc38a871707721e2452e821911c23f2c28e8ac31435096606e83570046145412c43a18772114a12cc7350e0607e496188bb116621143c4821904b214e48d683df177e244c4a2841b083e124c227806f171d0966381884f11821cd48038a5d11c2147424b921907323cda10cc73504b2002428e893914b903761ab80230e060864459884f1126230456b893f0a062bc430091f312ba3b2c574820f007a348c160857301ea0ca41798083113a1ce45718cf712622b6c50c80dd074208447d984ce913b28dc7ce457384321c0c1ab80230ae6213c4608ad715e22ba4459888311761f14570889d15b6150456f489da6a227245768a1903b62272578c357004609a4041900716352ba610c802306ae2b5c38188b30f12224c30091f312ba083c19282f315c21ce467b8083251e139c74983ab19062b6a570c0231f3a020c51b493f835e24fa56bc70306ae008c10c8573109e230445d87c50232356c5668ad7139a2c445708a1f15a6020c8ad8b1b02be401c8828b0695af47cc1079282959b04645f447cb810629c22b9c21906ae008c381811111661fb47a892251e4a0bcc10791f315a62fa450f8f9b072632da160cacf15a22b4c15f8acc84d315cc577421980462b5c1ab870315d222ec3e280230e6a0864489835903f24b0c86f81db1406257403783b9032e156407a81551e2a13f40a881c125b908661ab870315d222cc44988bb10da1f1401187350516244c1ac81f92586437c0ed91f312ba00f41dc8bbf0ab2251420f8eb120f2336c16081f514aa086478a87cb01ea1f746bd826895d3008c6fb8ad695c71c0c45988830a8213ac7ff910095af1cd40fc92c321be0afc6464ac3892e3382503c11901211176460845c8be716742f948ed8b0e23b24a8c5410bb50ed62c6817507690f56262895082173ed483d80f50215093e257841a8463162c59e41478462051c08a8105049e0f54503414784621a8c19481470df647320a3c2310652051c37d8cae8477165411d44798a92134423c408f8452023a55dc73503f215046464ab98eda1d92331c60d0cc50fa61ea83e900552aa65a8853f169d27a634c870d218e11ec1ed84af0df61bcc64990f113d12a0e264836494c32e7c543853f1515296e0898a4110e12966968841294a72d942094a51945e0402527c555213605540a884d703ca0502314c6010c5240143c3479581521e52520c31304e628961ba9393047d0e1601482eb12161a741c247d38b3e1f4a505c3c1195119661078658940f383c19249fd9a3601b24fcc6f5214d277644a8e21001d1ed63da802093b32bd48dd8af09397351488649b18eda3dc249cc6a7036924ce2e38f02913f2c0c57f80a31435221611692e684a30b2c128487ba02a1b5242ecce304e640da3c1c3070f050e76165839c8fb71dbc7ae47b38e12328a374c5550dd10afe2a082be8847166421144bf8eea12fa3c0c53f1a750cde37b83368eb3163479046d78eda38c2332c58b10b911d63b784748bbb18445c945138e063172062c7090189117e2a087da88bb1c14427405180ee0142093c6d7024d0d3e382834e868b162c1a2443da4da4ed21ddc69726b90d96384917a80d301a43c0434d94ba4a6a14bc7b30a8214fc4ee40859ef61bf470b88fc8107020c5f48115010a153c14b8405079a06c214bc02301060364112808508be1a8c3888e2d17d204542a78703052e097c1fe83cd05ae1d6420a408581063dec37b8be9252a08949b380d916ee0d3443d808505621d343b18c6b07210d8e81a843d01663d1c81d434d84920b8c12b43378dfa24e4962428f9b4e093602383ea81070eec1268083060a1cc41258349069a07341f7931d0cca123c913900a849b0a3c6ba8082831f08ac66a410d821a23f2075c513243d020e1268083031e0a5c1468c6700463e7429c8b8100461c0c394833723e6484c10783b901d6097c6ae85dd21323aaa19bc3570bd10a5e63380231f3a0d5c22e418f91b60cdc041836300461c0c46788b30fea1fb44e582f312663e744d888850e32083c5948a2515ae48947cd826706ca227c1c9818f052d272e19b80831266482c442493386ae0eaa19bcd5f12660cda4d8c703109e3e7442a86df0e3213bc57a4885804622140118703222243d246bc28d15d10f4e08483d31b091d662498f36810709340414627976200aa041c083004604449128f51041e0c2c3138ed90a723e749608c768c4f3d442a9c6fb2195020e147808289430e2c1c480b6851f)) (q (ReplayFast.packedGroup 6 0x240c365925f005234024a6c72918dd24263b6872b0dae242248dc76d1213343c3b040598b6a2534484805913f1207e2da858715ca25923f5c6951c59038e07187c181420e2c1c486910eda2b72071c3071ea2038a1fec61b0e5239d432e40e3860e0ff41bc83711e4a038c48d8711060e36ac79280f51a46083c1bc836f04c20dc40ab8d5b0fd60d5c58b8b0313a62bd46328d590f811fae38883071b561fac30492c08fd70c1c1ab8a1f15fa2bbc66c8d590fd50ff638883070f0636ac6ad8d23041e0d5c0d7881f2582319c58b8af521120ff45ec481f835e0c1c5888a1f139a2c7c57e8aef05ba076c262916d103e0e6a1fec3fd26d132566bb8bb2874709840ab83a2992727fc6438bca84172894105823e99071c1499b423f9a5e08fc141c0b105064e4a640d1bb171531ee5c58a39166a419c57b4c7780de243a637c6151eda0a8c32f4c6b87ba106a62ec7f516a130f62a89353275607ba097c22d025e322a61bcb130651048661b8154821b04840864c379a1634244b04c339f26097a5ded2391c852ed65a38267148d2eae0a0814a96a32d445974b879cea02bc8fa4187830e48ba153ce9b010f0a9c5c38086973f497c12a4b93864608945c7c30b245e27a48d78187810e02940c34b5195ce28c48338b6888f32e2c23c8b34931b10644c68b5112c12e1e05389608d8319a43604b79875a0422274c8b306623e7c44184e883e3042430d81f1127d2b1e30d8ac696db07b40a94b5181a60bc25a7c013038619c259ec15f25452cc61ab8e3896534d6c1564b23909e441c5784b1d8cca153a58ad32117192c4e184825095af097c56b825a82ff1bf4185817e961b23445ba815f13c92c2e01d8b0781a21e42128c25f04a2096a580c6f3158d2bfe195832515e7045437d877295e32e2c5b491c5174d2ba61ab826890ff2ce46618a3c82ff05fc21c854e82ff32e40bf47738ee61a5434347cb864e1bec37e84fb0f961d5443f868695cb161c89e4ae3895a1a5468844578afe16143aa84570d952b862ff866915a52ae605880a515710436671810c95bb40543654ad785960bc24f4c3071c1e07c44f44ad38e0a4442563c6910d0d2b0e0138589087205fa55dc0b1014a0bc255cc2f1267128de7dd86d317b5288e6be8770943b101c2094a1ba3ea104a4f4c6fb127e383a4ecd1831a7e0972063cc2d171a2f5c0638b6a93a32f7c8f98bd692bb0f0499b4013860e0dbc1b8827d1ec2004c0a94959931a104a4a5c0b719ca100420c493f885e397a229c453179924e62a283cf126b0fec20b49318c361a3a229cb7d16ba2f0c2298bc891832dac4608bd7125b0f045c648c1971a276c5dd489f9cea14ca29bc537028a14b243fc049074e383c80e47cba4a213f23dfc59508d51dce217854e8c6718cc6198649186d030e06180608c9724dc34446338c9630f22f5cd7309e5115e22b91348ae729c47ce44f38ee60542267c711060e313a260c7070b9d01260238049065511e61338a3888bf034426044538cd217fc27943f38e66153409c8ac686c31cb4493409988ea0d0c7708099125a02da12ccf651d06396207dc72d157102e60938f9c812b02541ab85e90172096444280fa84b302e41ab8095162a2c7407d8a0715e6150404187a5164502e605c851501f502e604a835715ca02e44e88b1500461c0c58e82bf15e603ec08c8361144609642688549126a13f458583b90e9234843e3820f22b63c9c2f5425986ae025407d8023162a2c043e5825886c3008c5728b15057e2b3457940b9812a0d5c2f480950172234c8a540b986ae025458a83611602357c579854101722ca458e80fb07e64b021b0c357012a2c5429f80230f6d0866460894a817302541ab80b915ca26c407d40b986ae025401180b91abe2bcc58a82bf163a234c07dc095229502e604a835716021c5c1ab809500462c5429f873d117e21fc05c8af3235a044c4c0918f163a1bf41dc8361127502e638b8357012a008c58a853f0e7a22fc05c928d13d22c7205cc357012a2c5429f871700461cf445f885320960ee457282bf163a413c2fe893b0e2e03ea04ac479012a145405c4095812a0d5c01187350c66114c6464095812a2aac05cc09511b6117c10c835700461f2c3df857308be1f2c10c809506ae008c3818f9d113222cc4ae91f31156224c1078d2301723acc267853d0106227a05cc4ad077214e42c886a301720c94231807f1c1e0eb4209457388be1f2c10c8357004615cc3dfcd291f3915ce1ab845f0f96086404a80230e0618047ce88991166257429c88ab11260ee42738adb010638e46418af50972106a273c53d07822b72267c09506ae28645678267010629444ec445f84321cd464683570046117c23cc8db0129117e31984538e2e0eae29e8f9c8433025414680950046437c10c92c3012a008c4ae83b9049f12b46ae4219a1be155439a870312ba22cc1dc88931e9e3d042618945257a107c67e851d1fde167486b8a5c81bb08b47998f1c812b025428a809501ba0d5c01187030432117c44c884f115622fc4408af11ffe0ee422984790a7215040418a1d1d26028c12783aa88f3025410c8703113222fc578802308f2114e04a802304320d5c22f8703113222fc578884f11023eec1078d231ffe0ee4459889301ba2864567826708a61cf40418539049e276222fc219012a) (q (ReplayFast.packedGroup 6 0x22cc4448883159e29149d086d317be2dac84e8b8c959f2f545eb8bd309e646ea097cd73025d296620f8680825f41040974a5197aa2d1c5909383148d13ce5da8bd4825f13cc0978f1112ae144c0248be9119e22cc3fa888316a231ec195820f03820f0452241c195be2c82097c4f317d201245679041025e2b742898ac70c62294461b820f038214e452c83c118ba233a0e0c79502aa05440e0890c94a32944567463196c62f545a389f716422ecc523863117412b3e2798be900922b7428a9041139f144c4e78ac713a6233c3fa888916a22b3c56f83c11e7a2d244da8bb695bf2f545a39067148d13ce6b984f28c5f144c3178adb17862ecc2cf8ba089e74104279832b064e08ac37d817e95b72d8c5eb8fd9178513ce0248add00a613cc56f8be90a2622cc4418adb0656083c3178c2d0da623065d28b890a762f22317c5131166220c460862f0da64e82317c5131166220c31784e9264a2c52279c55d02aa07942794adf97d2364c259832895bb0a342f54adb96c62d1c4fb8b2117862ecc523806f167928669b888ce916f246c45b8a1893970f04677426984d244f226ec4dd13952b3e56c8b21144e2c3c7d98b2a958f2bdc5ba8b7317122e0c59a8c7b12aa0d3e17d8813069d2286175869d26b2240c0ca88a094b31c145914a458c5a3df42ff8bda94570dac3474a2188e21d8a50fcd010d9527360b1891b139a2866379929893f3178c3b049d3936627fc4fd84a513ed22a64fd866913ed0276454809c939f2f7c5b58b2d175229345008bbb0c622d324e4c5bb072126b63b68f3e927b3ebc45680d492630a046a080b1016a314c3b448d7a5be1d8a44ec6890d16186c21d447f830607240e587648093012406c8225012a0c945f48af30092089419286fd01b2025434b889d1d3a1ca476085ab26d23dbc23f8b7904be0ba46f585c31e0a40245bd874f0afd227602487d781b2089458983248dbf00ac15480e10a611b7621a8686807f0eec01f81b681c7394c3b0404980924aac02480530129020e9598686809301240718db10105038e07186df0dba3c6c024882f0eda262c4af88c28e33083c56946df81c640a436f43b1876214da36fc0e30dbe1b740248a3b263a08ac2a8901510ed1b7607180170dbe1cb410783050e221b7429c8bc08dbb3e7436e87170e2a2b4c5cd46df9cce038e02480950d221b7c73580e28dbf012404a889d14221c6410f871112361f5c36f48b78d2206547c1489d809202546918d9306491b7e348876d0dbe246c36886f324be4a62259c6910eda1b2c10f87110e3212cc48d86df0faf1bcc56389cd253112ce3b684b3094e1f5c94c86f30e864c343b047d79f06350405885c91c451c6638c8439158d1c66115821f14551b7e48d8d011601049e92f89028093012424e81270ca700a42a741278092049c29c872d0ca6127418287110056369c73a8b548ca7041432946678e5a0e346e14653826205421d1c93707461bfc0148d18874724dc0158ef10d0d049e0249029024d0b0638b87151735049e0248d79024d0a9e2ff865284d31d3c7184127809212740938f25020a348c182871118b1049e0248127049616ac04142199bea118a093c1270092005c38187d7117e401c39e86dd109e1d2444087f11cce083c3158b4317a229146c38bce824f012413480170e060864803873d0dba1c5c4278b9b16de22043158d95024d09a624e8305021b1c446d5854e80930a9c1838f51054e348c10f8f250092043416082a7060e348c10f8095009208ac40f8f25144a098410787030e221e0c6d583fd04d22cc445988830fda3d545c0835719b2287a160c2a7012a0c1c38887831b560ff416042a780920254388850b07461fac15345a38b2616d487d8109005200744b242a7822248940f4818f054d0e8e024828d0cce012446d83a306ae34a21d1c6670e06012404a850b0a72233c6a8884f110222644558269166241541dc83a30d2a164425684e794b2118a1d1c5390b460d5c36f84e711ae2b6c50c84c90746111c8ee46df95d614f457c466780920254285826911b615ca32fc55d0b471dbc2da8587124e18249c886f5258a3d847a38150858f0cdc47689270652047e37a8e852589012604a80e30092047c0f882c704d2168c5748703109e22041ab8e9318c248922d1c26911390b1e3948615058e04243338029075a24c46a089ac823f0254071811f0a171ca430a82c70cbd0e8e5758acf1392057c2b642c78c2a1ca415186b10d120b7c8ce411f8092047c13482c715d21c0c427888106ae02547498f55041e2bfa163c09505820fc413487031132213c7ce881d10ea215436f87150e32472c7cf82ed139e3a3c510893d164a2c6c5848fb5077e0f1c647928b03b622b496080f7092a126c2d188fb058e08443bd42c18ae609a61348357163e19b458d42698cde19ac1ab8b24825b23441d18cde823f025407180490e06142c45b884f0e9222043e3811f0e721cec1ab82691d260b042ff89d3025a2bac57689c91432057c8ad49d395b6422456f411f8e6a047c44e48b78aa218262df872b116e1d3c3b0450b94e21cd43818899117e182439e811f96c2142c38183571dea16bc5ec4049812a038c4ab89d30b2e047c7638d85064e01245c949d3812a17ac3e5c1190a920cac10f87ca8bd7156408c8cc5014a17aa4e6c6910eda) (ReplayFast.packedGroup 6 0x281c009417d909e1d2442a881318f635f427841458026037634f8f1d01ba0c2418583e8824301243a4881311761f1407a8013115a2bcc353832513d2274c5a58bb927122f2a086c8850025031e59c82b5174d027635388ac80a7144c51188b317122e0c6748b8c8027004c8ea8052810f46dc3c8405380264d9c82080131af20124029809d041e087c11680870e56031c56e876d105e28844bd8e8904b9031e04381e30025021e04e822b045a087c107804900a6004c7a881110dfa1bdc4c08add0eda2884043825d15be46ca04ed2250025014e0099367002604440098053064e0c24185832b0456027406387550e221cac3a786fd11ae192a04ec58d0b7e2592029c0130e22014c3b68691208a02746c988b7064902764508f7a80a7004c9b380131af2014c086809d002601247a892250222063c37b83090616083c82085130d1e3b6446788b30a721fd444181210eaa1634498864a82430c2c1848b8f235e25940ab859d11a22b6c59386d31659043600985930e22168c9bc86970222031e193832b04562e3a04ece7100270484691822b043e004c626822d1e4a0c1c388809d221a1cac2df80c70762187a063c5bf0e5608ac183871104d2245204ed04102423c9400981851a46087c1838f7b018e0a0c8d485211a6205f47038711009208b46f4809d04ba3a242e084ab086502760ab86a50366051428980f50a720524229809d190e274a063c0130242348c115821f103e1f0409080131a4608ac10f881f030a0c1c3c1861b08720434130804902423c941838f7b1a46083c11680c6828b390c585890c818f03d4063410d86ea28ac1b7409d94022dac04e8a4c80270484691821f1e4a08ac00983071ef6043411f4013a08205140c2859b0eaa0484691821f060e3dec792823f144a1abc3c1855d169e186c0098e4b1c861b745b68df2828b061409083071ef601247928a2504c2348c10f823f01ea08b41078711135a0654063c513028a22cc45d80c72742220c42c86d3075d065638881211a46087c1838f7b1e4a08fc512827d1c561a0c3c18f2b07f212a42dc8490830b356c09041458a261b8c5b189f711de291a0a1c3df135d04be3828dde8243048409780d91ef60c2437e8be9044a1cac08a854f07f614dc2e285c71e12095466e8a210e9a2ca2090c145028604bc0908185105e1db42a8811512f621dc744901504ba0b4c10141459ae60514097812126a630f46858a0e830b20bc11686992766065488e8203016e0e3c1284121a082048402481430a2a2b741078e670092048428a81430a26233c4448acf0fea22ec42c812f18f62d441e0818501ea13c419884c70a7218245798cef177506160248121028614547968adc82ff1cac5108ab904aa3ddc3b14143825e04642a284d11cca13f2090c12f0e2204841828dab1ae604540828ea31afd04860a2812f009205fc02990410a26154430487ad119e1fd45798121022a4c1c0c281430cd22bac43b898d08122ba20a1c04902fe41040978053028a154430485130f5a233c3fa8af30bfe04840828115126e22cc4418ad320aa083c1dc814302a604dc15b874d0c96153c0148af8856f1cac3b087630a4e25641c841438c121cac01d82b702861d8c4928d6882ff1f2c097414591b604be82087d7025e046408281150e220e8c0bf83050e5a2ec45c38d07051e105c20a814520460d2a0bfc3a3025e045408c817f009212cc317851314a2197c329820f043e19c429c8795121a313405985c30f2234ac2c281c91c4519c64678af10fea2d448a08c7a8ca704bc08a865304a1197e02481190c5e03d4388859b158e288c29c8795121a02c405989610d921e42317c22d24d20942259c101074701240bf812f023203d41d185150a26031c45d8859075e18bc334893d0d4e2e2c5b48ba70db22f2a1d1c12f0232045438883a3060a1cb433384750a2a1574672828f082639d42a743a382fe04bc08c80490a2a197c4e7417f825e04540bf80d9044a3dec34b86f7165209c407190410745038e3b680e30e850e8e0978119009205fc11281150d2e2ca413080d907461454289868f14322b9c5828b2716422bdc58c86d916590e8e0bf86971ef61bec184812f020a045401586dd01b208945948cdd0dee157412a8f0903ca16ec33890a682ff410409783a302fe1cb41828105022a1c4448a8e6682ff05fc6c984b3064905fe1d1812f0232012407a85150cbe144c459884f018e220c42a83af0c5e1b4c1078105022a24dc0bf83248d1f2d2459c8b2f168e2d345a086d9166918be5d28b8916ce0e5c5e443af97422e0c7a98bc2874704bc08c8049020a045438880530d1e0c14396866712360a3c49b83a30dfe1d5468c83af154e399c1078b550c5d1a3e38889cd15de04bc08c8115020a014c289804901ea1eb446788b3018e1fd44418af30da62bd41078ab915f2192c3a683250dee1bec3b092050d1d2be666e8b9e95eb04543294af3969227ec5db89b5164d2bbe097811900a6144c02480f502021eb4572820f0dc64e842ff8aeb15a524b64968b6a95d74e845b0866912592ba65dd8a0116d629345a6806f02be31a2371c8bb11662164441862d0dc617fc2788b8895cb1574080876f064a1bdc1848ab91442390c12a8adf9f021d8a3d6cb4713ee2c845d98adf0f5a233a56fcb4706f62c8256ec513119e)))) (q (q (ReplayFast.packedGroup 6 0x154191929115ae034c12f405580260454016871119f2153a029c02d0026154c19340498b322a42016c013005a1dac391402d805a0c14029801304961ca4762849d0e22399c10f8872805b00b402981090026185c00e87110e5200a440c8c4e805b004c01681111ef500b60098053005a0fbc7ef85c305be3552016c0130e5200b408281151d06182c02980130e220df4627402d80920154042802d00261ca40298f110a26294406c884f0e92220442a881300ba2d4433283270616381c0a0405d8092004c1e0805d061605041079141174e0e5c5e5414184b62b5c12f8249014a34245d5405d8e220ca4107821f04563c5c316405592ae014e009872900a6092c762805d00aa0a12029c0130a52004c0298111831e182a029c04900ba00b428a851321c2014a042c50b0025017608c8be900ba0f4c7a88d850b2e063c18581871ac501762f5802d80261c4401683050e62092c02e849d1d8a399c10f8c4d04b1017601680130e620c14388824b051a3b1424e825900ab447c271402d802627d402e80550b221dbc00987291ea204440e3830b0059017602a80130ede36940248641010a27d45178513129a1d24409822d109e2204528876f18f635f40a0817d101612b40f68d5d00ba2b5a0bec5e913fe26d45dc41418ede2d2c56c8a290c020b7419781d310150216205805580aa4d9c3b780130e5201547bd8309024221345f480f5044a012419b8085031e2ca43aa80090a261d2440981410686288c29c87db028b3c2412f4141828a2cd2090c76f262240246288271139102160428055802628bc388850b13ea01549bc88d30d49015602480130a161dbc394828d0a2a144c3188749102631ec5a88d7d078233340be853901ea05540a881e50ec205042f380190f0900b64fc87370345004e820802d060e3dec009802d0e2201543b6869b0eae162c3d3830702423c9411f80290f05015602a91d500590156016929500aa1cac016830700261c443c183271b56478c80d82310415015601683071ea200b41838f7b024201540168307009205fc0c28327064a03d41078d3102ae144c45d884f10b222041d783e9190e2f343698bc8830b04840168307002616443c18327005208fc2da87ce82ff356c0164121802600b48438782821b1a9c7d24055a3d200b60169367005a35e40248013005a26c40ca8055030a04342898121244a063c2a7820f109e220452283b907f606c202ac02d26ce00b46bc802d0222015206ec2fb138501560248013005a26c40ca818501ba144c193832b02121bf4179820f00aa10b47538157024205fc42788cf11021fd421986d311a22c9a0bfcb4d149a312c7cd8bde824307047d68ace80ab144c5638d7d00aa213c09081b306f6220443f817f148a1c7c31141b3964e2cb467a8b04832b00b4009936703e1061600983d3005905fe51b89d0828f1cb45ad412d9de211aa016c02d1422004a06fc89320f103662898b3515ee11e450c40558a262d1c5e98b83164207045ea8d7d0e3a0bec6fe402d80260124388802d01b208947bd8be90d461bec18480f51c5a01545668147031e153c289866501be1a8c45987491106204c1168af31a5a0ee42a883fb23be104c21784591b9504865a48ad9166a2cec2ff871d1b7d037e5a389f717662f0c0ca8edd271101560098be901ea03640248147140e063c2a785130cca014e4278749074622ea016c71100a61cac016830501be127409c824322120414154802b0aa2227a016c013025a045458e812d022a004c029823b0092236c28a851300aa22cc3a4820f1106224c409822d030a1bec184877314a22bcc6968669077205fc0168121083a3fbc52541858092004c029823b0a2a144c9058054828b2c3457b412d8026014c11d8049028a144c195820f04562c7402ac8b30e92220c40981e280a7015402981b3020a004c332849d0c4d014e02a83050cce1cb40098049036603d408c85150a2622cc45d888310da09a4107843300a60adc09681850da630b215bc591154d09a67338054836735cc02a418593f62e945db8985179104b64fb8bb3174226145e140558366004c0c2866500aa041470340558366083c00981850092145415b834f0a2622cc44184330e92204c134812d08922f745d48b2d185a3d5438d82fb00a9112636989fb164e29245e4837b05ba30c2096cb21025a2942219cb49168e1b4c5a6426984d22cd21a7c95703090ade0d9822b043e061462692c51ec215740a841b3865603d40098a07030a145402481b3056d0b1e34a8431126e1a1a15bc5131166213c3a4878910aa208440983af07d20d3c13482b717523d4c5e642b7858e2f2433482b6858f076c7a98a3d160a0dec47d42b79792290c58c80a3025a2f2a134caf7025a31ea0d9c55d058d06160248515030a144c15b88b30e9209a44418813041e06ca134c26901ea01240c285150a26213c45d874915ca0e8e42a886d10260d3c1d183e993ca27b47a989ee87470e8c1d885cf02be234458c43b197223d4c5d643a396e62dd44c28b7c869f2cd459c8f5316810ade5ee8ba9169a2e345eb8b2d045a13141a742698092061428a851311661d2444188130656083c0f1c22d03672bcc0f181b2845b28045a68c4b165a11245dd41e38da6065445441b395e606cc7aa89f683672bcc7aa8195968e2c844da8bb2830b) (ReplayFast.packedGroup 6 0x14fc6e3900685871cb481541f783ae01a41aa898b2212342c01d85ad1fa2005c1ac8a7514f61f4453f41d786aa166c46d806906aa005c7e8837d06b229d41d58a76836b0c6c569406986aa399c1b08355002e1c0c1ac834f074614e425480690a7e1cb47e88a9b1376076c44c88cf266e21d445588890772057454f8497036a4ac44d48ce101360b5c1fa8a0904aa0e3c1c3838d05861a5c0a982b3007637620aec76d0836408c812406989ca1ce41ac89bd152e1cb47e88ab10bfe246448e8539002e0cb43818899119e4cdc569881d111622ac6a883b90a4e132467b82f30cce051c1818ab505b601a428385a90b4e195411b906909c61f540eb879e80d307dc2b38e0b0cea057403444e384aa3b3c1a44303a02a106a034c30300d112a625482bf0a7e2a1a254c9e315150e8e1aa834f002e3e747e8837c869f0d541b0898b1a1600ec1d1835506c2442407a898b03a60d3c2a88359002e1c0c1fb8fd11dc612a415f84e3151209046d18a6489532574545434f86aa0d6400b84a906c20d544c58d0b00760d3c1d1c839131e09b41fd8de717ea0e0a1a7c98b03a6005c54584cd069e28ec1d145ad9072263c9b2811707f6379c2d1cbf500550d861aa83610b371cb43b7858f0a9d154e3b7872d0a9f2a9c053854e86c30d541ac88db1fa20a1600b80130ede11d4396837d0aa62a3c543855d06c22a242648c831fb60ee41798667154e33942a787530509154e0098017078212a429e8c831535153e23a872d0ec240942dc900e8a6f0f0427843d384da150a1ddc70f09a61fcc78c41c9861a06dc1dd8eff1daa261c1e98019039206049788edb0b6610dc81941219d8204821aac0950e6a004c1aa85298cde19ac28e8db114b90d561ac80130e6a0d540fc88b1057e323439a801303f222c41ab891303b61c0c2ac85370a52147229bc01304be0bbc17382eb0112280c0378c750076384c45d81510f8a279a294c4970e060d0c79b452795162efc551435586aa0d6439a80130a4e15542c788b10fd21f6c5278e4301ea045c0e983570e6a163c04a8703122619e45f58a0300de3e2a293c0130e6a147433788b1191a12a429e85270a2b0d6428a45278cde004c04a870312ba4c2c52e451586ae2952289c3890ecd0d561858094835f0d540d744e393720afc4db44cf842a4afa266c703243112ce10a848089530f041a0449d8aba252a116c729045912462698ac28373006c0dc446f8c2a3db222ec61b0db9116630d893e82c3135431b406580ca0582229c70517ed09b61368838818b19ac0624441803a1102224c5991d6910ce0098e34880b1c1467a43fd8e0e316a028c59900a10fa618788cc87a7032c730430b8d2239aa01fc27707760c2c01f801901563b6c37d91151dfd0d3e55a82bf15250c162ce85ac847f10dc036400b8016463418240238a9a16c2005c00b1e3e002c4a783050e1a0d3c4c5825b0c7a097c12386fb0de60bc4069823e8017002c011819b860a42cc350930310821be437d83d31b9605a40cd8e1887a71bec37c92631035008e005830507a20f8c1e980230a720d3c1f4402380160c1400980231f3a0df42a88139240e23ac71483e990963a8c12d43d3860a322c37d86990eda4c741328147167d0f261ac8a8e82770e341239228801704ec00543a7870e396c357438389a2152462b409d848629ba005c305013a42cc78f83d107c6210400583871caa1aba005c6a11e3e0f8c0058b2886c70ffc1c143418e06226445f90650e79087e26287b2813b42cc00980230e060d8c10f834106fa3e745b88a3306b2026c04e8ee28683087c182872d0aba1dbc1a7825b02a60d043b1421f86c6004c18280230d32322c132931d0df60df40a38f9d0a72087a1d1ce8904bd0d8e1828363069e262a1b1cc8b129e18441f1836286fb1c5c38a904c86c71bcc37c8551027234544c5888d11d6379c12f434f84be096c1658d0886870b5c12f433799421a1a195c9f11e5e3d041d3836286530394623400b9b924c0c4208dad00150c9e1f183d11c790c9613f8e24860f22fc41f830686470d0c3948e9d124e409a185c3bb008606da184c1cb016d053e01d814e860f229c20e856e804742cc0114305a166025216fc5870afd0ade5a9806f14710a367a2856f050202d481342858152286a0f8c1f1245e01040c3422d8c2a3db411642699bca11b212ccda1257108b630a822d0dfd08fe05491f684771cb41c78762845b1ac42ba8c9e84570e3485342258192053210fd0150f21082e5b18bb3083e2f52101d2d10d1507c615c91ae83cb3f747cd41e38e52402486587630cba07445e340e38eda1cac10180e3120a1d820e3c2091099070613081b3883a1cfa0cac60105f647e20c7c60308dd061626683c880bb01745ae4105820a2bda0bfd2c702fb1be40f94105820a2c120a2cde508c9050622e873c827f167c1bd8810823f047c582871b164d047e38e871f1749045651e806f16ad04467988f52821323b408f8926820b14ec58c40eb8a762bda06cc3b9106102162f386ca80bb14ec5ab405593de279429d89ec80a70bec7ed402d96fa0f045ae401380261ca401683070e224a543c18f51031e3c94014861707fa133c11f402d80a600b409f801280a7004c016872f00a6045402a82251ef61bf42a784050a6e17142e3814480ab004c01680eb00a6)) (q (ReplayFast.packedGroup 6 0x3a475084e2835b16a406b41879c9e13442a48d5f0e1e04e4399802301d210ca06bc01301ae1cb40c385910ede153a0c3c017030e06b41fa837d028106b61ac8fd1041e092c00b85ab23e6026a0c3c0d7230a01cc06b80170ab20f647f581610a8e090c37c8cd30402061c73c8255041e07f47b68474830f02a42588a1c81af004c0398187035a005c31081f10046083c708820d050a035c180420da57a35749b984bb073a0bc20f8c187035a1dbc2918778835b004c0d6820f07ea14c20d6cfd10b61061e0c386e90046163c2aa87a908fe0c3c1c64187a0521c3c03980170c4207c42ac8187041e06b43ca820d23e624ec3488325008a08d41d5802903f64b44719825d083213dc364432582aa054409a8410841b15640898597231e39ec3d48849079e02341929298835b083c00b8731077606b423a418780e607c401181130b2e463c4c0878f07c2358c26b93b1030d07c60f8807304033f442ac87310e1e092c88f93731d8a0e741788d0901a63f520f8c073041a15640398621040205440aa8f2f102e04d42088597231e079c3d481f1142e0f3c04681c9048639e412e441180762c1c0f7420180e618842ac8045046a00a41008e330e5a31b2106c0230226165c8c789810f1e3d0c1e783e10df21bf426b8ce3030e090c1068325011901ce0098072809f1c3c280896b009d0a3e2a881390e660ffc44690e50dde1bf4244828f082117961218db280e701cc2efc73104963b1488f890b1fa111d68f9893a80e701cc46d84748aa7091c171825c871b07ec3968aa7071a0d2223ac07304571574396876f08ea154c3aa8753095233942f2822a8953021c3b0447f8b1e19e2039c47f0b52177c23f84a900e6027e2a889951316169c304825e80e711fc2ef85fb0952005c113844502720a2c2a889952212027c61f812301ce01cc7378c9900f205e2304c7df0c1117ee23f898b1a16177c4ca85390bf62ddc12f89330c13257c94245fb88fe177c25489950b4e090c88481231316342c29c8733002e083c11386df1a4e3ca420d45df8c4211fc25480170046087411385df02721ccc29c898b2212027c091824d0dbe349c20d44a99c9e008c10e8227074b0e942c488390d5e0fec25445eb802e3e72254c02b19c612a22efc023041e4afa2e7c69d156516ce175890288ff11fc2d8c37d0a0f005c283447f88fe0f9e90483e689530c440988107028e315223fc09d0046089c10e86790e9e338c78c820f0ab2005c39686af08fe47cc49d84a909fa28b42d6c3cf121512a63aa8f190ab21c3c08384f70952105a1eac3d50e79153603d810f1582052a298c017257d0e3e399854d027233ac2db8530868f0e3c1a345a9a212262c08781e103ce154409c809f240e02da04fc8eb07f6027a2d3c98b09c648a44af82548a5311d43b784ad0b221a8c2ae880b0be207b42dc8523017e376468b4527870e21aa283c3f51f390a161ac828489c71ccc00991091d8a42921fac35914c10f9e8c7855913020f841e786f90dfa135c70d890b0486083412a885d1f1a0fd204ec3d9177e1a8c2ca83d90ab2024427c8161020e1be437e83e71216090c04e825525aa440a078c0b7071e03c2254c535170e120e37d868688b300640b98103235d0fd62ac81131df10fce2cc807d1a910f4e2cc807d17f10eae11a81fd1c750e8e11a8ca508650d8e0b8837486c31be449b8173258d0d56217802a858f134c4a092c702e60b1a0bfc17502fd0d3e2588b588683213c8c58ad2862f421c7b6827f005507260e48e3c80d3004c18b866f00d21cd4508851c862f01a439a8013069e07e41a085410a7e0c5c646434186ae01a41a0834f0e6a004c0fc8e4f0a2a1c5c39e88c710f243dc28a8735128a3d2c0ed891286831cd4009834f03f232341a083b921121ee438a85151f960d321a7c069069e102c39a8013191a14f446d8514869f004c46d87b70a290cde34a934c862f393c28a41b5836a3f6a161c5550bf50a862ca85591fd109b6382821519e106de34a8277036e01fc03c84591c821284215868a849317fc1b241d7890607cc37c86f312e21d0a0e4c27f1c81038e13f8a2480d3004c9618359012a1cd42948357012a008c1078735251a4afc45580e303f236dc29f870f0a2a13449b2877f126e01a428e849719c2280c10e8edb12160c5c6d5406980d20252071c0950046083c95f853901ae297486b85ab0e52236c5de82490bbe2a9a06bc5ff15a501a634880e28047004c0058069117a004c01180690016072406b8359002e2a643dc8aae8393002c03480d7002e008c1ac8a990e2e3e7429e859b1519057637c83368047004c1ac81c9012a008c034800b0e060f4c55788cb0a92263c2ce8d65092e2af4136815c8393008c0eb80d7801601a486f402380d2002c38181c9012a008c1ac89bf155e0a84752834f0b3a0b0a011c1c9012a01a4005870306b226fc546809b027215340118b6d154a131c67e90170b3a29ac06b836325090726034800b21be0d6400b8a8d03920a841a78341077215440ae41c986b2002c03489bf21be1c0c1f98aa50e921f1c884898b01ea074c0cb8d7b00de29ac0e48a0c81c71b5c51a80e2869f2abc46582a1099a2af20fbc2431afd075e41c84d122121dfc1fd810712f101a60348e6706a901a60348355002e1c0c0eb81f71fa20d6453d8a7714fe) (q (ReplayFast.packedGroup 6 0x15444c5873304be106c11385e70dbd036e00981f70402154409c8621178a027a01cc04f005a02ec0aa801300e6093401c80db02b62adc5e48b990cd2131438d85ff0369056e009824d0772061433485ff0772004c0398705065a22cc5698789041e1ed40ad892f06b624ac19f8aa1138a202416d8c8f1d4a125424d85a50f3d056e38288b30f12224c45d88590f8a17fc3348ad300e60c7c1098f5313da076c9bd819702ae01ac0ad88f91671056e7a9897312de19a41e383bf07724e240ad83b10efa25f441b8ba70d4e4b220c2c0730e0a2b145d288c1098a17bc16c80f51b3227ea06dc445002601cc54a896312ce2dcc5c486690bfe1c6c569803d04260c6c7ed84cb030900e6009804f02aa093403982c500722adc5e48b99148617fc262871b042a1b4c43e88870f661fc45a08cd904c2158201cc0730026013c01680bb02aa093416283c7077e004c0398705065a22ec4278859110200e43698263125e0d6c4958a15067e2a844038211098a1c6c2f7877701b63f6a131c215063e0c9201cc70511661fb41e383bf07720bb456289a3174a2304524910b098a17bc16c82dd19b203e44fd829b04c216642b0806b169232dc1318bdb0efa1a544be879708d62edc01c841d23210b160098a9514722e24147c21515c109360398b8d17ba2ea461685ff0e36093211dc4c504750936262807315961c1411dc9530bdd055669a80bb07723f2c398824b1d8a02ec1dc802d009e004c2ef93731fa2447c55d839d1a12425c178820f1bca02a420d84150a720fb40aa823b214a052c0928731002601cc38292af058a1d3445d884f10b2218c3ff824d154227b407e90be849b13144128510847711942cc834f20fe1d4402592f70fc215ec63c415585ae004c0398a951472271c7c2846f08f209b205dcd350026013c01680bb00e60554382823b03ee442410080f50499067e382910b118213a20aac5df26e63f441ce8d09041e486c0cf80130e0a1d2440284e90a720cfc0aa80f51e6231f20cfcfd1041e4dcc16b89c714724abc23c8b8b052a48447be40bb805a013c0098073033e02ec88480f503ee0804382824d813e083c37140bb80e62e34616807301762b2a0cfc04f00e62e340098acb243630b405dc70506620c7c274402d809e34d405d85df00e609348498013268624b40168621033d00b633485ff00e600b414783c116ae01742628ad3063e1dc2147c6690bfe01cc5a98b73092e1c6c38288bb15a63cdc43c831b0732176467b850520ed093669a804f0176177c0098621049a08ec0cfc1f72212262c10085510076067a11dccef00e6230411d424d80e634d40098621047614e4616910913160a3c0cfc45f01ab106c79a824c8177013c0398d35017624b4016819f212619a42ff80731a6a004c38288b315a61e2410780d506861b120cfc72d1a6a1c1412589c726e63f4416b820f255e067c45987ed060628e41e0872686070a5423c83c116d232dc59740bb9a6a01cc38280bb2212262c09d80f51a124dcc18140bb9a6a01cc00980bb047623046778c2c867f2adc60f8a9481ab035424b908a84771c14459884f1106215419f8d2d04750cfe56590e7171902ee69a87050c4219f49b98fd1223e3e4c10780bb255e106c29c8b22864b3d4c51e4303a69e1b8a11dcb8921ce2b120cfd1f3251a22ac4d492ad16d104d6396852681f704d47f3404f8b36013c07d8325022e041c2ac819f0d3a0bac12f85e50aa6242c33c83cf0e9e0c0c09a815303860214711419f864a045c083837f009e03ec04e80730ab21c14396819f04aa0cfc01483cf0cf21d3c11d841707f23d8a19fc0fb064a041c438890b222509562ac8f19065600a41d3419f8e5a045c083837f013a15646b880f50e1e004c34b8347048e00a426a845d092219e44a3874f05e6213c46787ff1aa20e340cf820f0642310c5508aad138a2614539419f84aa0acc19f819e871b1cb42ef8f9309510dfe0fb883907f600aa0cfc19f02a50d1e083811710e2242c7068a808683443c649432581f6013c2ef855902a2055409881351a1600ec35681ef01a20d041e783e11216168a123c30d070e3b5210ec21d150103ee07d85590a8e0f6437e81470cce379420d42198b2a08643df40fb809e18843968559068e091c98e876d064a045c1bf83a5095212ac80a9023026a03ec689815286ff004c78c837f2225091e1a385590e5a1884009870f071a045c1d28247046a10cc01484f51c650e960fb83a4871b1564192d10906490d1e2ac870f049619f488f9373068e0e747448f931a12106c0aa815309ea0f84437424784b6097c121824710e20bc41e780d314cd0d0627e8cb30825013e1f392090e5a044c2cb83411302135c2ac804f02aa334c0f383871cf50d064c0918f04b6135c26a83e11d450c063828db8854f092c8b4428591d22aa20f8c21501ad06b6022823481af1c141a040b9895a164434a846315c610740358cfb0be6065a039c01301ae236c0d6862100e6035c0c381f703e204e400b8359131644242a88d0b007603d42d382370496182414280b90e723b8c6688da3251a0a044458655054e0fb4353905d1eda026a05cc0b90f4a0f22142c4af04be31ac11a420182721ccc88485510206043c01582a907f614ca0fbc30f03ed07c6039862101ae061c09c8017035a008c10792bf0a72) (ReplayFast.packedGroup 6 0x40c4ee802b01760f3406d413b8a76074c2eb8f4b0b3a325209ac8530e36420455f899b132e2e0c1d7853b098a0b1204ec0630bbe34d4351802d013a228c07d812501e21c6c2838abf13ee2e0c6e980fd03b614ec2498f5310ae216c42988930f8e21d47de8f4b00d62ecc835841d08623fbc5ea41259f0e2f4a07dc661174103c66868bc280e7163c161406380e6236c031407380e64634115806280e7018c46d806301e201cc11540f18b36018a076c59f1fb1031e29d859f0639028e29d877080c7031c0518063005a27cc68640c781da1c3406381f70272262c2a891090402342c684825f045e317c15483fb1d76277c69392330c6a106a063c06301da028c09583f5018e0c442f540ed8146018c0168d0c8147018c051931d0eda03b44178a3b1d1202dc3d5921b002e00b40c387d11f0d03b6051876d263a1cb40788063005a198400b87b88147028c076870d03ee04e409d898b0aa24424684825f045e0aa462f8ebb07f6349c4ef841b109248ca076c0a300c600b46b6818703ee04e409d898b0aa244246d18541050234245e282590521028e03180a3018e018c051837d002e1c0c53683f51dad028e03180170e0600b46b680a31fa2271c9579373041e0b5c3dc8cf1166e099c5ce40a3805a3e3c00b82c11f0e0d6454c82dd0a7e1cf44628789014626a404d88bd0286422480c40c78e1a1cc488f90c71f32092c30680ed0015018e820802d00c62f0c4f99041005a018c5e18ab714862f3406389e1123e2f248d48bcb0d4e180c5a082f704ce262c0fb813b050e34244ec8393198d031e8208063156e1c240168bc3173204ac1218b7d179613148c68bc92352031c38d8603193a2d02063cbcb179a290c5e491a9056a2d02031c063208200b406389f3157d031e031872d263a1db406380f18d320e0428c816904ca03c2063c063208200b452389eb005a2f5406393b1168d031e38482f704263e6a031d041005a018c0638abf142a2b2c48f89e101362b1435391a9247a262c0fb813b13b2342416e8cc6818f018c8208709018e1c3448f89e12352262c0fb81390aa2442409d820107ee03d4684834104be097444c8749041e08bc11b888b100a317c239832107da2d345a486e50dc21a9c32b40c78e1200b44c581f70aa244246d181d304020fdc07a8b4713ee09045d940638e5a03ec8c4904101f6018c5658a15158a04ac1218c97013646a43538603247a3e92031c0fb0e5a462407d8243208246a4095806314922e944608b891692031c5ed406381f6090c82091a902561cb409a806317522f7c5a68b8d185a031e262832480c71c244598893054e031c384871b0a7640f411d80630c0626ac09242a788f23202121c70d0e5a20c4859860f0d260f8c110816907d2313c09886ff1e8a465c49841358e1228e451e853b0e3604d41568a4a826b1c3441890b30c1e1a4c1dc83e304420fa44ed8c4f147d03ee820802d2102291c5eb82dd01f63f444e392af041e13cc67840fb805a410455f90811742291c4cb899b17a603ec5c18125898a14ec38d82dd113208ec2f78f9f115603fc07c83cb092e26a432291d281f74104840802d157e291c0168ba10ab22f4c38d82dd0e5a03ec5a3830d070e04d41a58243024a3c647f58bb316c613242cf8497109e3cdc8e988610c92145a07dc70f005a2e845e9871b05ba1cb417b889912b6233c4558893056a2f540a18b63092e26a48e986450f0e130c26480fb1e322eca0a1c55907b23fac2ca869509ce0c3c05d40ed854e0d244ef80ed1c8d04ae2ac8a6d0286447c095860d04423ff2198c35915490cb63018fa4864b0bdc3848771063e093218ec4c713b6236467d83b90f750c4638b87151729061e016818720310c0e0b08a5f14fa4c02176c60f03e50b1607c80ff063a412c1e588b4855b180c11d429b89161a1a14ac0e5235d098e3838709151909361338cf107263e6a10ec6a3010216647ab83b903a645bc236421386f24a92106c2d71c5d082638284e8836b057c556419f8d2e067c239820f05660ab40358261032e3b74722419f8ffa200c3fa87c51c8a065c130806b1b75061640086d282d70c3c10e41678b2e047467f8cd682ab0f7403e897c81f70c3c1218d1d04122812074c493083a389a027c70512b900b6016804f0c4201cc46d822a813308542024085959619a456240738aba03ec0098731071e177c9b98fd1041a0e7470883dd093a026441a83a2805b00b402780130c4201cc09c81f72212262c2a88201024600ec2d3860904be03a40738bc5067a39bc34e875d010901ce0168073028f0bac2e74073809e00b43d1815514223d3400980730e0a051c1e09093268601745ab85ff02b71c6c11d414780e61c140cf85ff028e0cfc5508a851e6244c20a3c073025e051c0ad415580e6013c01687a30e5a4c747a680130e0a2a545be8a39042a2e242ff88b3025e1fb41dc89eb02d60a5414d815508f201ac5a981670a1d05ae00987050c420b5c1cc825f04ba05ac1218235003a101c71991710829055651c870519e212044f589e5011a11e20a3c7051166213c441885504c618b206dc30d062247ec040897d085e2dfc22440bb828e199c6f2402d9a6a00b201cc21515a500b605d83b9005a013c01c81f713161544100803b0b4e18240aa80da82b70854521415583ee080400991090246))))) (q (q (q (ReplayFast.packedGroup 6 0x161c2da876f124e1bd42be92c5029217c42898e3e8293052401ac01711b6249c37a92c51ec2161c2da80350bda054201ac76f1bf100be01780351921038e27c85010dfa135407188708593131c2628aad1c622a82160caad05822a82163c473002e2b62018c03115950b061608a84824b049451342c5812627f2161c4c908090b06975809a856f0adc037933a855b25b431d41d98b1e15542fa41778426298a09ac017116104a634881291e89024e3b6806d8b161a6c0bb81d9026a024c036842d0f360ab209ac4af02ee076434d8487026a162c234413582ea04d49494125824a2c82156c1350ead05de0bb84310b161a6c15685790eae1c4403642ad8d36121c0bb843121a209e4216858b055a1a6c2e184290d950ab66ed845682ef1a6c6c8869b27021bbc2c58177055a129c25b8df111850ab6377915d090e162c34d8a9d0196230a154c2b3132601fc139802a854f25fc1ba429784de08ca02cc059161d0a4639a8287802e147213ec70519f5042e263810a80bf1664040805f1b1107469a281d084d701ec1574263802e098a132c4c30ad9098e576835300262a2a12cd0151bba3ce20fac1f504d509562b18442817b298419f4071817a1e64038424b97e21d5a05fc0bf1a4e003a02fc1a704c2017a121c01700263232074c59101d109066f08c52821b180c086404999562b2a01dc9a50bba1664040803b0206069c0b983db009108ee139827f196908de00b8013069908ce3518de507a62772115c4c9104506ce13081b30ad9088e38488988437005c646421393aa03f457b4201802e437a0fbc0170a2a3a5c55041d78af24aca0e8c085157d067e4488672830f124c4d041438ade14d484a41398466088c0154055852e015202ec05d16a504a67c286cc81a71a643b680d31c46123441886cb0d9a409c2e18e4881a71a6486987ef1c4501163a681288083005c034401d83fa007434d84af07e6034c23d860f11cd00760fe801d0eea12e481788e6803b04e406980450082061c3ac801d028604ee3b6813b02c5061e7c2890324b904e638686991e1e07f40a1883107a237ec0c392ed097a12ac09c91ef064e05c480a8df303a2069487d874f027615ba09cc18703fa050c4188dfb027215bc3a784591a05061e34c917682ff005c04a416b802e0d320adc2b901a5050e046925c82771a4450f41399f0a497434886cc81a707f4009823481431db43488163120645dc0698485014204e494c86f315f61d0a09cc2c91be2170c6cd8e230b1a0e2c7c180228143058c3489177090a240c0698d01113a00a41648df105020e2c05040a38a7e40e202cc059165a075c02c8b2d02fe1bb46ce405985da01641dc8b210e0a10c434a8e9d1e7a2c9a02cc6b505da01644ea8b2108621a548fd8a27024a05fc56c801314c60bdc74e83f1058e2c9c08f8b0515ee19a4262830080b3016458c801307e204e45318b050986134c57b80fd014504e634a84311d3a2c9c596813907720bb46778b2082734b1c77d81cb02ae10c434a87f91a7a25f406680b70026298c345826104fa3a2c56c40598312016209ac6f106e904c65f982cf17d904ae35386c0824b08540098a628247085472b40e98d7e03a433d40fba2ce33c2078c0a7014a0e4206ace751245027e2f1915705bd027614181811a5d018e3849242802f004c00b403b908200ac119849e805b1a8430982230c7d005e0318017120200b42d4809c805b018c00b82eb013a04e40fb85512212097c07d8123044e4294737922701e1005e04e88db00c600ec05d803b0e6a027401681f7002e44244c58f8f1a1a22f407d81d3027615042664017813a07dc01d80170e6a018c016888f0bbe44244c58f871a1a04ec07a81d30e2a15043c58d390986250a01dc063013a00ec09c86a1045205a42a88b7704be03c493c403b813a027c0fb85512212262c100803b08be035407dc83907f621c204fc09d03ee080401680fb178602740fb888f02762afc09c80630d461ccc4fb80fd03b615444c591091a1600ec091809f0b4e089c12986df1cde07141bc8dd9055e368c3ae8b47033e213207dc725013902ee11480ba813b02740a3806281774b9c005409d80c602ec04e8009045502ee031809d0d4200241148d35025617e478f8f7302d2325c00583b9260a097c5bb81310bfa0b5c93b80f10a7202ec5d48b8d1596056c5ee40bb992e02ec5ab8ba717322e9424b86a71f4503c65c281510386040c0f740bb992e226442788ab10aa412c5c48b8b16fa2d4c35388fe813b018c04e85df045502760168d35114634d405d809d00c600b42ef80f1024a03ea078c02d01e104960168263026a049438d813b0286005c39e88bd118a231c24b878910f226a41cc8950828713140168b63157e125c6e989f701da2ecc10d858d168e1dc4467921901ea1fd40e983951b2d04ee80c8b82826b0cd429d8b828177018c1f38d35013a018c01688a301f603c405d8135117a0cc424b80170f0104d68408b6313ee2ecc06dc49703b63baa05dcbbf1e320f840b58254813b018c29480630bbe34d4351802d013a020490480fb024a03c438d80bb002e0fd41ea9018817700b469a8063013a03ec2ef81250e3603c49049081157e2e0c29d80bb055a2f5205dc09d241200b469a8b8300c611142ef812501e203ec0b58247026a21d409d854d1eae) (ReplayFast.packedGroup 6 0x26a00fc01f209501b637993050e42014c0098331152a1cac55084c50e5208dc0738c970de62854036809b0062180c7cf88cf23a60ee44448b33233e2a12036cc970519014e3908013152a039c379814700a62afc82783b901d5014e0098721028e1db454a872b15420b3c39480e70e5a1c4c37980530d221a1c20e8a11067a2a149a1849323b20e5a029c237152a2a842628a6300da014c539406d95420b3c64b808d138a09640369083155909665508a95098a3334542423f94e60bec2628fda80b301645954225960a275426282d8803b00748dc8224835f1bcc76d40e78e4206bc073421f802606620d7c72b0e42004c05e872d035d039e3958013017a1cb410f835301cd087e390872b002602f4396907080bb0a1402e41cd84f6192a096cda70259071e31981c683871c6c10f40cd8d421db498286fb0de6011c0e18765071612846ee8391019a08a415941c38d4209a43b6829304b106460df86ca82771db436687631fea1d82094c50b062a0c92075c013003a005c04a876d05923e7a073c0eb16090386023876d016e1b34166876281a70f5c43886130c7231b431d40478eda4cac815401d803a15bc6f18e5d07ca04ec2c48190803b183c82780130ade378c7a2860f0eda0ca40e68047216600744ef80e718e204a4481832701c24b1c11f8e8902a6070c06941cd8ade378c2b7860f0eda42cc82792fd064e04a448189df08aa12145f38e89039a034a194c60f209e103c19e4327a09e340c97e430d8e5e3f2c20191a3142d0c263868328818b03143bd4015818a0052172c0c50eed0b462dc824083671fd46a8815f03663b4a15fc31903ed0a3645990b30fda083c186422da61e1d4411641bb83760fba144c2f703c909a63b682e4844b1db409442218442183c41882f9051907fe0099041064d07e63218672838f30d461d8651188106fe2448308836b13947cf917f13b606d48098843114e2eea0dac76f1f3e45fc4ed8d7d11262ee45dd85b71fde402411b41b1877209a20c8c70d1359060e54289c500de2852062c017030603141ac8013120d060e1ab80c482f31c143a440c5a08203148208353002624ba0aaceff062a367a0a0c01719b9031600b89488147004c19840a180061cd400b8069012a004c0c18199014207dc6af821b057e15041a283f1064e028c463914f261605aa051c0170e6a01a46af821b0a822164436907b1322042c1dc8fcb068e03148a240a180261cd40cc80170306025403485030e2e14fc39e88bf118e214c43388791b9a086c82582bf098a0ee41a286950fa60c9c0aa843106c21a1a001c00302f2004c39a8017030601a4050821b1abe07dc29f84ce81431504267400382f2004c39a8017012a060c050833102820d1c30a81911dbe000c193841d0146432c0fb4191802e01a439a819082831cd400980a10662060c00b806902f205040c8c345057e125c10d8d5f03ee1e043c783268283005c03480130e6a482410d8715030605e42a0814081430a2c5088017014202520c1c017012a004c39a866b0cde0d1c6d8828680fb166434a93a508da01f41aa4179802607e20a7c19110ca4db20a6c201067e2afa09ec1b514e503ce6ea82b2814f24e407980a711be357c3aa814d076e041c5df83831216290409e414d814e299c0a683ff014e150c72782eb1f25053605381b081e7029c2a284d101e62fac62b40f3814e151449a40f180d20802053c4d10efe0f3c0538beb26ca00aa053c0a7029a1344387872b040a096a053c3cf09a224841e78829029a03c41e784d10efe357c2a28e4f0eaa13dc59483950266029c0a780f2814f1d546e58289014e1182079c13309a21dfc72785451c0603cc1128f090565053607883cf07be13443bf8d5f0a8a1c3c0a68e031c0a396c86081ff1f8613720a6c3cf09a21dfc2a2870f029a34740158871026605420a6cd5f0a8a0cac2d68133020e49fc0c181bf029903c607883cf26ca242a078cd5f1c9e15143e183cf07be13443bf80170e1e071c1ff8403071a03c46f78179059a0b44155438d8e560e2c1c681810731071e6af8e4f0a8a1f0c39583cf09a21dfc29981332182071c1ccc02b1c0a4c220e3c72b09a21514296875d0a5e357c72780170e1e071c0788f77115d07fe0ff802a872b0edc1f0802a8727379c0d243918eda3ce20ffc1ff03fa4454699438f877211321c6c02500323514728438592be1d8a1c0c72d214d01ce0f684b500e50dfe2cb8d6511b2074c29c81a9190a0df603583a086b712841b742e585ca1b32153c175054d00e62ff80388657134c2a3832a869f164c295434d80d64bba1a5c01712250b16162850881471c5c0514349802e145211fc48d047d0d1e00b8a5c8127024c6ce4345802e4b0a1a1c01712890d0600b9158867f005c682433d8d2245da08fca71023d0cd60128384837300940dc433185222b2a193c0170fc5020e3798082864b1c3433143118bfe0f04229430f87720eda186cf450603098466c419b8452066a094c12921650bb63018fb885bf214c433810a859f07e48208ab683f31cd40cc40ab89a602ac4be8345033a4b1a0ccc01703f105268088faf088e3daa08ac7091175042600b801314d20d4c5684035806a1574476409f822a27b201ac035013e066496286f5124d027e2c385b5006a488c3b781490ec2042437a809e8293)) (q (ReplayFast.packedGroup 6 0x66c04a86930c1e1c342c6800b0d0e10e44ef822f02e60a52074c0e90336020a074c0230142004c1008017012a0884859409981420802041c0230142020a011c01700da008c04c80950d2e164c3b7803503d22a9c40580b504e2227204cc023122e03ac04c80e881d71cd412180ff002603b400b80950e6a03ac336850b02d503fe00980fe81db008c3b7806d053203b207fc717069103b62c98aa681d71cd47ce853d03ed03a639a80c780260a1a05dc70d0d264de204cc02300da005c9cf85930ede00d404a88db0e861a445088761113a16ec7af824103d632fc25f40238046004c00b80690fce0802011c01301321dbc01a806d0046005c04a806904024e1c349860f06121acc110883103da0a6419185e08133005c009806901760802036c0eb003e0264009806d0e5a1ca43958721018e4e1c198816b0cda03a2063c0eb003e026400980c700da1cb4394872b0e4203a4009830b268903ae00f80130e4202640638c9701d62afc9c383311ee60a3450a40eb8132004c390801f01d62a143948237018e01b4310830b03a2013a075c6eb003e1fac06340e983ee14f42b9409986b21c8400f8035018e0264349872b187201b40098c970e5a1bac41883b926f23c1c1a982128133031c04c830b003d02663908729046e01b400f872d01322c84596866919de013c1dc824f15cd0266036801f006a1c843958c390e5208dc063872d0e261bac00987eb05ea02640a683110cd242f204cc09916c5039e5d486691741031e396809501ce007c01a87210e5630e4394823700da1dbc0098c970e261bac07f86b5018e2afc556809b006207444568a1519da4d0c6548a84818f025411b80eb018e3efc59040c7812a08dc0758669018e0bd422983b90782093c0768b68818f19a401a80950bd22c3c35388ad018e33bc768928d144e2b9c1dc8889115603a207fc7210e521cac00f801301fe040419840ff8e421cb404a90bd003e1ca4395810081cf007c9c380130e42039c14340f9883a1492076c6031f7d039e00f80350e421ca411b93870026325c0738aad0062026c3f380531509039e00f80350e421ca411b8013192e1cb437983530bd22c3c06382f915cd031e35380539d6e0bb201cc59311c9007e390824300261c8439480e7003e014c01c8cbd117d014e00f80a10e5a0254390801300a6020e009820080a700741434039a19a05aa00fc039003e020c2b180530e42039c0098c970e5a2bdc02c87210e5208dc301872b0e5a2c14262871301da0892041c01f00a61c84394823701ce004c64b872d0de600e457b8b1915ce020c59080c7165a4c1451380f90c060a3459540f9892e1cac390872d160a13143898dd313aa03b66178e1515b1031e390872d15ce020c590872b160a1bcc82783b91e62412a041c72b0e421cb45828729046e18842ff83c1072e1b6442b8851165a220c0e1862d15b2083c09283350d3a0bac134933880db1c84121403986a6014a00fc0530e421ca411b80e70026325c396872b1872007c01c8b73160a0bd403684ed10b20452036cb5707720f045d088311fc62e9a01cc01f0e421cac61c8729046e039c39686f300722bdc58c8b0f15ce167c03684ed10a2214c6a8887519b63dfc479841d1656058c596406d87720f045908831209e2cac6248b2c80731c843948237007217fc036805280731c8412181ff0072014c17a801f0e421cac61c8729046e039c0098c970e5a1c4c379859f01062d8c4cb80c701da181c302810b25321a443438cdd083a4b446a980ff01f20b9473981c682173f645eb40ed96c6167c17a8823105a1d1c73640c7841603ac73640838e42014c01c82f5003e1cac61c80e70026325c04187210e5208dc06386991fc62da40768bde818f1bcc8d2863881071c8402980390b3e0bd400f872b18721ca411b80e70e5a1c4c349883107720f44452882d1a96020c3278647198100e6029801f0e421cac61c8729046e039c38986f304c62eb45ae80390bfe180c5e18bcb0e422eb413180e7234a20c201cc2f5105a0ee41e08bc3209e20c45e68bcb0d4e225a00fc7210e56014c009872d03ee41c43908729046e007c01c80eb00a6039c0098c970e5a1cac0638af7161e167c0858a2305ee2b6457b821300960c72085c7210e5208dc00f803901d6031c3968b210e5630e40098c970e261e1c76840eb8bfe180c5ea40c780a61c84036c72b18720bd43908013192e1c4c67b40398de60be200fc6f30d2a382400f86950e421cac61c80530e5208dc0098c970e5a1c4c3798a11179a2cb45d48bd717760bd42ff859f1cda1074343401f8e421cac61c80530e5208dc39687130de6007c57b82f500723f6c5c140398d2a382200fc7210e56004c0fb87130e421cb40098c9701ce1ca411b80530e5630e400f869500a61bcc7048721067d007e2ff801f03fe0ee401c806d0b3e0b6404c89d523f6225420e818681330bd47ed406d9632208c3fd886910b213bc0859330807300e458c8a4305ea026201cc6690d2a0b6401c80c71365014e3908729046e039c0098c970e561bcc1678aa1152a014c198806d157e1b6454280eb142a129404d869504b207cc0638aac83e71bcc0f942598026271411f81f3155908fe2cf80110bde062c7eb40eb8e421ca411b872b00262a8455f86d9150a1cb45318713047e1a8c459812b035e) (q (ReplayFast.packedGroup 6 0x7fa020d04303fd000e0b9800300823b9400541738026005c665416f85f607920b2c55d002e164c0f4891702c905ae00b912a82cb1f6c721416389924db438d8d4c82c3055c1cc415d8e12233a0aac4c703550536009814c82a700d42dd82d0825b00d40ff402f805e04b201cc02f0071035601780d4829f00bc4724149805e246a0a1c02f121105060178ef0827f00bc9bc4129805e05ba08bc02f084504460178e2c821700bc6274107805e152a080c02f1c55039601792e281c700bc9ba40d7805e0392068c02f203d030e0178204813300bc73a4091805e1d5a041c02f0dfd00b601685571ad64002016c40b2412020c87b81ff002e0f642ca8e4f0ab2024408c84f901ea130c016869f0d461a540bf90811176233c3a4884f10da1fd440280990196030c068832105ea0b1a068c125042a18944118a3c8187035c0f880c3024a1c7c51e40cb859e271453989851541030e4278881119e035c0f8812514960bd4314409997aa2afc4fb8b47104e291a016c02d012204642ac840b06060262016c08301220464904859507b2156427c84c3081643dc00b8e4f019616541ec855909f200b4048811924121c2487b840b022e086420e84c303fe393c0cc8cfb0b3e0afa016c59507b20a842ac84f90986024407a81190816482404190f703fe005c727802d0132032c06180e301a22b6438f8b3881c7275438f89ec81a3057c1a98b051632167c0ed814e819707fc16789c514e6298c550813d027d030e041840b012204641ec82a1005a005c04c922b0122046415083d9005a05342ca855909f2130c0b0810705ee242c0b28fdb046d025e02591ef1b12428c1574083a412004c87b83d90b2a156404884f902c21bd437e8a5b0186025c0418d8122061d3414c8a251d9a0bc469f8256818743dc2ca83d90ab2038a04bc2c51c3d020e1ec84b1083501ce2c581fe80e307fc038869302d200bc41883df00da0f443078693055a42cc0128c4f07d2381445286891f0a0972038c1ff0c1e1a4c156883107a244749829369005e313498785ab053a38141514061a55e142a026c0fd0642083c8f281b904a100ce2aa8feb0c3a009400d85910d2a1dbc3ed8073066e073405b402f805e020c3a587510d9900be041825d0106097c00b81fb0186032c5f2808300c2363c017828b01a2032c60d8c2705761aec170804d0fed00be12280d1019601843a9870d0e961c2c38787510e22040460d8c27057611dc35d803317f6285c04b81ad005e303c5f7846d0496375c225807105220ada019c0330e161c4435d833105761c343878dd7042a002c5eb410181962f92073c2911f99034606580831811032e065808301a2018460286b71815034603080d10d721af460e40d181a2190c38893ed0522067c3c940d180c22f8c35e80ca818319a411b406180c2020c12f40a581a237ca030c0a501ce083c03087110e1a1c2c38784170a720534104821a80c302940738be10106300c06080610f26224400b840d267a097460681fb0e76304435c81f90185039e204855b01cd03c629d81f681cf005c041825d03f6030a052c3b90e161c4405284ad03321c2c388870f04361c340a68287010609740fd80e7184e19a411b8fcb0ab607dc206853b1845039e38587110e1e086c14380170106030c7e5855b03ee103429d8c070d723082061c6eb0e962882052c70d0e161c3c388814d04360f0409a408381061bac3a580a502021c3c00580a50dd61d2c061848d0ec1030e08585390106029405480b50e1a1c2c078932d09120bc420a855b05160ee411b80c31076044426280e68187156c5f28c1b184e305c60a80c30ca21e345ff87dd04a605045fd81f5180104467cf883a82170294375874b01fe1d82080c40107f2248a07fc489236d0296052855d0f9a20d43a9874b01fe3d7478440ff8dd61d2c73c8762814b02942ce80f18dd61d2c3b040cb8e161c4414340a58e1602947448f090e1e020c38880f1059a39e406581f70436066414384c50a761c2c388870f04361d4c38087511fb23e7c0d8813481e31bac3a58762814b005c375874b070a020c375874b0e1e02940058765039e2ef42e1814b0a7203d4385870f0e22288c10d40ed866647c2052c0a50162398c0a580f50e1e1c2c380871103ee086c088819881074c6404140d9819e07ba041c70b046e020c386871111b605342ff80ed0aa2308406c871904b503b63858711046e020c334828681074cbc17385510106405206cc0170e164c7c1658711010637b478484191a12054c60c85d30331020e994926e803b18040a4400b82fe002c00e80ec8047119483583b920f607fa00ec7350046007400980830332086c143816b0a82433406c88bf10a6150400e80130e6a0a1c83d830720960d0c09a83f10691020e036808302fe3d14349801720be431c7fb81fd02860f8c6fd8229025103b6009801701e1002e00b80950016008c0508013134a0802074c3131a49002e00b809501061a4c005802702d1002e0368023002e025407480a101da002c07f80830e1a183c117869313be381407286ff235e1d3c0ae400b80460284009800b040103fe00b809501d205c4041869302d103b604a801323720802075c2770d2e03b4158822701d503b603d80eb82aa05c46cf40e98026008c050820101d2005c04a860f0d263af4036801701d2) (ReplayFast.packedGroup 6 0x7fc0708fef2376107413082a716520ac4021806b010d03866158c971d6d0376176889b108a0e3c78f40d580360cc4061816b0d4e00d402981fe8187006c1988ec1046e06bc13b869723723b6c345814d21021be437d861b06ea030c0db820f1a3d030e00d833103ae33bc3b083b9052a1d3c49440ab801208da00ac0d501860cc416780dd1176005442c887903fe0fc40558245017a07e482583b902fa2b5206ec02d192d005611b80c3002a26940e840158186005406cc9a50299005601681f9098e07f44278881117621e44678d5101861a5419882cf0da6415410b821107720efc06c801509d613040d185a901ba07ea00ac02d03f2131c0fe88bb10b2233c6a885630cee11141348fb501c2068c09e867501ee3abc2d084250029038601681f9113222ac4678d510d2a09a418e85a119c20b6c249849b274a01948c940d983f2131c1678245017a1f4c06540d581860a2c4a640ab9dbe02ac11b83b907ca33bc0a640c381860cc40b586a7046e0a2c14e81fd01aa325c46787f501b10356198828b053a07f406a80d999be02c206ac80f10261fb40bc8cd90cb20532061c28b053a05ac7d3814d005a325c19690c7046d02d663182368167125c11240b1802e07ea044c01b1576004c0d1818303b6022406c91ed18e5027607e80938632086a043c3fd1e3e0532023c013034500de1a9834a803f076c100401b8036005c01b401b80361db405890e28037011c00d82c10ab2007a023c01b0dea0b0400f876d01621cac365875509f61c8419e808d0d3605ac19d80132102027411b86f7010e2b240ff8a2503be04d200dc76d016202cc02386d5070a1db405880b30daa0bbc04e93b100361bf4049831506260b0419e808d04b602d40a5835101c102d600981ad06764292059c76d0e821db4058833d00360c4c47380e5013a4ec437e80930d9e02c419e816b0d36004c04e82371d1240ac2e0848d091e07fc0618cba803702c419e801b013a0b0404680b51a5e0a0c059879d1d121b3a05ac0b1067a006c473920f05821db434c833b1e720bbc81582b703220dda00dc01b0d32447200dc0b10d9e483c058809d0eda0bbc815893301aa02d4014801b082a40fc1f540b59d2a02c600b80b5016202743b68cdd059203bc51080930626078c160808d013a1db407283750ec215dc05940ef816a02c4164809d19ba1db437b80e506de0e2480a40b58162027405a86f70e5a0cd429040b58d3a04ea058c0b1016a0e2c07785ce816302d4093890301621db44bb80e4824f02d41c580ef9c461b1c09d86f7052503961c580b11a8e072c4ba40b58582405405a920f07121cac71185c905ce483c160801f07120b5413c8f18816706045cb80ef0165030e20f81348167351404140938186288201bd041028e05ac348824d006e024c379813a81274a6409386910d0e10dc94c876d04f6024c71185c31d1221ea049d29904f61a44343809301661d7c2ba80e481670b04815801f0b12366a01bc24d028e05ac348876d1422050c0a486f325321a1c01b80291a024acc21d86d11c4602cc7bb403785820a046a080371c4509360a385b302d505be00181aa828f051c00982cb02de420414482f7059a070c092824c859b0d4c144c01302de42040a382c682df0b2c0a380130eda0cec0368c97051207ec0b781aa85130cec0018013192e01b43b682888597004c45c42c9813a33743b692990de6187451042c783f607f49c181aa83c7027434c911d142506ee2df81fe813b02747ef81bb03c5097628d814a83c72ebc169825c813b36c450888e11b6a3f7c1f78dc503760b043b682c703c61bec30c8e89091e19f47bb84150832023404e85591c390b1e1f781bb0b823a22160ceb30582157c162c01302690b06160876d00da1d843b1939f09723fc436782cd1e550b063f4858f0abe4e1c0a6803503fe111400990811cd61a4434e816b0c0223c42ce88bb19fa21b426186e709920a8c22d81b082231a8c08842bf844a085411342bb862a0d8a15bc38b003e0382159d2eb03ed0ab61a981cc85531a8c4858f09055107d647a81fe82d7005c0fa83530026026a001c00302d5032e00180ca80b3000c02c4105800604120c1c003030506d600181b482ef000c0bb413d800604f2092c00302490a8e00182c08543000c163409f8006027a018c0030061084e00182128093000c024429d80064952042c00301090a5e0018caa852b000c9a14291800624b2142c00312a909a6001892a84b3000c5b9425780062ea2128c0031609093e0018b388497000c5cc424580062a82120c00316a508be0018ae6844f000c518422580062a12110c00316ad08660018b6a8417000c4f7420580062802100c003136507f60018a7283f7000c53141f980062a520fac003165507ce0018a4c83e3000c52141ed80062f320f5c003163107960018b2e839f000c5a641cd80062b620e3c0031669070e0018a268373000c59641b1800628f20d5c0031429068e00189c4833f000c4ea419b8006279207dc0031719013638488dd07720132050c8bb108a055c0d381a300d6074c76185651935025687d81fe80fb134c0ff406985ba03ea005ccff00f9000e00b809500061cd40a689110015000e001801701420254034876f0071061e1da902082ff043c4ee40f382da05c404086a31fda03cc14b41738afa)))) (q (q (ReplayFast.packedGroup 6 0x21c0d5804900360cc43a48821006623ec0e9809a806701241bc803303a61dbc85381d900d900ce1bc801b0662021c0d582dd0066060c02481a30e92243c3e382610326055c1af81fd06ee1bdc85340338066006c19840338092164404381ab0ede226440e803123a6124c2fb85f103a623ec1bc90a70aaa01b2018c76f0d6a435c3b0823700da00cc018409b8ede07640ac404981460b3c0d18049010e076c0a181ab1132207404d414383460b3c04381ab1ed20892024c049010e06ac0d182cf03b6226440e801b0662026e47d8379005a01b43b44049810e06ac0d182cf03b61d243e388b310861fb40ab814303fa08940c181970092026c1308ef30147006c0514049808201240228127083a113c228849307723bda024c2cf017a4864024409b844a068c16781db028a09142cf908309923bac67e80d50a72124c04d80a30d224ba41018418828b068c16781db010e1d243e38183032e03d411281ab1166210c0a28147087e01220a3c1a3059e076c04387490f8e060c0cb82250aca0354024c01b009105160ab81a3028a107420f8565013603540518691270a1a320a2c30f08a1050e0d18087035622643a4881d0f8e0d7416781db00360054198822511f60b7463b835f22b5021e0d1801d03fa006c1988087044a233c3fa8149028e0b3c2d7814b028605140ab813b0e9e01e40acc06d0ec1051600e814503f9052600d8331010e08940d1801d03fa233c6a8859d01aa0b3c09685b702be4db41224143808a01f405e410b825a0b3c00d83310b3a06ec05e88f2810f05243a488130346226443a82cf0286052c0398153010e1674945802d0179021e0a18149003a07f400d874910260cc40a5807302a609144598893109e2154351813b026e130c37c83b300fa021c20e810b121607e405e809b20963fbc1dc82370c7e3f440a6819503f5054e02281bb0275052e00e81fd0346057c09e4149803a07f40d18147825a057c0a2c749102604f20a1c01d03fa1d244098157027b2344058413b8afe07fa09bc58103fd04a62c181fe824f16140ff410b886207fa083c43703fd03be21c81fe81cb170c0ff40df8b8207fa068c57103fd030e0ba81fe812f137c0ff408789c207fa03fc58d03fd01e62c481fe80b7161c0ff404589b207fa01ac5b702a5008e00c8128803b0074011858b020e00d42df82310b7a3d2489e842d02f60aa201ac01d0222008c2c5802d192e00d43a487c7034607e408382cf0d46091405e84c5191e3a947cf84930b3a0ee440a913d008a01ac03f81611d7100d600e8111004600b40fc82cf0d463c8c0ba867f01ea3de412280bd1ea6074c4298d6710ea16742ed88e309260f4a011c01d0d46030c0b5801b066207fc01a806d010e008c29c80df00761664040814d01ca110404b889507720f3419c91c900f20ea443e805b0561025e2cc86a308822d94040803b0222128c25880d10dfa0c4c2968097126503968fd800f079a0f7425184b11c6e381411d835a81bf007408882cf03fe00d40fc8087098e325c00d8331018605ac1ae828b04d2068c0ed80df1c1633ec6b2815702b21084249849b11f207ec0729291046d0396301810d1fc60cbc17e87e481bf007408882cf03fe006c19880c3006a325c04381f900461d243e388cf111235440d18cbd1156076c29c806d02d616742e6807901be15940c9806b01ca100c11b8d830bf20742072ce8d0a5a04cc09b90c10dfa136c1ba839904de0f740a240df9d5e3fbc0ab8237218e100c3e4814d0dfa2d7c63f4079911205ac20e8b651fde43248658236804707fc043803503f2131c0368c97003a044416780c301be068c07284931d4a213c3a48f9f10aa1f1c1dc855114a6167424981110d46008c713806b00f21d3c75c87650aca0e2c0f78cb081cb068c01a8c97003a044464782ce81bf07fc01a81f9003a0444167801b0662030c06f91a523f5037e0ff84c702d600ec0a682df10ea02042cc86a3083a037c2ed81d31f423d5a06fc4c7092611b41dc907b1fa6215c35b80de810f00d40fc8c97003a04441678245017a167c11f81a305be21d42ea8f4b0926074c0078f57083a03d46a94035805a0076061816b00360894043814d210200d4167801d01ca07fc20f80ef014e0914264859f19f503be112816b03fe107c198849703f20a5426391d7036a11341228539107a3544326856681cb007400d8035059e021c840822506620394053867f034603bc2d740e581ca091401a82cf010e0534112801b0662042c0fc829523ad042e00e801b006a0b3c0439081044a0cc4061858909a6042c0d185af133e2352085c4d30e5245740c388f510321fba07bcbbf03fd039600e872900360cc41128035059e021c84080c302d6107420f81ff01ca03bc2d781a3076a26248ae88f70b1a0a9c3ae86fd01220a94139810b021e1d62077c5391cfe02f2072c225018605ac20f81ff083a00d416780872102006c1988fb1047a068c070c59d01ab076c64d401d80360cc411280c302d6021c0a69081046e0744353801c806b021c0a68225018605ac00d8331006a07fc20f80d5046e074435382ed14163cec44d81f9077221b405382a31c0223f206ac0c302d6021c112803503fe420446d90d7048a16742648cfc810f02ac350822500360cc4061816b0d4e30ac64b81f904520354167849701ba) (q (ReplayFast.packedGroup 6 0x13944598353110608bc1e0909d0412048c0b5823702ca4c2c082400f851a0532002c007027e023400280c300fe03a4048800b001e041c0248057007901268f7865a801f01fc061817502521d74896400b812e03bc0944005800e04fc046800b083a120c003813f011a002c20e800f003200140098c97002e22cc44c88cf0f122074038837106f208dc00d80130ade1a1c0a685fd005e14740248ae1024a092401081aa80e3004c0078c97027e22ec4368007011a01c413f801900da055c7ad8a5680eb070c14681b880e3002c20e8007001e00640028237027e004c64b8017011a006c39f868d06de0dd40a685fd06f2055c01788b3113222ec4678789103a21b402485688017002c003800f003204fc0098c97011a22ec436856d02ae01464cc83748017004c0078c97000e006409f8cfb0b3a22ec436856d02ae002c046848300a1015e71482bc80a3004c0078c97000e006409f8cfb0b3a22ec436856d02ae002c44c881d11661e244678005046e005c046801b06e20de42b78687029a17f40178049829a08dc28e8ae1009204941b281aa8093030447d85d119c100be0f681f1051e0b3a005c00f00da001c09f808d04fe47bc34287690ec20e2c1b3874f028200bc02b80490536002c67f8414805f10ac05b80770271002e05780d7235d001609f800f0026325c0368007011a4c3c74e841d005e006467d859d000a3c141b38140800b001c007802f0032004c09f808d192e3a7420e930f00da01442cc800504fe18540058e05062e072404184a103ce339a00cc4c70485002e00c8005117621b467d856d0b3a055c78282bd014a002a028cf6f00ad00be003813f011a006c017930f04fe47bc74e80c300fe03bc0ad8091007a0af4684825e807b0724015875d012900be003813f011a3a7430a800f00da425414d83ad218e015c038400f802e001c09f808d0036004c007930f1d3a275c20e8007011a0044840802f059e22ec4368cdb1abe0912017c14d04c200bc13682dd0a1900be0038002801f001c0078003001e04fc003808d002e00bc488814c805f08dc003808d0022006c10a8d5f005317fc3848ae1119e06e454182568023165c061807d025203a40b380ef1c49003e6af8013002e07ec09f82cf000e06ac11b8e7d011a091400780e900221d7423881f50992167c010856f083a4b4467d8c13184a19445fe4021846e1c7400d801306620b74134814d210207442ff8fdb19de2b8413e832f115a0bfc17e839f007a11f40ee81d50d560312008c13f00260b3c122800f06e21bf44c0400f8b2e055c0618dcf10da22ec08987d92101001e00b8007001e1a8c040859901c61d6c008817106d60da46c4802f1215004600785990102069c003838b0712040c0878399005208ca007c05100221ec402880a702ca00842ce808f029a03743008013003a1c140ab80c3001e08840ae841f23fd004602880a702ca008400380dd00260074047814d00ea180400987050022037a03ac3891c510146003816500420e2c1c4808f01ba004c00e801b004e030c03f80df00e900860b280dd0026007400d808f0042009c061807f0276025404b91270731009e0a686010e0a003c01381350682107c80882870e0a1a9c46a8e77046d009e38282570442092c12c83c113810086047814d01ba1804009801d0e0a029c0fa801183ee003e264800f083e213c67d88230b3e07aa007c22f0e3e3efa003c0dd001e0984137827300420a7c00380270ed2167403d805102ae030c0088a5904810146007802104c209bc14f8273000e009c3b4808f029a0374009801d00a203242e285c71e11014603f805080f70374009801d011e053405385970192030c028c0df0725009e007826f04e6008414f8007011e0374009801d0dee1cac1b880eb0185001e016806d0ed2038c0138f79000e05c46de817e804f033c05f4021801e09cc13780dd0cee01ec351808100420334054872b00a2058c2e28027126501462cc80810d4609cc7bc8b4506da00bc71e40279a4e01447e7802704a902a601080cd022209bc0798163017e0714054907281e703cc7bc416381e60dc437b8768819b1664351827304de030c1b88f7905720c5402880bf019901ee007826f04c20374009801d011e053403d80eb018601fc1b886fd0276037c0728075816e01d409cce29034903ae0a6826101931804382884f18fe107c029407b9d5a06ec1a98c7f083e08ba029c22f04560882007c2bb06e60dbc37b800f1fda1d8c3a6826b00a60aba007c36f0dee46741b786f706e60aec00782531b120ac403d80538192067412e8768801f0dbc37d86f705e60dcc061816d011e053406e86010026007438282e31e120ba43b481570036004c2ce81bf091a1e84499800f046e014c0b1822081bb03ac0b540cd812a04ec04b8398811f46e478080cd02d61a8409f808f0076066414381350012125c11b86a701b903ee7ba80fa811f46e401d80c300fe14ac09c875d06e21bf437d8129259a023a09cc07f018605d404a813b0df20ecc09c40538e12014c353828682731a841cc813919fe18fa0bac0c300fe04da0b0c219057e089400b818505ea08ba0a5c1c300de08ba0a2c70500264da40a2414983da336c12b414780f205ca0a2c16b0c0204bc45982bf108611320a1c07d00f213ea051c0c1050d012624280568067) (ReplayFast.packedGroup 6 0xa6145801b00261a5c046808f003a00a404580250201022e76091b9029a00fc060808a807f004c00d828680531a5c0028013003a3b0411b8247003600bc01f820f005246e40a6408f8026023a04ac017039902461e089cb11aa260c11b408d9ee6004c046808f83fa005c156408d829a04b400d80131d82028c045c14d1d8208dc2ff80132102006c14381350332125c45988830f1218ac62286c4810b0144003808c810701f403c90fe8103055c093407f86a605da033c01303f101968f28236809b013402889170119013600d804d00ca0082026c01700420c64384802f11b6019c0bb81c3033e07ac02681db05ba0bcc9bd88b31056055c3f6831b06f20c041bb40678042000c01082f5063200dc026c02f0486236c18c870901fa066442787ff0642083c10a814d009a4b9c09a403d8b2200f2010c013005e068c0d58c970066167400d85b703760cc4167801905ba03540ed8d65044a005c24981fb25220cbc01085fd05f100be00d87e90a8a00bc201806707be105a033c07f0a8a00bc08c8467014e00b4948830d01fe30ca017c07f0a8a00bc9bb875500ce034a017c54509a2004c040902d040e029c840814d046e01fc07a802d002e213c01787ff01062b840b0812506a6012a041c14d01ce0cc489481b881030ee41038237029a17fc00990811bbe029c1dc8207029a004c040407f840e029c2a288331e2a05341dc801300fe08dc2ff812f010333bc073407f8a8a3c2c03c8f150772081c419814d014e00b4201929109260512032c319050d00c601882250e0a188419881ab04d20b74467928d109e3544455888100fe08dc0e8808f084e33bc57088ad1e6e0b6c16781f907720ef41e2844704221aa424c812d11fa0194132407f86ba1c14030816b002e0b1a018c02d006100d63948236806306ac1ae801500da04b400c81ab06ba005409687050e92204c018859d1c1633ec0ab841d006a19d46a181a2806b16e42dd876f006a02dc29181fb20ce05ac34a868a80630d7400a876f0e0a0cc401888ad2012021203dc1ab06ba00543b7807b0b3a00b40ac407b83560d7400a802d025a006464b80f919f604b203bc0451d75016e64b88bb10f2006c08583310066004402d80b080eb02c434b813f059e07e400d8c9700a207f442788550662233c3fa801100b6234426380a101ea043c0818537126e4c140a6406982d6107c0fc84c70022325c46788b3109e46643fa8889108621540ab8fef046e01740fe8cdf053a0024040814c80bb001c86b808c80b707e464b88bb10f2213c42a88b31086233c3fa86b5088a04b408582cf0056016c0a98137048a02f420e8f53194e41da02dc157018623440fe405180161a4c002404f811e0532025c1a301c200ca01ec013192e00443aa805b06a6068c11280870066233c0d580190b3a354416e85690cea33f463b815703fa05ac1308050804b004c01e814d050e004c09a80030022004c0ae8d51004a08dc060804f043500963a787551d3a4024760841d0b3a03440128e69038d00f60008013002200f40d18331059e00ac0ed804b011606ac0c1808905ba2fb4146404b80260b3c00e8087192e01e405382450196167c43388750bb1012624b8134807b3dcc01e4043841616740dd80550ba900f6384801706a601d2000c58f00b60064021803d00020d4c00b91b90399000602187550026183c008858f00da0c2404580490432081414b800103e50126009858f192e01b43a7876100b6183c2ce8cfb083a1cfc13080030eaa01a2021c05b0026163c64b8011010e0cc401980190356060c2ce82dd121e070467d403d8026163c64b805b002200f40d180330032057c6a7403d8eaa004c30780110b1e01b4184805b0436131c01b815f03661ef428f81d30d650096734856b02be066a008c0130b2e164c03f8011004a325c10d819902aa14e44678d511efe05ac734841d0eaa006c74e8287046e326c4e581d3029a2e140b4402b81060b3a012c0130b3204d2008c59d0021008e0cc859f03ed00462cb874f02b1002e002800b0022046c7924011800e059404687550016008c0618011057a01240368ec901be38a2011c02302ca1d54005814d0e0a07dc45d886d10f2009408e802b03a606647a585390e8900ae08e87550e9a0af40d4815700864db427f859d1dcd009603b814d000e1c140b2804b117621e4436808d0d22008c0fb87550e9a002c01281d3057a055c9b68dcf0b3a0b3c1319139007900960cc8f4b1dd630b424b805c804747540038165011a1a44025814d00ee357c1218023261608da011c705109e220404889cb057e2b82005c00b000e05940468005004a1854025822d0e5209fc011802b01324da2005c00702ca023400287550e9a00940a687050dee40242ce87631c0a0d9c1b4838b193e002c20e843519f641cc6af8018804b004c03d820f029a08dc2ff81650096001c0468705046a03a40ab80c3004a22ec570812f0eaa1a4443681ed07720a446e788df04ad01ee00d8094804b009403d4095800e348c11b8165009601dc0a68705116600bc3c4828715c2023c15f409186620a44091408f85ba03044d4404b82ca012a041c0b30661012e025800481030f0429b8fc508a101ee13f864a80ef001c009816e80e3001c34a8cb480af04b405d8387070229e40b5403d800a1d3408b82150e0e))) (q (ReplayFast.packedGroup 6 0x154410d84971166210c036935302a2074c0998c9b0b3a1d843a68169029a0f04048844d02d5007600b85cb004604144794019889a107c1dc83c11fde01940a6400f8026086c00780070026000400c81db006d006600980030002325c46787f5000e00647228261003a055c00787490f8e208401f9219073623ec29d8017006e0d4c16b816f03ee05dc0a9834d1f79006600e8157001e000401f84970026325c0368fdd00321d3c90c815301e1007600180070002003c01f84970026325c2e587490f8e233c3fa896911a2006490c8c9b0a3e01542ce8077033d00661bc80130002172c64b88bb10f201b40ed80430ed1003e000803f0026325c45d8879001e16740dd88f301e2090a007c0130436001c1a98017001e0044000803f000e004c00185cb192e233c3fa88b3108601b40828251243217bc0e980f51d5201ac761841d026e055c7c88968801f000c00380010022004c64b88cf0fea22cc3c4884300da00fc2a8804502a63aec6b7852d02e6055c897841d1d1623443b080491d86235413081c30e9a01ac1e082b104520532003c013044a016c0038013001e0a540a683b903f2000464b8041044a233c6a8803f1cd2167400b81fb106201a2003c013001e0a540a68001192e0104112803f000e107c0b58075051a06aa007c0030002172c0098c970082006c01582251166210c01f8007089a05ac03a81ab0012003a003c01300b60892000c01b00260a1c0038001043e05ac00c814d00264204162812d083e004c46790111aa21a9c46d823721ae16741594019802604d43b7834f02d602ac096841f0026000c3538fef1126256c45981a30db6063a003c00100260664009816f003205ac096876f0006099c009895b00c6224c1bc800719e604d200cc12d00060d74009816b044a0a7420f868102be068c096801303d21ba464b801919fa167404d40078d4e00d43b14001843e0004003800300170534096835d002605bc030823700120bdc46d8215058607da004c01b002600c2003c013000242040a6821f025a1dbc00b80030072021c17b8121000e08dc08f899d03ed0006000821e800f0a2c00d802f004a053a000c76f003600040564003802600240968199007e0024096808f0026001c042800b11661fb445d87c500820b14001803700de0072005c08f001204b4042800700261c2401481a28013007c00980270346023c00580850026089400380090dd2325a013c01f004e004c01b4049851a013a013c0270b3a023c028816b010a1c241628cfd0dd20062013c08f00a2009c04780050e9a44e4028816b0e120124003804d0d4e180c459884f11260bb40294049803e001c047804d0036004c10c833104ae081438484c900a20214005805702d606e467e82f50b3a3f8c013c05d046d007e00b8007011e01340138029003e00fc16e822701b606c200fc013007e01240c48007005200fc45d886d011e013400f809f1dd606346e7401f8312001c014804111661fb445d87c5011e013400f801d044d007e00988bb108a0624227841d083e05ac0fb856f1dd60534259801e8083006c009833100960892014c5cb0312006c009870903560cc40c1802b05ba076c0448130804f004c003808f009a009c0d58225048a0b3c264802921022aac64b40298026006c19882dd031200cc4598c770b3a1e241308cfb19fa10740b5873f193e053411b81d119de111c6704027800e023c026801b0e120d4c11781c3029606e412881eb05ba04542648c7709021f144228261024a0c7c0cb81d3004e107420f873f02d5009e67d8305089d007616e88471f790026042812d009a004c12284c900360cc4028816b00ae33f40fd859d0dd201a2003c029000e079400981fd0e12006c0b5801d021222cc3c481cf092e002411b810d0d4e360c13086c301820b5c0a682291e3e0df41554009802607f400d816b003a04240e7816b001205343008709117621b44228497004e0104097820f1fa20ab2020c3b9078203dc0e34027883e113466d83b91f96093a00ec01303fa1c2400d81cf0ede04b420f88cf1aa222247f782370e52236c3b08ba3049d001e0b5802700fe005c0178013007e07dc009801d000e1c2488c88b3112622ec4368353045e010420f92eb19b63fbc2ce834121ae08da020c013025a066464380d502ae16740204081a2a2235203fc02702d603d40178013003a1c2400d88bb10da0b1403f8083010207da041c02f0ab2050c20f81488103001c009801d0e1222ec162807f10da0204041841f0992336c8cc818b0415020e07a855902850206009801d0e1222ec43c82c500fe03d40cc849726fe3bac041407f81ea001c09681bd083e1a840a68c7f04c2163c2aa88c90fb61bf46144027802e001c009801d0e12009c09688bb10b201b400d82c5043e0204897807f224a3d4c88c8353037209442d78045037640c203fc007002601fc00e4081800e04b410f8013003a1c2445d88590f8a020404e80368103001c009801d224a3d4c1a9819f04a2319402281bb0101009e0b5808b004e107c162402780260074013814d058a001c10f8013003a1c24046821b0026007438488bb108a3c7c1dc844d0b9a276a046c8bb10da006c00980fb1cd2066406a819a804f006c009862118fe09842b080268117004c00e870902d60b1420f876f00da236c3b082851b15) (q (ReplayFast.packedGroup 5 0x1dbc2dc803d05323caa004c707000600cc2ce808700360004036800503fa00841228009059e02f49b7400980021dbc2c88299154d001e0018013192e22ec42c800703f2021c0108245098a003c3b884f10a7202f41dc8008801f05ac0018013000e068c0fc8c97010e00040108245098a06ac16e80330b3a226442f881d002e05dc00588fb065e03b43008539017a05341ed80088017004c0ed82cf0316382c09640078026086c0018013192e000400384c5098e04b4039800b006e07dc1a08c8902a5002e0018013001d001e0018013001e004c00180370026325c00188bb10b213c41dc874906a61f1c00588db00220d040039389012900460098c9702d622cc000804d0d463c7c7e5814d025608da005c01303ee004c64b88bb10b213c43b885390026325c45d88591ea60ee40cc80099bfe0002001c01700050016009800900f60532001c00506ba000a002c00500361434002831904360014384800b11661fb446788890002004400a83530386099c00c8cd8802b001438488b300021a8c01d8111029a04ac00a82368033083c14582b5016a0492008c0050e121d2440288b30fda0004008816b0d2a0d4c00c82611d16055c00e820f003e070c092860f0785007e1308e8b02ae1c2446787f50002017c13a82711ef2040c0f08232803b11cc66c80f51aae070a00cc0010d2a4c3c11b801915c2036200cc20f1b1242cc0924015800a1c2445d885900020d4c0f582391d3204142628f531f3e03d410e400b855a00160058005002607f2002c00b0007001403880028017004c0fd837b192e233c3d787f502ae337c130800b00023de47f681d30419002e0fd801b192e233c3fa8cdf06ba06ac14e80150662000403d800a802b0d7400d80150001003e07e8036800f01b40008073037601140a98e91134d000600085cb00060d740098007005e003c00c887510ce4a3411180cb235a053200cc0130032001c01781f700020b1401f8709117621b40078497000e3bac6e781d302ae007c089801c803f000400980030e1222ec436800f130a00da00ed18f06fa068200cc00f000200fc1628497000e00bc00982450b3e17640ed81a3022646b4840837e801f00041628007007e000c1ae807900fa003c20e814702521674072801910ea23cc29c843c8033001c03c807d001e107409481570026000c40682230279003e0038001058a00fc009807d00f2020403e807921020f7c4944007802604d400180070026000464b884f10aa1ffc4598893108600fc24b800f0436006407a835300390066263847324e614dc10783b9029a0064006816a803b004c000803f192e22ec43c800f003a) (ReplayFast.packedGroup 3 0x1041000600b400040038036031c0048003000a1c2418c80070cee000400b8353006e084c02c84c7109e1d243b888550f8e14e493983b90016083c0068125036e02e40e684c10681002e0018005063200dc3848007002e00041a9884f0ffe1d24109869505420c84179800b04ee04448a683408017001c33b8017000200141a980590006084c0048319006e1c24427885524e60ee426387710a721d243e3804d01720412004c093000b019c001804700261c1c0018087006616740048021048a13140058cbd00061c1c043801b000200140fe8021048a131403681ab0066167440e885f11f6005c0bb80ed017a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37236 : (runProg 6 (evenMask 217) (s37236,get4 s37236 0) p37236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h61 h64 h69 h76 h84 h94 h96 h100 h116 h119 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37236 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5054,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1797 100),(R Z6486 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u57 Z2512 57)⟩,⟨⟨Z293,Z3778,Z293,Z293⟩,⟨(R Z1070 u69 69),Z5369,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1996 7),Z6977,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R Z461 u12 12),Z4243,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1253 57),Z5477,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2188,Z2965⟩,⟨⟨(R Z647 u69 69),Z4650,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1579 u63 63),Z5776,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2345 u125 125),Z3323⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),Z5217,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1885,(R Z6694 u116 116),Z1885,Z1885⟩,Z2560⟩,⟨⟨(R u7 Z317 7),Z3821,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z5388,Z1108,Z1108⟩,⟨(R Z2055 u36 36),Z7219,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 Z2816 126)⟩,⟨⟨Z486,Z4291,Z486,Z486⟩,⟨(R Z1313 u30 30),Z5497,(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2228,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z699 u94 94),Z4699,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1668 1),Z5805,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2403,Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z5292,Z943,Z943⟩,⟨(R Z1922 u69 69),(R (R (R Z6883 u68 68) u116 116) u119 119),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z2612 u116 116)⟩,⟨⟨(R u7 Z340 7),Z3860,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5408,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,(R Z7630 u116 116),Z2080,Z2080⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z545,Z4351,Z545,Z545⟩,⟨Z1384,Z5570,Z1384,Z1384⟩,Z2254,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u71 Z736 71),Z4947,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,Z5840,Z1729,Z1729⟩,(R u127 Z2441 127),Z3454⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3719,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1023,Z5324,Z1023,Z1023⟩,⟨Z1968,(R Z6900 u119 119),Z1968,Z1968⟩,(R (R Z2662 u116 116) u119 119)⟩,⟨⟨(R u65 Z415 65),Z3955,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z5458,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2128 121),(R u57 Z2941 57)⟩,⟨⟨Z615,Z4579,Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),Z5740,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u100 (R u76 Z2288 76) 100),(R u127 (R (R Z3258 u119 119) u125 125) 127)⟩,⟨⟨(R u76 Z785 76),Z5015,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1753 100),(R Z5998 u68 68),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2485,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5199,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1845 100),(R Z6526 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z2524 57)⟩,⟨⟨(R Z297 u69 69),Z3784,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1075 u69 69),Z5374,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2012 71),Z6986,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2767 u119 119) u125 125)⟩,⟨⟨Z472,Z4258,Z472,Z472⟩,⟨(R u121 Z1270 121),Z5483,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2196,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z652,Z4659,Z652,Z652⟩,⟨(R u127 Z1594 127),Z5781,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u126 Z2380 126),Z3335⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z5233,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,(R Z6713 u68 68),Z1899,Z1899⟩,(R Z2581 u54 54)⟩,⟨⟨(R u71 Z322 71),Z3825,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,Z5393,Z1121,Z1121⟩,⟨(R u100 Z2061 100),(R Z7226 u119 119),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2831⟩,⟨⟨(R Z515 u12 12),Z4303,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1339 u94 94),Z5503,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2234,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z704 u94 94),Z4711,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1694 65),Z5814,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2414,Z3422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),Z5305,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,Z6887,Z1928,Z1928⟩,Z2619⟩,⟨⟨(R u71 Z362 71),Z3864,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z5413,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z7673,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2924⟩,⟨⟨(R u76 Z585 76),Z4363,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1389 u92 92),Z5579,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u76 Z2272 76),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z745 71),Z4956,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u36 36),Z5845,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2449,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z5333,Z1044,Z1044⟩,⟨Z1974,Z6924,Z1974,Z1974⟩,Z2667⟩,⟨⟨(R u65 Z424 65),Z4099,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),Z5464,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2145,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z625,Z4594,Z625,Z625⟩,⟨Z1485,Z5748,Z1485,Z1485⟩,(R (R Z2318 u46 46) u61 61),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R u76 Z797 76),Z5023,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1757,Z6030,Z1757,Z1757⟩,Z2493,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z871,Z5204,Z871,Z871⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6626 u119 119),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 Z305 7),Z3799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5378,Z1082,Z1082⟩,⟨(R Z2024 u119 119),(R Z7014 u116 116),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u76 Z478 76),Z4278,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1277 121),Z5488,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2211,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4679,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1600 u96 96),Z5794,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u126 Z2388 126),Z3355⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,Z5266,Z908,Z908⟩,⟨Z1905,(R Z6767 u68 68),Z1905,Z1905⟩,Z2592⟩,⟨⟨(R u71 Z330 71),Z3832,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),Z5398,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2069 100),Z7475,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u76 Z522 76),Z4329,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1346 28),Z5546,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2238,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z714 7),Z4934,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z5825,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2428,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5316,Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),Z6892,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2632⟩,⟨⟨(R u71 Z369 71),Z3874,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z5424,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R Z7821 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2928 u119 119)⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z4535,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨Z1393,Z5710,Z1393,Z1393⟩,(R u100 (R u76 Z2277 76) 100),(R u126 Z3204 126)⟩,⟨⟨(R u71 Z751 71),Z4962,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1741 100),Z5854,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2463,Z3498⟩⟩,⟨⟨⟨Z269,Z3756,Z269,Z269⟩,⟨Z1053,Z5337,Z1053,Z1053⟩,⟨(R u7 Z1981 7),Z6934,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u65 Z431 65),Z4210,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u96 96),Z5468,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2161 u46 46),(R u121 Z2953 121)⟩,⟨⟨Z631,Z4614,Z631,Z631⟩,⟨(R (R Z1496 u94 94) u125 125),Z5758,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2323,(R u126 Z3301 126)⟩,⟨⟨Z811,Z5042,Z811,Z811⟩,⟨(R Z1788 u36 36),(R Z6162 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2501,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z5212,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),Z6678,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z310 7),Z3806,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5384,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2046,(R Z7032 u116 116),Z2046,Z2046⟩,(R u126 Z2809 126)⟩,⟨⟨(R u76 Z482 76),Z4285,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1288,Z5492,Z1288,Z1288⟩,Z2220,(R u57 Z3022 57)⟩,⟨⟨Z679,Z4686,Z679,Z679⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5800,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u126 Z2394 126),Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z5275,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1914,(R Z6823 u68 68),Z1914,Z1914⟩,(R Z2607 u116 116)⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,⟨(R u7 Z1135 7),Z5403,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2073 100),Z7518,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2885⟩,⟨⟨(R u76 Z529 76),Z4342,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1358,Z5557,Z1358,Z1358⟩,Z2242,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z722 7),Z4942,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5833,Z1712,Z1712⟩,(R u127 Z2435 127),Z3445⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3713,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5320,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1954,Z6896,Z1954,Z1954⟩,Z2655⟩,⟨⟨(R u1 Z389 1),Z3878,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1184 32),Z5429,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u121 Z2121 121),(R u57 Z2935 57)⟩,⟨⟨Z603,Z4562,Z603,Z603⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5730,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u100 (R u76 Z2283 76) 100),(R u127 Z3243 127)⟩,⟨⟨Z773,Z4976,Z773,Z773⟩,⟨(R u100 Z1749 100),Z5863,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2478 u46 46) u64 64),Z3505⟩⟩,⟨⟨⟨Z289,Z3762,Z289,Z289⟩,⟨Z1060,Z5365,Z1060,Z1060⟩,⟨(R u7 Z1990 7),Z6955,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2735⟩,⟨⟨Z450,Z4227,Z450,Z450⟩,⟨(R u57 Z1245 57),Z5473,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2183,(R u121 Z2961 121)⟩,⟨⟨Z638,Z4631,Z638,Z638⟩,⟨Z1553,Z5769,Z1553,Z1553⟩,Z2336,Z3318⟩,⟨⟨(R u1 Z823 1),Z5048,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1792 100),Z6338,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2505,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5193,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1799 100),Z6502,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u57 Z2518 57)⟩,⟨⟨(R Z294 u69 69),Z3780,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1072 u69 69),Z5370,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1997 7),Z6978,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2755⟩,⟨⟨(R u76 Z467 76),Z4246,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1256,Z5478,Z1256,Z1256⟩,Z2189,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z649 u69 69),Z4651,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1590,Z5777,Z1590,Z1590⟩,(R Z2346 u125 125),Z3325⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5218,Z897,Z897⟩,⟨Z1893,(R Z6698 u119 119),Z1893,Z1893⟩,Z2563⟩,⟨⟨(R u71 Z319 71),Z3822,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1109,Z5390,Z1109,Z1109⟩,⟨(R u100 Z2057 100),Z7220,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 Z2818 126)⟩,⟨⟨Z491,Z4295,Z491,Z491⟩,⟨Z1322,Z5499,Z1322,Z1322⟩,Z2230,(R u121 Z3046 121)⟩,⟨⟨(R Z701 u94 94),Z4701,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1672 1),Z5808,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2405,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z945 84),Z5296,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1923 u69 69),Z6884,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2613⟩,⟨⟨(R u7 Z341 7),Z3861,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z5409,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z7639,Z2083,Z2083⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u76 Z573 76),Z4354,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1385,Z5572,Z1385,Z1385⟩,Z2269,(R Z3120 u92 92)⟩,⟨⟨(R u71 Z739 71),Z4948,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1730,Z5841,Z1730,Z1730⟩,(R u127 Z2443 127),Z3455⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1028,Z5325,Z1028,Z1028⟩,⟨Z1971,Z6905,Z1971,Z1971⟩,(R Z2663 u116 116)⟩,⟨⟨(R u65 Z418 65),Z4058,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),Z5459,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2131,(R u57 Z2945 57)⟩,⟨⟨Z618,Z4581,Z618,Z618⟩,⟨(R (R Z1470 u30 30) u61 61),Z5741,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2295,(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩,⟨⟨Z788,Z5016,Z788,Z788⟩,⟨(R u100 Z1754 100),(R Z6010 u68 68),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2487,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5201,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1846 100),(R Z6530 u119 119),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z2525 57)⟩,⟨⟨(R Z298 u69 69),Z3786,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1076,Z5375,Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6988,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2769 u119 119) u125 125)⟩,⟨⟨Z473,Z4271,Z473,Z473⟩,⟨(R u121 Z1271 121),Z5484,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2198,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z653,Z4666,Z653,Z653⟩,⟨(R u127 Z1595 127),Z5784,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u126 Z2382 126),Z3337⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3645,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z904 84),Z5262,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1900,(R Z6719 u68 68),Z1900,Z1900⟩,(R Z2582 u54 54)⟩,⟨⟨(R u71 Z327 71),Z3827,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),Z5394,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2062 100),Z7336,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2832⟩,⟨⟨(R Z517 u12 12),Z4305,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5504,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2235,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z705,Z4713,Z705,Z705⟩,⟨(R u65 Z1695 65),Z5818,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2425 u63 63),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z5308,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,Z6888,Z1937,Z1937⟩,Z2620⟩,⟨⟨(R u71 Z363 71),Z3866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5415,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z7675,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z2925 u116 116) u119 119)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z4403,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨(R Z1390 u92 92),Z5582,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u100 Z2273 100),(R u126 Z3200 126)⟩,⟨⟨(R u71 Z746 71),Z4957,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u36 36),Z5848,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2454,Z3488⟩⟩,⟨⟨⟨Z247,Z3738,Z247,Z247⟩,⟨Z1046,Z5334,Z1046,Z1046⟩,⟨Z1975,Z6925,Z1975,Z1975⟩,Z2668⟩,⟨⟨(R u65 Z427 65),Z4103,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),Z5465,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2151,(R u121 Z2949 121)⟩,⟨⟨Z626,Z4603,Z626,Z626⟩,⟨Z1487,Z5750,Z1487,Z1487⟩,(R (R Z2319 u46 46) u61 61),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z799,Z5024,Z799,Z799⟩,⟨Z1763,Z6041,Z1763,Z1763⟩,Z2495,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z5205,Z873,Z873⟩,⟨(R u100 (R Z1866 u68 68) 100),Z6641,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 Z306 7),Z3801,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5379,Z1088,Z1088⟩,⟨Z2030,Z7016,Z2030,Z2030⟩,(R u126 Z2803 126)⟩,⟨⟨(R u76 Z479 76),Z4279,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),Z5489,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2212,Z3018⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4681,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5796,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u126 Z2390 126),Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,Z5268,Z909,Z909⟩,⟨Z1908,(R Z6811 u68 68),Z1908,Z1908⟩,Z2593⟩,⟨⟨(R u71 Z331 71),Z3833,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),Z5399,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2070,Z7476,Z2070,Z2070⟩,(R Z2851 u63 63)⟩,⟨⟨(R u76 Z523 76),Z4330,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1347 28),Z5548,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2239,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z716 7),Z4935,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5826,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2429,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3708,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),Z5317,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6893,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2635⟩,⟨⟨(R u71 Z370 71),Z3875,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z5425,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z7822 u119 119),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z2929 u116 116) u119 119)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z4539,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5715,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u100 Z2279 100),(R u126 Z3205 126)⟩,⟨⟨Z758,Z4963,Z758,Z758⟩,⟨Z1743,Z5855,Z1743,Z1743⟩,Z2472,Z3500⟩⟩,⟨⟨⟨Z270,Z3758,Z270,Z270⟩,⟨Z1054,Z5338,Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z6941,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨Z436,Z4211,Z436,Z436⟩,⟨Z1235,Z5469,Z1235,Z1235⟩,(R Z2162 u46 46),(R u121 Z2955 121)⟩,⟨⟨Z632,Z4615,Z632,Z632⟩,⟨(R (R Z1497 u94 94) u125 125),Z5759,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2330,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z814 1),Z5043,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u36 36),Z6305,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2502,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z888 u20 20),Z5213,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),(R Z6682 u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u7 Z314 7),Z3808,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5385,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2050,Z7040,Z2050,Z2050⟩,(R u126 Z2812 126)⟩,⟨⟨Z483,Z4286,Z483,Z483⟩,⟨(R u28 Z1290 28),Z5494,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2222,(R u57 Z3032 57)⟩,⟨⟨Z680,Z4687,Z680,Z680⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5802,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2396,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z5278,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u69 69),(R (R Z6867 u68 68) u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2608 u116 116)⟩,⟨⟨(R u7 Z335 7),Z3841,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5404,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2074 100),Z7612,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2888⟩,⟨⟨Z531,Z4346,Z531,Z531⟩,⟨Z1378,Z5564,Z1378,Z1378⟩,Z2243,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z723 7),Z4943,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1717,Z5835,Z1717,Z1717⟩,(R u127 Z2437 127),Z3446⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3715,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5321,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨Z1957,Z6897,Z1957,Z1957⟩,Z2659⟩,⟨⟨(R u1 Z395 1),Z3879,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1191 32),Z5454,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u121 Z2123 121),(R u57 Z2936 57)⟩,⟨⟨Z605,Z4563,Z605,Z605⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z5733,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,(R u100 Z2285 100),(R u127 Z3244 127)⟩,⟨⟨(R u32 Z774 32),Z5010,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1750 100),Z5864,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R Z2480 u46 46) u64 64),Z3506⟩⟩,⟨⟨⟨Z290,Z3763,Z290,Z290⟩,⟨Z1062,Z5366,Z1062,Z1062⟩,⟨(R u7 Z1992 7),Z6965,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z458,Z4231,Z458,Z458⟩,⟨(R u57 Z1248 57),Z5474,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2185,(R u121 Z2962 121)⟩,⟨⟨Z641,Z4635,Z641,Z641⟩,⟨(R u32 Z1554 32),Z5771,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2339,Z3319⟩,⟨⟨(R u65 Z840 65),Z5049,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1793 100),(R Z6394 u116 116),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2506,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5197,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z6514,Z1805,Z1805⟩,(R u57 Z2521 57)⟩,⟨⟨(R Z295 u69 69),Z3782,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1073 u69 69),Z5371,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2007 71),Z6979,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2764⟩,⟨⟨(R u76 Z469 76),Z4254,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),Z5479,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2190,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z650 u69 69),Z4654,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1591,Z5779,Z1591,Z1591⟩,(R Z2347 u125 125),Z3326⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z5219,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1894,(R Z6705 u119 119),Z1894,Z1894⟩,Z2564⟩,⟨⟨(R u71 Z320 71),Z3823,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1112,Z5391,Z1112,Z1112⟩,⟨Z2058,Z7223,Z2058,Z2058⟩,Z2821⟩,⟨⟨Z493,Z4298,Z493,Z493⟩,⟨(R (R Z1336 u92 92) u94 94),Z5500,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2232,(R u121 Z3047 121)⟩,⟨⟨(R Z702 u94 94),Z4702,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1689 65),Z5809,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2408,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),Z5298,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z6885,Z1924,Z1924⟩,Z2614⟩,⟨⟨(R u7 Z343 7),Z3862,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z5410,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z7641 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u76 Z576 76),Z4361,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1386,Z5574,Z1386,Z1386⟩,(R u100 Z2270 100),(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u71 Z740 71),Z4950,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1731,Z5843,Z1731,Z1731⟩,(R u127 Z2444 127),Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1030,Z5330,Z1030,Z1030⟩,⟨Z1972,Z6911,Z1972,Z1972⟩,(R (R Z2664 u116 116) u119 119)⟩,⟨⟨(R u65 Z421 65),Z4062,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,Z5460,Z1212,Z1212⟩,Z2136,(R u57 Z2946 57)⟩,⟨⟨Z620,Z4582,Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),Z5744,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2310,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u76 Z791 76),Z5019,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1755,(R (R Z6022 u68 68) u116 116),Z1755,Z1755⟩,Z2488,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z5202,Z859,Z859⟩,⟨(R u100 Z1849 100),Z6614,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u7 Z302 7),Z3793,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,Z5376,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z7003,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2770 u125 125)⟩,⟨⟨Z476,Z4274,Z476,Z476⟩,⟨(R u121 Z1274 121),Z5485,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2207,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z654,Z4673,Z654,Z654⟩,⟨(R u127 Z1597 127),Z5786,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u126 Z2384 126),Z3351⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R u84 Z905 84),Z5263,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1902,(R Z6725 u68 68),Z1902,Z1902⟩,(R Z2585 u54 54)⟩,⟨⟨(R u71 Z328 71),Z3829,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),Z5395,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2067 100),Z7337,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z2846 u63 63)⟩,⟨⟨(R Z518 u12 12),Z4306,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,Z5506,Z1341,Z1341⟩,Z2236,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z707 7),Z4722,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5821,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2426 u63 63),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z5310,Z958,Z958⟩,⟨(R (R Z1945 u46 46) u54 54),Z6889,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2623⟩,⟨⟨(R u71 Z364 71),Z3868,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z5420,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z7676 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z2926 u116 116) u119 119)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4414,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1391 u92 92),Z5584,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u76 Z2275 76),(R u126 Z3201 126)⟩,⟨⟨(R u71 Z748 71),Z4960,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1739 100),Z5850,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2459,Z3491⟩⟩,⟨⟨⟨Z265,Z3739,Z265,Z265⟩,⟨Z1049,Z5335,Z1049,Z1049⟩,⟨Z1976,Z6926,Z1976,Z1976⟩,Z2671⟩,⟨⟨(R u65 Z428 65),Z4114,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,Z5466,Z1224,Z1224⟩,(R Z2157 u46 46),(R u121 Z2951 121)⟩,⟨⟨Z628,Z4607,Z628,Z628⟩,⟨Z1490,Z5755,Z1490,Z1490⟩,(R (R Z2320 u46 46) u61 61),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u76 Z802 76),Z5027,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1765,Z6057,Z1765,Z1765⟩,Z2498,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,Z5206,Z882,Z882⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z6646 u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,(R u121 Z2544 121)⟩,⟨⟨(R u7 Z308 7),Z3803,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5380,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2038,(R Z7025 u116 116),Z2038,Z2038⟩,(R u126 Z2806 126)⟩,⟨⟨(R u76 Z480 76),Z4282,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1280 121),Z5490,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2213,(R u57 Z3020 57)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4683,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5797,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u126 Z2391 126),Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,Z5270,Z915,Z915⟩,⟨Z1909,(R (R Z6816 u68 68) u116 116),Z1909,Z1909⟩,Z2596⟩,⟨⟨(R u71 Z332 71),Z3835,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,Z5400,Z1129,Z1129⟩,⟨Z2071,Z7506,Z2071,Z2071⟩,Z2878⟩,⟨⟨(R u76 Z525 76),Z4334,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1348 28),Z5549,(R u28 Z1348 28),(R u28 Z1348 28)⟩,Z2240,Z3071⟩,⟨⟨(R u7 Z719 7),Z4937,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5829,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u127 Z2430 127),Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3710,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5318,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨Z1951,Z6894,Z1951,Z1951⟩,Z2637⟩,⟨⟨(R Z386 u68 68),Z3876,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1177 u119 119),Z5427,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 Z2117 121),Z7837,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2930 u116 116)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z4543,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨(R u28 Z1398 28),Z5718,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u76 Z2281 76),(R u126 Z3207 126)⟩,⟨⟨(R u32 Z768 32),Z4964,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1744,Z5858,Z1744,Z1744⟩,(R (R Z2475 u46 46) u64 64),Z3501⟩⟩,⟨⟨⟨Z287,Z3759,Z287,Z287⟩,⟨Z1056,Z5363,Z1056,Z1056⟩,⟨(R u7 Z1986 7),(R Z6944 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨Z440,Z4215,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5470,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2171,(R u121 Z2956 121)⟩,⟨⟨Z635,Z4623,Z635,Z635⟩,⟨(R (R Z1498 u94 94) u125 125),Z5766,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2332,(R u126 Z3304 126)⟩,⟨⟨(R u1 Z817 1),Z5044,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u36 36),Z6330,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2503,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),Z5215,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R Z6686 u119 119),Z1871,Z1871⟩,(R u121 Z2551 121)⟩,⟨⟨(R u7 Z315 7),Z3809,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,Z5386,Z1103,Z1103⟩,⟨(R Z2052 u36 36),Z7112,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z2813 126)⟩,⟨⟨Z484,Z4287,Z484,Z484⟩,⟨(R u28 Z1291 28),Z5495,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2224,(R u57 Z3033 57)⟩,⟨⟨Z683,Z4694,Z683,Z683⟩,⟨(R u1 Z1663 1),Z5803,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2401,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z5283,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1920 u69 69),(R (R Z6868 u68 68) u119 119),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2610 u116 116)⟩,⟨⟨(R u7 Z338 7),Z3854,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5405,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2075 100),(R Z7621 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2897⟩,⟨⟨Z532,Z4349,Z532,Z532⟩,⟨Z1379,Z5566,Z1379,Z1379⟩,Z2245,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z725 7),Z4945,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,Z5838,Z1718,Z1718⟩,Z2438,Z3451⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3716,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z5322,(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨Z1963,Z6898,Z1963,Z1963⟩,(R (R Z2660 u116 116) u119 119)⟩,⟨⟨(R u1 Z396 1),Z3881,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u32 Z1197 32),Z5455,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u121 Z2125 121),(R u57 Z2939 57)⟩,⟨⟨Z606,Z4571,Z606,Z606⟩,⟨Z1447,Z5736,Z1447,Z1447⟩,(R u100 (R u76 Z2286 76) 100),(R u127 Z3247 127)⟩,⟨⟨(R u32 Z778 32),Z5012,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u100 Z1751 100),Z5866,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2482,Z3517⟩⟩,⟨⟨⟨Z291,Z3775,Z291,Z291⟩,⟨Z1064,Z5367,Z1064,Z1064⟩,⟨(R u7 Z1993 7),Z6975,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z459,Z4235,Z459,Z459⟩,⟨(R u57 Z1250 57),Z5475,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2186,(R u121 Z2963 121)⟩,⟨⟨Z644,Z4639,Z644,Z644⟩,⟨(R u32 Z1555 32),Z5772,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R Z2342 u125 125),Z3321⟩,⟨⟨(R u65 Z843 65),Z5051,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1794 100),Z6437,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2507,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5198,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,Z6518,Z1817,Z1817⟩,(R u57 Z2522 57)⟩,⟨⟨(R Z296 u69 69),Z3783,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1074 u69 69),Z5373,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2010 71),(R Z6980 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2766 u119 119) u125 125)⟩,⟨⟨(R u76 Z470 76),Z4255,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1268 121),Z5482,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2194,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z651 u69 69),Z4655,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u127 Z1592 127),Z5780,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u126 Z2377 126),Z3327⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z5220,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1897,(R (R Z6710 u116 116) u119 119),Z1897,Z1897⟩,Z2576⟩,⟨⟨(R u71 Z321 71),Z3824,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5392,Z1114,Z1114⟩,⟨Z2059,(R Z7225 u116 116),Z2059,Z2059⟩,Z2826⟩,⟨⟨(R Z514 u12 12),Z4299,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5501,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2233,(R u121 Z3048 121)⟩,⟨⟨(R Z703 u94 94),Z4703,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),Z5812,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2412,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),Z5301,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1925,Z6886,Z1925,Z1925⟩,Z2616⟩,⟨⟨(R u7 Z344 7),Z3863,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5412,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z7642 u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2920⟩,⟨⟨(R u76 Z579 76),Z4362,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1388 u92 92),Z5575,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2271,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u71 Z742 71),Z4955,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,Z5844,Z1732,Z1732⟩,(R u127 Z2446 127),Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,Z5331,Z1032,Z1032⟩,⟨Z1973,Z6919,Z1973,Z1973⟩,(R Z2665 u119 119)⟩,⟨⟨(R u65 Z422 65),Z4097,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1215 84),Z5462,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2138,(R u57 Z2947 57)⟩,⟨⟨Z621,Z4583,Z621,Z621⟩,⟨Z1484,Z5745,Z1484,Z1484⟩,(R (R Z2316 u46 46) u61 61),(R u127 (R (R Z3261 u119 119) u125 125) 127)⟩,⟨⟨(R u76 Z795 76),Z5022,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1756,Z6029,Z1756,Z1756⟩,Z2489,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z5203,Z864,Z864⟩,⟨(R u100 Z1855 100),(R Z6622 u116 116),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u121 Z2538 121)⟩,⟨⟨(R u7 Z304 7),Z3795,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5377,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z7010,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨(R u76 Z477 76),Z4275,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),Z5486,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2210,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z657,Z4675,Z657,Z657⟩,⟨(R u127 Z1598 127),Z5791,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u126 Z2386 126),Z3353⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z5265,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1903,(R Z6751 u68 68),Z1903,Z1903⟩,(R Z2586 u54 54)⟩,⟨⟨(R u71 Z329 71),Z3830,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),Z5397,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2068 100),Z7428,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2848⟩,⟨⟨Z519,Z4307,Z519,Z519⟩,⟨(R u28 Z1342 28),Z5540,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2237,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z710 7),Z4931,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2427 u63 63),Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3706,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z5313,Z961,Z961⟩,⟨(R (R Z1948 u46 46) u54 54),Z6890,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2629⟩,⟨⟨(R u71 Z368 71),Z3873,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z5421,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2105,(R Z7683 u116 116),Z2105,Z2105⟩,(R (R Z2927 u116 116) u119 119)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4531,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5708,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u100 Z2276 100),(R u126 Z3202 126)⟩,⟨⟨(R u71 Z749 71),Z4961,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1740 100),Z5853,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2461,Z3495⟩⟩,⟨⟨⟨Z267,Z3754,Z267,Z267⟩,⟨Z1051,Z5336,Z1051,Z1051⟩,⟨Z1977,(R Z6931 u119 119),Z1977,Z1977⟩,Z2677⟩,⟨⟨(R u65 Z430 65),Z4191,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),Z5467,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2159 u46 46),(R u121 Z2952 121)⟩,⟨⟨Z629,Z4613,Z629,Z629⟩,⟨(R (R Z1495 u94 94) u125 125),Z5756,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2321 u61 61),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z808 u96 96),Z5040,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1787 u36 36),(R Z6094 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2500,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z5211,Z883,Z883⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z6666 u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 Z309 7),Z3805,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5383,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2044,(R Z7026 u119 119),Z2044,Z2044⟩,(R u126 Z2807 126)⟩,⟨⟨(R u76 Z481 76),Z4283,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1282,Z5491,Z1282,Z1282⟩,Z2215,(R u57 Z3021 57)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4685,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),Z5799,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u126 Z2393 126),Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5272,Z917,Z917⟩,⟨Z1911,(R (R Z6817 u68 68) u119 119),Z1911,Z1911⟩,Z2605⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3837,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1132 7),Z5401,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,Z7508,Z2072,Z2072⟩,Z2884⟩,⟨⟨(R u76 Z526 76),Z4338,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1349 28),Z5553,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2241,(R u28 Z3080 28)⟩,⟨⟨(R u7 Z720 7),Z4941,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z5830,Z1706,Z1706⟩,(R u127 Z2433 127),Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3712,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5319,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1952,Z6895,Z1952,Z1952⟩,Z2639⟩,⟨⟨Z387,Z3877,Z387,Z387⟩,⟨Z1182,Z5428,Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R (R Z7842 u116 116) u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2933 57)⟩,⟨⟨Z599,Z4554,Z599,Z599⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5723,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u100 Z2282 100),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u32 Z772 32),Z4973,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1746,Z5860,Z1746,Z1746⟩,(R (R Z2477 u46 46) u64 64),Z3503⟩⟩,⟨⟨⟨Z288,Z3760,Z288,Z288⟩,⟨Z1058,Z5364,Z1058,Z1058⟩,⟨(R u7 Z1987 7),Z6953,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2719⟩,⟨⟨Z447,Z4223,Z447,Z447⟩,⟨(R u57 Z1242 57),Z5471,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2180,(R u121 Z2957 121)⟩,⟨⟨Z637,Z4627,Z637,Z637⟩,⟨(R Z1499 u125 125),Z5768,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2334,Z3317⟩,⟨⟨(R u1 Z819 1),Z5045,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1791,Z6334,Z1791,Z1791⟩,Z2504,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),Z5216,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,Z6690,Z1879,Z1879⟩,Z2556⟩,⟨⟨(R u7 Z316 7),Z3818,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z5387,Z1105,Z1105⟩,⟨(R Z2053 u36 36),Z7189,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z2815 126)⟩,⟨⟨Z485,Z4289,Z485,Z485⟩,⟨(R u28 Z1302 28),Z5496,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2226,(R u57 Z3034 57)⟩,⟨⟨Z689,Z4695,Z689,Z689⟩,⟨(R u1 Z1666 1),Z5804,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2402,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),Z5290,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1921 u69 69),(R (R Z6879 u68 68) u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2611⟩,⟨⟨(R u7 Z339 7),Z3859,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5406,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2076,(R Z7622 u119 119),Z2076,Z2076⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z535,Z4350,Z535,Z535⟩,⟨Z1381,Z5567,Z1381,Z1381⟩,Z2248,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z733 71),Z4946,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,Z5839,Z1720,Z1720⟩,(R u127 Z2439 127),Z3452⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3718,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5323,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨Z1966,(R Z6899 u116 116),Z1966,Z1966⟩,(R (R Z2661 u116 116) u119 119)⟩,⟨⟨(R u1 Z398 1),Z3911,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,Z5457,Z1198,Z1198⟩,(R u121 Z2126 121),(R u57 Z2940 57)⟩,⟨⟨Z609,Z4575,Z609,Z609⟩,⟨Z1461,Z5738,Z1461,Z1461⟩,(R u76 Z2287 76),(R u127 Z3256 127)⟩,⟨⟨(R Z780 u12 12),Z5014,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1752 100),Z5869,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2484,Z3519⟩⟩,⟨⟨⟨Z292,Z3776,Z292,Z292⟩,⟨Z1067,Z5368,Z1067,Z1067⟩,⟨(R u7 Z1995 7),Z6976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z460,Z4239,Z460,Z460⟩,⟨(R u57 Z1251 57),Z5476,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2187,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z646 u69 69),Z4642,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 Z1556 32),Z5774,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R Z2344 u125 125),Z3322⟩,⟨⟨(R u65 Z845 65),Z5052,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1796 100),(R Z6442 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u57 Z2509 57),Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37236 ok37236)
