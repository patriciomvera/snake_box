import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s29112 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7822230220953321111580) (lf 855777394668585002) (lf 286739)) (node (lf 3288653861) (lf 1026940568519524406) (lf 3288653861) (lf 3288653861)) (node (lf 182524098199564) (lf 1103483073842315286) (lf 182524098199564) (lf 182524098199564)) (node (lf 3277089) (lf 6124994649384040972300) (lf 3277089) (lf 3277089))) (node (node (lf 24740957921293) (lf 1026906485403975708) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468971) (lf 1026926274868248640) (lf 7449468971) (lf 7449468971)) (node (lf 16711885013) (lf 1130511270018580522) (lf 16711885013) (lf 16711885013)) (node (lf 3473755) (lf 6272586620770541846548) (lf 3473755) (lf 3473755))) (node (node (lf 5838921751) (lf 9150548925446248644652) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 1117009263874179148) (lf 8120639543) (lf 8120639543)) (node (lf 1108016365720617126) (lf 666607513789169672) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1116987274648551468) (lf 6125057705276382412822) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 1302559) (lf 963869283418030132) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 1103463281693196296) (lf 13356277955) (lf 13356277955)) (node (lf 16712130775) (lf 7305658325498614562824) (lf 16712130775) (lf 16712130775)) (node (lf 125353386082376) (lf 108858631045152) (lf 125353386082376) (lf 125353386082376)))) (node (node (node (lf 1335443) (lf 85769020948508) (lf 7305793463174249873470) (lf 1335443)) (node (lf 7046897713) (lf 7896071256936496496698) (lf 7046897713) (lf 7046897713)) (node (lf 14295916691) (lf 1130504671874973722) (lf 14295916691) (lf 14295916691)) (node (lf 3375413) (lf 882782497342226444) (lf 3375413) (lf 3375413))) (node (node (lf 81605370723245044590002182) (lf 9150395803058917769260) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719405) (lf 981890280339488832) (lf 3288719405) (lf 3288719405)) (node (lf 12913288357382577569822) (lf 1103486374658949176) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3441003) (lf 891794094777696276) (lf 3441003) (lf 3441003))) (node (node (lf 2214764553) (lf 954862082686631988) (lf 2214764553) (lf 2214764553)) (node (lf 16644571321) (lf 8456585292) (lf 16644571321) (lf 16644571321)) (node (lf 1941677) (lf 6272568599774962565128) (lf 1941677) (lf 1941677)) (node (lf 102258474139655) (lf 7305739397988488773654) (lf 102258474139655) (lf 102258474139655))) (node (node (lf 14966841503) (lf 864793387331960886) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1130512367248523272) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523735103) (lf 7969786148149640167432) (lf 8523735103) (lf 8523735103)) (node (lf 963886877818667092) (lf 765702103586127908) (lf 963886877818667092) (lf 963886877818667092)))) (node (node (node (lf 11074117765) (lf 85767007830044) (lf 999907975907491910) (lf 11074117765)) (node (lf 102816082649251) (lf 102261695545402) (lf 102816082649251) (lf 102816082649251)) (node (lf 1098997070630109332) (lf 138002265882656) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277119) (lf 7453250294686092181516) (lf 3277119) (lf 3277119))) (node (node (lf 10134659219) (lf 837764097147093036) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 136347495530568) (lf 12550824099) (lf 12550824099)) (node (lf 15504007331) (lf 1130525565414785092) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 8191147083631627206676) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 8043645206227906461748) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 1035944470984310868) (lf 35738356244535) (lf 35738356244535)) (node (lf 811059) (lf 7305604282303086018568) (lf 811059) (lf 811059)) (node (lf 864793392365174842) (lf 792718200034033690) (lf 864793392365174842) (lf 864793392365174842))) (node (node (lf 12013854883) (lf 1035933474257109046) (lf 12013854883) (lf 12013854883)) (node (lf 117661100425350) (lf 1130496974353940492) (lf 117661100425350) (lf 117661100425350)) (node (lf 3514795) (lf 7453367386077380771848) (lf 3514795) (lf 3514795)) (node (lf 1117012563415990362) (lf 972867686445547556) (lf 1117012563415990362) (lf 1117012563415990362)))) (node (node (node (lf 598025) (lf 8412670146501176623132) (lf 598025) (lf 598025)) (node (lf 95119232770189) (lf 1035930177333149754) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571222) (lf 1130525563267301412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3375437) (lf 909804097522712588) (lf 3375437) (lf 3375437))) (node (node (lf 99516339626131) (lf 954857684640301100) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638441930775) (lf 1117012562409111624) (lf 34638441930775) (lf 34638441930775)) (node (lf 1892455) (lf 138004682096744) (lf 1892455) (lf 1892455)) (node (lf 85771235688476) (lf 972858890352525332) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 8043618172539877081226) (lf 963869282075770932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 1026940570264436826) (lf 1581121) (lf 1581121)) (node (lf 1859763) (lf 6272631650169745866760) (lf 1859763) (lf 1859763)) (node (lf 1026926277485690944) (lf 8191210137324945391642) (lf 1026926277485690944) (lf 1026926277485690944))) (node (node (lf 125906229436549) (lf 125351037075510) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1130500273425743892) (lf 1663051) (lf 1663051)) (node (lf 3293463) (lf 1071931485487693832) (lf 3293463) (lf 3293463)) (node (lf 136348771008632) (lf 7453340380972290916390) (lf 136348771008632) (lf 136348771008632))))) (node (node (node (node (lf 1106053) (lf 810733701947621404) (lf 828759095439196208) (lf 1106053)) (node (lf 3825606695) (lf 119855223881782) (lf 3825606695) (lf 3825606695)) (node (lf 6375989323) (lf 1130512368188047382) (lf 6375989323) (lf 6375989323)) (node (lf 3408169) (lf 7969669056758351577100) (lf 3408169) (lf 3408169))) (node (node (lf 80999653353768227677749252) (lf 1116978477548781596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 8043735284817523802176) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275530) (lf 1130525563669954602) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 7305604288900155785236) (lf 3318163) (lf 3318163))) (node (node (lf 117657878806662) (lf 9150566939844758159404) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524816023605) (lf 1035945568885194828) (lf 66524816023605) (lf 66524816023605)) (node (lf 8121032807) (lf 6789068426640514777096) (lf 8121032807) (lf 8121032807)) (node (lf 98965375074356) (lf 7969732112650693017622) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 6375612447) (lf 8486484157588052852788) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1130488177992351752) (lf 13624729795) (lf 13624729795)) (node (lf 8121032793) (lf 8781397851398063046664) (lf 8121032793) (lf 8121032793)) (node (lf 9329000520) (lf 6494001601647080685604) (lf 9329000520) (lf 9329000520)))) (node (node (node (lf 1089541) (lf 837755297430192156) (lf 909831585313407038) (lf 1089541)) (node (lf 10920940896786177097736) (lf 864793390150582330) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14698569923) (lf 1130514567479771162) (lf 14698569923) (lf 14698569923)) (node (lf 3506485) (lf 6789140486433576091660) (lf 3506485) (lf 3506485))) (node (node (lf 1433735) (lf 94562832269356) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1026926276613275712) (lf 11879702701) (lf 11879702701)) (node (lf 14967038111) (lf 1130525564609478712) (lf 14967038111) (lf 14967038111)) (node (lf 3285391) (lf 6125057704176870785044) (lf 3285391) (lf 3285391))) (node (node (lf 5972860937) (lf 1035926877187260468) (lf 5972860937) (lf 5972860937)) (node (lf 1414164371814629418) (lf 963886875604074580) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69826438324303) (lf 7231799291609604079624) (lf 69826438324303) (lf 69826438324303)) (node (lf 9328721974) (lf 7305766419586253045782) (lf 9328721974) (lf 9328721974))) (node (node (lf 10625612834976808796176) (lf 981886979388424246) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125357547602052) (lf 1130525561388253192) (lf 125357547602052) (lf 125357547602052)) (node (lf 1040505) (lf 7305739390291907379208) (lf 1040505) (lf 1040505)) (node (lf 981902375571374166) (lf 7969786163542802956324) (lf 981902375571374166) (lf 981902375571374166)))) (node (node (node (lf 13221798021) (lf 1026906483658915868) (lf 13221798021) (lf 13221798021)) (node (lf 837764100167843978) (lf 954865384040333370) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1761367) (lf 138004682096672) (lf 1761367) (lf 1761367)) (node (lf 3211591) (lf 7969786150348663422988) (lf 3211591) (lf 3211591))) (node (node (lf 10403111059) (lf 8043645201829859950636) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112869908) (lf 1026937269984591944) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1603338648727339076) (lf 1130525565549002822) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3416479) (lf 7231979442191768993812) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 9150449850652492824628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705583) (lf 8412697199984778100822) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056437) (lf 738665108095631368) (lf 2056437) (lf 2056437)) (node (lf 981886982408585274) (lf 909811792090497050) (lf 981886982408585274) (lf 981886982408585274))) (node (node (lf 1351717) (lf 5100863542) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1103492968776024076) (lf 48933166964805) (lf 48933166964805)) (node (lf 3244301) (lf 8781532959386884407304) (lf 3244301) (lf 3244301)) (node (lf 1035953267949748324) (lf 7010528451209908797478) (lf 1035953267949748324) (lf 1035953267949748324)))) (node (node (node (lf 1122438) (lf 954848891365916700) (lf 1122438) (lf 1122438)) (node (lf 792728653582860428) (lf 105558217130048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603593) (lf 1130500274633703462) (lf 48934106603593) (lf 48934106603593)) (node (lf 3539277) (lf 6272568606372032331796) (lf 3539277) (lf 3539277))) (node (node (lf 117108525670533) (lf 1116987273641558060) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 1117018059967332424) (lf 65424633159703) (lf 65424633159703)) (node (lf 61029808136231) (lf 630578716770140168) (lf 61029808136231) (lf 61029808136231)) (node (lf 981870490002604060) (lf 7010456384819777716246) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 15944730714125) (lf 1116991671688069172) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543137) (lf 1117012562409242714) (lf 4362543137) (lf 4362543137)) (node (lf 2007269) (lf 7231862342004387381256) (lf 2007269) (lf 2007269)) (node (lf 105562445267008) (lf 90166933094432) (lf 105562445267008) (lf 105562445267008))) (node (node (lf 1026919682161262724) (lf 963886874261880886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 1103489670777962516) (lf 58829979623499) (lf 58829979623499)) (node (lf 3162395) (lf 6124985642184786214924) (lf 3162395) (lf 3162395)) (node (lf 774704902646890524) (lf 7453376409769309945894) (lf 774704902646890524) (lf 774704902646890524))))) (node (node (node (node (lf 1597573) (lf 864776894657511452) (lf 7969885249331675054128) (lf 1597573)) (node (lf 7046897703) (lf 1117019159478976566) (lf 7046897703) (lf 7046897703)) (node (lf 7449862223) (lf 137998776467478) (lf 7449862223) (lf 7449862223)) (node (lf 3195179) (lf 7010456379322219577356) (lf 3195179) (lf 3195179))) (node (node (lf 95118293049477) (lf 7084360466799689891884) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 954868682575216704) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066907) (lf 1130507971886301232) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424613) (lf 693635713455046676) (lf 3424613) (lf 3424613))) (node (node (lf 3825393685) (lf 9150611975841031946284) (lf 3825393685) (lf 3825393685)) (node (lf 532537) (lf 119855223881804) (lf 532537) (lf 532537)) (node (lf 7047258185) (lf 7453151213295266594824) (lf 7047258185) (lf 7047258185)) (node (lf 98965375254580) (lf 6789149499130388987926) (lf 98965375254580) (lf 98965375254580))) (node (node (lf 4228112407) (lf 1026919678201331764) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1130494775062216712) (lf 15235375299) (lf 15235375299)) (node (lf 136905708437688) (lf 7305676339897124077576) (lf 136905708437688) (lf 136905708437688)) (node (lf 116557292929100) (lf 7453232293481722200100) (lf 116557292929100) (lf 116557292929100)))) (node (node (node (lf 4630585349) (lf 837755301054070812) (lf 891820485338775620) (lf 4630585349)) (node (lf 32438747504683) (lf 954865381221662778) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531272257522515988) (lf 137999715434528) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3424567) (lf 738667311682322444) (lf 3424567) (lf 3424567))) (node (node (lf 2214731789) (lf 1026915279751790636) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 105561572851776) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 1130511271360757822) (lf 1859683) (lf 1859683)) (node (lf 3359091) (lf 7969732111551181389844) (lf 3359091) (lf 3359091))) (node (node (lf 5973155849) (lf 837768491569725492) (lf 5973155849) (lf 5973155849)) (node (lf 105015911211163) (lf 981901274113589332) (lf 105015911211163) (lf 105015911211163)) (node (lf 16040902830) (lf 8191029983444245594120) (lf 16040902830) (lf 16040902830)) (node (lf 117657073008694) (lf 7305793441184017317910) (lf 117657073008694) (lf 117657073008694))) (node (node (lf 2886000675) (lf 1116994970222805046) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1103463281961631756) (lf 1630279) (lf 1630279)) (node (lf 3195139) (lf 7231979435594699227144) (lf 3195139) (lf 3195139)) (node (lf 1117010364392734806) (lf 828752498369429540) (lf 1117010364392734806) (lf 1117010364392734806)))) (node (node (node (lf 319495) (lf 85770363273244) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 8486484160886587736122) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748167) (lf 1130500274499485732) (lf 119311441748167) (lf 119311441748167)) (node (lf 3342663) (lf 7231979437793722482700) (lf 3342663) (lf 3342663))) (node (node (lf 14161240211) (lf 94563100852268) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740197) (lf 116556688949320) (lf 101716973740197) (lf 101716973740197)) (node (lf 1603338648727093284) (lf 1130522267282505802) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 9060286475) (lf 8191237155624174780436) (lf 9060286475) (lf 9060286475))) (node (node (lf 102815008792731) (lf 963869282075738164) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 8486529212276024311894) (lf 106115691405487) (lf 106115691405487)) (node (lf 2056439) (lf 855758700152094728) (lf 2056439) (lf 2056439)) (node (lf 102263910383674) (lf 6272640667264605274138) (lf 102263910383674) (lf 102263910383674))) (node (node (lf 6778429477) (lf 125351037042742) (lf 6778429477) (lf 6778429477)) (node (lf 48933166964745) (lf 1130534357749841932) (lf 48933166964745) (lf 48933166964745)) (node (lf 3211535) (lf 891787499989942280) (lf 3211535) (lf 3211535)) (node (lf 126453166194790) (lf 7305703377987562766374) (lf 126453166194790) (lf 126453166194790)))) (node (node (node (lf 352267) (lf 9150548916650155622428) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 1026926274868215872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120901719) (lf 1130514568285077542) (lf 8120901719) (lf 8120901719)) (node (lf 3473749) (lf 7231799298206673846292) (lf 3473749) (lf 3473749))) (node (node (lf 954848892909928580) (lf 8412670155297269645356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1515577) (lf 136347495776328) (lf 1515577) (lf 1515577)) (node (lf 127008828350631) (lf 6493884492663606050824) (lf 127008828350631) (lf 127008828350631)) (node (lf 85771235967004) (lf 747680004065984534) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 1279038238836817932) (lf 8412670159695316156468) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953567416) (lf 1035953267077333092) (lf 12953567416) (lf 12953567416)) (node (lf 8523817079) (lf 8191093033839028895752) (lf 8523817079) (lf 8523817079)) (node (lf 105562176995392) (lf 855785088431357984) (lf 105562176995392) (lf 105562176995392))) (node (node (lf 3691372583) (lf 1117009263874179126) (lf 3691372583) (lf 3691372583)) (node (lf 99740291179273090748661770) (lf 1130534358286712852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3375389) (lf 7231790286609372577804) (lf 3375389) (lf 3375389)) (node (lf 8043555121041219354652) (lf 999890383721447462) (lf 8043555121041219354652) (lf 8043555121041219354652))))) (node (node (node (node (lf 1597575) (lf 963856087936057372) (lf 7305766438277950718008) (lf 1597575)) (node (lf 3825508361) (lf 136347898544182) (lf 3825508361) (lf 3825508361)) (node (lf 6107619411) (lf 1130493676758532122) (lf 6107619411) (lf 6107619411)) (node (lf 3440941) (lf 738667307118886924) (lf 3440941) (lf 3440941))) (node (node (lf 94568470126730) (lf 7896017206044386557996) (lf 94568470126730) (lf 94568470126730)) (node (lf 16040452263) (lf 963875881829974080) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331803290) (lf 1130522265537675312) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3359079) (lf 792714901499150356) (lf 3359079) (lf 3359079))) (node (node (lf 5972959255) (lf 94566456573996) (lf 5972959255) (lf 5972959255)) (node (lf 12886417588) (lf 125352782102604) (lf 12886417588) (lf 12886417588)) (node (lf 1630363545429098570) (lf 5682272789415183171592) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 98965375500340) (lf 7969759134248457289750) (lf 98965375500340) (lf 98965375500340))) (node (node (lf 12819095707) (lf 9150620987438333214772) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 1130504670667014152) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056379) (lf 765686710423339016) (lf 2056379) (lf 2056379)) (node (lf 125353654517836) (lf 6494019616045590200356) (lf 125353654517836) (lf 125353654517836)))) (node (node (node (lf 10000343173) (lf 8412580074508629049372) (lf 1071964470836527172) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 1035930175722291258) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530437) (lf 134702522892320) (lf 119311307530437) (lf 119311307530437)) (node (lf 3440955) (lf 7010510422517748121612) (lf 3440955) (lf 3440955))) (node (node (lf 3288604689) (lf 7084387488397454164012) (lf 3288604689) (lf 3288604689)) (node (lf 3691405331) (lf 119852807848008) (lf 3691405331) (lf 3691405331)) (node (lf 15504023779) (lf 1130525565012131902) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 6494001592850987663380) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 864790089333997620) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 1026937270387376212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1941681) (lf 6051225685288554807304) (lf 1941681) (lf 1941681)) (node (lf 126453166161974) (lf 972859989864153110) (lf 126453166161974) (lf 126453166161974))) (node (node (lf 11476967587) (lf 954868679756480566) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1130488178260787212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3293443) (lf 8191210127429340741640) (lf 3293443) (lf 3293443)) (node (lf 1035947770123173978) (lf 855774096133701668) (lf 1035947770123173978) (lf 1035947770123173978)))) (node (node (node (lf 1368199) (lf 1116978477548535836) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 9150611983537613340730) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804250415303) (lf 1103489671851704356) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195211) (lf 7305793435686459179020) (lf 3195211) (lf 3195211))) (node (node (lf 5704491029) (lf 1035922479140896812) (lf 5704491029) (lf 5704491029)) (node (lf 1098979476296319124) (lf 1117010363385823304) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1099008066820260004) (lf 138003205652568) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 85771235541020) (lf 8191246162823429537812) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 6862900449933387776138) (lf 98963160629300) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935583390) (lf 1117010363385987158) (lf 105565935583390) (lf 105565935583390)) (node (lf 2056419) (lf 972852292208558088) (lf 2056419) (lf 2056419)) (node (lf 105562176553024) (lf 7453232287984164061210) (lf 105562176553024) (lf 105562176553024))) (node (node (lf 125906229436579) (lf 8456306742) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259970569) (lf 137998641659924) (lf 57729259970569) (lf 57729259970569)) (node (lf 3326223) (lf 909801898499457032) (lf 3326223) (lf 3326223)) (node (lf 136348770959466) (lf 7305739406784581795878) (lf 136348770959466) (lf 136348770959466)))) (node (node (node (lf 1400971) (lf 9150566931048665137180) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 105561572573248) (lf 4228259887) (lf 4228259887)) (node (lf 8120901705) (lf 1130534359494672422) (lf 8120901705) (lf 8120901705)) (node (lf 3408215) (lf 8191029990041315360788) (lf 3408215) (lf 3408215))) (node (node (lf 954862087519248516) (lf 8043744281021662281772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279136309) (lf 981901273039798348) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108016365720846534) (lf 8190984947447971807240) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 864785695783780396) (lf 891795194289324054) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 10537353364) (lf 954862085505450036) (lf 10537353364) (lf 10537353364)) (node (lf 4765294659) (lf 1117019159479009382) (lf 4765294659) (lf 4765294659)) (node (lf 8523800631) (lf 6494001586253917896712) (lf 8523800631) (lf 8523800631)) (node (lf 116557292929096) (lf 104460584468512) (lf 116557292929096) (lf 116557292929096))) (node (node (lf 1035923583015338118) (lf 1035945568885194806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14631395466) (lf 1130493676490096662) (lf 14631395466) (lf 14631395466)) (node (lf 3522845) (lf 8191020978444014092300) (lf 3522845) (lf 3522845)) (node (lf 774704906270769180) (lf 792726999885283370) (lf 774704906270769180) (lf 774704906270769180)))))) (node (node (node (node (node (lf 548883) (lf 8043591149838238384156) (lf 882798992432857130) (lf 548883)) (node (lf 3825524773) (lf 1035947767908483126) (lf 3825524773) (lf 3825524773)) (node (lf 1495237412451287052) (lf 1130504671606538262) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3293473) (lf 6493929530858903093260) (lf 3293473) (lf 3293473))) (node (node (lf 42333143965709) (lf 1035913683316555804) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243495) (lf 1116998268757835840) (lf 4228243495) (lf 4228243495)) (node (lf 136354006221012) (lf 1130512369530224682) (lf 136354006221012) (lf 136354006221012)) (node (lf 3490139) (lf 6789095454835348815892) (lf 3490139) (lf 3490139))) (node (node (lf 84023517546408279781031942) (lf 963864886713696300) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120639543) (lf 116556688949324) (lf 8120639543) (lf 8120639543)) (node (lf 9076870067985174806694) (lf 6051198663690790535176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1116987274916986924) (lf 6493992586751244533782) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 2214846491) (lf 9150548929844295155764) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1130484879457419272) (lf 13624713411) (lf 13624713411)) (node (lf 16577781975) (lf 7453232278088559411208) (lf 16577781975) (lf 16577781975)) (node (lf 125353654517832) (lf 972888576092618784) (lf 125353654517832) (lf 125353654517832)))) (node (node (node (lf 1597587) (lf 1116978477548355612) (lf 7969876249829001691198) (lf 1597587)) (node (lf 7046832137) (lf 8043645209526441345082) (lf 7046832137) (lf 7046832137)) (node (lf 14698602707) (lf 1130507970409906202) (lf 14698602707) (lf 14698602707)) (node (lf 3391797) (lf 891789696731185164) (lf 3391797) (lf 3391797))) (node (node (lf 1302667) (lf 810742499382820908) (lf 1302667) (lf 1302667)) (node (lf 4362477613) (lf 8486529200181396406336) (lf 4362477613) (lf 4362477613)) (node (lf 12913288357382309134366) (lf 1130507972423172152) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3457387) (lf 909808493555613716) (lf 3457387) (lf 3457387))) (node (node (lf 3825475605) (lf 963869282075590708) (lf 3825475605) (lf 3825475605)) (node (lf 136352328261812) (lf 136347898544204) (lf 136352328261812) (lf 136352328261812)) (node (lf 15906676909) (lf 6493929528659879837704) (lf 15906676909) (lf 15906676909)) (node (lf 102263909990454) (lf 7969822184643240591382) (lf 102263909990454) (lf 102263909990454))) (node (node (lf 999903581552459926) (lf 102259413696566) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182341) (lf 1130514566271811592) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523604031) (lf 792708308187611144) (lf 8523604031) (lf 8523604031)) (node (lf 1026937272333533268) (lf 7010555471708161441828) (lf 1026937272333533268) (lf 1026937272333533268)))) (node (node (node (lf 13221601413) (lf 954848888547246108) (lf 1071965570348154950) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 1116994970222952506) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9002984002601856041108) (lf 138003205521440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 7969759128750899150860) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 864785691287486508) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 8456339528) (lf 12550824083) (lf 12550824083)) (node (lf 1876069) (lf 1130514570432561222) (lf 1876069) (lf 1876069)) (node (lf 3539321) (lf 792714905257377812) (lf 3539321) (lf 3539321))) (node (node (lf 50031738724379) (lf 8412580087702768582708) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 1117009263874359380) (lf 69823350956091) (lf 69823350956091)) (node (lf 679987) (lf 7453178234893030866952) (lf 679987) (lf 679987)) (node (lf 102263910137914) (lf 855768595756744730) (lf 102263910137914) (lf 102263910137914))) (node (node (lf 15235080355) (lf 105560230330422) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 1130500272888872972) (lf 126457193447558) (lf 126457193447558)) (node (lf 3547567) (lf 7969876220142187741192) (lf 3547567) (lf 3547567)) (node (lf 1117012563684425818) (lf 999889284209819684) (lf 1117012563684425818) (lf 1117012563684425818)))) (node (node (node (lf 9195012228) (lf 8486457122796149047324) (lf 9195012228) (lf 9195012228)) (node (lf 97318390243469) (lf 1116994970223198266) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076770979996205891734) (lf 137999715991588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3440973) (lf 5682272796012252938260) (lf 3440973) (lf 3440973))) (node (node (lf 117108525670547) (lf 1026915279751970860) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 119855223881800) (lf 31339772698647) (lf 31339772698647)) (node (lf 61029942616135) (lf 5460866824533992112136) (lf 61029942616135) (lf 61029942616135)) (node (lf 85771235721244) (lf 999880488116797460) (lf 85771235721244) (lf 85771235721244))) (node (node (lf 1286173) (lf 981883680853688372) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 1035947768177016922) (lf 35738356162593) (lf 35738356162593)) (node (lf 1728691) (lf 6493992579054663139336) (lf 1728691) (lf 1728691)) (node (lf 1035933476472012864) (lf 747687700647411744) (lf 1035933476472012864) (lf 1035933476472012864))) (node (node (lf 810742502000967812) (lf 7114162230) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50033081294923) (lf 1103483073708097556) (lf 50033081294923) (lf 50033081294923)) (node (lf 3408153) (lf 5534689831825006821388) (lf 3408153) (lf 3408153)) (node (lf 6641602571436743295004) (lf 8191210143922015158310) (lf 6641602571436743295004) (lf 6641602571436743295004))))) (node (node (node (node (lf 1138821) (lf 9150395794262824747036) (lf 855780693203468336) (lf 1138821)) (node (lf 3288653833) (lf 125351439925302) (lf 3288653833) (lf 3288653833)) (node (lf 7449731147) (lf 1130514567211335702) (lf 7449731147) (lf 7449731147)) (node (lf 3457321) (lf 6051225687487578062860) (lf 3457321) (lf 3457321))) (node (node (lf 81000833945388945089052676) (lf 85770363551772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 8412670166292385923136) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275482) (lf 138000118644778) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3514795) (lf 7453178241490100633620) (lf 3514795) (lf 3514795))) (node (node (lf 117658348609670) (lf 981879285223211052) (lf 117658348609670) (lf 117658348609670)) (node (lf 466997) (lf 1117010363385823308) (lf 466997) (lf 466997)) (node (lf 7047274569) (lf 7010429355525432049672) (lf 7047274569) (lf 7047274569)) (node (lf 837768496066019380) (lf 738672809240461334) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 2080595991) (lf 981883681927544884) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 134699301470216) (lf 14161600707) (lf 14161600707)) (node (lf 13872496543862660726840) (lf 6494019600652427411464) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 136348502523976) (lf 6789149506826970382372) (lf 136348502523976) (lf 136348502523976)))) (node (node (node (lf 872488965) (lf 837755297698627612) (lf 972881980096708670) (lf 872488965)) (node (lf 10920940896786848202760) (lf 9150449853951027707962) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 14698569875) (lf 1130525562596212762) (lf 14698569875) (lf 14698569875)) (node (lf 3522869) (lf 7010501415318493364236) (lf 3522869) (lf 3522869))) (node (node (lf 1433759) (lf 954857684640120876) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 9150620994035402981440) (lf 12953460911) (lf 12953460911)) (node (lf 122610177982622) (lf 134702523285560) (lf 122610177982622) (lf 122610177982622)) (node (lf 3309935) (lf 6493992585651732906004) (lf 3309935) (lf 3309935))) (node (node (lf 3825475593) (lf 98963160481844) (lf 3825475593) (lf 3825475593)) (node (lf 1414164371814629402) (lf 9150548947436481200212) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13503516619794991923246) (lf 7305586267904576503816) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9328754742) (lf 7969849206241004863510) (lf 9328754742) (lf 9328754742))) (node (node (lf 1335331) (lf 1026922976333217846) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 134699302060040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1040449) (lf 7969822176946659196936) (lf 1040449) (lf 1040449)) (node (lf 981902375839809622) (lf 792723701350400036) (lf 981902375839809622) (lf 981902375839809622)))) (node (node (node (lf 1105927) (lf 1035913683047874588) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 8043744288718243676218) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48934106488855) (lf 1130494776941264932) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227975) (lf 792710507210866700) (lf 3227975) (lf 3227975))) (node (node (lf 12013723795) (lf 8412580083304722071596) (lf 12013723795) (lf 12013723795)) (node (lf 11363446580124630417428) (lf 1035944469373550664) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1603338648727339044) (lf 134703462809670) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359103) (lf 7305766418486741418004) (lf 3359103) (lf 3359103))) (node (node (lf 85232590957989897477251082) (lf 864790092957876276) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 8486484176279750525014) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2007267) (lf 747672307484590088) (lf 2007267) (lf 2007267)) (node (lf 981886982677020730) (lf 6272631660065350516762) (lf 981886982677020730) (lf 981886982677020730))) (node (node (lf 29140078338083) (lf 116553870278710) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259987013) (lf 1130514566540247052) (lf 57729259987013) (lf 57729259987013)) (node (lf 3260685) (lf 7453376393276635529224) (lf 3260685) (lf 3260685)) (node (lf 125353654567012) (lf 7453250308979743342630) (lf 125353654567012) (lf 125353654567012)))) (node (node (node (lf 1138699) (lf 8043744272225569259548) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 954868679756546112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882133) (lf 1130504672680280102) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375445) (lf 6493929535256949604372) (lf 3375445) (lf 3375445))) (node (node (lf 117110136348821) (lf 94566456328236) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 125352782102600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 108203214782563847118798918) (lf 6051162634893771505672) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 1026906486276390940) (lf 7969687076654419230742) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 18143888187405) (lf 98964502839348) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 119855224012890) (lf 4362477601) (lf 4362477601)) (node (lf 2007253) (lf 7305649318299359805448) (lf 2007253) (lf 2007253)) (node (lf 1116998269764829248) (lf 792724797103849504) (lf 1116998269764829248) (lf 1116998269764829248))) (node (node (lf 8412526040113556504708) (lf 981901273039798326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 1130512368053829652) (lf 58829979639883) (lf 58829979639883)) (node (lf 3195163) (lf 6272559594774731063308) (lf 3195163) (lf 3195163)) (node (lf 774704902915325980) (lf 7969885243834116915238) (lf 774704902915325980) (lf 774704902915325980))))) (node (node (node (node (lf 1138823) (lf 85766739247132) (lf 891809490222497840) (lf 1138823)) (node (lf 7046750217) (lf 126452293746742) (lf 7046750217) (lf 7046750217)) (node (lf 1728595) (lf 1130534358420930582) (lf 1728595) (lf 1728595)) (node (lf 3260715) (lf 7231817308207136849932) (lf 3260715) (lf 3260715))) (node (node (lf 774704907278172292) (lf 810742495758942252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819226795) (lf 8043744292016778559552) (lf 12819226795) (lf 12819226795)) (node (lf 122610245001371) (lf 1130511270421233712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457381) (lf 738671705165398036) (lf 3457381) (lf 3457381))) (node (node (lf 5972877333) (lf 1026915281496997932) (lf 5972877333) (lf 5972877333)) (node (lf 8120705081) (lf 1035953265466703948) (lf 8120705081) (lf 8120705081)) (node (lf 8121032777) (lf 7969660047360073564168) (lf 8121032777) (lf 8121032777)) (node (lf 954862086377865268) (lf 7305658333195195957270) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 6375596055) (lf 9150611980239078457396) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1130496974085505032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1121531563521802424) (lf 7453250292487068925960) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 117656804573260) (lf 7969741127546529169444) (lf 117656804573260) (lf 117656804573260)))) (node (node (node (lf 1409392645) (lf 864776895194464284) (lf 909834883848290372) (lf 1409392645)) (node (lf 58827831877675) (lf 963872580610621498) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544182333624451366932) (lf 137999849668640) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3522871) (lf 8781388846397831544844) (lf 3522871) (lf 3522871))) (node (node (lf 3288473613) (lf 94565113970732) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1116998269160849472) (lf 3691421747) (lf 3691421747)) (node (lf 6913040483) (lf 1130512370872401982) (lf 6913040483) (lf 6913040483)) (node (lf 3391859) (lf 8191093040436098662420) (lf 3391859) (lf 3391859))) (node (node (lf 10330573028833030750228) (lf 7896044232040197341236) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 102816351084699) (lf 9150566961834990714964) (lf 102816351084699) (lf 102816351084699)) (node (lf 1958125) (lf 675614717875765256) (lf 1958125) (lf 1958125)) (node (lf 119856096297014) (lf 8191237156723686408214) (lf 119856096297014) (lf 119856096297014))) (node (node (lf 3422871587) (lf 102263037575222) (lf 3422871587) (lf 3422871587)) (node (lf 47834058006599) (lf 1130484879725854732) (lf 47834058006599) (lf 47834058006599)) (node (lf 3219847) (lf 7305766411889671651336) (lf 3219847) (lf 3219847)) (node (lf 1117010364661170262) (lf 8781478931584518651940) (lf 1117010364661170262) (lf 1117010364661170262)))) (node (node (node (lf 581639) (lf 954848888547278876) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 981886980462428218) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748119) (lf 1103483074781839396) (lf 119311441748119) (lf 119311441748119)) (node (lf 3408201) (lf 7969849200743446724620) (lf 3408201) (lf 3408201))) (node (node (lf 7748434236364146507923) (lf 954857684640268332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 1026938369496236104) (lf 101716973740181) (lf 101716973740181)) (node (lf 125909316706469) (lf 1130525565817438282) (lf 125909316706469) (lf 125909316706469)) (node (lf 136348770959367) (lf 882786897804951572) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 102814874558611) (lf 981883680853655604) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 9150611998930776129622) (lf 106115691405471) (lf 106115691405471)) (node (lf 2023651) (lf 882780298318970888) (lf 2023651) (lf 2023651)) (node (lf 1116994971498381370) (lf 6789149501329412243482) (lf 1116994971498381370) (lf 1116994971498381370))) (node (node (lf 55528894341157) (lf 126450682888246) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 1130485979774369812) (lf 57729259986953) (lf 57729259986953)) (node (lf 3244303) (lf 8781541966586139164680) (lf 3244303) (lf 3244303)) (node (lf 1117019160754192486) (lf 7969786164642314584102) (lf 1117019160754192486) (lf 1117019160754192486)))) (node (node (node (lf 614411) (lf 8412697168098940895260) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1035933474257174592) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 1130522264866586662) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490133) (lf 7305586274501646270484) (lf 3490133) (lf 3490133))) (node (node (lf 954862087519248530) (lf 954857686116761644) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953558581) (lf 8456585288) (lf 35737953558581) (lf 35737953558581)) (node (lf 135805726941351) (lf 7010393326728413020168) (lf 135805726941351) (lf 135805726941351)) (node (lf 1116978478823964700) (lf 792716001010778134) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 1279039888305586188) (lf 8486457135990288580660) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953567408) (lf 1117018059967381604) (lf 12953567408) (lf 12953567408)) (node (lf 8121147479) (lf 738665112659066888) (lf 8121147479) (lf 8121147479)) (node (lf 105562445430848) (lf 972878680487821344) (lf 105562445430848) (lf 105562445430848))) (node (node (lf 6912663591) (lf 116556688949302) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233317385788735498) (lf 1130488178931875862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3391773) (lf 7305577262904345001996) (lf 3391773) (lf 3391773)) (node (lf 8412490002516081475612) (lf 1071947978162110502) (lf 8412490002516081475612) (lf 8412490002516081475612))))) (node (node (node (node (lf 1204363) (lf 981870486713974812) (lf 8191210153817619808312) (lf 1204363)) (node (lf 7046897701) (lf 864793387868880954) (lf 7046897701) (lf 7046897701)) (node (lf 14430150867) (lf 1130494776270176282) (lf 14430150867) (lf 14430150867)) (node (lf 3457325) (lf 747674506507845644) (lf 3457325) (lf 3457325))) (node (node (lf 774704907278172292) (lf 8412526040109193527340) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040583343) (lf 8412697187890150195264) (lf 16040583343) (lf 16040583343)) (node (lf 1126020317460381850) (lf 1130525564072607792) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457383) (lf 828743699054985236) (lf 3457383) (lf 3457383))) (node (node (lf 3825393673) (lf 1116987274044571692) (lf 3825393673) (lf 3825393673)) (node (lf 136352328261812) (lf 1117019159478976588) (lf 136352328261812) (lf 136352328261812)) (node (lf 1630363545429098538) (lf 675614713043927048) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1116991672695062580) (lf 7969786155846221561878) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 14966579355) (lf 1116991671688314932) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 1130507969201946632) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056429) (lf 6789194527430081380360) (lf 2056429) (lf 2056429)) (node (lf 9329000524) (lf 6789167521225479897124) (lf 9329000524) (lf 9329000524)))) (node (node (node (lf 11074084997) (lf 864776897476165660) (lf 909835983359918150) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 102261695512634) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 138001057775648) (lf 119311307530389) (lf 119311307530389)) (node (lf 3473723) (lf 7305658327697637818380) (lf 3473723) (lf 3473723))) (node (node (lf 1204243) (lf 837764093523214380) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 125351037075528) (lf 12550840499) (lf 12550840499)) (node (lf 15369789635) (lf 138001460822078) (lf 15369789635) (lf 15369789635)) (node (lf 3375481) (lf 7305658332095684329492) (lf 3375481) (lf 3375481))) (node (node (lf 32437673631771) (lf 864790089602433076) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126002723126591642) (lf 9150611997831264501844) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15973843120) (lf 6272586614173472079880) (lf 15973843120) (lf 15973843120)) (node (lf 9060565046) (lf 738675003700281370) (lf 9060565046) (lf 9060565046))) (node (node (lf 12013838499) (lf 963875879145439286) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 137998104789004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3318163) (lf 855758702970912776) (lf 3318163) (lf 3318163)) (node (lf 1035947770391609434) (lf 882795693897973796) (lf 1035947770391609434) (lf 1035947770391609434)))) (node (node (node (lf 1630343) (lf 85770363306012) (lf 1630343) (lf 1630343)) (node (lf 1351106279510409228) (lf 1026922978078392378) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311441649815) (lf 1130512369127571492) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260747) (lf 8191237151226128269324) (lf 3260747) (lf 3260747))) (node (node (lf 5704687637) (lf 94565114118188) (lf 5704687637) (lf 5704687637)) (node (lf 1098977826827436180) (lf 117656200593480) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1099004218327990436) (lf 1130534362850115672) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 837755301926486044) (lf 891794097059708948) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 8043492070650799079562) (lf 1116991671688036404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144299262110) (lf 117656200757334) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 2056403) (lf 999873890375434248) (lf 2056403) (lf 2056403)) (node (lf 105562445021248) (lf 8191102050933888303130) (lf 105562445021248) (lf 105562445021248))) (node (node (lf 99517413499013) (lf 116553870311478) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 1130493676355878932) (lf 57730333745161) (lf 57730333745161)) (node (lf 3227925) (lf 8191327221019652587528) (lf 3227925) (lf 3227925)) (node (lf 9060728938) (lf 7453313359374526644262) (lf 9060728938) (lf 9060728938)))) (node (node (node (lf 1663115) (lf 981870489130188828) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 954868679756578880) (lf 7449485359) (lf 7449485359)) (node (lf 14564384981) (lf 1130500274902138922) (lf 14564384981) (lf 14564384981)) (node (lf 3424599) (lf 675621314945531924) (lf 3424599) (lf 3424599))) (node (node (lf 1237015) (lf 8412679162496524402732) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 1026937269984591948) (lf 4362543159) (lf 4362543159)) (node (lf 1108016365720846502) (lf 630578721601978376) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 981879286095626284) (lf 972859988789952534) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 10537353356) (lf 8043744285419708792884) (lf 10537353356) (lf 10537353356)) (node (lf 5033746499) (lf 1117019159881777254) (lf 5033746499) (lf 5033746499)) (node (lf 7986798647) (lf 6789149491433807593480) (lf 7986798647) (lf 7986798647)) (node (lf 117656804573256) (lf 891820483057057824) (lf 117656804573256) (lf 117656804573256))) (node (node (lf 126455045701766) (lf 117654858416182) (lf 126455045701766) (lf 126455045701766)) (node (lf 119860392116362) (lf 1130494776001740822) (lf 119860392116362) (lf 119860392116362)) (node (lf 3178785) (lf 666609717644263436) (lf 3178785) (lf 3178785)) (node (lf 810733698457960476) (lf 7453313361573549899818) (lf 810733698457960476) (lf 810733698457960476)))))) (node (node (node (node (node (lf 548899) (lf 8412526031313100505116) (lf 891806191687614506) (lf 548899)) (node (lf 2617548809) (lf 119853881704502) (lf 2617548809) (lf 2617548809)) (node (lf 182524098150412) (lf 1130507970141470742) (lf 182524098150412) (lf 182524098150412)) (node (lf 3227943) (lf 6789077436038792790028) (lf 3227943) (lf 3227943))) (node (node (lf 42333143932933) (lf 9150620974244193681436) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468967) (lf 105561572606016) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 1130514568553513002) (lf 1794139) (lf 1794139)) (node (lf 3162463) (lf 7010456383720266088468) (lf 3162463) (lf 3162463))) (node (node (lf 86871553228934) (lf 8486484153190006341676) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362543157) (lf 981902372551442508) (lf 4362543157) (lf 4362543157)) (node (lf 57731273498697) (lf 6124985639985762959368) (lf 57731273498697) (lf 57731273498697)) (node (lf 94567329153068) (lf 6789140491931134230550) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 2214846487) (lf 963869284760207412) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1103464381204840456) (lf 14161584323) (lf 14161584323)) (node (lf 136356019618006) (lf 7969741112153366380552) (lf 136356019618006) (lf 136356019618006)) (node (lf 126452897726536) (lf 118754235842592) (lf 126452897726536) (lf 126452897726536)))) (node (node (node (lf 1597603) (lf 85770363125788) (lf 882809987549134910) (lf 1597603)) (node (lf 7046897673) (lf 8412580091001303466042) (lf 7046897673) (lf 7046897673)) (node (lf 14430134467) (lf 1130511268944838682) (lf 14430134467) (lf 14430134467)) (node (lf 3424565) (lf 909804095509102604) (lf 3424565) (lf 3424565))) (node (node (lf 1433739) (lf 837764092583657516) (lf 1433739) (lf 1433739)) (node (lf 3288702993) (lf 1026926275271098432) (lf 3288702993) (lf 3288702993)) (node (lf 105785658223678075989245982) (lf 1103489673193881656) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506539) (lf 972858889278324756) (lf 3506539) (lf 3506539))) (node (node (lf 5972959253) (lf 981883680853508148) (lf 5972959253) (lf 5972959253)) (node (lf 1531963) (lf 8043744303011894837332) (lf 1531963) (lf 1531963)) (node (lf 1957999) (lf 6789077433839769534472) (lf 1957999) (lf 1957999)) (node (lf 105562176487478) (lf 8191183113528157863958) (lf 105562176487478) (lf 105562176487478))) (node (node (lf 4362346525) (lf 954865381221548086) (lf 4362346525) (lf 4362346525)) (node (lf 125358554259650) (lf 1103500665089097736) (lf 125358554259650) (lf 125358554259650)) (node (lf 69826438225983) (lf 7010591485112017682440) (lf 69826438225983) (lf 69826438225983)) (node (lf 1035944471856726100) (lf 7305703376888051138596) (lf 1035944471856726100) (lf 1035944471856726100)))) (node (node (node (lf 11074183301) (lf 963856087936204828) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 7896161328929044070458) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1098995421161226388) (lf 138003608223776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3547567) (lf 765688909446594572) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 864785691555921964) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 963886874261880904) (lf 1482805) (lf 1482805)) (node (lf 57731139264581) (lf 1103500669249847366) (lf 57731139264581) (lf 57731139264581)) (node (lf 3187075) (lf 7010591491709087449108) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 8486367063997741006900) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 116556689129556) (lf 69823350956087) (lf 69823350956087)) (node (lf 1666396739890462770) (lf 7969687068957837836296) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 954865384912748602) (lf 882790193923620890) (lf 954865384912748602) (lf 954865384912748602))) (node (node (lf 15235113123) (lf 1116998268757737526) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575395639430) (lf 1130507969470382092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 3178765) (lf 8191237149027105013768) (lf 3178765) (lf 3178765)) (node (lf 119855828156506) (lf 1071946878650482724) (lf 119855828156506) (lf 119855828156506)))) (node (node (node (lf 9195012228) (lf 954848890023739420) (lf 9195012228) (lf 9195012228)) (node (lf 130304007577741) (lf 102263037968442) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798001593970114710) (lf 1130534359360454692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457357) (lf 675621310113693716) (lf 3457357) (lf 3457357))) (node (node (lf 117110136283283) (lf 1035922479140929580) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 1035953265466703944) (lf 30239992635415) (lf 30239992635415)) (node (lf 61029942616103) (lf 5534653800828964536328) (lf 61029942616103) (lf 61029942616103)) (node (lf 954848892238331932) (lf 6051225692985136201750) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 18143888236565) (lf 1026919677798481972) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 9150621008329054142554) (lf 4362592305) (lf 4362592305)) (node (lf 9224480056518695862450) (lf 6789140484234552836104) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1035933476740448320) (lf 828752495148040224) (lf 1035933476740448320) (lf 1035933476740448320))) (node (node (lf 1026919682631049378) (lf 136347495530550) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 50032947060803) (lf 1130504671472320532) (lf 50032947060803) (lf 50032947060803)) (node (lf 3490073) (lf 666609712812425228) (lf 3490073) (lf 3490073)) (node (lf 774704901438930972) (lf 855775195645329446) (lf 774704901438930972) (lf 774704901438930972))))) (node (node (node (node (lf 1204357) (lf 810733703289798684) (lf 7305793455477668479024) (lf 1204357)) (node (lf 7046832167) (lf 1117018059967332406) (lf 7046832167) (lf 7046832167)) (node (lf 6375989319) (lf 1130522263792844822) (lf 6375989319) (lf 6375989319)) (node (lf 3522857) (lf 6125012663782550487052) (lf 3522857) (lf 3522857))) (node (node (lf 81000834017446539126980612) (lf 1116978477951549468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 8486457142587358347328) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224209946) (lf 1130534359763107882) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375461) (lf 7969687075554907602964) (lf 3375461) (lf 3375461))) (node (node (lf 2214780949) (lf 8486529189186280128556) (lf 2214780949) (lf 2214780949)) (node (lf 8120639541) (lf 117656200593484) (lf 8120639541) (lf 8120639541)) (node (lf 66527500738633) (lf 7231790284410349322248) (lf 66527500738633) (lf 66527500738633)) (node (lf 98965106786356) (lf 6272640665065582018582) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 4228112411) (lf 9150566944242804670516) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 137997836353544) (lf 15235342531) (lf 15235342531)) (node (lf 136905775325369) (lf 7010528434717234380808) (lf 136905775325369) (lf 136905775325369)) (node (lf 136348770959432) (lf 7010510435711887654948) (lf 136348770959432) (lf 136348770959432)))) (node (node (node (lf 1409359877) (lf 8043618171436002656284) (lf 1071961172301643838) (lf 1409359877)) (node (lf 1400875) (lf 864793391492759610) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 137999044902938) (lf 1744981) (lf 1744981)) (node (lf 3359031) (lf 7453223273088327909388) (lf 3359031) (lf 3359031))) (node (node (lf 95668115947654) (lf 963864884029079596) (lf 95668115947654) (lf 95668115947654)) (node (lf 12953460909) (lf 1035933475868033088) (lf 12953460909) (lf 12953460909)) (node (lf 1827033) (lf 138001058168888) (lf 1827033) (lf 1827033)) (node (lf 3342703) (lf 6789140490831622602772) (lf 3342703) (lf 3342703))) (node (node (lf 5972959241) (lf 1116991671687888948) (lf 5972959241) (lf 5972959241)) (node (lf 1414162721943142426) (lf 963886876946251860) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13503584176538181550126) (lf 7453160220494521352200) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 116557561364534) (lf 8191210135125922136086) (lf 116557561364534) (lf 116557561364534))) (node (node (lf 2617548835) (lf 1035930175722176566) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 137997836943368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 991297) (lf 8191183105831576469512) (lf 991297) (lf 991297)) (node (lf 1035945571099918422) (lf 7453313358275015016484) (lf 1035945571099918422) (lf 1035945571099918422)))) (node (node (node (lf 73735) (lf 85769021095964) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 963872581952913466) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 1103475378200330276) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260743) (lf 7010591487311040937996) (lf 3260743) (lf 3260743))) (node (node (lf 14161207443) (lf 9150449846254446313516) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 116555346772040) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13134550210374361710628) (lf 138001997692998) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3383707) (lf 7969849205141493235732) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 98961147363380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608856825886) (lf 9150566962934502342742) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 2007251) (lf 792708304429383688) (lf 2007251) (lf 2007251)) (node (lf 1035930178205564986) (lf 6493992588950267789338) (lf 1035930178205564986) (lf 1035930178205564986))) (node (node (lf 3557138469) (lf 117653516124214) (lf 3557138469) (lf 3557138469)) (node (lf 40136939708425) (lf 1103503963892465676) (lf 40136939708425) (lf 40136939708425)) (node (lf 3293453) (lf 7969885227341442498568) (lf 3293453) (lf 3293453)) (node (lf 1117018060974129252) (lf 8191120071929467584550) (lf 1117018060974129252) (lf 1117018060974129252)))) (node (node (node (lf 106507) (lf 8412679153700431380508) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 963875879145504832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973401685) (lf 1130507971215212582) (lf 5973401685) (lf 5973401685)) (node (lf 3391829) (lf 6789077440436839301140) (lf 3391829) (lf 3391829))) (node (node (lf 117110136283269) (lf 7896161321232462676012) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 1117019159478976584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 108203214782563847118798886) (lf 6124949611188743929864) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1035913685531148316) (lf 8191048005539336503318) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 1279039888305635348) (lf 7896161325630509187124) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691389105) (lf 1117012562812010586) (lf 106115691389105) (lf 106115691389105)) (node (lf 2007221) (lf 7453223270889304653832) (lf 2007221) (lf 2007221)) (node (lf 1116998270033264704) (lf 91266444738592) (lf 1116998270033264704) (lf 1116998270033264704))) (node (node (lf 1026919682631049348) (lf 1026937269984591926) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979607107) (lf 1130514567077117972) (lf 58829979607107) (lf 58829979607107)) (node (lf 3244315) (lf 6493920523659648335884) (lf 3244315) (lf 3244315)) (node (lf 7822194192156302082076) (lf 8781559997477323096102) (lf 7822194192156302082076) (lf 7822194192156302082076))))) (node (node (node (node (lf 1204359) (lf 85767007682588) (lf 972874283515314224) (lf 1204359)) (node (lf 3288637449) (lf 136347495776310) (lf 3288637449) (lf 3288637449)) (node (lf 5839167571) (lf 134700509429786) (lf 5839167571) (lf 5839167571)) (node (lf 3309867) (lf 7305604284502109274124) (lf 3309867) (lf 3309867))) (node (node (lf 85771370446980) (lf 810742496027377708) (lf 85771370446980) (lf 85771370446980)) (node (lf 16040452267) (lf 963875880487796800) (lf 16040452267) (lf 16040452267)) (node (lf 1126021967331868874) (lf 1130512369932877872) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3506533) (lf 747678904554356756) (lf 3506533) (lf 3506533))) (node (node (lf 2214780937) (lf 9150620983040286703660) (lf 2214780937) (lf 2214780937)) (node (lf 991289) (lf 125351439925324) (lf 991289) (lf 991289)) (node (lf 13282196222757368004680) (lf 8191020976244990836744) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 963869285632622644) (lf 747680008495218710) (lf 963869285632622644) (lf 963869285632622644))) (node (node (lf 6375858207) (lf 1026919679543509044) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1130500272620437512) (lf 1613893) (lf 1613893)) (node (lf 136905573990584) (lf 7969759126551875895304) (lf 136905573990584) (lf 136905573990584)) (node (lf 119856096297036) (lf 747687705076613156) (lf 119856096297036) (lf 119856096297036)))) (node (node (node (lf 2483134469) (lf 7822284264148849655836) (lf 972885278631592004) (lf 2483134469)) (node (lf 58827831894059) (lf 981886979388538938) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531270608053633044) (lf 138000118136864) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3359035) (lf 6272640659568023879692) (lf 3359035) (lf 3359035))) (node (node (lf 2214731785) (lf 1116987273641377836) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 116553870311496) (lf 3959857203) (lf 3959857203)) (node (lf 7181475939) (lf 1130514569895690302) (lf 7181475939) (lf 7181475939)) (node (lf 3424627) (lf 738671709728833556) (lf 3424627) (lf 3424627))) (node (node (lf 10330573028832359645192) (lf 837768493851426868) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1126004372998078634) (lf 981901275455766612) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040960177) (lf 8781325793804024987656) (lf 16040960177) (lf 16040960177)) (node (lf 125353386082358) (lf 882787997316579350) (lf 125353386082358) (lf 125353386082358))) (node (node (lf 6644097059) (lf 105557948629046) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 1130485979237498892) (lf 56630687899719) (lf 56630687899719)) (node (lf 3227907) (lf 7453340364479616499720) (lf 3227907) (lf 3227907)) (node (lf 117657073336406) (lf 7231979450987862016036) (lf 117657073336406) (lf 117657073336406)))) (node (node (node (lf 1122439) (lf 963856087936237596) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 9150566947541339553850) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881991) (lf 1130504672546062372) (lf 122610110881991) (lf 122610110881991)) (node (lf 3457353) (lf 8191210129628363997196) (lf 3457353) (lf 3457353))) (node (node (lf 1220629) (lf 963864884029227052) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1035945568885194824) (lf 101716973625493) (lf 101716973625493)) (node (lf 130307497435301) (lf 138002266128458) (lf 130307497435301) (lf 130307497435301)) (node (lf 774704907143184412) (lf 7453376399873705295892) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 120409073885339) (lf 1026919677798449204) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 1035945569153761366) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 2023635) (lf 891787497707929608) (lf 2023635) (lf 2023635)) (node (lf 102263642112058) (lf 7010510430214329516058) (lf 102263642112058) (lf 102263642112058))) (node (node (lf 99517413499043) (lf 7114129462) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745221) (lf 1103466581033435156) (lf 57730333745221) (lf 57730333745221)) (node (lf 3260687) (lf 7969903241739952013320) (lf 3260687) (lf 3260687)) (node (lf 126453166358630) (lf 792724800862027814) (lf 126453166358630) (lf 126453166358630)))) (node (node (node (lf 1155211) (lf 8486484144393913319452) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 105560230395968) (lf 3288719403) (lf 3288719403)) (node (lf 5973385289) (lf 1130525563401519142) (lf 5973385289) (lf 5973385289)) (node (lf 3539285) (lf 7453160227091591118868) (lf 3539285) (lf 3539285))) (node (node (lf 954862087049461892) (lf 9150539918246993887276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655861) (lf 136347898544200) (lf 3825655861) (lf 3825655861)) (node (lf 131407143297191) (lf 7453115184498247565320) (lf 131407143297191) (lf 131407143297191)) (node (lf 85771236130844) (lf 828744798566613014) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 86322065875085) (lf 954862084163272756) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953518256) (lf 125352782151780) (lf 12953518256) (lf 12953518256)) (node (lf 8121147447) (lf 8781388844198808289288) (lf 8121147447) (lf 8121147447)) (node (lf 9060319304) (lf 999900278654697504) (lf 9060319304) (lf 9060319304))) (node (node (lf 88859811120685952352403462) (lf 981902372551442486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860392116362) (lf 134700240994326) (lf 119860392116362) (lf 119860392116362)) (node (lf 3440925) (lf 7453151215494289850380) (lf 3440925) (lf 3440925)) (node (lf 774704904928591900) (lf 7010555475006696325162) (lf 774704904928591900) (lf 774704904928591900))))) (node (node (node (node (lf 1335435) (lf 1026906483658768412) (lf 855785091249979448) (lf 1335435)) (node (lf 7046733833) (lf 864793388137316410) (lf 7046733833) (lf 7046733833)) (node (lf 14698586323) (lf 1130496975293464602) (lf 14698586323) (lf 14698586323)) (node (lf 3522861) (lf 765688905285763084) (lf 3522861) (lf 3522861))) (node (node (lf 385041) (lf 8486313016404165951532) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 981890278997311552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1826911) (lf 138000521297968) (lf 1826911) (lf 1826911)) (node (lf 3309929) (lf 855765297221861396) (lf 3309929) (lf 3309929))) (node (node (lf 5972877321) (lf 864790088797044788) (lf 5972877321) (lf 5972877321)) (node (lf 136352328261812) (lf 126452293746764) (lf 136352328261812) (lf 136352328261812)) (node (lf 1630361895557480490) (lf 6051207670890045292552) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1116991672963498036) (lf 7010591492808599076886) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 12819095703) (lf 98964503085108) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 1130511267736879112) (lf 55531042054213) (lf 55531042054213)) (node (lf 16779215084) (lf 7010555456314998652936) (lf 16779215084) (lf 16779215084)) (node (lf 136348770959436) (lf 7453250307880231714852) (lf 136348770959436) (lf 136348770959436)))) (node (node (node (lf 13221568645) (lf 9150449837458353291292) (lf 8781560015069509140550) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 1116994970222919738) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307415701) (lf 138001460477984) (lf 119311307415701) (lf 119311307415701)) (node (lf 3506491) (lf 7453232280287582666764) (lf 3506491) (lf 3506491))) (node (node (lf 1812111379) (lf 8043618180232095678508) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 126450682921032) (lf 12148170915) (lf 12148170915)) (node (lf 15369789603) (lf 1130534361105285182) (lf 15369789603) (lf 15369789603)) (node (lf 3408249) (lf 7453232284685629177876) (lf 3408249) (lf 3408249))) (node (node (lf 50029859676187) (lf 7822284277342989189172) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227823600260169882) (lf 1026937271729553492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 974931) (lf 6493947543058389352456) (lf 974931) (lf 974931)) (node (lf 9329000502) (lf 747682203089240090) (lf 9329000502) (lf 9329000502))) (node (node (lf 15235063971) (lf 981890277923356726) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 1130493675819008012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3350935) (lf 8781505937789120135176) (lf 3350935) (lf 3350935)) (node (lf 119853881704455) (lf 7969885242734605287460) (lf 119853881704455) (lf 119853881704455)))) (node (node (node (lf 1122313) (lf 7896161312436369653788) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 1035930175990972474) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976533143) (lf 1130514568150859812) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293515) (lf 882782499758440460) (lf 3293515) (lf 3293515))) (node (node (lf 46732801187861) (lf 1116987273641525292) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296204436) (lf 1026940568519524424) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003074083391570215076) (lf 138003608305758) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 864776894657298439) (lf 8191264177221939052564) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 8043618172539944263818) (lf 98964502806580) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105565935485086) (lf 1117010363788755030) (lf 105565935485086) (lf 105565935485086)) (node (lf 2056371) (lf 74773770272776) (lf 2056371) (lf 2056371)) (node (lf 963875882433953856) (lf 6494019610548032061466) (lf 963875882433953856) (lf 963875882433953856))) (node (node (lf 125906229502117) (lf 117653516156982) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460469257547055112) (lf 1130494775867523092) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3227927) (lf 972852293282758664) (lf 3227927) (lf 3227927)) (node (lf 9329164394) (lf 828753597881057318) (lf 9329164394) (lf 9329164394)))) (node (node (node (lf 1155085) (lf 1026906484061798428) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 963875879145537600) (lf 3154468903) (lf 3154468903)) (node (lf 136903762043093) (lf 1130504672948715562) (lf 136903762043093) (lf 136903762043093)) (node (lf 3359067) (lf 6051225691885624573972) (lf 3359067) (lf 3359067))) (node (node (lf 3691175955) (lf 8486466138791496826924) (lf 3691175955) (lf 3691175955)) (node (lf 4362543159) (lf 1035944469373550668) (lf 4362543159) (lf 4362543159)) (node (lf 1071983720075411622) (lf 5534689829625983565832) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1026915282369413164) (lf 999881586956828694) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 86321998758028) (lf 8412679166894570913844) (lf 86321998758028) (lf 86321998758028)) (node (lf 5570617411) (lf 136347898544234) (lf 5570617411) (lf 5570617411)) (node (lf 7986667575) (lf 7010510420318724866056) (lf 7986667575) (lf 7986667575)) (node (lf 119855827861576) (lf 999906875724562464) (lf 119855827861576) (lf 119855827861576))) (node (node (lf 126455515504774) (lf 1117010363385823286) (lf 126455515504774) (lf 126455515504774)) (node (lf 42336231399437) (lf 1130496975025029142) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211553) (lf 8781316788803793485836) (lf 3211553) (lf 3211553)) (node (lf 810733699665920028) (lf 7231979454286396899370) (lf 810733699665920028) (lf 810733699665920028)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8486313007608072929308) (lf 7453313364872084783152) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 1117012562409111606) (lf 7046750245) (lf 7046750245)) (node (lf 5302214727) (lf 1103489670912180246) (lf 5302214727) (lf 5302214727)) (node (lf 3309863) (lf 7231799293808627335180) (lf 3309863) (lf 3309863))) (node (node (lf 42334217805837) (lf 1035913684658733084) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 7896161332227578953792) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 1130522265135022122) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277151) (lf 7231817312605183361044) (lf 3277151) (lf 3277151))) (node (node (lf 963857191810515078) (lf 981879283881033772) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543157) (lf 1026938369496236108) (lf 4362543157) (lf 4362543157)) (node (lf 7047274597) (lf 6493920521460625080328) (lf 7047274597) (lf 7047274597)) (node (lf 98965106638900) (lf 7231862349700968775702) (lf 98965106638900) (lf 98965106638900))) (node (node (lf 4228128799) (lf 8412697181293080428596) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1130485978969063432) (lf 15235326147) (lf 15235326147)) (node (lf 2039929) (lf 747672311913824264) (lf 2039929) (lf 2039929)) (node (lf 126453166161992) (lf 6272640672762163413028) (lf 126453166161992) (lf 126453166161992)))) (node (node (node (lf 7158066364012550996100) (lf 7084387479601361141788) (lf 891817186803892286) (lf 7158066364012550996100)) (node (lf 10920940896786848202788) (lf 8486367067296275890234) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 14430134419) (lf 1130512368456482842) (lf 14430134419) (lf 14430134419)) (node (lf 3473717) (lf 6125057699778824273932) (lf 3473717) (lf 3473717))) (node (node (lf 1302663) (lf 864785690750533676) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 9150611986836148224064) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967070935) (lf 1130522266074546232) (lf 14967070935) (lf 14967070935)) (node (lf 3539307) (lf 81370840039444) (lf 3539307) (lf 3539307))) (node (node (lf 3825377289) (lf 1026919677798301748) (lf 3825377289) (lf 3825377289)) (node (lf 34638576050203) (lf 8486466160781729382484) (lf 34638576050203) (lf 34638576050203)) (node (lf 69826438324327) (lf 7010438362724686807048) (lf 69826438324327) (lf 69826438324327)) (node (lf 9060286518) (lf 828744801788035094) (lf 9060286518) (lf 9060286518))) (node (node (lf 4362346513) (lf 963872580610506806) (lf 4362346513) (lf 4362346513)) (node (lf 116561454579844) (lf 1130522262853320712) (lf 116561454579844) (lf 116561454579844)) (node (lf 14093884494345342271550) (lf 7231952413996934955016) (lf 14093884494345342271550) (lf 14093884494345342271550)) (node (lf 1117009265149542484) (lf 7453277329477995986980) (lf 1117009265149542484) (lf 1117009265149542484)))) (node (node (node (lf 13221666949) (lf 981870486714122268) (lf 13221666949) (lf 13221666949)) (node (lf 837765199746654346) (lf 954865382698156090) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1098997070629994644) (lf 16845176864) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162439) (lf 7010555458514021908492) (lf 3162439) (lf 3162439))) (node (node (lf 14161191059) (lf 7822284272944942678060) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112869924) (lf 981901273039798344) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 57731139018789) (lf 1130522267014070342) (lf 57731139018789) (lf 57731139018789)) (node (lf 3219847) (lf 8191183112428646236180) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 864790091615698996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 1117009264277127252) (lf 69823216705591) (lf 69823216705591)) (node (lf 2023669) (lf 8191047997842755108872) (lf 2023669) (lf 2023669)) (node (lf 963872584167505978) (lf 891797393312579610) (lf 963872584167505978) (lf 963872584167505978))) (node (node (lf 8338730055520019054755) (lf 105561572507702) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200121478) (lf 1130512367516958732) (lf 126458200121478) (lf 126458200121478)) (node (lf 3195149) (lf 882780300735184904) (lf 3195149) (lf 3195149)) (node (lf 119856096591962) (lf 6789167522324991524902) (lf 119856096591962) (lf 119856096591962)))) (node (node (node (lf 9195012228) (lf 9150539909450900865052) (lf 9195012228) (lf 9195012228)) (node (lf 130303739076749) (lf 1116994970625966138) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 1130496976098770982) (lf 1777753) (lf 1777753)) (node (lf 3490125) (lf 6124994653782087483412) (lf 3490125) (lf 3490125))) (node (node (lf 99516339626117) (lf 94565114150956) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 125351439925320) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731273252903) (lf 5682227753418909384712) (lf 57731273252903) (lf 57731273252903)) (node (lf 963856091493089308) (lf 6125012669280108625942) (lf 963856091493089308) (lf 963856091493089308))) (node (node (lf 18143888236557) (lf 98963160662068) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 1035947769519194202) (lf 4362592289) (lf 4362592289)) (node (lf 2040053) (lf 7010501413119470108680) (lf 2040053) (lf 2040053)) (node (lf 105562176831552) (lf 882795691481792544) (lf 105562176831552) (lf 105562176831552))) (node (node (lf 1026915284114751620) (lf 8456339510) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829040083011) (lf 1130507970007253012) (lf 58829040083011) (lf 58829040083011)) (node (lf 3522841) (lf 6051198665889813790732) (lf 3522841) (lf 3522841)) (node (lf 6862963500321660567580) (lf 7969876236634862157862) (lf 6862963500321660567580) (lf 6862963500321660567580))))) (node (node (node (node (lf 1335429) (lf 837755296490635292) (lf 7969876242132420296752) (lf 1335429)) (node (lf 3825524745) (lf 125352782102582) (lf 3825524745) (lf 3825524745)) (node (lf 7449731143) (lf 1130525562327777302) (lf 7449731143) (lf 7449731143)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411))) (node (node (lf 81000834017453136398098442) (lf 810742494550982700) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 9150539929242110165056) (lf 16040468655) (lf 16040468655)) (node (lf 1558295504352788506) (lf 1130504673351368752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391845) (lf 8191048004439824875540) (lf 3391845) (lf 3391845))) (node (node (lf 1543675913) (lf 1026915280154820652) (lf 1543675913) (lf 1543675913)) (node (lf 8120639541) (lf 1117012562409111628) (lf 8120639541) (lf 8120639541)) (node (lf 8121032805) (lf 7305577260705321746440) (lf 8121032805) (lf 8121032805)) (node (lf 98965375221812) (lf 6494001593950499291158) (lf 98965375221812) (lf 98965375221812))) (node (node (lf 6375596059) (lf 981883683269722164) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1130493675550572552) (lf 14161633475) (lf 14161633475)) (node (lf 136905708437720) (lf 7231889363602151653384) (lf 136905708437720) (lf 136905708437720)) (node (lf 9060728904) (lf 7305658340891777351716) (lf 9060728904) (lf 9060728904)))) (node (node (node (lf 2483101701) (lf 837755299711893532) (lf 7969885260326791331908) (lf 2483101701)) (node (lf 25841543503907) (lf 102259682246714) (lf 25841543503907) (lf 25841543503907)) (node (lf 1531272257522516036) (lf 1130534358689366042) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3408183) (lf 7969732107153134878732) (lf 3408183) (lf 3408183))) (node (node (lf 1140957193) (lf 981879282806997036) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 1116998268758081600) (lf 105564995961004) (lf 105564995961004)) (node (lf 1818840) (lf 1130534360702631992) (lf 1818840) (lf 1818840)) (node (lf 3482023) (lf 7231862348601457147924) (lf 3482023) (lf 3482023))) (node (node (lf 5973155873) (lf 98964502659124) (lf 5973155873) (lf 5973155873)) (node (lf 105015911276699) (lf 8412697198885266473044) (lf 105015911276699) (lf 105015911276699)) (node (lf 16040911023) (lf 7969669054559328321544) (lf 16040911023) (lf 16040911023)) (node (lf 117656804573238) (lf 855766399552307222) (lf 117656804573238) (lf 117656804573238))) (node (node (lf 2885984291) (lf 102261695397942) (lf 2885984291) (lf 2885984291)) (node (lf 125358554259588) (lf 1130534357481406472) (lf 125358554259588) (lf 125358554259588)) (node (lf 3187075) (lf 828737105206640648) (lf 3187075) (lf 3187075)) (node (lf 1035945571368353878) (lf 7969822192339821985828) (lf 1035945571368353878) (lf 1035945571368353878)))) (node (node (node (lf 188423) (lf 1116978477548503068) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 963872583295090746) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151126) (lf 1130496975964553252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293511) (lf 7453313345080875483148) (lf 3293511) (lf 3293511))) (node (node (lf 12013756563) (lf 864785694911365164) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112755220) (lf 1117009263874179144) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1603336999258325028) (lf 1130534361642156102) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539327) (lf 855765300040679444) (lf 3539327) (lf 3539327))) (node (node (lf 87421711769747) (lf 954862082686779444) (lf 87421711769747) (lf 87421711769747)) (node (lf 96114251522628260181950494) (lf 981902374967394390) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2007219) (lf 828737101985218568) (lf 2007219) (lf 2007219)) (node (lf 102263641948218) (lf 7010501423015074758682) (lf 102263641948218) (lf 102263641948218))) (node (node (lf 6778363941) (lf 119852807815222) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745223) (lf 1130525561656688652) (lf 57730333745223) (lf 57730333745223)) (node (lf 3162383) (lf 8191246156226359771144) (lf 3162383) (lf 3162383)) (node (lf 1117018061242564708) (lf 6789194543922755797030) (lf 1117018061242564708) (lf 1117018061242564708)))) (node (node (node (lf 221195) (lf 8486466129995403804700) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 981890277923422272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973401673) (lf 1130512369261789222) (lf 5973401673) (lf 5973401673)) (node (lf 3424597) (lf 7010438369321756573716) (lf 3424597) (lf 3424597))) (node (node (lf 810733704834072708) (lf 8043735273822407524396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104703966975552176150) (lf 126452293746760) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 108203214755541699262988326) (lf 6272523563778688778248) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 85769020735495) (lf 738672804677025814) (lf 85769020735495) (lf 85769020735495))) (node (node (lf 1279039888305635340) (lf 8043735278220454035508) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115624272048) (lf 9150621013826612281444) (lf 106115624272048) (lf 106115624272048)) (node (lf 2023543) (lf 7969732104954111623176) (lf 2023543) (lf 2023543)) (node (lf 105561572507655) (lf 96764002959392) (lf 105561572507655) (lf 105561572507655))) (node (node (lf 1368103) (lf 116555346772022) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1130525562193559572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3277083) (lf 7010429357724455305228) (lf 3277083) (lf 3277083)) (node (lf 7895981168451274506268) (lf 972868785957175334) (lf 7895981168451274506268) (lf 7895981168451274506268))))) (node (node (node (node (lf 1335431) (lf 954848888547098652) (lf 7231979461982978293816) (lf 1335431)) (node (lf 7046832165) (lf 8456585270) (lf 7046832165) (lf 7046832165)) (node (lf 6107603027) (lf 137999044313114) (lf 6107603027) (lf 6107603027)) (node (lf 3326251) (lf 7453178237092054122508) (lf 3326251) (lf 3326251))) (node (node (lf 94567463469188) (lf 7822230229749414133804) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819226791) (lf 9150548936441364922432) (lf 12819226791) (lf 12819226791)) (node (lf 1126021967331868826) (lf 1130514568956166192) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3539301) (lf 765693303332274196) (lf 3539301) (lf 3539301))) (node (node (lf 3825475607) (lf 1116987273641803820) (lf 3825475607) (lf 3825475607)) (node (lf 136902151184565) (lf 1117018059967332428) (lf 136902151184565) (lf 136902151184565)) (node (lf 61030076604459) (lf 666607518621007880) (lf 61030076604459) (lf 61030076604459)) (node (lf 981883684142137396) (lf 7453250300183650320406) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 10671579287) (lf 1035926877456089140) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 1103483072902791176) (lf 46734412128323) (lf 46734412128323)) (node (lf 2056411) (lf 8191120055436793167880) (lf 2056411) (lf 2056411)) (node (lf 125353386082380) (lf 8781397866791225835556) (lf 125353386082380) (lf 125353386082380)))) (node (node (node (lf 9463472261) (lf 8043645193033766928412) (lf 999906876395864132) (lf 9463472261)) (node (lf 58827831861283) (lf 1026922976333332538) (lf 58827831861283) (lf 58827831861283)) (node (lf 1531272257522401300) (lf 138000520839200) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3391803) (lf 6789149493632830849036) (lf 3391803) (lf 3391803))) (node (node (lf 3288473609) (lf 94566456148012) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 117653516157000) (lf 3959873587) (lf 3959873587)) (node (lf 7181492323) (lf 1130522266477199422) (lf 7181492323) (lf 7181492323)) (node (lf 3506547) (lf 6272640663966070390804) (lf 3506547) (lf 3506547))) (node (node (lf 10330573028833030733832) (lf 9150422829054728552500) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1126004372998078618) (lf 8486529211176512684116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1958065) (lf 693629111553441800) (lf 1958065) (lf 1958065)) (node (lf 126452897726518) (lf 891795196571336726) (lf 126452897726518) (lf 126452897726518))) (node (node (lf 11208532131) (lf 105558217064502) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1103466580496564236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3260675) (lf 7969849198544423469064) (lf 3260675) (lf 3260675)) (node (lf 1026940571136852058) (lf 7969849213937586257956) (lf 1026940571136852058) (lf 1026940571136852058)))) (node (node (node (lf 1237127) (lf 1026906483658948636) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 981886981804605498) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122610110881943) (lf 1130507971080994852) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490121) (lf 855760901994168332) (lf 3490121) (lf 3490121))) (node (node (lf 3557007381) (lf 1026915279751938092) (lf 3557007381) (lf 3557007381)) (node (lf 1098979476296319140) (lf 117654858416200) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1099008066820260036) (lf 1130534361910591562) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 810733704162213916) (lf 7969885233938512265236) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 120409073868947) (lf 1035926877187407924) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935583406) (lf 9150621006130030886998) (lf 105565935583406) (lf 105565935583406)) (node (lf 2023603) (lf 909801896485847048) (lf 2023603) (lf 2023603)) (node (lf 102263910547514) (lf 7305658335394219212826) (lf 102263910547514) (lf 102263910547514))) (node (node (lf 125905692565667) (lf 136347495497782) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1130488178797658132) (lf 48933166948361) (lf 48933166948361)) (node (lf 3293455) (lf 8191264170624869285896) (lf 3293455) (lf 3293455)) (node (lf 136348502524010) (lf 7010591501604692099110) (lf 136348502524010) (lf 136348502524010)))) (node (node (node (lf 1269899) (lf 981870487788011548) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1116998268757803072) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 137999850209318) (lf 8120901717) (lf 8120901717)) (node (lf 3359063) (lf 7969669061156398088212) (lf 3359063) (lf 3359063))) (node (node (lf 7822230220957683957892) (lf 954857687458938924) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 963886874261880908) (lf 3825655861) (lf 3825655861)) (node (lf 135805189808295) (lf 7969624018563054534664) (lf 135805189808295) (lf 135805189808295)) (node (lf 837764098019508268) (lf 855766396733489174) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 86321998758028) (lf 9150539922645040398388) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 1117018060370149476) (lf 1597507) (lf 1597507)) (node (lf 8523800663) (lf 6272640657369000624136) (lf 8523800663) (lf 8523800663)) (node (lf 9328754760) (lf 882809985133166624) (lf 9328754760) (lf 9328754760))) (node (node (lf 95668720124038) (lf 1026938369496236086) (lf 95668720124038) (lf 95668720124038)) (node (lf 13624688778) (lf 137998775877654) (lf 13624688778) (lf 13624688778)) (node (lf 3490077) (lf 7969660049559096819724) (lf 3490077) (lf 3490077)) (node (lf 9150359765465805717532) (lf 7969786166841337839658) (lf 9150359765465805717532) (lf 9150359765465805717532))))) (node (node (node (node (lf 1597579) (lf 1035913683047727132) (lf 7969903268128231079992) (lf 1597579)) (node (lf 3825606665) (lf 7822284280641524072506) (lf 3825606665) (lf 3825606665)) (node (lf 14295916739) (lf 1130500273828397082) (lf 14295916739) (lf 14295916739)) (node (lf 3309873) (lf 855760899175350284) (lf 3309873) (lf 3309873))) (node (node (lf 385055) (lf 810742498040643628) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 9150566950839874437184) (lf 1450033) (lf 1450033)) (node (lf 69825364451415) (lf 1130534360165761072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359083) (lf 882786895388737556) (lf 3359083) (lf 3359083))) (node (node (lf 5973155863) (lf 98960878780468) (lf 5973155863) (lf 5973155863)) (node (lf 16644513972) (lf 136347495776332) (lf 16644513972) (lf 16644513972)) (node (lf 1941733) (lf 6124994647185017716744) (lf 1941733) (lf 1941733)) (node (lf 98965375664180) (lf 7231952421693516349462) (lf 98965375664180) (lf 98965375664180))) (node (node (lf 14966579351) (lf 1116991672091082804) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 1103490769484300296) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523735135) (lf 7305703361494888349704) (lf 8523735135) (lf 8523735135)) (node (lf 963886877550231636) (lf 7969759141945038684196) (lf 963886877550231636) (lf 963886877550231636)))) (node (node (node (lf 10000375941) (lf 864776898818342940) (lf 972886378143219782) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 102263037689914) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1098997070630109380) (lf 138001997414432) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3522875) (lf 747674510937079820) (lf 3522875) (lf 3522875))) (node (node (lf 1812127763) (lf 837764095804915756) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 7114162248) (lf 12148170899) (lf 12148170899)) (node (lf 15504007363) (lf 1103500669115629636) (lf 15504007363) (lf 15504007363)) (node (lf 3424633) (lf 747678908983590932) (lf 3424633) (lf 3424633))) (node (node (lf 32437539397651) (lf 7896071253637961613364) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 9150621005030519259220) (lf 1564735) (lf 1564735)) (node (lf 811091) (lf 7010456377123196321800) (lf 811091) (lf 811091)) (node (lf 136348770959414) (lf 765696601867157530) (lf 136348770959414) (lf 136348770959414))) (node (node (lf 11476983971) (lf 1026926274868150326) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1130494775330652172) (lf 127008023044291) (lf 127008023044291)) (node (lf 3449251) (lf 7305793433487435923464) (lf 3449251) (lf 3449251)) (node (lf 119856096428122) (lf 891802893152731172) (lf 119856096428122) (lf 119856096428122)))) (node (node (node (lf 139273) (lf 8043735265026314502172) (lf 139273) (lf 139273)) (node (lf 97318390292621) (lf 9150620990736868098106) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571270) (lf 1103503965503078436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3342667) (lf 891789699013197836) (lf 3342667) (lf 3342667))) (node (node (lf 83418980840616371454885892) (lf 94566456295468) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638441930791) (lf 119853881704520) (lf 34638441930791) (lf 34638441930791)) (node (lf 1099008066820014244) (lf 1130534363252768862) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 864776899690758172) (lf 909808495569223700) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 8043618171440365453450) (lf 954862082686812212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015844126878) (lf 9150612001129799385178) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859795) (lf 6125057697579801018376) (lf 1859795) (lf 1859795)) (node (lf 981890281211904064) (lf 7969849208440028119066) (lf 981890281211904064) (lf 981890281211904064))) (node (node (lf 125905692565637) (lf 119852807847990) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123517960) (lf 1130496974890811412) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 3277079) (lf 999873891047030792) (lf 3277079) (lf 3277079)) (node (lf 136348502573176) (lf 7305766428382346068006) (lf 136348502573176) (lf 136348502573176)))) (node (node (node (lf 24740152582149) (lf 9150611967044938924060) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243499) (lf 981890277923455040) (lf 4228243499) (lf 4228243499)) (node (lf 16711885015) (lf 1130507971483648042) (lf 16711885015) (lf 16711885015)) (node (lf 3440987) (lf 6125012668180596998164) (lf 3440987) (lf 3440987))) (node (node (lf 3691241495) (lf 963864885371519020) (lf 3691241495) (lf 3691241495)) (node (lf 466999) (lf 116555346772044) (lf 466999) (lf 466999)) (node (lf 1108012517094375590) (lf 5682263782215928414216) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 94567328989228) (lf 82470351667222) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 10537304204) (lf 8486466143189543338036) (lf 10537304204) (lf 10537304204)) (node (lf 6644359235) (lf 1130480481410842632) (lf 6644359235) (lf 6644359235)) (node (lf 16712130791) (lf 7231871349203642138632) (lf 16712130791) (lf 16712130791)) (node (lf 119856096297032) (lf 107759119400992) (lf 119856096297032) (lf 119856096297032))) (node (node (lf 1035923583015338118) (lf 117656200593462) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 182524098199620) (lf 1130500273559961622) (lf 182524098199620) (lf 182524098199620)) (node (lf 3244321) (lf 6051207673089068548108) (lf 3244321) (lf 3244321)) (node (lf 810733699934355484) (lf 7453340383171314171946) (lf 810733699934355484) (lf 810733699934355484)))))))
set_option maxRecDepth 524288 in
private def p29112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2842e785af8b5e17ec0d450fd8b3201ac03780711836319c0cc90fca26b02dc5c88055226944f62d98bfb186604540868b9117ba44ee02a90d8a273165c205840f226f31c48338c6ea1f3013c05090f9020544d605b80b3172242f45df5133858e424419551318d9a18d2897c4e509d23332896c597225701ec1fc5129817202dc5c65127955e44962d48ab0a24706140c58c16977b093c5de512198e213a466145c78d8e171a88fc597183630a42749067184d298e2d48a62a23b2f1c87d8bcea18f1514863868ca237167c5b551198082024a88bc6c70c2144560c181670142022c889c5cf0d8a1712888c057221f0194886c037007205f2328c40b081e330a2dec651014216f42ec510b8ba60282884c6b90c95441e028805318dd441664a910389d20dec1de510180ea165c1fc50ff86f611341de50fb8b2e43ea87ed0970526008412550fb88ba12aa872c5970816103c64b9067192942ce03b90b2a163419c664461f8c3e0282483c063007200ec5ed45b38bd2439487090c5052e01642cc859706be07dc0518181034206640078025035606dc0bd83fb216216cc61b8c1f1786314463d8c9b192e059c24382530fe116ce02790fb120e16cc12782511779241e027890718b943ee0bd85971782313c60e8c35190a322412a8167090e1fc2858c19d014643148588bfca1cb0a5c02c90a121c943e62ee86b90ba5187e2eb82a70b7716ec30f50f780c62e2287ad0f51856064c5f950f58316063c60750f38a2e302a878c06f00e23072877c527113943b601b805900c5439687290e8a1d716641ba8356a1d30a5c873c05903ed43962cd829700ea32bc135800f012d17be35485ee920f085412785b300c62e8a2d9c28100e2165c2058517120e08ec30885b30ba2028405c8c17090e3112860c29721a942c601090cf004a165c0d0819d07f62ffc5fc8bf31816303c1278517090e241a657c59921c917a62cd8599216217a403a90c121a60a5c657826b21cb06fc1254cafa182434c8718caf00b231942f48219217a2eba871c59906da0d5a869d0c118ca17a463c8205175e432e01b9050a18317a485882630082327c86580a721a631e410590c0a1a7432c868c0ab014e4282865cc4921a602a486590d1175d432e86980a92195434686885e8a1a717a402090d320a22eba2f4d0b10b3617a403c80a321ca09ba2f4d0b11892166c2f4826f21ca06746098115021a438a872d0b121c23124146859906b60db465781230256438e5f88baf008a414285ac6c70bd517a65e890b121c2312405890b5051a01b412685990b2e09741258c65004200940df803518f2433c6178167011217142d785e921c60d6c0d0819d07f6337c6098cd7017e121c0a450e398ca42c4870836d040632ba870c59b0b3209b413880790526437286fc27121bb06e412550db8d8e1742858d0b11892429c657812302562fc45d790d98072018a86bc07702b942be857816700ea2f42866c59906ae0d7c1468374a16342c402a80a9175e434c62450b1a19a42c464f836d055d42c68628c8d2162093c632825117a2433462490d1175e434e86a819d21a543562cc835ea1a7045460950d18082018a867c199212d433685890c5191a02ac1468c9f049e09446328bd10082312486090cb824204545f890bb182543060318baea163166485890a721960d7a858d0c12161432e14b828d18f2327c1058201175e3194864c03b00c542c62cb86fb0ab615440d0819d0332337c60990b119ae419c6678465089a23e2863c6cd0d6143162cc81ed80f207b2861c07b07f543062cb80a30342066466f8c2f217f121c1fc8cd6a17b00dc03150bb8182041285cc599216f0a341af50b38b32165c85941ed8526091a0f2c1e5001e07b285ac1810b32165c0c18185185e304c03b90b381920582858cc2f189242bc2cb84870fe205ec0bc803f012d42be0b1816502ce2fc45e890ad807e024a855c597081a1024854cccf20ce335a853c599014e02a41af50a580b2428e14b90a1836e07da84fc19d020942762cd85590a9200ec01e84dca137004401281e2a13300f482850978b32165c1acc07702c10d5e1ac80ab06ad18ce14d85308b87170c3195091a12218d284ac1c103861592311c6c90c45424e0dd80268c5b1b3431650918d9a1882847c4170861423608082ec8d6b1ad42a2466f8d8219ba2f2c5670b2117062e085e4a11701842378d2e8d07122c19586830d1618f2844c66b0cfb1b3433e458f8ace163a2dfc67b091216fc33f50878cd619de3668676a10b035c16450838b320cdc19c82c10489420616485f50c4b1b04312507f86e641f615580aca0f710642455079838a0a5412250778202113a83ac5590a961672839c291048941c62a9854b0902163a837c46920db1054217506b801a008c1d35069866e0cec03c81b905260912833c07b07120fea832c0c101dd418e077802103d10cee2cc833aa0c3193482fc6a90bbd06f615d82d6837706ec0de8564a0bb016c1e0505b85aa03ba342c6c50d0916562b38594a0b3166453250558aa2118482a50579746121c5d450558b3229321fac07b07060fd2829c0550785414602a8064a09f07840ec8026a09b1af4347c6c90d1d412e1f4848e8d971b34365504981a2056a823c55f0aaa13fc27c829903ed411620f8421004d07fe0df829103fd) (ReplayFast.packedGroup 6 0x1d3c8c1918b067e18d44a38c168c6b16644d78101149a03ec2ad86350186425c0cd863f06e118d631a85990e9e2f741b98bd9051604540fb8b830fcb003c03346358b3224d44d78101149a15242ad80d501b6291c220847d0b230c7c1b8415d8b3205744d7859105fe18d48cb8c23194603ec8cf85970b32294c82c855b0186425c0cd8cb9093e293431fd05508fe0c7a31ac15d0b32164449a89af05fe1d3c3a883570c6a1f940cc835f052e0a345f2863f1562323c1008c5497cb16640ae89af0b220bfc49a83570ea21d3c31a91b30fcb16645eb817901ae20ba31ac59b22ce30848718c1f0c6a30640e682010fca306c1358297195d18d68b390e3183e428c0228c1b041643da2c8c59902ba26bc2a4855d0b220b5c16c91a50c6a0bec611863f145118d62cc874f0ea2469a2c8c59902ba1d3c3a89195236a15242ae82db0b320d5c8d991a882bb16648c2815d1386164431a836d2362270c1b68c17235a1cec8b68bf3128f01a48c046358b22057439d85490aba18d449582d705b2469402291672146306c10786cfa0a22e2231ac5910616464c5f28c3a8b2305748c29177232e05742c8892b219a1b3a2c8c2f102ba15242ac859b056a0cac31a86cd0c420b1c0e481d109b2282a0aed1850b320adc2c881c902ba0d5c63582f1233a44cc4a3519d98d6465c866c2d5233d31ae17f8ca282bb16440ae863f06e12ac617f8c6a8c7f429c1ba90cd051a06640ce8c2117e60b8c8508c1a82bb16640ae836d235e05748538591039206640ce8c1717e6043408a89071711057631f8591232e308c8cd8c91187a467403b85970b320584558815ca33b0724053919d022a241c5cd4ab1804200340618ab103c5466e14f83728c7f164416a863f23692ac6131817e8c7f16448d9863e8ddf1bbc634463f85aa46a22c8d1850a9215742c882d705b618fc367916706da1d9e60c8c1f042e30b2367c55d0a920b6c2cb85991846315c03b80c302be425c07380a700c62e6c10e8cba8c7f0c842cc831706ae1da43b391a7184516468c285490ab2166c2cc82ff0b220d5c4a38c5703a213645524591956215e415b85490ab2166c2d4863f065618d431c86cd0d82188431882c705d6074410382010b2213645b945918a9215442c88cbb06da327231fcab10b52266c2bc82b70ab2154419586390c7e1b0432286310d9e0bb417580fb03de07cc8cd89970b4e149427d519b8b2e262c2a8855b093a127c8cd898095630adc8c285490ab2166c55891a316fa0c048db899d065618d43668621234146de3ed87dd0a9215748d2919505b646a48d991b5a33e465a8d9c59906da46c60cc91af86be46b614d9156a35704845c351a997ae305c09091431711465606a91a71846465460b811521b22e228d3c5970b32030c8b3815f232e039c61e8063022a2e6a8d2c5490aba46928d1c2b705fe468a8d2cca31842459c16c51a3a30a2ac42a4855d0b320cac31a86cd0c42468c6518c210332459c1af82d9052e0a344ce8c6b191e080416351a38a9215642cd8317133a468616381c903a213645ba5185a30a16641b083570622328c8cb80fb184615442ad83212342127408085ab23362d6a8d0c0770b2e166465c819b02c2030c8cfcbe7233b043461e519b88fe118235fc6c10d7d46662eb80a0a32f308c8598c04a32b46540ce90b3020a03045eb519597e6459c5e95193980642cc610466d8d9219b25f2c117021a30848b38be4a3230ad4164518f856a0caa8c3c24b18fd460e1b08599230e460c82c518b8b32462a8c6c47b0881462e8c38a28a313166445f8919068e22ca8c3d18706820d1c5585187942e0d0c4e151858b56285a8c1c345135d460608a8b88a2ff0ad4163517d996a102c65e517980ee16648bc517b8b52266a8bcc249048e00840559096a2ef0dc44e151758b5a2df2859c197216545ce03b85970b32030c0ba815ea2e30adc1a3832aa2d704540878bd8a2cb307428b8c28a28700ec8285057a0ae2e2289bc29f06e944d6484849f120143ae3f2829f21d5448e1118c768fcb450c14f86ef22d61f9414d916d2246431487885970b32429c1ab835f06c206848b28bfb18ce44d463a804f04ea187c2068409226d45960fb800f036e41448b28bad042a318a3f2c29b22da165c2a885990ab605e48b8805906be07f40fb80a3034213d40078465012645443fc87f10fca1fbc080849f181d45c65fd8c3322df04345ee516d8b3206741af516b853e1bbc14d859922d306641af51678186433a8b2c21704462e445c781b722b942b605190aca2a345448b28bb302ca2ee28b2c16b02ce2f5a8a8cbd9182e05a45dd5143a2a2414400680390076450c84f820122c72f6c0868bf8a2c304345c1509f80ae427a8afd1491869457616a81e2a1ab0a6c86a515b856a44ca891d12317e6060c5fb5159853e455a8a2c0a121b61842307c6c50c1d2ef68a28bbd1781455e2cd853aa2ab015403451538816015489690bd17954546105820d1759453e08a8c0aa29b0454604514b8b2e32148338c82a29304545fe51478402082c5c7514584aa09446275143807645061008c30a27b04845c450fd8b2e2e8c8338ba08ddf17a413d85b30b3244d487e913d00ae06741ab835f06c202941498c67020a42cc60d8c33030644e42cb802301820fec5ee817918e2059428b86ef227f)) (q (ReplayFast.packedGroup 6 0x2d405b80af182e30f46228c49186e2eec8669101186a311e62083270a2e121c5294c11988e30428d6c4872237145c88d51ab988e067c608cbfb042630428b6c5970816103c8b651a9849a091a8cac51718fd311e08a8c47232946960d08c3c8d671b243598544a347093411c4c478426311a8c1c5970b32460c1a0834514ad461e2cb8599137a2a841a38a22a30b082c8bbc2131939416e022905a86970c9c1a54cb78156028c2cc81ab0362461a5ecc4ad196d2f5e015816701111d3e646905518c918162988c9e87cf0f9c30291950156028c2cb905923462f5c3a7840908221034855853109ea0fe46614bd780e201b40398bc1220232123a7d0590c0a45dc302819921660604051804d0b2e16648c2811b0e9e045461d8c3d234a2f6413f802b018602840af85cf02c61b142e28089049a094c5eb8c30a30b017405a9129015e461461b51a784fe09d464851a5977645cc5ec5185827200f405a8bbb220246146204bd7836e2f5c8ae51a38c0a066c8c951a18156101c2058cc919be467e27a8530a33b145c6695195822a30ca8c4c2871919461628b9188a30304546205177822a30d28b7c1151891318e10a822318c518168598c110c0a088c5ff4a4d879a0ee2302d0b307ce2fec053863f17f2087460843e7827200f40cd81992166060405580a3009a165c2cc8a4d230a2fdc6028c0f016a0a0c8b7919522ee46040508bb50b9e17442e9802b0d8a1b1c35c85c50b6218141028bf920aa2ff40d883e703ea057c27081630a62022460982330b4a26ca8cad0b3230a082c5ff5193822a31128c6c4112155462629b8c48a30b084c08a8c46a307165c2cc8a09068626a28b6cc4120ce30fa526d16d033242cc526820b22d12936859819b181e45bc0cc8c0505062fdc05a8139007a060405580a3009a165c2cc91770142173c36285c523022ed4015874f17a6030c0af8163011209341fc917918162ff428b8a4c87cf42cc5fb80a30b2e008c05d80c307f6001c5e98c0b07ce05ac0455181a1662fdc8b9812117a545de038806d17fa43345da516f8b2e10242068c0b20ce30228b6c19905ce45ae08a8c3ca2d332441738bfea2c716641469168a1bb460c51450db800e028486d85b08c2b1a2430a4c518b32314463d807921b944f689e8c2ea0ab06e482a513d864e3232899c3fb192d444e0dc826ca1ef0a2463350cd80ea166412f8246a147444c05050a18ba2028284ecc7b064e324282cc0790a9141562cc807904ba09223a7c10f0e9d1f6e52387da995f030484f4c8f864e051a635c3270471315602c863e981b01c411c4bdb97ca02825ebc0770b2e1664006804500822ac2531c289049515262cc85488c6f1b2431b4a0ba12e030c859916b17a61d3e0908bf68b9b185434485cc8e7701d413191188c6b16a44ce4549837e0a44125415d81ae036c432403d8a9215740ae86350e761d3c5ed8a0b17ae05e401e83471116035c090899d1712432416d403d82ba2f6c505874f17ae18d401e913c941705745ed874f0c6a282c5318c0d007a45ac5c14c0d82ba18d43a78bdb021a298e5058a172166460c8c5833f14c642cc63545b98c2a001c34485b8941742cc8c1918b067e0dcc39d85490aba0d1c6068c5517f618fc16d8a0b17f131568598c0d191e2f4c1a380772306462c19f83730b2e1664657815f02fe310c85980410e763152657d0b317a601dc006814f1886222c0b58bb504c6024a647d0b3181a31ae5e9873b212e003462ac0632355310e5fc8207182107de14581f6981b42cc173916f068e460c8c5833f06e61cec2a4855d0c7e0b6c4ce8c0d231207348b14c0da3060ab48c5460b8d5e182a5edc74f02ba18d439d918323160cfc2a4855d181a0d1c1b98c1721662fdc1738c330c7e0b6c6188a0b933a07341568918807b1cec2a4855d0ab6018c01d803d213a0b6c2228a0b125627bc0e880db17b5303639e874f02ba18d439d85970b32305c5ec90b317ee043c5c68063001a00dc558c17f02bd1d3e0ae86350e76460c8c5833f0e9e01dc85991730186425c055819b128e3034621811500c2311462a8a170b4a2ac46244c55868e2bca621d18323160cfc1b9859b16fe310c1738b910c7e32bc5c78b9304de094c8c44c439752460c8c5833f142e16945588bae981b2e1c0308af3068e27525f2c6a90ba9291e5238bf7025a2e1a523c11d02322e323edcc0d188604545d3473b8fb60d1c39d474f8e9e2fcc523913b1711291e08a8c16928f029c86c474f80ae0304082819f185605748c1918b067e2ac461780690b4a2e240308af28c6b05748c1918b067e166482c874f0c6a251c5f98a47018204140cf8c6b1855291e31a894717e62f5c6478c2b033e16643a78c55148e2f940854c558b3205e462a4c8f928e41640ae918323160cfc635c5a5156230ba62ac0d9105d2f962a4855b23192ac629b8372928f42cc31a905902ba460c8c5833f128e030c84b8a6386e6066c60785a5149b14dc60949478b3241642a4855b128e11042408a62928f42cc31a8bd30b3226bc0ae8a47149a0b7c4a380db1269251e31a91930b3241640ae9183128e462a526c599148e42cc31a8bd30e9e05748c1918b067e15242ae8bfb01b624d416d863f06e518d60ae859920b2460c8c5833f0c6a0dc44a3c31714c518fe14590a08c6b16644d7815d05ce) (ReplayFast.packedGroup 6 0x300e8e28a4d20b202ac8db8c0317f2067461d4c03a36e293430291c5234208f41f3905921e2060402680a12246438c0ce8c02a247175435486870ba21b1c32c86110bd643c40c08597229e052c0a4800322460c9c6598cbd20ce46ec65a51238baa1aa43439122a29f06040518163224642bc8a78c3d02ca059c5f38bc5007e02528a7c5970b320c9c5e38a5714a6419c8a6c5a5233942be6248cbd215e0c9c126814d000208e2891cc7f1912471c64645d98bb20282879c3270b3246b262dcc0f090e302a5f7ccdf090e42a211ed1c5149a02ac2cb8bef0342067c5fc823d1982419c8cf90ad022a316a856cc130816302a660c19f22991cee82c8c83233e1cea5fccbf904fe0a04659919f19792fe682c8c7f1906467c8c4423d847a2fbc0cf81a1238a0f9c526905921e20604055804d0b2e02842e886c70bd618445fc9067233e323c6608147000202fc11f90f3182533065f78c8f034212741938cc11879323e5269059224630d25fccc09190632cc05f8c8e847b2fbc0cf823d23822fe462dd16d18912fe68e28bf9081644b48a74bf9828616648548beb87d60f8c5204bd38d7216d239dd14b0816323211ecbef033e06845269059238208f41f8d189239108f65f7819f2382050c0b191c50c0a0f9c526905921e20604051804d0b2e02842e886c70bd6184432c915f178e419c39d8c49234a3104899851707e208f4043824d01322eea39dc14302c6067c30283e7149a4164878816502ce04545e98bb50e762fe25e3c163187e05940b38beb178e1cec85691a318b5457e526905922bd2fbe5f791cf2326303a8e7cbef0b2e121c8a69067229e31028a6d1c52299470652691c50156467c8a6d14d187d2fbe5268605238a468482c91cb07ce43c40c0804d0b2e06748e6832704fe02845f785d10d8e17ac30891b7028e000411c823f049a47046648cdf20ce46728e0c3e7149a41648788181009a02842ea86a90c82471430280ab090e42a42d291c1069946862cb8537231a33248d091aa97df058c5269059238a472c0ce91cd04fe0c9c1f390f1030201342cb80a10ba2175436386a90c2219048db91cf1992337c622906702ca059c6698bef179e145c856824d0479473e8e6827f064e165c24390a90b4a0d340d28c3f20ce311a854c597215147362cb8cb31972419c2438cb4a397452c2438c88a39331fc1408cbc987717a4140915e980730ec08a8c02a38f16942504bf997fa2ed45fc90ad234706bc8d151c5a36e29341d880ab014e15642a891c389f207f28e0c361055d46fe526905907ce46f601e9165185d46ee28b83f2a36746cc6445123949a416489151b98b2e1694243887aa31309fc8c451b78a6e18128dad0e3033a30ee61d811b17ed305e8d28c44980704ac6014605982e1814648819d186e04545ff4605949a305c05580a30b2e18148728c9f233e325420383f9192d18165269059182e31ec1f38c1f064e02ac2cb85990c0a32548338c97233e327c8d6c5170b422992899c27f064e000c002814d07da08fa302c3e7149a41648788c1718f609fc0c0804d0142174c35c864b0146165c64e83d30c0a0ee41bb837b2265181605584e109c618128d5d06719a545262d58b6aa247067c8a446518ca2333c2038cd6a1a332e40cf8c04a17f173c05050b18446322a855c22319a9330665c819f190304546024c6386c60c9c45c4c61a34e09e463f4c17949a43446314a4d982e29348918c68949b14dc5264c51816e14dc61b4c17949a082c1098537193930462cb8409081a32d48338cb2949b30440ce8a4d17af2f5c142828718d92f5e63c82831979293660b8c11033a46ac05580a30b32293463c8c49197a337c5eb8c8d049606e41028c6497af0f9c617806f0302013485580a10ba21b1c30885eb0146165c19381b10472093485790bf0295293660b8c11033a46ac1f3859717ae31d465c8c2b18a232241938a4d0816103c8588cd2949b314464481b107ce30ac0378181014601342cb80a10ba2174c36386b90c22192c11f851719a6419c1fd8cc906ee0e0c2748a4d1981314605580a30b32092c0dc820518c12f5e60b8c11033a0604026859708222f5c1b991ad236a01bc05085d30d72192c6408c51186631b46388c690b4a46da628c0ab0416081462851b786c6121c55051b587ce447a8d6cbd707ce46b488fcc1b0416307a5ebc411182e0f9c0c080a3009a165c5eb803d183646d48788c1d22ca028428b906707f6174c88f8c2706ee0e0c35c8c250c9629328dac3e7183341541028c1897af104460b8c11033a060405580a7014601342cc806f0142174c2ea86b90d52192c34391ad19022f5c61e8c41186a1694243824b094a0084224810897af104460b8181009a01bc05085d30d72192c8d68c810baa1aa434385cf0d8a1714608819d0156028c2cc91b70b4a46d42438c85048e43341268bd7179546de03780ab0146166463f8247219a09345eb8bc4a36b060425051b38b4a121c25051b18b2e31fc64285a5090e2d9a640c0ab014601342cb859907c20fec01283770706092c6408c672362452a8d6c411182e0604026806f01421754354864118220674051859707f246b28d8c4e9149946b60c08597188e46c48d68cb4a363169419383670699311e2cb8599188e30f28d7c51714a5305e608819d23560f9c05585970b32))) (q (q (ReplayFast.packedGroup 6 0xa1c0a0802f0b2e311c63990f3198643ec60584ab08aa336e08e8cd098e7311c0a08cd918e60a648cf8537192a088c6664cd98b2e00bc2558ccf2172115408e8cda98e7165c0a0802f09561124143827f064e31cc52090b9230a0a3c66c50b9999e43ec6094a41831a01bc5204cd9805e166429b8ccf00b643ec0568c1319830b9c3914c47850e09fc037818d009a02842e986b90c9605040178597188e43cc2558449197a45ac1dd4cbd87a212b46684c479982311c143827f00de063402680a10ba61ae432585d10d8e18442f58141005e165c89990b9053232f42554cc19982318c143827f00de063402680a10ba61ae432585d10d8e18442f58141005e165c89984ab08920edc1e983d1095a3362660ccc1051642e4623cc4719ad42e6143827f00de063402680a10ba61ae432585d10d8e18442f5814122660d92660c3b10ab215446608cd719bb0a3c11e4cc1850e09fc037818d009a02842e986b90c96174436386110bd60504017859722660d94255828f197b112466e83b6990f0f4466d4365805e01342cb84ab08920edc1de83d109c214c465e4287a25a0504017809d06ca0a1c328840b21f64604856428786ca0a1c0c6814100de00bc02685970142174c35c864b198241646428cd5190643ec5fe84ab08aa04746434cd5a0b20dec017804d0b2e12ac22483b707a23352660c365028242e48ce919302823304639c02f0b2e31bc87d8bfb0956115408e8c72998300bc2cb84ab198243ec22a820b2347326408e8bfea3270a1c0c68c6300de013405085d30d72192c017859706f6464c2558449076e0f448d0c4ad18e5464e1bd804d0142174c35c864b005e165c8c9519d80f200bc2cc8c31851230c285cc28700de063402680a10ba61ae4325802f0b2e3214633919d190643ec85c8bfca33b00bc026859706f6464e2749189877a112425543658282027464680790a9231e43a78364a17312ac05f82e7089243e266ec3d1197b12b466d474f991a01e42a48c79040a1d3a04ec18d00de013466e90590532467c64190b9197a192c35c85d3014209e404e4cdd8b2e00bc25585372156337485c90fb08aa30ec866cc87023a2ff285ccc5107ce320a628c3b1080e3142855c279050631a266ec02f0a6e0634037804d0142174c35c864b197a42ac2cb84ab0892063403790fb1876319c5208bfc98770a5461d4cbd8b2e00bc2558449009a32f41bd83bd076e13841e88531052a33562568c86997b0ec4628c3e71909290605f82e721f105068968140869b0a2c1fd4141869a050405a8c448eab138c52e43e598ea337c2ac85510b323324281834f89d2297211fc28921990506628834d19a6050465c823f18ea16cc8718ca90256311211fc34d069e00bc85c414198a20d3466f814120b243cc644414198a20d3466f840b00de0634026828701421744363861118ea05046448517064e06c411f4141869a31d46288cdf081601bc0c6804d050e02840a0834f8416326a0a0c0790ba21b1c2d885cf0d8a17141a6806f009a166414490cd048e092c5e7824d035600ac1a7808907ca050400345d798de138c63b43fb80f6165c52083fa8a5b17a465e43658416327a0fec05903f90d3e015808c869b165c89584870eaa0d3465a8297051a318a1a6c4870a5a32143aa827318a2335c8c6818f00de013419385a5069e0a2c64b80b701421754354864106ca0d321a7cc51090e335c2968c850eaa09cc054918d031e01bc017804d069e017c050434f890e31c42d28327031e175435486410d0e0d3c1738c5b09461124085452d98a24634037818f0eaa09cc02684870512325c05b80a50a9231c466b8293196a169429684e519a914b605085d70d121aac296475598a2121c66b802f0b3233748b78c850b320c9c2d287570eaa02b28b7c35f196945ae2718cd4a2bf335c2ac85510b32457a66ec48719b9457e281912114c133762cc80790a92092c63881b9040a3172628cc510a6e326c1118cdca2473244857c223197542ae6378cc184163252647c20b18cd318e64b820b18e13146243912d188f14dc8558c969877166403c8c318496005c5dc4c03979609b45fcc25118c52ee603c80ac949b11240834a41803202b231fc24f21d50f9e2ac855100f2152414a823d89fe14c2017c3e7047a02dc057802f183e2ee48808537237d16e68cf85371929027629b8c7a805f08f405b80b5186e46d411e80b5015e2eec8808c41149a416461a8bf91892145c2cb8599187a00bc1938a5307ca2902017c23d016a02bc5dd91011882293482c8c3517f2312428b80b7186e02741f390f1014e30f46238327188a067c5fb80bf005e18fc618402f809a00bc0d785b9047d2fe611e80b518a108f652683e70156165c8e2823d184e419c8cf91be8c0b0c9c0a6423d847a47141f38a4d20b243c40c080ab009a165c2cc8c030342067c5fc8c3b0c0a33048338c8f224617ac36385d1215e0282891c149029602fc1938c048c0b30ec601819f034208f42cb8599224618145e39067215f42b48be832714ae294c294916e978f44b43284605a24630ec0558a4d238a300c0d08bf9033e08f430283e720b243c40c0804d0b2e02842e886c70bd6184432c90af178e419c8a780bf029a0c9c8b5514f980a302c89991ba978f32cc1938bc6a247323c6014c3b81562934601919f1981) (ReplayFast.packedGroup 6 0x42bc14c8059081d1cee82c90b08c0b181411e91568c0b1d241a6823d0c0a469c39d4605869a18146474749831a060c61e473b827a01bc02685970b3202842e886c70bd618441058c6d064e1d2c0a6814b0002058c11c824d04a2093c5df911918950d3611e834d0e7616cc8bb8c688e770d342dcc02f21a90d3611e9157047a32440c6873b20b20a642dc8c7b069a0f4c64e473b847a32440c6813d00de00bc02685970b3242ac05085d10d8e17ac3a48c9518761cec84e8c6319351d2611e8c91031a04f403783b107ce31ec84e834d029a052c1e883cd017602f40b18c9919262f84023843d01e11bbe10586ee8e7700bc2cb84ab08ba11548d14605805e30ea1ddc5a509d22d9a1a6c06f009a08f48d380a10ba61ae432585d10d8e17ac116813d005e165c2cc909d0e92053405d8003017e0edc5268bfe84f72f5c13d90d2847b04f40178597053e08f402c828b069a0eec39d85b9081e14b405687c70a521efa207c13d005e18121ddc28b07620fec29b8650869b08f4145802f081e08f4145802f0b320d7c1a6823d0516416402c829f027a00bc2dc874f120a18141dd474f8a5a0fec64380ac8c0b165c2cc8c808777165c6468c7f0b4a1f1c05643658b2e166419385a514ad0d3611e828b005e16641af823d0516416409e806f005e013429b83f1014217442e986c70d7219643258cc70e9e18143dc834d077632f41bd864706c91d3e037804d047a4164145853707e2028402c813d005e165c2cc8c810e9d331e63f852d07f6191c65a474f8baa1aa4343813d238e1d3a643c3f919692416145905900b204f401785970b321eec255890519030c9c3a580ac920b320c22e845521991eee2cb85991992322466f9067064e46bc66946058ba61ae432585d10d8e19642f5823d20b204f4037802f009a165c3dc84ab08920d341db83bb000618123dcc13d00de337c644912d19a6191e1bd91ba881f063466d43bb8ba61ae4325905919aa3212143c18d031e32e211ec02f0b3242dc11e813d005e0eec65c8c3d0a6e0a1c65990fb19010eee11e813d005e165c29b852d050e32cc02d9067196a0fe4056828907750fe62cb8079232a1efa143c52d18da165c2ac85510b320ec427485030f721eec5b18a51015a0a2463f82a90466241211ec13d005e165c11e82870a6e0fe45e3906721f642b466c913905ce28242948a0487f3165c1d8912b0ca10a1e2cb8537231a337c207840b2356191a11ec3f9031a01bc026802f0a6e2f5c05085d30d72192c143919304790a1e2cb802f095611240268cd9095a321c14347c5855a091a1fcc13d005e165c2cc853707f231d463c85a514ae1f143e380ad064e43da1fcc18d00de013429b8bd7014217543548687027a165c2cc8cc70762419c66e83f9064e294c8a68a5687f3016c01783f9031a04f48e350a982ce46e266ec18d00de013405085d10d8e196430885eb027a165c2cc874f21520c9c0d8913307de1d2c0a58239010e058c126809917a1331e09e802f0b2e15642a885990a06191c66384e90f7229445b383270b4a0fe61fc8c88998f04f42cb859919be1d3c1938c638b46295a5ecc64917731b1c32c46478b2e16646648ccf0b4a295c3e2832719060fe61448bb88777446c63f437798ce08fc5df428f98f2139c670428787620edc1dd837706f646d48908cd682832f1411f8c7e827b00bc143813d016a02dc0578c3d186e2eec1468075234104f609e8141005e08f602e84ad047a43ec3ed423d987e04b4663413d82820a1c09e823d051e16cc5ec812d18790a3e017828721aa448a11ec13d050e0504037804d047a14b4207919304f6192c35c85d30142060c61b820b186508f61d8823d051e101c2cb82870502029414d83f919690a061d88280847b15642a8827304790a3e1d88141050e15642a8828f07a22f6414d823c851f04f41d881410b2e00bc255844900de013414780a10ba61ae432583b706ee0dec8da8c62851f0a1c0c18281053630f2140c5590aa208f209ec3b10b2e050401784ab050e01bc0268599027a0d3414585370a5a1944147828119b60284323916e99b716640c1835f1879191e1bd828b00b21124017804d0ba61ae432583bd09c207e400e9180851f41642cc828e827b0ec4143814100de00bc0268c470a5a103c8d691930c961ae42e980a1030604f46208c3d051a0fea09ec2870762311c296840f00de00bc8d6804d0282464c32586b90ba6028409e81450306191c36285c5027216641f08cdd19b601f4015808b07d205ec4175193881e0ec42cb802f09561124026919306ee0dec8da9121197a0eea8dac597218546b61398281050a2f5c63380792343429c0565193881e165c01784ab089201341db83bd07a213a48d0427b84f60a14634428f86be31fa143c141005e166414380b5016e02bc61b8cdb064e2eec03a9193230244b46208c3f1866016c87d828f17ee31248cfc2e7233b145c4d75193850e02d40578bbb00ea02dc61b8cdb064e00bc8c0910119b9460602c828b015933761d885590aa216646238503188231246198517069d336e61a823f1775311e2ac855119b90a1e2cb912b028200bc2cb8c47095631cc1438cc321f6115466d8c0a97d70a648cf4287850e311c193859917d545ae22a87da99a30d8c514428f851e02b2639c407095a31040968cd0988f)) (q (ReplayFast.packedGroup 6 0xa3e1738c42827b04f42eb912f027b165c2cc89ad1406050c40f40698aa21564281859900d204f46378c6718ee0c9c28b875483eb15442ac85030b2e166463c8c13199e0b9c67084e7135a280c89e8143047e05ec40f414598160b9c4d68a13064e0d0c64287c5138104f6173834f064e2ff2034c59900d202de193919c812700145c983270b7101fe0148c470156028c2cc819f01260a3c03f840f191101fe03f824a8053166401480791861024e2a885590a0600142cb8b91175e2e8482b83bb175102365e985c880ff005c3f2402fa1460232014c5590aa21664014802f237a06340c58287196a31b463f852d180a43ec28b85031966017c274814514b900be03f8c23032204f40178bf280ff06340c58287180a00be87d8c46805343c4002859b005e14dc8de80b707ca016c0148b9b196a14b428b8067007200ec01b910d22a209bc62b8bc504a61fd2016c00517360ec402d8597239a019c01c8037221a454443b4029805a165c2cc8327005231c46058cd700a206c405f82e7136626bc2d2852719a607d4255860708921a242f08102805300b401485e905ce43cc6094029864e165c2cc87210e4626a44d783eb090e0fec28b83ed017e31e466f81b10956112452081030bbe177435486b90b6e184c2f680070472051c014807f049a058c0498bd087cb02dc29b91bd0aa200142ac85990a0618145cd8cb518da32cc296805509d2145c1f2805e8c0b154429b85590a0602dc8de802f0b320c9c3028c711816335c89082e71359181605b8537237a0c9c01791550b7117ae4078345104d0d3e2cc82e71812304c1fd834e8bd343cc63c45b9800a16645c88b87233e2eba05bc537237a00bc01680050b2e2e4c63f8c8518ce2ff4646805505ce102c03483b10b7212ac2248a41016e30d22dcc5971912472c2d28a0880d332342ac85511906140c2f585a1142500be017853700d246f222ec16717a101a6034845c87cb29740a1910f110501a602b8068851f0c9c2cc828f0a2e29942d283e4851f15442ac8503199e337c24385970b320c9c1b2828f14a1117600285970ab215442cc8b9117362e8c5d783270a2e294c82b90fb0a060d3c5d0440f991a15642a88c830a0617ac8d8402f990a14dc646840b18ce01440028b93183a015c01690f1186a00bc05080b7816242f45e0402f991a102c63380510b2e174c35c864b005e43ec2558c8308920dec2f583bc805f17543548687191a102c8d98c7e805b00b413f827d18d900b62f48c7e800b001405b802f21810016002802d0b7108f62038beb196500b6896802d016e416411e874887f71bbc6094281992e31ec28b8c9e805b0014017802d016e016414c8beb184e01dc056416185ce040a05bc3fb016e01dc859802f0b2e16640b080c30e760fec8c240b7800a447a016c02f0b2e1664302807702c200540168299015900b630290b3081e0fec05b85970b3201dc017816101860a0414a802d08b9103e0c8818717ed02de05a80b7186d00b61bd840700e642ac2cb859900ee00bc0b080c32166013405085d10d8e16c4207802d0e772fec0878bdc805b165c2cc8077005e058406180bb009a06c4003802d04162f82302c3fb000a307c0028223185916ce8d38c6118f50fee29b802f0e76416414585b307f508f62cb859900ee00bc0b080c32166181422e85970b3201dc0178161018642cc002803d0a2e08f2302c5970b3201dc0178161018642cc302473b8b2e44ac017853714161cea2d9c5970b3216ca3a4c00523790fee002803d005e30bc1fd91648e77001401e8c2f183630648b246ef8a2e2ff2302cc13021e2fc222ec45d181517ae64684e918cd08f611e8bfc8bd30a0c63345b9a32e308c2cb859900ee00bc0b080c3021e2f9a2d9c07702c20054056445d821e2fb2207d0b317fa165c2cc8077005e0584061823d821e2f7a09ec191032a303c8598c2a80bf31b429685970ab215442818cb309d22d8a02ed0b50c91001602f823d000a017409e85e90b660d341059138827b16e402e409d86c6288a02ec005005e01742cb809d0e9e304465c8cb3095611748b5409d881e02740028597080e2934002840d080e08f409e83270bd644b463945eb845a165c2cd859919a644041368bcf04a222f2207c23d0e7632421fcd183230d0276002823d027a165c04e834d07f2102c5e3837322da419c65a8363230d0fe664680790a92082c63c434da1ca327a04ec005005e30ec63f834d22960f84204809d19110d368968c50800b08f41a6800507f216cc37743f98b7200161a6823d027a01bc017804d0b2e1d24302905918c202842e886c70bd6184432c840f0f8e1ee4482852d1966419c65a83f90a2e46ec0018005029208ec0b1824d04a202645e2490598c21d2403785970b320c9c529874b029a052c00080bd017e058c11c824d04a2093c8968905229e0d9428b87bb21f6330a3dcc7c7081e1d24037804d069a08f4302905918c202842e886c70cb204f42cb87b90a5a191c526d12b19691ee63e3840f0e9201bc026834d047a181482c8c610142174c35c864b0ba21b1c32c86110bd604f401785970b320c9c5298a570e9605340a58003000202f40b18239049a0944127890506ca149c8c487b8920b2fc45e88c65008a024a3e3c60520b231fc3a7c23d0e7704f48c18373230d103e1a686050e76) (ReplayFast.packedGroup 6 0x187a02fc09d0156028c014837300ca166402f819f00d2091c0a28261016e30cc8a08c36816f09341fc90ab031a01bc05b83630172462c1f5814117f6013c30f414180a2187a05bcc69193e45a41b3829c80d30dcc855859900d205046198c3518922fdc17380b682830fe40c6806f06c602e48c583eb07f6013c05085d50d5219040a0851706ee319a0a0c18d18f23234173834a80d31664140909d21b9017e014837300ca017c0348c69186e0d3464f8c9b00a205020b0c51719bd0276014837300ca42ac0c6806f000a02745d18c71192e335c620805106c602e41b2807902c201f40fa86010d5217548a980a082c3325c62080b900de2f2c0bd8167107e20ec294913e827b310466b818d00de165c2cc918d0b4a02845508a2d0b9e050c2d7409d80520dcc032813d034e01a404e8161000a432c5c6437785ce0a762d089c682c301e4855818d00de00141b180b902c231e45c8913903ea180435485d50142013c88390fb17f5058605c836300f20634037805102c2102c05085cf0d8a17ec0fa818d00de02e4028840b0142174c35c864b000a165c255844914822e1c87d91031741058602880b906c601e40c6806f000a165c5d784ab089207d42ff86010d721aa42ee85d50142101c85c80bf02c107d601b81a902c6025204ec49d21560634037859702f612ac224809d186631248b68bbb00a202cc0508a410ba62fdc35c90fb0c96440c61f409d831a01bc1b180b903ea2efc0b386dd013907d60c6806f00a202740b38bd1081629040508bb50ba6447435c837b09d2192c1de409d8b2e0272034c02906e6019403490cb000a165c5d78b8d20ae2ea41b185a5154101a61b9817b028a02a40348363053a07d4028876f0b4a31d2034c17b00d2312462291b921b2454214ec36303ea102c0a08bcf02ce168441f41f58b2e337c5e8848702ce20da034c005175e2e340348ba8834f0dcc8558c69186e0d3464f80510282326c0fa8051031a01bc2cb8bc3016202842e986b90c9612ac2248a4117fe43ec882414580f2166c2cc90df048d0506855818d00de165c24385a51542069c25080a117ca1a1a09ec02906e6019414e81450776015409e8075015904f6014806506e605142cd859904da05ec0a0837700520dcc855813c828342ac633805102810eee0028599175e2e4c5c68517064e33420a2cc7b21e6327a032c029028a01e414a8599049606e400b800f0776005c007800500ca2e521ddc063000a451c5c8437798662fe45df4145805205141b2c00517460dcc6208239006e0d3e0029051174508e66428c970b36166460141458052165c2cc8373028a319c6348c3303470c9c0d1414580520dcc855813d028a0c9c11c90cb000a165c2cc8b8d03470d8c51481a3144508e601490ab06e604f40fac00521962e520a2c00521962e4a09ec051031a01bc2cd859904da05ec0a083270362051409e81f51776094405988bf04720fac8a241f5864e04f42cc83631452068e1f48a1c828b0c9c028806f000a165c2cc8b95186e2f0c02a80b102ce1f9c417882d04a60fa41f591150066241a0a0c18d00de165c63d8bc1186a059c0598363013b06a441d88370c020fac5ed40938baa028202fc02906e6017c865859b0b3209b40bd8093064e027409e8487188a2fe45e7413d8b2e166451188bd06c609445dd409d8b2e166461b8bc31936059c243882c8127165c63d8bc1186a32240b38363090e20da02fc0050b2e16645c98b95171a415c193809c8053166401480a30156017c29b91bd0496003c00286ce80bf00a405580a3000a15642a8859900be024c5cd8537028204f463f4141812614dc8be852d17ae00a46368cb7196a00145cd805f0302029c28b81410346469485e8051000a2e6c0378bc5016202842e886c70c22019c11d803b04a6315a0a0c19f005904f612580250281024e049800522aa2e8a049c53717ae017c01480ab014615642a88599027a024c82a823f049605ec012814100de00142cb8b91170e2ebc5c68b8f16fe0144173840b006a059c0588821222a0fa440d4093805204f429b80a7012642f4049859902f6051419381f50a2e20bc147c94722a107d62cc8c7918922f4460982e702ce203a0a2cc8d18ce2f045fe8c3505ce059c2d08824828313ec829413d8a6e017c1d880290156028c2cc819f00fe444409e800f006e092c046413d814e019a046c5970b320234193813d0f760d94416845d189104f62cc848717de31145e7851702ce20ba046cc8d178230d48548c8880ff00145d7905717522e341b28b93047e05ec034d0a916fd017e03780290302441c623865117ae01a465a8c6d0a5a32cc65b837b09d201fc60280bf00be145c63f814120aa315c01a80070b621b1c2e88649014243fc0588c1680bf15446368c470a5a32cc274800517361564281859900be29740a18883128e05e203fcc6d188e14b465984e90aa21564281859701f6434461e848700be145c63f8141047e059c0bd887480d315440148c470ab2140c05580a30b3201a46388cd7224205146238cd7224215442ac85030b2e067c66985a522be2d9c1938143190a221c11f817a80d300a462385510ab2140c883806f0156028c2cc807f03ea01a41169055047e091c125817b049a06ac09e828f18de2fec619837718960dec05f8167006a02c4003808d0111)))) (q (q (q (ReplayFast.packedGroup 6 0xffa315c1a10955187615a83288c370e041d34613804a0ea2308c5670b3906ee0dd81ea8c1b125c3104387a0ea102a1c2c387070a1592303c2670b39181616382eb0c0318b431045f980e231aa2fbc40921fd17ce02290628bdb166483445e9800a415a0a3c04522b901be0378146847701c411d414980de05220a6c06f02990ee602983b8811301b404443b780a60eda1dec0530779052e037814a8207013c08143ef80e60fba045c06d0115023e036808e87e701cc1f945e78d821ad22f0c6c10cf5177e36086308bbb1b0434845db8d9217ca003c6b9000d175e35c85da8bab1b1485f45d38c8a18aa2e8c6450c39173e322860c8b9319142fc45b98c8a179a2dbc68b0ce516d634586668b671a2c32b45b18d1617da2d7c6af0d45164e357869a8a931abc33245458d5e1952296c6af0d25125e36684968a531b3434f44df8d9a1a6226ec6430d59136e34486aa89b31a2434e44d78d521a1a24dc6a90c01126635b8544892f1ac42a240078b6a001a033c18300cd07de02c81f6892b01e483c445d80f241ca04dc0750135025e03a8096888f15a426c42db8ada0b6a1fbc07b07ed07ee02c81fa83f301640fc424b80f2092a121c0790485091603c8244848f01e4123424980f2092219bc599066d11062b58440888b165c24b44438b2e126221fc5970935103e2cb84948787016c1e1410580ae0412085c0570215025603a8094813301d404c410980ae0422083c057020d102e2b484d687f715a426f43f98ad2136a1f8c56909b90fb62b5844687d715ac22143e58ad610fa1e3c56b08890b662b682d885bb15b416e42d78ada0b5a1e2c5670b250cf62cc833c8673166419c43358b320cd21e0c0772091056e03b815a82b301dc0ac415f80ee057a1ddc05b07890dde02d83c6806f0f8401b406580f201921b3c00521f90d962bf858e837b15b40de4363871241720ffc05903fd0d360028bae869700145d4429d800a2e9a147c00517450a1e0028ba0850700145ce4281800a2e6211fc005172908f60028b92847300145c841f5800a2e3a0d3c0051719068e0028b8682c300145c14141800a2dfa09ec005171102e60028b9a816f00145d640a1853602b2046cd1102d233d2034c0572175019e03780bd02ca051a031c6af0c3500ee01d816702ca37d201dce2502d23a8a01bc02922c600a42cc8357006e0ab486240378076018c033802921c60a342cc835f033a165c5028037000a2e1c5cc82e31721019e01d803d00520a342cc835f033a06848718c5b090e311408b8ca880c700ec01e8029051a16641af81a121c6165c0bd806300ce0a3c43b4067805216641af81a1033a316c2438c7519520284171882080c7001482b8068807700a401d8067006f00dc853806280cf00a48718067183630841088c2c80cf00a40bd806721c60a342cc835f00760d5c2cb808d055a0a3c41682330fe102866228167179d019e014828d0b320d7c0d084870a6e019a04ec6430cbd02366338c7d0422322a034c005171a00f42cb817b16fe059c43b403b800a01a2017d149153900b641b85ab10f500a6014802d007600bc1b78077000a2e6c5ca8b99011a15241048b9080ff01b40598255006a022201dc029000a00ec016807f20b20dcc014802f011b42cc0028b95170e2e341b19161000a2e4c5ca859b22e6030c5bf826d212e09440cd88cf0b462ea203fc029005a0dcc01790b3000a2e445ca8b87171a451c0868b8305aa0c62016c02d00b200a409c803d03ee003c031802d20b200145d18069972614dc28b8bae80cf058464440658b32298a016c029005a001401dc02f173500b6014802d005f015403b85970b32018c85e800d00722ac2016c139007a42cc03b80050b2e16645c88ba3171a2e1c028828300e6061c1738537175e102c28b8b9322f2415411f8289049609345c78b7f004202c401a802f212e0fa40cd8a090b4a2ea2014c02d005200145c491430ecd00a6016802920b214dc8de402d805241648788059000a166c0168065173632d46488c7f00d214b428b8067007200ec01b910d04d62ef48a887f480d3324461e80b9030600145cd90590b660a645f5823d1966014c1bd80a10ba61ae4325853109c232ec1dc83cb213232c2032c02d06e600a482c800500ca2e8c62090ed04710196014802d06e6019482c805900d20c9c03185970b3200e401b910d22a220b441783e9105501a663d8c8b042e43246274065a0b200142cb859917262e540d18b8c805b00a402c80050ab21544145802d0a6e01940348b9a80cb14dc01680290516016400285590aa201940348ba280cb00a4016853700ca0a2c02c85590aa201a68e180670016004405684a90781019682c8005175e43cc5c9405f80b21f940fb402d805241648788059000a165c143805f173632d463f8c3d1972102424385370a5a0fc428b87bd005a32cc32386590d8e174405080b1217a2f1202fc05f19a614dc66b85a5005241646428c41000a2e8c2cd90ed22862f2c0bd826f18ba059c12987f880bf00a429b807f0516416402c85590aa243b40bd808d076213e43f281f88053017c60d8029183e0834616405f80be00a46368c91041a32ea02fc065005242ac0c6806f0b320dcc04e80a30156017c6388c9719ae31040288363017204f4669819f1816462c17389a1138e0c9c2948c852352) (ReplayFast.packedGroup 6 0x21c3968e0a8e132e24394913b003a09340a387090e16166c50186548e130074126814722762e2439480d500f601e4384836d0a3e1e643db8b870f951c261b9833f00ea01dc38a82330de21e6c384808714c61cb6706820519cd1c5615b83290c7a16c428f86eb0f6e01e403b814302e22994531470b80f2073c531870904663e646b0820b1f0d1c2650e86f0826f295c09b46e7896a08cc28d453d87d2122209bc3170cce14f409b86e70e16035c384470b80160c5c828870a8e1f11f4398470b8e5201dc06b870b0e2e050c38781010226043c38a847d1a891c3e03b8d1900c21c3a373c00b20a21b6424087310dce040484586e0826f14f400d800b062e03bc178866700f201dc09b86d90db61b5c15b82c90c4218b4240872d0dce1cc62c0858e8e5b0adc3da472980f601dc52e4137826e14f400d800b062e03bc333807500ee1ca424086ef0e8e04045294729826e14f400d800b062e03bc3e287aa826f14f400d800b062e03bc82882f10cce01d403b87230e12294c15a82c90c5217042d8872d026e04542408d12826f04dc03087288e5b119c08c874f02da050c399453d8036002c18b80ef20a20bc4333807500ee1c4c29e87230db21c2439682b5059218a42db8a53171a1ecc398807b082e1a4439947138e8a036406b87128e8b1b5c06d86e48a7b14f400d800b062e03bc178866700f601e403b87450dca1c4c15b82c90c4218b43d586910f421ed62be8101171e0bb229ec01b00160c5c07780a5003a439c82882f10cce028c03c80770f6a1b6c36b82b705921884314862d0b6e2e4429e8d0519fa0b9c1af8d0a8a7b0adc08a812d171e0bb429e843097233a546808e6505ce082c74e836d1d311ed600d800b062e03bc82882f10cce1ed438582b3059218a42db807b00ea01dc52981010e8e1a443a58417171b10c408c811d1a011ed600d800b062e03bc3da87aa94a7398c6f181671cc91eae33382f1062e029400e90e7105e0adc03c8077171a0b243108a53171e040417387ab028639fa5c7ce69064e398a5c6c0770e2e1c540a181011cc5294e15b862d22620cac0a187ab136715f484647b58036002c18b80ef014a41441788667014601ec03b89b3088610fc24e841306be0adc5c687150f6a0b241a386291cde342c2db811d08611ece20a846d08611e9e3a9866714a6295c37981430f861cfc03d80771366110c21f87b3093a104c20e87a7171b15f4080846d01b2113c84384309713006c00580f0970f08cc1f48fff1e2e0b9c7e54b8387d214725bfc43116c70b24558c5d30ce9299612a8f5c94c701d403c80771c163d2c1288f4c94bb107421f4a5394a61bcc52bc07500ee05ea529c2f114a6295c52e81c922b61c7416a87d9046628a252eca5714a6029400e90e700ea002c03c807720a229747058f4f1dca3d2c69c825106da04547a04a5d80f201dc3ec82331a7608147a84a5794ae1cfa529c73f0e06294c52bc3470fc1294e03a800b00f201dc528836d1dd241447a181151a7d199e051866694a314841364a4d8b5e18ea520c52d099128b60e7880e945301d403c80771c1e3cfc0b58e8094471cf41a387dc943b050c3df490780ea01dc482c905120d282e76681691ca524164828e9d02d2387a37ac5a90de9241e4838f428b87170c3614a058ada1672501c01b001615b42b580f6936701ec03b8423087d26be2ba82b705f20b244d0c60105d9251e2c083c4920f3a140b58e10920b05940b38dee917f010c04b48bd8aca071419d407180e209d48cc43f3880e0dec1de8bd907e5221e03984090ba9097e01f825f012d220e0cc833102b121de22283f4843f0a2412242098412368c1078fd484130884104821f1b0d1b3621186cc8d5711ec20d86aa907712d42674641809219023cbc82b015a01dc19d477590761dd41ce879690770e7c1cc8780905f160423f858e8b9b09442e6482d808a03d22e6c0890b9a3032037c18b017e01ba415c079052602b20d7c1af04a63032413c1970192041a40fc265012d206e3238374901f12cc26547f189be1a323f3c423088903e6061815881e703e400680f28fcb0a4c1ae47c7883a0f923e2c4810e9d1ef628f859c8f77165c2ce43af897a075c22343a5874a00441d747b980860e0c1d3476f8ba60b1a3b3c4a7095d10062a484008eab1524201474f883a11023a4c2bb06751cee336868f099214fc217472183ba0b6a377c41b08811b7684891908d9f19bc31c46cd82aa1112364c4bd0976009a363c41d081d1b1615480ac8d8303ac16d46b98b621ade06e81708d6b0ab41b946b1856a0cb2357c1b904891ab625a851c8d5703ac220448f882e123a354c00d03c51a8e1c0905c832b010c04a418d831a062c351418d831a3ba40c98f60831b06440c681951dd91a8e0c7818d1e591a7e027844d0bee4184081469d8ada15a40f4469b8d3640441eb900c8d370f341e8900e892312441e04699819e0aec0ac4693832e0412348c423094e103a345c1e503ce0af416c40d182b2435c068840e8d131214255438d871a0e2c2b24687870a0e9a33dc5e70cfe1222339c28d055d199e00d81048ccb015c0ce80ac8cbf067c0824659801a414232bc00b20a1195629c859c8ca31484137464b86a602b2323c28d034202b2050c1a10141191602483a68c87067402b80a08c830e141d546318a92)) (q (ReplayFast.packedGroup 6 0x1ea400a847b0006312c273844d0f5a14cc27e400398421e4c0da879f1876062402b80551a6633ec0588002802b30c46108055002a34341e58d16802b30fc6108c3100aa005400480f505aa1dd41e582071ad11dd66188c2100aa371c3ba87a88f6309dc62647758a3e1dd23d4c1b50f3e30843c9859c8f3f1274053805b00ae015400c80150ab615442cb81a3236a425c232844d0bd21ea23c9c055002a00242b6856b01ea2e02001c06d06fe30c461081b5089a1e4c2068c3f08ce01540258bab1a2e02dc2ce879f08f61ec400185331bc11e7e02a8dc7093a0054004848301ea310416a83f90ee91e4e02a847f0902371c3cf83990f25313613e8d8a9897015c02a8d29079634ca61fcc211862016c02c80551b0235fc1e58d86984330841ec8c3f00b6015c79b81151f01308602d8c31187e015c6104c498a3e2e8a61fc3d3079a30c461f83cd18620f4c08a8f7e988f045479a4c3f80ae3cd2618c37f186230b402a8161187d311667e8c4387a639ea620c05b00ae157c2a98464974b19d41edc5d3059d0f561e783d51b7d0a161428d1287af0f4c1e88ee086ff0dfc0da42e585ca40bc1ed903085cb0f5c1724b9f879a0f4c1e8903486ff127425741b5836a0dfc5d28b9e987b074c1678c33945213425d2c3cd07a22e946168cbe974b0f441e983cd000a16743e69034973f06d41bf800500b62e7c662903f07b230fc8174b9f86fe0f6c1eb800500b640c46658c3e86ff06d41bf805b00aa2e9461e83cf07aa36fc3e68c3300aa016c5cf859c987b2e9461e8c33185a30fe3e6859c987b016c02a83c99ba20f246e34ba5986601545d2805b1b9a16746ee87cd0796370a61dc009012e30de290859c85d30ba46e64c35985a1672619c0a700b6015c2ad85510b2e118c2554c2d803200242b5856907550dfe02a805b1b9e376c1e78dde836b06d402d8055003200241bf84ad1b9e377c1e58c2d1b8918fe31f823c986310f461747a3802a00242b6856b01e91e4601b828e8eeb1dd43c8839b0f450dfe1bf83cd07b2016c256904086ff0dfc0da4c2f803200241d3437f803200241bf8c2d887a0e9a1bfc05706fd30866108f3086ff12b479981151ef90df66d783cb1b4d0ba66e183cb1bb90b961ec903e836b06d402a805b1a1e3b6476d83db095a3b5a0dac1b507a60f4477084ad1dc506d602a8d1500aa06d4142c3cf1a2d06d602a84ad1a2506ce0da81b3092d000e2748285221644241de800306fe0df487c82e905ca162c24b86ba9857189c3058228984f12e42234bed8abe154c231450197da361a27ec5010aa613f2611cc231e8e05a47114c2382d6059470a4c21822a3dea60fc05b00ae3be40878ea08f9b0064004851f07511c6e00c83f68e031c0438d81d30f99306e0e8917e982f305c60ccd0119c6059c67f4c17982e33a40b48d36982f05ac0b28ce6982b074c2684c138a3e102a608c4b309912fce156837481ff015c02a8bf281fb03fc07e90da981f148c2ce4c0b81b610da5e9c57f17a530262258f00980b3e3c10a8fd097f316045fc4c038c1a0b1a5ffc201040a36825fec2b303a212cc407857b218d2fe602d80570836118a08fcd1b023e353a5f9cbf117e62fe45fdcd09022e33f25fcc05700aa048c5fbc10d1a492fce02b8bf100aa346c68081111a9d2fc65f8812b022a04847364bf197e23a6c08d8e6497e3043c0938ef497df04547ba4bed8402368a5f5c15502f12f9e31182c897cb08346b14be19a9608346a64bdf8426088c7b5425d84ba0aba5eec0db232218a42db87b297b73b0c68382131d712f66558919097af0ab40f14bd58a460fea5e9c05b00b22f4625c84fe979f414400790e68f6b3dbc1058f6c8c2f4254873414d890e05322e6c2750b99040e0c580bf020513761c88564854b031400782bd01dd08ee039851703620a9411d861709ba14aa152c2a50f6a14aa5e3c17b02fe030c1ac4bc58b5e14625e1c5af0d01131631085d3092e1b0c262858a977f2efc06b80db10c12efe40280d912e12ef625a84b716252eee2cc859c976f107c1d44bb5873a10dc33886750a5a174c267854105952ebe1ce8bad896a13225d4c39b0a1a13225d3c17b02f200fc04b4ba38972102a5d0c5b50d292e7615f80e505b52e6e29485189733010c04d4b95896a132c3b7c76f0d2d2e4e03a80790a4607741374b9181b21eca5c7c5dd0c712e360e784d0971303542184b878afe1792532c1011e4a3bf40958d3094c70294529c01d21cd251e23f89468f4f04dc05280a306be0dc2382c39f0933126436cc5b7085d04de09b87a70db2288c2d4870494a3132c514c52d0c4d288e03a8079055a294250ec2b32109280e15982c88db304dc3d386d90b521d5a483c47b0ddd1ed626d91988f573a4c0b38de68f43395c1298fb88e8f094c1278e468e8b38ac1288fa28e5b143c38ac1cf0deb12d426546d98cce04dc3d38a570e161c5436c86f50e5608cc05280a306be288c483472b80f228a4395816702d23a5a395ca2900ea01e46f581651c391c5603d800b00f2007403b859d0a9a15b4501869d087e1cb438a87170e561efa396c00b003a1a742b680790dae1bc4395c1cd0466313238ac07500ee050c5db8bd502d63052385c0a5014601ec384c35f00511b665c48729227600741268147014a439c03a80770e121b6439981430e56) (ReplayFast.packedGroup 6 0x137462b808718f618445b94c7b873e1ada62bc5990c22245a26ec369163d0e3e1c784dc8eab03742d48b2116ea0e7c3aa4c05933a16a41b4899a8d7303dc70f80f7173e31ec66e8c5707c21ae406e85991bde021c60286b7073218445744def871216641f08e23096a074c5dd86110a8e152c4f282b3059a189c2d78e1d0a3237bc58d4e238b32184458b4cdd98ae0f8407b8b9f18f61ae466e8087180a1adc1cc8aea99bb0da45914c5781ee2e7c63d83e10d72337406e85991c4638ac1cf8bbb0c2222d462b854f056615e409c8335067e0bd416486210c5218b42d885b705da05b408c84369c57166430889109c4703dc2cc861112351ade06e84030cc619a433785c9086a1adc2098139088933761b488e88d7303742d4842b19ba021c35c8c0583a60e7c60246b981ba283c62b8c7902721ae43144cdd963212d40e98cdd0c4e14b428784ca885716a406e891311d612d41cf88b718f2189c314852d0b6e10aa63dc0f718f6387e1fb8391804a00441c84e1d896e149c28c4c7b98f603dc2cc83e10c22264c4b488a11c2b0e7c04384030cc61774708c1cf180d37d604384029bdf149427c4c7b81ee0f8462e84b50b52228c4b58087073e100c33185dd1752257262ec5a9132910462088c5d18c231ea6f5c61110cd376e0e9808704b1370e1b489769b4716a45a24cd38c22202a3aac91919a6021c3aa862699a724646698a169aff174c1664cdd91d6279c669c1d305660b3263dc15501ea05f25cfc0f707ee00945cf82448823008c1fb439187220e0c20840f78b32184463d80f719a633746374cd398f603dc6698cdd1961334e63d8cd29a6f0bac3008a0299d328a41664cd399ba32a45dd856919d20374641ccd30b5a320a674cd37199e35fc2d58ce9154d35fe6748b769a6f16b42d48a85155233a61cf81d1180e338634a86970ba616dc66fccd5059933761568cdb84d633661368cd78082025266ac5430869332e2db8436980b301c5d0840281ef03dc1b48c6f07ee0e3c22283310d6903de07b83698ace2eea07bccc318f60da41fb802300220e0c07b8ccb16e6266c58f8c051111332e2d48b75133a2c844458c05980a2eea1b4c22d18f60f845dd854d088a04e419886b51952332c667836919a722342d5883c86d30da455386ad073e1a94668c5b507fd0da606e85ab16ee1ab41cf86a10d4e189433785c9086a05b42a183690591333e54185ab1645332e2d485ad19522a1441f8aa9073e037425a86ad0d421774337842b8992162421b41578856055c2224cc983a2203a663c39f20d933162c184f887130e241fb4c7b82aa31ea661c569177532fe09c848c997b32341254cbb80f641141f284410706038c0134cb9893e1222632c07b004e03bc6324cb7818603ba65accb50b5616a454f4cb5954216b45b64cb38c2231be65985ab18dd32ce54885ad168d32c689385ab22e932a664f85ad0e8d327e4cf85ab1291327601190c29937008c00880f4993300440f44c538646314a64bc47f192b160422f4c93a1221872648c5b70d29323e1c88383081532360e281b9088d322e25c8c898afe13e2643c0270586109e2138564891f105c2479089085d320e2d4883e94cb127c5324c818a8e16725cfc289173d31fe2d585ad14cd1ac6358909122fd13ae1da84ea98fb0e748374c7b888a15343dd4c7985f2280a63bc5d3140531d62f386a098e745ec4ce4c71974a10da637c5a9151d31b64bc85a912ed2f7e2d48aa8973f0a5429d47b5837e0a4412547478b52252a3a2c7090b39173605985cc8d3f2f7c3da46938e8e1d120c9c1930d3d0b962b08336831f2e7c172414d831e05322fcc27f0bf117de02985f6838307040fd44938336124a064c0c90d2531ae2cb859902be008c86b90c3033200a2384c5990152029c00c859721861c22634c2bb06692fe623e8bf88923066c248470b8b321c2a633d12b07ee1074632c383078d318e2908c61812e317600883f698b7055462bc4450ac60cea628c4550d45313e0e98258989b05543d64c4b836e439a620c0db0f6530fe1f28555078930ee1f285550b1d28b62838a2c986b0a2c0fe42298a0e073c114880f0c131a3c3044c31804200340f44c2d836e07ea610c56109fd307e15d8336980f0e7c41d4a0b94163d7a602c0dd073e2fa258ecaef07362c725d5cb3f073e2c6a5c0c1b903cd1eb620e84448f53066c07c479f8982009a3c9c33b06bd11760df845c86ff3014105837e879f0f3c3f181d10fe50f3e0e681cf10090df629082ae802b0f3c699400380060df400a83cd07a61e4c02b8055034616743e68f348f27015c6168c06802b015c02a800303460df45c280150b391c6e2438d2c802b1f3462540038006043c38d800306fa015408680148eeb105c217471b8e361f3461a8055034d1c6e08680028927124c0ad441183c60fc2038cc0d0c2a01c21bec0030822035460f837c8823000c090837c86ff08147d2427784ee34aa1bec05500b6015c695800304ef04346aa423b8b1e06d62aa844080073084618805b00aa000c6aa8055002b354c02a83cb1ab9000e6108c3100b60154001837d1b51000e61f8c21036a016c02a87930006374402a805b050e06242ce80a900b6015402580170a721484299871b1b3e09146e98dcb04ee364420884e50475000e1bf8c31184206d461f805b00b2))) (q (q (ReplayFast.packedGroup 6 0x323c1fb48579452203a42ac305155d214e23e8c9490430a2c29d4019803244aa40ec023002203ba40ac33b066e0a4c122476f8202074c78247558c4a17741668755099d1a9e15980d705ee42040b846a58d4e1a942e485b50edd2006826858a8fff10741f2874f0feb0e0c0abc0470751017e06a8a028033017c626841d02ae00623f9c5830ac91fae669883a80330fdc0128019002231923b7c087080605c43aac39501aa0f1a36cc41d009201141e343918a3e0e42304c609044d1ade2ab84fe8cc314b4516464f975a151e36c86948a2b155c2f244db89b6193a281c39f073a2afa215c2f5058d10463aa880c880316ac553415d873e1cea07bc1390671017e895805f01ee147c6318521082210ac20088f315fe219459c8087074a2b34079815d073637c2200c42b01ee1484208805f0a3e100442987ed10c2074c25a881710860acc1cd82f70edd100621580f70a42104402f83890a3e318c1f084010a06074c28a808701e6035c0f28de68a2b140c0e984b51606276c0798ab50566035c17b82c90c4e14b42d7883b099614641e5859f1db1140e25a851f0a4223dc47083a511a60e6c45580f30566035c17b82c91da21ffc31344018a3e148457d88f1010e27b45df82b305ee0b242008626885703dc290841100be147c63183e1112e257c4ba880112f225c404384b5074a253c1cd84031cb619842cf8b9a872f08b4356405f81ee147c631852107c2104402f839710fa20243fa81d302ba208428a884c872f0e5c06e842b0a06074c2a389e3157e145617b84751769140e28f8b15010e1adc1cc8ae68857037428f852111ce243c1cf88b311b60bdc23a8a03156210da1cbc51f0a42259c4c8889f010e0e7c1d280f301b237c202fc05f08561fac1cb81d3073e301c34a86970b6e174c06d8cde872f1fac02f80f70a42104428f8397103a21241598399177e11d417b84d996c610da1cbc7eb00be10ac07b852108220e2463183e101ba021c35b839707321fcc2d4850309c203cc6f98df91bf610341dc851509b2193a281c1cd0a3e2b9428189d08fe71fac1f080f700be10ac04386b70732147c57547eb8856017c07b852108220e2428f87eb10ae216c25a81d30b5221644208815073a0acc2bc883b0d1a125c2098415192e21523f5c05f085603dc29084110a3e0f8406e87f3111612d40e987eb073a226c486857f1966079431380f30b5e315c759490d8b522b0244dc9c9157a140e15985031c39222e06e838907c216a458b89e1056615e4445889b06ca15fc23385e508620bc463b867491372ef463a8b129117104c20a8c97160d1fce28f8b1903a61fac1ce8ac28fd70374670883a885703dc29084110a3e1fcc3f5839f08560e9444d87e8900b332c34a442b8fe61fac1cf80f700be0f8406e842b0b522014486866307fd201606e8521116a0bd450186310c4d1ffe2cf8bc488571fac07b87f3073e017c06e852108221ffc28f88b70856246c1b2846705ea074463847eb8fe603dc290841100be147c3f580dd074a2344079839d0a223b4a3f9c0f70a42104402f87ff02ae147c47189130fe603742d4891106ca11fc45883a511ae23ec08480f30732040473847ff87120f843ff8805073e0f84668888a921b18943378437086a119c2a1859505e20b22445c1d1180d201629088e511d6387435085dd173e23423ffc51f0a42238c48987f3121a037470e86a10cde16a448888d7073241bc21b843511f6119c2098c9480bf03dc29084110a3e318c445805f0ffe0e7c402851f0a420e943fe889b83ca0f3c44ac5111f7520161f080f70a42318c28f84111116017c70a87ff8a3e14843ff81e5039e03cc06c8eb50a22253202fc965100a021c0f280f3177e379c6fd821d042e081c6718ded00be37a2445c0f70a42104428f83e11136225445187e3073e222c2d488a106ca119c06c8437113b18c4338488b8a42147c44d84b51116227428c86a10bba132428288929bd725ac2d489689b8707241ca8c7089d712dc29384ea8ef3000c3bc4cdd85660b1a669ca29059d31d663a8e1c8f2f0d443cb4cb396820b3a62fcb6318812e8633a85b902652e7e2828bae911743bc45147f985660bcc16347f785660bcc0e982c68edf1dbc26746b988062e842674547873e021c35b45038d42189416644dd88062e845d640f7973e316c2cc84dd01ee21a42d48dea81ef137407b8b450b3216a43088b4281ef03dc70f84dd173e0e2407b859907c2140c6e185470d721fdc25a87f903a618444454bcd8c4a0b1c5a0c2f10bc9222e2cc87f91116021c62d89f1056616745a085190b3e2f3462f8c7b8082026a5a0c6a10d4e18942e882c704b60bc489b488b8c222c023fcc61111e91fde3088b3a8d731664659454789ba0f8407b8389173e140c2cc8611168d140e2cc85a912f223dc59e89f30b3a12d40e982b30aea0be42a785470a960b1c19a86270c420cfc29685af0c5a0bac265851903de13942928503168113765cf8c5b09ba1ae444585a906d2222235cc0f71c3e03dc5cf8c5b09ba1ae42cc83e10ff21fdc63d8cd303a60e7c6038cd199a21a52669c61110fd31ee308885898af167c28c47f78b3218443fb47f998b616a43fc885b110220940e982b3180b0be43b78c068eab16a440546b9901a16642d48cd289bb03dc70f80f70d7230142cc83e10eaa) (ReplayFast.packedGroup 6 0x258459983e9159e0e6c67486b901aa3c5a4b0c15519650cbe2cc82bb0586153c19782bb0aae254e18c85e491ff155c2c7432f99660cbc3fbc65506e51f5e15d87c18586158c0aa8c65087d1e5e2d588de8cc7036c5da45038832125a017caff005e20bc33187d70a0632c2331c663005e20bc3cb839711d22b041ce81cf0c9d1e5e331802f105e1b343fb8aff0f82140e3cb850302a241f4477c0ad06a20dca3cbc5990ada19545d3837302a21e5a3fbc6cd0fee32d41cb85ab1505198e017882f0d9a2d0c5808b3307d22b3c1cd83ff0cc617742888bac8d9b129c36648cd919a23b62d5891a91572bd444ac5ab14ed193e6698774805f00bc327866f112a2d645be8b69093e19e450a48958fee22541cb839f12122e245a64895961e2c2c4f2849f0cf11fde5b68397164519be0aa8815001e122a327c02f16562d1c2f0813902aa2ccc799849f13b5178640a817b001e025a2a3c1550a07318c40a448b82aa323a017c02f0fee04e40aa89ef03ca0e9432785e1082e19bc281854716521dd4335867d0916127c72b88fe8cdf105c25a8397112a19bc4b08ab713ba0bd41598b7e8cdf105c24f866e912b25ac4f382f51ce117862f0889515ee23b44b689e914fa2b1244ac41911de127c20c8895091619fc2ee88ab1076073c44b48ef91ee2b444bc89f30a2215f473648958832225424f848b0cfe22ac4af839b129d2256568839b1605193e4778ab90c9e262c56f81d11129193e32788f9160a25ec0e98c071452317a327cab9082a10bc32786710a5a20ec0e8851112a523be57c8b3111de25bc4f58ac714fb074c15982f51e6927be01785990ace0c5c44dc65506e91fde40a8c7718c5151e44d8919133a1dd40e986710cea14b42e984cf0a82036c166402f8a8e2e9c0aa81510272054c08383a5005e178428187750cd619f43fb8b5b0b562a523fbc4190916127c50b8af302021fda2f0c9ef1689151e5d3815502722c342a385e11c220e5c2d58a7c9c2316ac54345e1893e10642f083970cdd178624f85ab083217844dc45479c2216ac2a34e118b562a22586cba702aa38447a18b2d072e2c327a1cba7027210647a1839711d62b0c7a3c39d1cad3d0e47b8b03039e412c33f85dd10763d061cd8ad09c232c445a7890b166a0e7c5c4c415085e19c42968e108e1b05443864679882a15f408085e1089e04e433c81790cda2e22734c2f105ad27f62bb857913f92ca656b8e6913a927be5948e4f13dd39b625a81d3056639b2734c49f0bc1393e24f84190bc1276e2f089f093930e7456048ab896a177473488ab13b6393c4e5466f891619fc3378775073a17844e44b8d87362e3279fc2b31e6b0e6c7404b8d8a222e3255cc39f15711fde2888f348c1b15f430687f695730e7455c4f33882e10645954f3180061d62796c30d0606249a78bc07d02fd3a0674082c699d3074c674883a9ddb25745d4896a997f19fc350851d0a3208b42cf8cbf06753ba62c185650f3f12fc3cf44c78aea131a772c049075200940f34ed3860a2aca0e2caff02aa17b440a833b08ba0712487c90f062225223f9c1d11319071e1ae829b052e13f20e2c1550676071419b8353038d1aee21284bf0fe509d61cf8c0719221dd2038c27500e1131e15982f9092e126426286bb058e131c2c54c0385660be46014ed1a09a1bd2715c6bd0d1e19b437a8e2b086117862be85e09d870c840de4cd199a220ea759d0c7180d178608085e09ce30acc4758e7116193a8e0e988a29d370acc17b8bc49d2f32446034b7f81b611d45bf4e858b6e1dd2740ca29107517862f0848a99a7324441d454794fe2a4c669839f082a151c60341538042054a738c4190afa074c6014e6d892e1a3437a460d85661832734c2b30afa179a473c13902f1214e2c0841b08fa239c22080470752038c1c088530cbe118a72bc51100c216cc5c64e53904e042401082c31029228e0e888a29c9f074c1cd883a9c8f0e745814e2b81aa072416d4e2380fa05ea70fc4b50a3522f62cc88bd102938762e886969c2b074c5ca4df985fe247a276c1f309d917862f0844e97872f0c28c4df1886a32445d64a5d82aa29726f7c3e907fd332e0e98cdc8b671a542d983de891f073c665439787d20e7c3ba848f0ce204e42d783970675337e1c283a899a7073c4644cd18cfa1a32665c39f0eea32442684cb9873e193a631c00f0042318a63bc2bb062e31da659c17902f600fc07a4c978532185a64ac0db09b112562cc8494991f025c0bd40cd819a042263bc5ed05ad31d607381e105b531961fb801118c703d40bc4c5f93ea23e462bc2b3039a10aa3f2c33b0fca0cda5e2c0db18bd2ef60db84fe973f0e648374423884623825cdc4b907f12d8e28f8c269673147c1fd4b15801e00941d348db86060c4c48e45cda00e393c7fd80350b991c3605188da8483000c38641c7802e071c12080ac95ff01dc00e8814921f0c3c183890e95f7266c4b483e913192b362ba857312452ac6189894a93db01dc03c833882a7054c40a49e380ee01d40be490f85ea27121e2c3190789125619a84950ac91ef62b487bc921b0e0c1fb40f7845a03da479c51f0c21239e20d847d07c9238682e84fe91b702ac0d090829167106465c489b96ea0e7c590488b858e188c33c48538836214a2f0c5e10cfd21962b88575142d21862908bba90b7)) (q (ReplayFast.packedGroup 6 0x15a40ee860720d600a48678cb28b7f16fc76647d7a09e236c48b420984121f5a48bc0e105b1240e1a189a291ef1424577485590aa266a477c1cd22fd222e44588be91db0c8416b48db857a0afc013485390a61672445c90d111522d614c81f8911715a428f873b04c621962ce853b10a718cc0144801850216723ebca2b068e27123e0c32105b9053e0a781788f172e7416d82bd004d1dbe07582dc8e77147c386c569088e1c062ac859c8cdf36bc804820b1fb90c2633783091da6267a337cab3061e252a184c3091561192e1a18345134d16fe2df8f2a8b9b369476281211ee116fe0878db68ae70c4417f89c48443287c1a389b884130d141a189b0838b071400185a90f1d031e1048225044208446bc40c5818a031c2b245478a8e3f3c1098d9a8a8f08341118d7a8a33243c281c30f11b513161a8864a891711d45714397891611d41cb448b965a11bc56843c5891611d41e2448b950e11bc53543c588da29b21cbc46d15b505f60be847508da2b6219bc47708f2234a0d6c58309f505f6595846f159d054e3578c68805f00bc1cb8153035a05f42cc856b0b3a295c20d847b095e0f9432a870d0f9a23ba0bec3c5066e0c3c2d4817d1642285c48c8af307360acc0e9850d085730cc163417d896a05f44f389ff085627620bec4b50aea0acc245890b02fa240c281868c89170acc2ba84b503a63854601850d15b6106457143378ad6131423d83370b520b0a19bcacd0b5226744ae84b50a1a200477642c3860624ba0d6c1530b3200bc2b5848b14ae06b425786550e1a2e9c1ba837302aa0bc41a88337015a214c0e241ad88f6120418581ad056219bc161891716d228545be8b5903a615e428c42c38ae6151c2df82c30b9919be2568c4c835b06b4337891716d228545be8b5903a615e415985188cdf12d42b985470b7e17340e982c3056627941f4839b099e177465f45cd920223a418e88b4858727f40e982c71d0218841cd867716160b0c4f245bf95b2275c18e8ac08a8f246c50c8af50a8e2c8a2b9cb0f1212281c570854783a63cfa28cc88b0585122e017856b02a60e5c24584c594ae166425786550e1a0dd41b982f106a20904056448b805e0e5c23d84811336260c4968969133e0c744c683c582aa2e9a18ec57d08320fa424f85bf0585054e0a983c50639117e231865f08bd10ae2b9850d10022ea21e2c587061e16a42d68cb1138e233c53c82b30a1a385218ec1530b0e0e5c65442c1896a2ea20bec8eb1752237a0a9c397005e05f40a985630562155c160844107ca03540748395078a07ac18e890f1f5e1c043378cbb203e10ac245891703a6266a245c3e9131a33a4484442b82aa10fa0a9c3970b3200bc2b5842b120e03a40be841b07ca122c0a9831d121e12bc7b9870d213204146d5848f822a3c8a245c58119bd10ae01781ad02fa0cde257870d095506b620e8155102a00940d6433399a2412a0d6c3f7087d05f60178481072e11ec48781ad0ac60ac419983c7072a2fac64f817d02720cdc7408cb0866f074c48089091236393c45a417d917e05f2199c1ad05820e5c0178481121e0c7423d8e530b3215ac2ce80e903d613142458c9f191e054419984ab066e074c828873b12110cde00c85330a3106b61cb802f0902243c18e847b1ca606b464f842b02fe0cbc865848e835b0e5c0178481121e0c7423d80e9035a0cdc19a815102aa32c422e8e530956151a215c42b03a623b22a3c02f0ad60e5c2cc80190caa41440f2848f0a8e17320d6c02f072e1204487831d064a2e9c0a8815506620d74146829b052e44ac0d68cb08e77240448d8a6511691c1648a81d3133106b60b1817503ca14642a381ac8cdf23a40e989688b9b3eb480382011fb5151e3f983e9039e23a228ccf9b1f66145c7d641ad9fb606b42e644c5922e266c50a876f16b1126625a8518891f359478281151ec910ae0e88948872f00bc15d80eb05b60cbe0bf804104eb025c0bf41c580061e2a017c1c5065e09d40178da310ca16a44ce8919142e2dac0e982b305f2105c262432f8f82151a0e2c275005e07146d185a916d62464590850f091d07163eb82bb03890b0e24f832e84eb00bc2d4839705620b0c15d89610cde10ac45b8a09125e09d44f3442b91ee105c24c8704872f00bc2d4842b0a8e19bc39d88f7072e105c24c896a91ef242c4c781d305f20acc740839d15c519be4bc89f311ee0be41598e150a1a2b42215c91d0cde10ac39dca09072e279a215c5750e76105c181850f08551cee2ba8b11073e0c0c287873b12db1af42c5491d93e623dc28785750606073c768858a8e0b105c25a892f0e0a25aa3ebc02f0b0e32c44ed82bb056200bc25a896d0b5a1f5c48e89dd082e126445389b704eb074c13a49dd919226f453f81d3180924764a0891d1276105c382c5750e09276e0178587196200bc4b685ad13b6161c2d48cb5072e2a124edc6cd0b522a6454284150a1e32e24b6c02f098f161c63744c5858e18a42628e84893312d4263442b9c56162a197c41920ed00be01782b105860aec197896d12c2276c24c8917163e2da450a81d3073e1dd433a85d30855126625a89dd082e2724327849903a6246c2bc88b493930e7c4e449dd92122c3c50381d3073e0bd474049db92d2266c496898d133e0e7c25a84170af212624b6c8f516862c044bb81d3096a) (ReplayFast.packedGroup 6 0x344c1d9c11919f90a1662280bf029212141fa8351095a0f5c142434980a60d8405880152132241c0278183035217f485a85fb0d4601f40bf806d033e1eb41fa8c8d06a221ac0a583b30baa0d2443d435186a20f4c68a8493890e34421a8cee3090e3b7a0cfc907095a067c2208421020d01c624388790b521282027c6a318ed00560278bf7002a241c351816702d601c463141b18312061473c407182d6209c3518115188639ca027cbf7002a241c84c8c5f02c6059c0b58cff09222fbc256816305e2000c0cc8077121a1314068401598be42640b18167027a2fdc2b5843d095e068432a8c9f064a0d446578c750186220c0ad84930d221a8c030804f02320054695404f816234bc6e68dd51b4236540278185080e094403881ab0362439c6c24c9f887a12bc0b187a92132059c63a8c5e892312bc2488440991f15ac3fb4c8d9a163b2c1e98ece98ef33fc631ce8907a63a4262fc56b2132058c0b3813d0fed30161d4802301dd04f6635813c97ef15ac631859b0fee2fdc62f80e518c6166c21e84af02ce42642b587cd0caa0dd418b8c0518eb32bc6064c0582c601f403b88830c8e0dd460282d504d1319618b859498bf2fdc21e804702c6426465b804718bd318e5fb843d095e059c0b190990ad62eec3d4813d0b39317e0b3816301de0304606cc0d025a046468c4c0d9a8a04547754bf782d642642b5816117ee1672602cc0518192fde5fb8521180b16a46024bf7920e05ac0b381632132313424084af08822fec2488bf6989b1484606c8dd010e2b02602c8df010e2b0a5f5c00d17d50cae15b832a97df30145f788271d053016178812b17de209c67f4c03833605625fdc19f02152d160918bee90032d144008d0697ef398c08a8cfe97df2fc45fd4beb80460ea2148c2911fb20b9c80c429185c60b847ef41bf837e0a448734be783fa02ac0854039807203d2295c21d1a09136e27183bd09b614aa5dac52104d52ea6060810897130a640fe4b7f833a042a5adc0db17cd23ae06e8a028ff301240f546018c021fe228ac51505ad23965ad88eb170e2392475cb5b062e23142d588ea91cb239428588d096b72d6c4744b7d897e0efc27f4b5b8b5223aa047c37b080e014c039818b0bb2428404e91170b8e0fbc6068143011d2d6629a859c876f101c1bd83b6817b02f40c18148968b048408a8e6a966304547844b2d83a23a02595c139231d2ca67928bef1b592c86087810d1ab92c363f884ee9607016402b80551a3e3c54778821d02423c0416a8e6695ff1484156853a95ef15ac2b2843b05b50ebe29183ae81fb013c07e4adf8a462eea566c04720d603c2268c68f09a12b1e02383a685d3063c1744ab9853214ea542c4bb0742102a2ddc5bb07f5269e539852714e92006090810d1a451dce2d5876c8ce716a42d6877286b7105c21a41df83420d6a0ebc1d70ce6077c0ee82631509077e4d3851903bd1ed63da84fb0a5e092a0efc9a7064619cc0eb851f0ad2098c54281df20a22002558c17f02f6030c416434d869a2aca54ad12b00512a1628f826f191a0aa253fcfc11bba08147f742a984de09c4154824a8faf07843eb4a6582fe05ec0708a64936308cc12b47e7894e1f9a339c51f0ce631242b481d7136129f65f88d4f17ee34224d8c91d0b3919ce33988658a3e15a43dd4141847e26c40a046738a3e269c89585690b3a00a433988648d87174c361858a94cf0e8420f83c68c630fa431844278b06109a532c077004d286603b80790675285e7168fa704a23e7248bc07b122d27f64fe8ff71c92094c7d449fd93fa093c12a8e4293fb38bc1288f9e914b0d141a188a48c7f08fc014863f03e927be05282ae93cf02a415744238aaa108a123c289048d0e461c883f693bb0a2412149db84660ca24e2c0ab055d26de28f8446934f075c28f85690b3a05ec0bf89a722ce1ad24d8d0c521d6094411e49a78ad216742ac891d134e0fc20dcc1b90491269e0bd817f10aa459c0a38370858716a4161496b85fe2586185892c92970aec16c435983320d62354c0210d5124be024840a923b1c240bd817f00ee21540619167008e00a448bc383004d222e2b0844685870c3c161460391163a9468981151ced09ee156827083af075c3018263123a09ec0208916923b147c2b480eb0b3a157463a82db122f077404b427b8a3e15a42ce827b0aba39a2445c7b91a5e048477d47b9821a043c6ac470d8c6614ea301c51f0e1a010444582f103ae2fcc04b45bb874e12ec22342a7855a09ac1b982938526092a13dc51f184e0d84865807502c615a42ce85590e120a040fa83f10f7200a41b6823f034e44a448b8179027a32bc0c181a3017e06a42fe8603216a16ec0a485e90c7e093413582a7014207fc13d463f83da18fa48bc7b9005241ac867488ba196147c2b4859d063e0a0242ac0250042433c130d1b50051075e131851f0ad209840eb859d0aba31d404b41d783ae147c2b488550e020fc242ac26103ae147c02081e3097a102a429cf851bba045479c434d94ce0d0450c42618a3e15a4130859d0b2e430c184c357005109860eb8c492196147c2b484bb07e20774130859d0b2e08f41918281061244ac429828f069a145c2d4885484c7147c66141d7808601d428f85691116309c45f81d704c6181c48b853b0e120e842978027015a038c0a749178f72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc03d8d4300f2364c03a8cf50c92445c85a81af00de35b40b1808901190176270807500ee17dc32490b500ba020c6738327017e053202ec5f70c9a135c82f844d081a064403c80771a7602fc243810300ba0d1c252408389c217dc884840d0322014c035807704fe020c88580b31a7a298c29b84fc87e7138403d807500d601e403b8cf31b6a34fc6c681931a4e020c6dc41938afe03f6256858e8107062c05f837b080e113424381930bee0fcc32490b5177205340a483ef046a08dc041808501f91a164f687a68c271f3c288878c8bff01e403b874880bb01e403b8d3b1a42365c2fb805d029917ee6778d6104aa362a1d6c5fb0bfe0eb2307c3271b650eb63ec807b1b961f3c3ce83ad0f1a0e6c6df45ff8afe17942bf80a500f2007403b90e709fe15842ff833b026d17fe052801d21ce360403b8d4100f23644051801b067604141aa8d2b1b660c9c66045fb8bfe17ea1d6c01f00161e741d683e90e521f0a2ffc0a5003a14c40fc85fd9ba613946c045fb8f9214443c345f380f2364403d8dcb1ba6145c3ec8c8b0fa1175e61582ca8bab148430845cb887e300c20745c78ad22b7a2e2c25b1c3a133a29ec5670ad615b4567895b0a03037442744ed90ce036c40544c98b562d72251c0db12b51286297853a89370ad4249c233065912462bd84ec891f2e2461a853a890b3f7479382e7203910b62b5859c87c7074417a82b317290f5e21f87a9081d0e0e007861286a300fc04d4349852e185a198c02521cd0a8629181dd184d09e6291844684e707cc15b82ea8497092c2808d728497092c10582051f55092e7ca82151fa9090e2cd826b0c7d08c62298616845f15ac3dd41cb8082025a0d8c261070600a20d5c90708f606a602383e4833f0d1c15b8328830f106429e418582d605947064183a032139c7eb4181955a289c1a389c0825f08cc51783e91469041e14a824a81bf0e6c26440d18902163a062c0c51fd2138c7f640c589ce139481e40b1816205a40b28e208163384c0b58f448117022c6f9407f80fe37a204fcdf71d1a059c752408b9d42059c744407f9cfe059c74a406d839a073c4c9406780ce249c0e688b080cf07440e7888e806b1f3c38181d30e3900ce52980ac802b0b541ba400786c215ac0589099002a001c21e80330fb602f401a80eb0b3a019c036809f06da022c03f85cb042a085c24d81a9030a34ca04fd099000e10f401987db191d019e023852109aa184c3fc4035a132001c21e8033017a1f6c00a83610ad6019c126859d0a4600d4036808985aa17ca01ac0b1006a02242e285cb0c1e126c0d48181013e061c0c18185181a030c07c8325035e03140968f1906623caa062cd271106348205ec0bd018a046408b8daa818b02f4692812f1a5d02f6096812b091d019e0338033000e10f484c856b0179019e0198007087a426404580c500ce01b410a82171a65019e1ba8007008e019a062c0b12132001c21e8033008e00541b08185022a046408b81a91b5617f42e3807f00da019e16a80668117022c09681151e35022e0458d22817b1f6c32a406d80da04b4598408b82323682036cd6f02323472033c6a901dd013e06280ee8067001c21e84af0182197a003d099009e049400384af033e180a003c4ad0872013c09180b12132005403e817f00660d840868107120e01b42b586a3000e34c40d18d2b14fa0624029840d035217f42fd90b50b8e175404480671a3224340458d21017a349c13c8655100102f60cc833101a1022e13f82511a4e0db440040679a6204e405e88770e35001e48386a30872013c0589099002a00cc1b0810700da209c43b8007030606a42fe85fb216a171c05e8067011602240d581b100a6037c2ea41b19b9e121c6e541ab87c6375c2068dca81bf093419282730462037c6cb84871b25037e12180bb80420422003c0b12132241c413804f020e00cc00a806d06c215ac2168d471a82350c0c4805306f606a42ff85fd0bf6175c2e38887011209cc12680bb000e037c0d5822f03960b1469d8d3904861fe426a8bba817702ec08441078242013e84c807d02fe241c00a804f020e0d241508183031206c44138e8e854302c484c801500fa05fc027810700560d242578907108a1a8c21c8361022a01340b0806d0ad606a42fe85fb0b8e022c0448351104e1eb443b884707ae3b7432a83e31d820a842ea43d7893e21421a8c1611cf239cc20686550baa0a847354349822a12b40cf812d1ced041e1a48907095e345421c86a3108a343c2268cfd104e33fc3d688770926211a027c0b1213201f40bf8907002a0d840278827092212042568107036206a41a885fb19fa3454342840d089a128c2d4887086a3041c1e98827050b045473d4107904e1a8c6878071822a39ca027c9070d4602c484c807d02fe00541b0804f030606a42fd8685020e343c14284af0f5a3b6424083f51daa10240384285895a04b476b410786c202c400a9099120e013c0c181a90bf61a1403e817f020e0a141a4c4ad033e0f5a142c4af0f5a345424083f5081a01c46884107850a0d8405880152132241c0278183035217ec34285fd216a01f40bf8349095e1eb424083f5022a12140ce8351020e02ec0a44485830639e473a840d00e10d2648384ad03421d3c255428586c202c400a9099120e013c0c181a90bfa42d41a4828487af) (ReplayFast.packedGroup 6 0x3d240b58e16818b000403a8077018a05dc28986e0818b0b1403a801b001601dc0bd80ee813f0b1400080750036002c03b80f502ee031404f850f0dd5027e000858900ee0b1403a800b003603d40bb8713013e0314162800b003603d403a807702ee1c4c07e81030002161c03b878909061ddc3f383e90efd040e000858700ee143424187cb0fce1e641f487b6818b03142c48000818b000428480c481fb01ec03a807700763a2a062c2c500ea01dc005801b01ea05dc3898001061a414407e8001058a002c00e80c50f4a2d8c0f18a230ce50316000830d058a01d4005801d00ee031408185ad0eca01fc51182070426078c6814103814a007406281f881fb1bb437280c59892370c5b140bf8e521dfa057c07500f2194204ec5ff0f4d004e394801300ea007c00d800b003a03c453280f4811b0fa45e184888113084c1118eb880df1c2c052806e806b15fc5a040018002007c01a882f20b900d60008089011a00d4381879d00f21f6403a807714ae1bcc043809d0ea608cc7078143015e1f0a04ec0a5003a28642ab8561013900d63ce808d0e0601e43ec800100f601d4005801d14ae1bcc04380af0f860fa47208bc904661d4c2ff8bbb0a3e14d401a81eb142d02be00f80770fce417204ed0e709f50226000801f078502162ab856109f100ce043840480573dc408a8f1c80030004019802a80df0df4308406b8f5639f2026ce191e7605a4749403381460294042835d13da00cc037809d01f900ce03d80770886021400980a3014a00cc10980bf06ba01ec03c8077009a3d447e58fc9090e1d2c3af83410e6501360428013014602940198213017e199c03b835d031a013403d807500d602247ac8f571c1a3b9c7aa840907a602bc226827f0b7a0eda044c085014a028c1ae8213002600cc03d80891fc23f7c24383d30efd02fe05280a306ba01e403b8fcd1fc602247ad40858f4e004c05180a50066002c03c801d00ee17fc4f687930aae17941b6808503c602ce1098223043a3e22042c5ff00ea002c03c801d04d202140f4402b94ae0004109821d044a00ac3a985ff0e3a27b439f833f0fc20acc2bc860480571f640008225043a084c052801d21ce0c943798001009a0294051807500d601dc05980c50206101c1bd813b046a08dc39f813706aa1db41a08e391eaa02bc01580be827701d400d807900ee3d4471a8f8702d2416c75b410380f601d400d80771f2238f47ac816920b63af2062c075003601dc71d8f571f1e05a482d8eba817f04ec09f90da8167013403d807500d601e403b8fdb1c6e3d4c7ec8fc7015e00ac09d813f080e0dec11a823721b50236511808c81271d2c11987be8103139c6e9405d82d2386a000c00100ba0294051801300662f44049857f0206031202ec08100020174052800b00f2007403b82af0a3e1e9c2ff833b03c6222a02ec0810cae01e403b805d0f4e27b419d836d0326155c2f287d280bb00042918b930cae0294059895300ba14c40c985f2816701d403c873f0fa60c6c38e890f0eda15ec0f980b3056627b419f826f05d6072430040b3814a028c1aa801d03f21cfc3b6871d0ea61f4c17983410305020632b80808117308c045408580ea01e40a6408181660214000807500ee18cc0c985f30102295c10686ed19e234f40b38d4c81670214052801d21ce024e05280a300f201dc0a58792811f17ec0478ceb049e33c2047c25104a6358a042c07b00ea01ac03c80770d0a195c0c886d30e7e1f643b689ed0cce1d4c0d783411a7e36346798db51b3a349c11a8233046e02cc203837b031602fc047809321b60fa42f780850291064600080a5032214c428f853a83270294298801d03f2064c2fe4191814a147c0c841af80f201dc6c8860f1a81064e2738080832312e42bf84ff1896309a0a6c52304d90236046876c8297155c610410380f201dc19e82e50d6d03163f080a501460d7c3428772813b01ec03b8555087d000632b8000811b16ac3f040839afa081c6b3405397ca357a000c001075a028c00d800b003a017404084e70fa61ce404687d100a617fc2c7810503d2020c08082071a39014e05280a306be014a046c0a50a61020605285310101022619387410e460d143ab4081814a00740fc807b1b0601e40408d8909c61f42041c4e700f6007c00580790f5e11f43c383ab0796363c6e08dc904fa101c1bd851709b501762ab80a5003a07e4051807900ee1e4c19e80530e7a1f443ee875109ce0d1c6be40538cce029400e81f900f214c4029805d0102139c39c87d5068e1d32040cd770a2e362202ecd8d0a2e36f2029c0a5003a07e403d8db51a5a360c06282e70e71000605280a300f201dc00080530aae1e4a029c001014a028c03c807700a615843c94053814a007487384fe80030eb4029807b00ea01ac00f800b00f201dc309866707e6064c0c6805d1a3233946908d311a5a121c206837b00020fbc1fe83a91a51000613f8487064e197432d809d0c2a17bc2ec814d0296020400085f880df028c41784aa80bb15fc5c3866707e6138403a801b00f201dc02e8cf91a8e365c193827f0106192488b90b5035e01bc6b8816302d2416c68a408380f6375c1bd8407003e002c1dc83cb0112371202ec57f09c201ec00f800b00f201dc206844d00ba350c6c9832704fe020c1de83791b82022606883aa8107)) (q (ReplayFast.packedGroup 6 0x95624e898109ae119c240897512b2105412a899d09b619ac63e906f13220e5462444db8aee19dc22781011255135e1b28255932e260412a895906ee0ed42858567199a167212ac51f0a4226444b3889f09ae260431a899b12b20e6c26d83650a72265c1bb8505076a40c480988bf0706397c3fc82551f7d136e240897518fa19c42968b8c89af2674417917a805700ac6d2446388f211c423b8ac4880f10f420342ef88c6030422f405f89b622a402f84d711260acc06a82f72322188431689b3068e237a02fc8bb00be188431684d7112622a417a82b30a1a163c1b2856f0b02236446a81f302020bba286d13b0a1a135c233858d0a2a13c459c802f11ad145606880f28a1b17945c381690aae06fc279c1fd052e0cd202fc4d7112622a417a805e89e3011c21e906b01e9136e41788d489af1e5c46184cd862e1452252c4810b2912263cb88c288d7106c37783e5008e0ea4011838108bd116e15b86b288b30e5406a8ce8840707940f48521222505a60b4820288af12ac0aa835e88a3115c5fd443181ae036c41a442b856a10aa203c04719360eaa1f9c31105fe26d21c6c38d20b90fbe007802101e10ef64aa83b9929a0e7c4a740e181ce03843cf414b8296036406b8972876f037463843ad86820d1c53c437d8a362934194437b8a4208ba1aac1dd0f150d36061815a867b00fc04a4323871a0eea18dc50f15d508462b685e505a21592107c56d11b609842b241778c9626ea0b4c177042205a2101c17702d2083c1018d728513074414482ce861b14845d342e7804200340f3426984d2162a059c0b31fe63f141028de0816702cc6c4821d1f2d0b961cf8b2c85170fe42b082da851328a4266427f83a22e52134c5750ae22822127c24f10be035c4b7424f81b2036c40141c38386392c718824f1c890976594825d1dfa046c6ad425d8256045c698411f8ad2303a05ec0bd023d0946119819e849711ac663423185662f120e1c1c31ff2094c7d541c384aa09447d0410585760b6a05dc28904b9006e8aa8ce3003602ec0828de48037006c1188ded051637a412581c319c508c632c8ce3044637ea00dc01b046237a46fd80bb042609a4671427d89e213dc2b242318042439a0e1c2131bf502ee05d8de90386092c67141c39bf602ec1098de8817702ec1728ce2817709fc0558bb31762070c13e8dfd03fa02ec279823084ff02ac873800f20a2379413f8ce285cb02ac5e7427d9bee04b46f241c39bf637940968df70a4a02ac1098de904fa378c87381fd0176070c22d8cc4817702ec873427f822a378a13ec1151bc9041608a81051bc509a602a80ac849737ec10391431bcd08de36e918e846b08d45c5811b17e908d609581171709089611182151f8106060c08a610682284a10dca0f15520d0452d4219843226fc1a38a2484330d141a189aa841306041a28343135907ae22c84510ac904c609888a711720d1c4674131914a22dc1a088c0823f047c6ac8f7302363bea08fc11f023a04c477a41af84120d320c9c11d025204b473241918322094c1278e02832337fc1288f02831b06343f680db0fc5063606b80d9112d023620c808c831745540c582ad0319062e0c585670ada0ab41918519043a32aa0c5c2ad0322062c15685670ada064c0958c52832715ac2b68121105a064a0c8c5670ada0c8c28c8c388317159c2b682ad064615b42b382ad0a3206440c580c11802045461c418b83220ab42b685670315064e2b3856d064614645f14191801a0ab4828818d8ace15b41918519172d062e1918519187204845f1417782ee3ec47ee82051b5d05de0bb8213040e35920bbcf8b043a35ea0b4c1691f2a08946af41698432086c6c3414d8676066419a414b90c6036c40340c7818e151c33741498d3e2f846ae413f81b60364406413ba2aa014a059c207042635d204fc09f1ec6084c6a4409f843a081c6a5408997b6022468b820b1d7d0226044820d1a09014e125809f0166014a081c10310ba11d4422410388de11b442140fd868a240a062c9f314920d0454840bf949e27fc1a08a98813f092c10b821d040e35e204ec95d012716ac49c407b97e229f45a28d010222346a03bc00f004a0eaa01dc0eb13c5004e20b80d90861000652b8013013e00042d4871e8027000401d80130b5a027436f872b0bfe1d0403b8b930ed208cc37c40778bfe1d0405f809304661da201dc00100ee00ec2ff85ad017e024c04e86df0ed21d7c3ad807b0e8102fe0008a230a1e1d82049c0010a1e1bf203dc233017d00ee04f801b001600ea03bc09f0036002c03b803b81de00ea03bc51f1726024c03b86e30de20fa403c807b17261b5437885ff0db608cc642851f140901de2ff807b00ee031447286ff0dee0fa40a18c29140903162ff807b00ea031407e808702061d441f48bcb1409040e0a18233007a281207ec74304661e6a062c5ff00f201dc05f87430286307450240bf80f601d403c8077010e390470783e902861d42049c5ff00ea01e437487950df6021c0498bc1140900ee38b86d70e221c641f4803a813f027c005801b058a03140b180ef007601d400f807701ae241c82e9051011603f405f83d3183102fe05f83e90eed03f600080fd0a1a1e2207ec00b013e01dc00d82c5018a058c0778075000245442b585130b3a147c3c1403b80f601d403b803b01fa) (ReplayFast.packedGroup 6 0x62e1b986b5053e237c0e7850f031508c615b8af30a1a25741188adb120e11ec30980d501c612bc1ca90990cbe33a43ed857111bd08c615b8101136626bc31780d5046114362ba86ab15b6143c28646c78a3216a42ba8aeb15a211dc287815d15851ab62d485ad14f119460e486ad173a0f842e545198b5227621d6c5a915d50d0652b8519095d03f607e89b501fa0eb450d40fd8ca20d0407e89d88cb7196c1fb46c58202088c09a42c78ad6218211ac2c70c4e16bc11a8afe8a13142457246c1861e247a0edc3c700b2108420f81db03aa009a35bc043103d1a760e681cf12a919de1858df88cdf0c7c1ba466b8ffe2972326c44100922eda2e1c95b03a623721a6c3ef05b5056e0ad834d05ce0412001c0030b851466001851886ab000c1aa464780061e7a302c0031dd1038600180e0841f000c10745f3800641fa2bec0030d9114960018c868a03000c48b44c580061f5a242c0030989113e00188da881b000c3c54389800620aa1bcc0030d89028600180a0860f000c3234305800641f217ec003209d02b600180ac804f000c01342e38006411a16fcc37005d0b26620830717490ae61cf884084830e2423242358a4a12620aec15d12d908c631b8b2b02f107c606d82f70c0907160a180130d9e0caa0c5c18b0de906ce51681cf0546062e35b86968313021c0b8403f81362e6401f83c6828f2b3c4e48ae881ff140456740b5873e29aa053cd3302563bfa02dc11b022e357202cc2c905b5015e07582c90d81015607580a70d81012e05382da801303c416d400380060bc4004870900ae015411a889a8063021c12d4003838a062c4a381470ef2000c3bd84150da2062c004805b00b2015c02a804b08da1c9c080857d1e223c8469280ff01aa1ecc1b88c2f0cd63bd419f8f1f0c5a19dc0d980b506f200c44d9844f057210340c481f121b5062e0a3800300120c5c417877b0ef21c9c1188240828f000c00484810e4e0abc3c2818b0e120b7c3c0814704820c5c50287cd187d0b7e38488f2855f15fc068418b97f2000c3bd84190efa062c2f987c483171f3424087c6828f141c5fe40a98a0e3042053c5630881005e1028f0e80130154054818b055e016400b80a700a6051c044800903c6015c0a48801021a0b7c1068b02836b034424081b485c3027c7b48d5d040a3db20c5c2e1031614843a242e18a421c2402c80550012005c029869d0b390b7e02b8055021a048469942c98ac60f1a148c0db19aa0b220c1c0eb078e158c16c40a7814e193436340a78152029c1ae86c700b6016402b818300060bf416f866f05c20f4c1488f2885c3016402b80551afa0b8c69342df8006016c02c805700aa121417082df1a3e0f4c78942fd8d8e02a4053835d0306000c17e805900aa1cd41828169018e1c1c0ee89e683070bf402d80590e4e1e3c3c0834517a6060c33742fd80b6016436b87270f1e0d1433785e50afe060e3c282fd03051b5e00185e50afe160436b82fd0e6d1b5e001805b00ae015428286d7090a1cbc1da8f370236374236bc05b0cde409c1da872e8dab14845024485867e016402b848505c20b7c78a46c78daa1b1a337c05900ae12143378fe48dab16a43b846c78d8e02a4053805b00b2015c3b58f310eb2251c3ae86d50afe0d743b18725076a0a4479482df1e251b5636385e50ed51b4e10a8d848d8f0bc479843c1883a0f02345c68b16de1444576468b8a16141c57440858ac2155c2ae856309fe325c04243bd80921a2a035d02d2052145c800404d809a01aa0b5c3bd12e20e644b2404d809a05ac0b28e0a8d6f17444d846b38b522b6a34fc88d10f2127c4384685837e31a2189c685141a0c4c4df468586020bec5534679887a03ca2f5cabd15fa0e7458945bd8bd616f4418401980321b1a339d0392006145c819466f85c63cba32ec1cf1145195e0e886570a0e215a32dc81d18cd037e28284b301bd195e1828c1a8c1f163c233860f0bc9194607e8a3e8c9b16ac2d687de8c930354483463f9a160474737413f827e21a406b89788c6b0f0c5f646158e8e25222f5c5eb0b7b16f441f83471021184e20d83e48c1f0bc4302cbd9211d13b627680d901ae25da300c47b0ecd16f61a18341104909fe7538b211dfd086e15a827e84333b147b8810d1e39057e10c821a819f033c0af406f862e01ba121c5990485108e2af8422805f130c017454b8a9616f20a0d0e1028117f61568bb48bf7160c5be427b8a4209ea0d5c41b035517e62368678854f148415342a98a420aa2211c429084517de1628ea28be71e8c3a245ef82261ee2231c5990c7d05f6231817c8bb30e041c583c68b87011484945bd8aa615842ac83228b670a5c0fe458988fa11aa2b8c521085913be288857d076a12cc0f984ee8a8f15ec13945458a420ab4101827a8a77037c1cd85b28a6f15fc6458bd1184e0a64625453580c6096a298c2b71365146e24084408a33206c1b844db81aa239a1eec1cf19d509561ee86351336095426d8515890212ba26dc80912ea03cc06c896709b6202431a899b0ace30dc44f80870132006a1eec6351336259c4ac8255095e119c23f848100c226044ba8399173e19c42a2854907ba0f7c20283b50a2201f44cb899115622d8a26bc39f09ae331a286c58b0b8626ca26dc8090b32165c01e89350286262a12acc73105e095226bca410ce1))) (q (q (ReplayFast.packedGroup 6 0x35409c85ad1072232c0c48a808c0b429434245f58b2e1b521dec5ad008a15d42c3812f0626162c35e866d0c6e092c190815d077a14962928aa8877b0b045458ec30576252c2f680d502aa423c54d42c18ede03ac1de818282bb092c2c3812f06260c840228521195a2812097c5ad02ba092c02285750606162c35e868f0dea161c19081c9037a04bc16081cf11890576125815d0aea161c19080450606162c35e868f0dea07243e082d7037a0af419e82a882bb16b412585750b0e0c8402283030b1617d435e868f0dea07243b781cf118e057446245f5808a161c2ba85210b161af434786f5039223b42ae8a04849716b402285750a06162c35e868f0c46181412585870642140c23585750b161af434786230c0a148437a85f503a21ab45d7893c8c0b18144658c571285181637a81d1039e2242125c0450aea140c2c586bd0cda1a3c2c3832108d6148437a8bad072a18140e8893f1276092c49e4605885a156c140913b078d17d6216847b194d0cae2c1841b08f60caa1d7c0d901b61ff20a7c109029e042a1aacb930a462a141d783fb07460d5223bc4b908ed108e211868a8b130bdc50e44c58b0216221c8c4c5072117c65d48109057e0b622f3d03720820f346ef43d7a04e36ec1e6902483570fdc1eb40e58ada106c48381ab01ca18122e1c10f1e7116461a3893289270adc249451982aa1f921c5c02507160b8a26cc109175210842204471827205ba104c2b30361079e6518ca1186d06162b68bba8303148466c85fc810b08240c0407f8a9e021202ec07f030a017479e4009804a008c00881e70011113e10689b087230b5c16e80e7089d0d3615e834c86372ef417142c786a631a2150c53f099d09062d685a9138d06c606e84d881ff12141b9404588e203fc0d880450a260a84163812e81ff011428981b10636148c25c82790ad6161c07f859d063e450c14041b7867e16420d8c045063606c4289831b008a31245b181c90a32147c2c381d70ad62eec1c883a30602078c35481b7048216a451f885111be2bcc4ae8ae30466050c358454d895204ca0d8c51f150a2d8c624800103b228140d882730aa2241c28443bf82820dca195c90706560efc177452591962a941288a248a1f04e471143b787320eda286c8bf02fd011602285130d5912862d58ada808b011418d85870542054e18f8bf2828b02ac1a98152808b011418d8b631892147c0a281d9036214242a88a048363315425090e6828b0c6c5b184b90a19011618d8b63189201242c3800103ae147c25c85690b0601141d782ad15fe14bc0ca8c4b04da17ec65e81450a49011618d84b90b062d8c62480490ad214340228687074e06c485285fa8a1b426c28640458ada000404283bf089d0106020804502fd142625c8bd107022382183c371060e12ba1aac27306a9000e00683a30a122a142b480010816157c2ac8553000507e60fc88b51041143628f8c130c8a111a284c00107f6111c1d1857c891b450c84c83fa88ef12ec31a44718b52144c47b42df8b320b7a235c5ad17bd10de1f48f82884b009400881e68847143c289850887af10741eb44059102244c0438b18863716a418d432d904e307a139c0ed04e50c6e289831a865706ac19541a983521102195c3a90c25000e00183c6837710740dd427381ca009a120c4230b9506ee2b585970db206ea11ac4250c0903fe18186c081f704bc4eb832b01f6213c51e82b715ea0d1c2bc8ae901fe08d4570837b0c02237456c81010482256c17b89a11995090651e80ff109e08d4570837b11ba10742cb8a05189a2bc4119819f0c76018c2d7865104b108d615b8347028645c431e85b102da2b6424f84190d0505b6483847b0c2603540b640ff909e0adc1a38acf04e6256c07f823511ba170c1668621226218741198af0846b09cc4ad82f704822b842cb85210b3a1534139895b056e0d1c4758621226245c430e8139045a10fc2fe83e1039208d4578427384822b842cb8a050daa31344e48ac111ba2bc4119819f0c7615242024241856e15e40a1841722e218e42f384b515e103ee195812f147a2bd45748231063e0bc44eb834701f62b3c07586ab02f22b6409c85310c5e18dc8b840fb95e212d417882b7068e15e419686390bbe179c176853104e6104c20b80fb15b22bb45708691094e160c120432d95e245c40cf8139045a08cc0bc88dd05aa17f2195c8ab025f0c542d4812e831711ec309413388f612ba097c5190d5a062c21b8a3f056e2144099846706560cfc2388adb120e11ac309860101aa12bc571849d036205b42fa85f10c4a19f48988c79091a0cb44ae86d511be04bc579432b88ce214451f847106562b6a099c85115d628fc2ba865f0266241c235861301aa05b42fa86bf0a1904ce32f8aeb15b611dc571837b0e9e1f1c46f80d51752011c36381010bc604cc003809b1c1111de23b8a3e8cbf28fc575857508f62b6c23b8ae306f6237c32f86c78d1e1cb457944778aea106432f845b096a2bca195c90708d6184c06a832b0c7a16c40b6c16d000e05c221bcad115d611dc4288ad10aea197c33680d9086e0e7c561465f8d7a1436287858a88d704e40a187e715c5062e18a818a84630dd41b88bf3216e06645d3418b8d5a1b1c28c85a9147e2bac579818b067e08c4233847115b6241c300846b01c615441ac830d0859) (ReplayFast.packedGroup 6 0x76e0f584fe81f311e407c41678302121414940f988ea065460b8866804f12e401340b1982e21fc427851110fe14ec42c408b8116305c1e680b1003603e40b38e86804f109c11a8026832b065408781211de2082c7794195832a3a641058e94832b200408a820b1ccd03e674f83cd1d4103960868d3280b3002402c890701f1016602c800901ca11ec5668b9b07f2157c2a984bb06e632bc1e18009095a1192072c00900b20b4c09b8373195e11dc1fc8447159a166c07285b300a503e61a6865080b301641b9405d866e017202cc059069a43a4029405d88ea23d202cc00903160cac1c1867280773dfc6238dc6801300ec0ae800880ab072c16a817e807700ec02a8059062e017428f80d38bca1544308405d8076002402a8059074a0c5c075876f05b23b942ae85d480b3002424180eb02f2075c2b68beb00b23b9461b90cf0d6901660eb80eb02fe010c1c18105054e025a02acc65007600240eb805901d6193402a40598012075c1d2803b80b215b401d8317170e0dd415581fd09c900ee0048483007603ac02b817f03b6010404b405980120d040048c6503ae016416a82d107da05f414e86d5084a1a6c00480fb028a17b40aa84ab095d01660048c6503ae15b402b817d053a281436a805905d2017416d85630aae158432a83770a660dcc1a484fa80bb0024632805702fa15b40eb829d0daa016417482d306ee19541c684f70cbd016607d802f00970eb45744009801214fc1b7800900b2012c16a82d100ba10e407c851f05fa1ef411783f518d600a45bf80d281f3016402581950d463b9457f82ad0a421b541f3826c80bb0164025804906de0b5400484410ab6107c3de83a8809701641b78137062e0024025843d05b6041412582bd054e03ec2ed842317320172025c22500120164025836f05a615b409b8317032a1a8c486827b0c6a1aac21687bd04e614cc1c282c701f6161424280f8858f09ec1ee422586de002402580ed0ada016409b8317053a1aac21686d5013609cc1c0829d0f7a19541638225037e01144fe88dd0a222442163c29d0a66195427e8423044901661b78137062e00242b6805905aa0b4430983c703b60c6c2ad8421078230b43de810901f6108c32a808900c207b65908d3280b30dbc09b8317001215b41f8805908ce012c1f282d30aaa156c2af841f140a1b540f680fb058e117413ec65500a507b6233853320ba13e421183c880b300241b7813707e20c5c2b6805901f616641c940f98d0a13f202cc00900b203e40f6833d04f503e60048059099a10ec1b781370ada165c256865507260dcc222819901f107b62b6800906de0c5c266813707e20164076809b225618d4502827d0a664174256865507260dcc29281ed0846162a292c4fd037e162c02285250a222dcc5bb8a0d16a60c745af458b8bce070c196858b0b5224621c9c65501fd09f61b7856d00121334895802504fa07ec27285fe84fb2e742b680590c6a03b421d82d3026e191c1c9827d0ada139402944cd86de002402c82d3026e0fc418b829d07ca1b542aa855f083e1a6c07d82c708ba23842118a7e878317b40a283c0858f0cec16383c087e30fc4266463588c60db401443dd973211e431a806108de2c2c4388b53010e0f72355c7bd07050fc628f84bd07e1133628f83f10ac212ec26645db8d4601fa02ec0610bb50136026820500b919ce0fd80528ca31a2c02944cd84e60b6a1b7c2dd054b0dd4152856d09c90a9626682d70ac615742ab856d054a0d241b744cd8ca215b426642fd8f7a0e8405b800105f917c65858b23093e2c3a266c4e506e90fee18a82ff13ad0cb689a891a817b3c0478682531c0102060408d8109c6362200acb7f065900268aa8015099a120c0be829d069a1a2c00482bb037a1b54355805280130fec1d28015099a120c0be80bd069a0a9c1fd85f106e62dfc07d82e900120b4c30145f1802a133433943fb802a147c1fd89b70ac212ec56382da817b17c405e46ab85560db412283348d1707dc87483728cbf197c5ff8d6f04163ea232fcfd30da63e4a1d5c047075500568a18014801341741bb8c490011005600a865f062e120c0be868b06e62dfc301469ba0ba0ba2345c65f062e19ce241817d053a19b62b686548cbf00542f8807a802b15b416a801506e24294272c5390b3a165c8958790814f0d8c3c8408189ca020202dc05b014d194662a90a506dd03c6011801101e118f634d820b1fce0f347f5458b8c7a19cc1e6858a8c8b35b46ba85171ac118f66ec8d990a2e37821e4c18f079118d623789008bff04ec2d98372826f17fc09b431b8abe155418d42259bba089480a461385aa176482e45db9aba001c67d458ba08640ec28b90048a7f44ec8a1909900b114964748061011d12465a98b5f093e2dda16ed13b22860b721f5c56307d50a9662a81f705ae0a9416e440d81b20e744028bae877b19d42dc839180c204d2189c53f08690c0e25b8527092102d61cd80b4858315a42ce424b94ce01641d1840c825f04bc23c86ac825f16b4097418983120b02097c12f224909060e88cdc825f04bc1204189830600ec1d0839082bb432c89d817e825f161c190812f008a0c0c28f848d1b5e0184356412f8aea161c1908045049604bc189858b0d7a18dc1de815d031216b42924189808a15d42c586bd0bb60aec0de894b0bda)) (q (ReplayFast.packedGroup 6 0x1641c181fb0b15020e29a808300120c840ae80570c220ddc1d280090a72027c09d81bf0709027e1ab8127010a031405f815f076a0e742829030810745540048321069a07ec308853900a502064da8a1b14d620cc0e28a6e80d701ac2df40578daa015a035c63f0252044c693405780ae14d41c181fb2132162a02bc53500120c84041809f05b6070430882db057a0414124805702ba00241ab80fd0ada014c5ac8377016601ac46b88d90a0e0fc2035c0b306ee014c040881f00220fdc03585ab134d01ae5758af315de141c035408182ee07ac1e28081079a2b9204fc0090642020c0da915505b60d340e08099057e0424082800900a627144ee86990179020e004832105fa1634233853505a644ec02f809f01ce18440048083037e30d42d98c69012e03f4047c1c3011e1a4c1118ff4810700242b68053138a207c10f80fd06ae091c0f58083078b084c10e8f8c87572bac1d58ac2843f0b7c28c89d115a62bac56e8abb063a2b9a04fc05f01a202641f781fb001244ec029821f01fa0d5c4ee81770432027c0d2843514e1087e10f828d83da0a3463442fd80120c84292858700ae0024190805f01ce05742de81bf186a16cc63480fd0aea025c34982fd078916f62c3815d0b1715b413e45878b0e15b40048321227630ec1a681fb04f9099e308832f04ce05fa02ac055022604a4699409f813e3de22c3c0090a4a0c822bac00904a615d21f5c3eb05b515d61ab80fd20563edc10e8db68a6b002447983208a4b23fc16d450f8b7a049a286d0cb02fd13ee1748fa48293092c04d80890292088c106810d1a3d02f602688131096211405e87e889f313241dd413f827e13b227bc30b12d113d642a8cb281bb2cfc06e888489d345546b944cd86221332272c1d1039e224a26dc31106162512266c30b1271132640e85d88963189c31080632262096c287918e88cb0e744af445f9d2e0f7222ec4c9152d10ee591839f168d10e61d58e46879b130c2f5839f079910d605a8a68884f0e741cd8a7a884b108c09744058c4618dc20244238012054e161815288431544640441f804a3262202d19109b6463a1fcc6071561054e2c3815309860cde0f2833687e3409c2748fe482e316c40b843e7896a0952046c49f01190f761cf843487af035c61e43c9879204ba1eac08707d239821e6c39b15950f2618a8336860f11040d48c0507c90b2606d82c8854b12cc152424185ea09020efc59720ce00a40d084ab08aa166414681df06da1c2c18343c3a0a202da0adc15b21ad06061568180849f058c127413f8b5204fa1e0c17b02fe030c1ac433780120cdc2c38152877f0fa414743938a1a0fb219bc045066d0d765148c14866f00242d4858706ba16a439d8587132a283c489833708ce0c7c1a0839286bb19741ae43ab873e3d021d4c00f0d150e4e4ca89131102101406b81cd1d5a0d4471443858b6631a21c0c5f712b90dbe0878ef886bf16a4548435d863e3ec21aac2ad04f6432c02943458a46309a1a1c5350c4d0cde2ba86c318ad06ae40e81aa865702fc07e83b501090c16580808711e905a6828816885fb0a8c7fa418796a62d7c5b98187162d0ba61bf8d810402367a16ccb1716be0fa45b942c78576205411a815a85732a0c55783e9153d0aae1f48b42854f021c1f486b8854b15ec0f98507161a28b2054c62f0d1e02a2142c1dd06a909fe5bf86b484f33da478581151ae502f608081f3017909ce3238af6828f03e40a341e183c22dca136c4cf107612cc5bc425386ee0162125c8011d3235340878ef2848b062c6374235815609140a6422595e22b041f48ae084431abc0f6c335029a0d7208bc43d022d04ae7648db102423dda093c1ed07ad048e0918d0b02563a72091c1270246354210cc843057221220f6c1ed1b620f4c81041ed87b20f2c6d941eb8f42400208bc0f10755044610c81110246045c73741119d3a044477b41e194b208cc48841779ffa3ed41298e50817f02fc0bb83470c9628820eccaab0b562dea08dc5a9112903e607c811b167507562d58b76818b03141108343068a26920d6c5ab14e1046e1cc839d162d03e61cd839d160100ae01580f90256045c69340f99dee046c6a84009a2aa0022013d14322760b6a004c1ad004e00241a0837503aa157416b8c5501f21e420eac0270cda0dd20d6c02705490506014828f0282315401b4137873a369a07cc59720ce15442ad84ad22021194064817a804f009c09b80090b2e44ac014836d047e03e42a8855b095a45643198643016e119410684f5047103e625780a122b1009e336802680ab3b842e18ddc804f15b4013859d06e604dc1c98c37061a06641af829700aa014a013c02706da03e40cac5971529063e14183cb016d059e8338c9d08bd051639081dd0ac209e2058c43d1599026e058809a81f319b401340e589520c12026c04d182d02c613f81210509026e0f68d1680b30ba40c783d50791009e1b98059016207742b6800905a2078404d83bf026e0764013851f0e1902c609b8373016201640ea81668163016416a800906e6429409b83170ada0b9c2128c7b213e03e41df859d08ce0dcc1fb853307261a441ac80e5008a065421180b1096206b207cc37300b20b9c84f8c7b214a0b54004890705a20c5c3b380f90bda05140ad40f981f60d6407c860281cb02240a4819501c9) (ReplayFast.packedGroup 6 0x2f5200cc01903b102e654a859c8033006405c863315fd02e635a80198172284400489990566049c5b787050032037201fc90708b2062a00cc12716de2de425a80090e0a245405c88851636021c00c8b6507d21ae41cd8aec8033245405c88851636021c0938b6f16f212d40048705142226641598601083a04a45ab803f0eaa18642c28ddb04b600640dd829f17f604040c840dd967e03745d582cd19c218a4098c4cf025716dc189412796f221945b28a110012266405c8885122a098c52f81430926049c31c4129922a221458d80871332107401f81ab01ae006a05cc0b90012266205cc0b902522d5c1628b6f14220acc48a82f71996188431681b7136504a616280b916de1c1448a81290256189c296826c8257315c5084129872a062c5d540b9922a04a45bc89150c7202e41318a5e82532844093c62518ad03f609c833281730ad4119849b065204e419f80b8808309ec020854481730dcc1b8817901aa05ec03e82f1053e0ab448a81cd06860b3a053cc310082029c27a81e8814f0fe40f24073801222aa036c2bb0519019603287fd01b2253a032c3af01ae210a00bc0170cbd014602081e2807b00dc03681d1114100de0368910803f0044011801f004a16642cb800520a200dc095823900a200f4014828f0f220d5c149835900e608fc1b080090f62090c84d824d22ae0a6c0508665069643d489484090c3d00f60088023004a0f84280818f06cd00de00890510aa200dc14085e507f500de094801120a21664012812b047200dc0538126806f00448288025025204ac11c85970ab215442cc813121c601943c88037017208f4833836701fa0c9c27f84e7055a00f411988d8826304a40089051041a08fa095c59b03ee2ae487340a78ab215440f7820d0bf613fc053823e825300441e14127934607cc51c411d861e0bdc4eb411787e6044e00486768207324c8c840f18832127c33d40ed905e02ca073c4b90afe2384625829920ba322a070c009023502ce05989510012128453640cf868e151a059c0cf15a6147c2b480b315aa2734070848f03e6123411c8c3681c3033c56989cd0566147c56d856901662b5446a8ad7177612dc2938a3304660d1c1be40cf81662b6c56a84b315ae074428384cb0d1a137c18189cc8167038456d8ad3016625444e685ab056629b42118ad90afe033c56b80d1156e0b9456240e195b6312428f85a915b21a8c29b40cf85ea2732059c0b3017b15fc00a85e481671acc56c40af8b562baa052c31f00120c8204fc3150ae500e60bf817b018600e2047c8f1039a25c2045cc83010e333a041c119023a3572040c1b90b321ef40208b8080ff023c1e583d91aa901be32c8108802f005c037807f04020ba42258d1e80ff35ac2258d1c80df0dfc10a820b1811009e3018193004e17bc0928d1a804f064c1d98d00802f13ec2258f03002e348a00ac009064200542bf80270b3215641ab802906c6322427f8299066246d202bc1c7092a13f2013c009064201bc02b8267004d01be013801500ae0b6c03f856d186e4174008827480bf017c7dc900b042a36ea02fc0831b3a08747d1402780120c8402b801500be01bc25c81b5004d01be168857f0ada08441c6831a804f017c1688009064200542bf856d0c82017c1688009064200542bf856d071a005400483210afe015c013805f05a215b418d8565097e0024037860509fa14bc36a822080df0724004806f010217d417383f70b9501be8a1800900de335c04580c90149020623380fd010216ac5758af315a20eac3278ae280bf017c004832100ae06d2037c3570a1d017e8aa805700be00540048321013e01bc2bf8105057e158c03f83630b96033c08482bd0ac21ed436a856d06c6167432a85330132026c12580610a22085c60b864510f902961ab8127013614440af409f8afe0a2c2848b1521ce0a643518c8a80df015c00a805f00fe1a8c004810501fa0afc2b1807f06c6172c0678357017a241436a809880bf0b6c02bc0090642005416982d500be15b42bf913b00ae01bc308838d0a663222041c2170446359a037c56d0abe0384052861680af002403780e100ae014a037c56d0aca0e2c470406b837e07b414b8c6880bf44ec16a80090642017c00e80a521ce01bc029405f85aa0b4c0048321002a15fc013806b00be2e74076827280bf15fc041805e811f3dec1e98d52810703c41a6811708ce44ec004856d0b3a148482e84ad0a6602cc171840f09fa0b1c874812702be03147a3813080d70b540588b9a80bf03c41a6857f0ada017c82e84ad0b3a0b8c0598521081e0b1a02fc56d069a44ec004835701fa167432a833d0a42017c124808e804f00241908365002b002400a855d004e16641ab802907c202e4195836680af02bc4f7401580ae005416a856d186e0cba00ac05700d6005416a856d228630b432a814880d7015c16a82d10a6a0024190856d00d61634041804919bd020e240856d0646450c004809f01061b5417340bd843204aa041c00906ae03f48a18c2d02121b5463d812b029208644e28159120901ae02b853500d61b54772406b80ae0b541f6805705aa450c004853504a603f41ab806b0192335c0418905020501ae07e835700d5020e8118a0b0431015e04180090642015c89d909909020faa059c38f07ed015e29a805701060024190848106ee)))) (q (q (q (ReplayFast.packedGroup 6 0x16402380ef0352148c08f822f00fe430c14741a9961225fc437835111fa1aa40e6808719d5060684c913b07d905c64bf886f01ae02cc0798b2708ea05668aa8d12826307441cf82cb0c4e18a4296813080231cc40088365161227e42ca831712fe02cc0b887bd00862d42012c1d102b1004639884e1030216540089051004a07ec0b883170ace1ef420f827c83031384059817107761ef40ae85d500b20e940ab839282e305c40ae809f148d05c60ae829c82b7132482e4159839a23ea08cc1f30231054e23f80148297147c290815a82830404694412f856634da095c4b3048207442838a508233141c15181cf02b1043e0e882cf051204ac31440e783a2134206fc4810ab60f9428d81a9213241943ed40dd81362e1a065c049173502c60658108815f054c28140a388ea103204dc82f00290126073909b0a462a14024408b8b5626d2025c04b13a2022c17a89548117012c4e8800905f629c2025c0a311ae02bc538800912aa274462b804b015e29c4004895501162b2431485b7013611fc62080b28137026c51b8599015e29c4025856715d600244aa86210c5a2744159857906ca2b940f982eb067e1fda045caeb035a274404d8a3715ce2aec00480a311ae2bac1d68ae901161204424809906ca021c57281e50a4e07cc34e8e331712389a051c09b146e0eb4574852106d1026e575809b12aa00240d6409b93a20b145758347015e29c4051862122fe0724058862f0c6e187411685fd013502c6051862122fe07240578a7115d60d1c2bc82b505d607bc0e6835511ad028e57583470c5a028c29880b2814720bc025409b8d3a235a045c481095e159c5dd830d02aa054426284aa80f316cc6a58d85024a04646828caf1a3d01c62838a2d0fe20c0a02ec2b503a645fc31386210b5e44c437385a113b5010e1cd851103a230cc1204013974a10ca005c629027205c2001cc7d1922037a000c5690a3e1eec00080030a2a147c005818101460e9c00f87bc80170604001882f20e241ac084800b0302000c83884bb158e12e4417854b09a612f403c80010a3e026c009804300ba345467e844d00fe139c038407f96aa2d2c1f48b0880e307e4682405d8a3e087410981f91d51010e68780711d41004e03c8003105e12e42a5801304ee04841b7401380f2000c0c084d320e212ec563809b00260484087821d1ddd004e28f8079000612f425c818120e212ec563809b0026139c2718043021a07e46a540439a6a22d468f4013800620bc2a985e5002a060483885690ab21584343804309762b1c25c817f0295002e001818120e241ac25d8ac70972134c25e83f500f2147c009800b0135004e41781088017002c109821d03f23e42005cd571a2204346964005936602ca001c1d700ba002c09780dd0006035c57d400380ba04bc11280130a3e05040008133150a4174257800b00f200140018d010cf201fa001c013025e0504000851f00060254257805d01ba069415c81810162022a0c0c51f070d001628f8569000a16720a0c05d001601e407984ed02c21ef2097c0790a3e216c14782c081bb222443c83e910b1004e03c80128117001c00d405d80f20172005c079001601760228013816e1ef2005c1d70012016c03c80010a3e004c14284af030a026423d832106ae06bc726800b2035004e00480dd00ba119c6418ccf196a31bc06c80130ce219d465888cd011615242e483e902e6100c0d2839914ed017642d8099025e05040c0805d158211d45804181966611d45704141909e11d4433405d82820174043806108ea0aac67a414191ba2bc453b81a5010e0fa4712412f990604bc5708af1158229dc0d28436825f05046678399025e32d20a0c30500c233da097c417085e19c43188cb0817332c466783e91969028e497844680f3450c84c8b3880eb081c676401d9c6238fc1028cfa80171a7c19680870be10006000912b0956068401487bc8003147c2b487010002002c41781d7013244ac28f8569088e450c00e400b905e12a41bc81d70a3e15a405c4001a256147c2b48079001601d4828800104de00760a0859c800344ac051882f003a075c03a812f000100760eb80790302002c00e800903c61cea051c0a3095506de0048bd6817302e41c48cda8003000438186f30fb21e741ea87c283570d4c1b941938cba244c0e6899482ef00f47d8414f8a9e0cea089cba9019a0f1a04fcba9029d016e02d882f013e0b0c4b5409f80b620bc004809e80b70bfc02d811305862582089c00902ed016e0bb805b00120bfc089830b0ff5044e17884a502ee002417f818f170e044c02d80f3061624a4491850b076a0ddc76d418f81b2035c490417780b60bc404f84a50bca15fc2b782ff07e60c444dd89b91022271c4e081ab172219c42c984eb1385016e0c783f305e2063c04f81770326450c41780ab021617942bf805b05fe0c440d5c50b1381064e0c7809f105e05dc055810b05e217942ab857f05ae136c8aa84cd0a16016a0bbc2f1031e027c2f284210afe064c0bf913b02ed064e86581778a7205da0c8c1a108ad063e178837114ae1214118417785e207f406340bb91e60e9201cd0cb007101b605d806c80932e8c61385370092186a0a9c1531e5905663048a2c81a70c5c06941498b4a3f0a0a2c57f0b06120a094c46705bd049e86583be81bb07742dd8145008e) (ReplayFast.packedGroup 6 0x2d647dc82791f8a11440a4408180b63ec2039c0010012012c4ae83e313b100fe002800708ce00244a684d7129d0016000804b000a108c356400595ea0014070895a800b000402581d113ae0acc01f852115ea15e40398599000a2b842168acf15e20204560403f95ea046c000804b11ba275c57a8579000a2b84004895b0566074c57884b51582089407880b3010200fc5674081896a105c7594073800203ea002c0730156237400280010096074c08b81550d9a04740a383a5025202040a7412982fa0b7a08ec56b025219aa08bc0ab11ba00040258117147a047457a400580020014427411d80ba2bc2002c0ab11ba012c0e989d701f62b04043811d19ba189c31080630c5a376c11682b30d4e04e419c87e7067e0012055c0ab00e701cc4ad40ab8156075c0bb40ab858a14842cb80010b3a0dec29e80aa82ef012c1628ac10a42165c2168acf094604ba083c1e502ed02be0578336812b073c5bb40238502438c0ca400f99b6041c0078095004505d60ba8001151605ec5468507030214844178a87031e17d45488a891372123c24f81f302023fc45fd8f14831f20bc0008a8b127a07445438001151605ec546850714d60ddc03083b51f7e450c6e8418180b6000454588c7030224f40e984c7151e05ec54681e5145a1a5c53585d311de0b3c50f85990862018405d815d084e35a20c0c001098e2a3c4638a8b02f62a34548805b0a0e073c516868d0d2e18b426f85cf14d626e40f980cf09de0a941148227143e2a1c1d883d1053e0aec035847f074a18f20bdc15302eb0d7c547415386ca2e1c2bf815312a5059e8a18fbc82af16a40c9415192ba0d1c4984131963e23a41198a42825f0e7c0e8805b026215042a184cf19220f72096cc2d02ad047e449895d00e2255a087c3b907361192085c5ab000503d623a8c9481d3016c33140e780c214441ef80e70ca50126240800680270c64252400395c603d40018b6d0a26004c13486bd0d1e00045b08049131e074437a8b6a8093000c5b680090b5a2a82009c00316da0c04504400380b6000c28f80130012263c001810b14120acc0038ba3184e0e54024847d01d22cd2009caa10216000c06e898f01ea043c59a80db105e2d3c20a811f068a148c0e48ba3072a004a08fcb4f166a263c48581cd0591043e157810a80072d842888003154200244c78a0907c62daa001c10b0afe000c0688b34821701845b3800116c212cc28580f50a762c4207ac47908de2db44178b4e81d3122c64a400381ea03a45718b11105e2d3c05e800316cd03a6074898e81eb0d8465a40e981d22b8c1ce851101b6043a074c2f31411033622980cc81cb281c17a898c81c70d4c0a881ab02f205ec12f8338818700040a380c3005e2cec58b82d916be22743ba40c388ce05f406180df94ae12bc07280fe818722ac23a8c6e815703cc1d2814717d102060408c588143141c664408392d2202c04388a0809f03cc2b5804e80f344ac1fb8429088901d623e80b280b30aec035404d809a062c30083f5023e1664184404d920e062c3fa856b0ae221841844027920e15c420d847b0e16165c2a882ef02ce00a4657913b08c2077c0509159047d008e889827080430354220401da28602da00bc853010604b2008cbbf039e0632003c4af002e001c00e80110892165418b8001060e10742554017800e165400e81810022112426c83170ace02ac0d0815b032a1ad41b280010caa07940fe8016800f007400884490ace12bc01380e9000e05ec18680970f7618ac35a40078002159c2ca801d095e066c01380e3212e19541b9817501d206040088449062e12ac0c887c7052e080c003401d803a16540088449025e057418b8567004e1f6c64d859d0caa417418680c3105a03d41d48016803b00442248595062e03cc00e8b7f104e0424085806f00420034011906b0156439c04a905d06e6000413f81b7009a01641e7806500f100762ca915501bd001e1708007003a01d467582131c4d01d610e807482e3081c2954157837e30d4135412f97f612ba013c0110892027c013412d9a6604b477f40278a1a009a092c35d199500461b2801081bf0c5c079802680ff07440e688e280f3340c758812d1d2501560ff81c109e500463988010808f063c40b80db0ff5004605980470a1600442ca831700c201e403f81f322aa035406f81fb0042042402a40df9b0a04946a5407f9246035c40c4079a2aa011c2ca831700fe248c0f980b300c201e406f8d051a1607fc0e08985066a164206fc595016601840238317124607cc03c801105e220741dd80df113208a4000897c81bf165418b881d01be055c02c40df832a047a03fc0b300c2011c28580110b2a0c5c178807f103207cc15985d703a2073443687ef0a46455409780f301be10b2097cd1302c211d4216885c80ff45540598061008e00442ca831705e201fc0798d1308ea27a42bd81f300f204bc68281ff03820e5c19a8347148901fe05980470a161654178807f02e222b40e682cf0002189c33089f682e300442ca831705e227ec0d482cf0c4e14b437a8170835300442ca831703a205c64fb80df023d01fe2ca80b300c2011c28582f103e6162403c86270c16466c1154047816600442ca831700c205c40c080b30b2a0c5c008806102e213e411d8595062e25fc00889f91612010c5a88061103a)) (q (ReplayFast.packedGroup 6 0x1400980531969004e4178013005a0004439402d805a004c435846f00960ddc43a83b500ea141403081d102ce3742025c02d06c9004e039804b00a6004a039c04b01e601d406b802d00a601840ac8475021605d2016c07500a6119c2408073005a06940ba805700022a6a016c053005901ce030804b090203cc03a807322aa340203ac04b105e25ec23780531282200c0d28925020201d424084d900020d944c389890a0a3ce203ac05b12de093c5d08b9080e7035c06d885e80d71444002405d80ba2da2032c39f05420f72029c045000201940298a0716be01ac5af803f0482188489882ad0a4221840018a55033e08b466d406b80a6281c025890903a6039466e86270a5a0014288871516d101960258053008a2632029c04b000e119c002848108fe014c401892512de25ec1278b910202016c1de4053800e11fc240800508ce014c4fa886b164a0acc02d800103620e745a4405380a6001c00284671d360004500805783a203a2029c00709020014233804b10be27ac127805b0202162431485c10721012e0048cb500120004001804b00a6015c0048005021620dc0ba80a31539015e00480050002000c288804a80a71204040404b8b562a6a022c5a9000500fe01f805b0ad2159c2b5800519560e94652804501f100fe2b68567063d00f60ab803c806b06bc1ab832103cd0016002804b128e00d4004803f017a01ca025c0350136001201ac00500a6159c02b8035000e11fc24080b3009601942ce87bb0aa200e40d3809f0346040408689cf0c1e272a032c035000a001c02d80570096120403291910c5216dc035847f01660ad4310862d00e2001423f80b30902272c5c8881280e315dc1a3908c8097001402985671776001401a8007090201c4032805b08fe02cc02b803f147220a45188b910cea012c1ed4071800a00d4003847f0166120403580530ace0da43dd8071146a127c2fc89a2806b014c002803500ea0da450d407180a600141b48a30806b01ac2d5805700e200d4002857f009645fc31485b7105e03440598c4114d501d62d5806a8097014c0e481d1184e012a038c06b007e01c2035c03f15de00142bf8057000a01ac4a9405792ba0014076800500ae253c24080070125015e20a891f0af200fc4ab8035000a014c1b48151126214c4317800108b60f9c0254035806a001201fc001009600fc02d800909c2014c002805714f2276408c81f300ea237a02bc04b007e141c02d800909c216ac4da81f30116203c346862d019e015a045c00900a600140e788c300eb455409682390c2100fe02584b300ea141c01f800500ea001c025847f090202cc050812b0d2a16dc62089ca80eb012c02980050ace027404585ab00ea016c05086970ba645fc5dd8a1a80eb01d404e408b813a29e40258053000a159c32b8bbb147d01d60e8804a80d7001400380530ace11fc2408bbb01662b4451f805b17b9015e0298009030a286a029c52100a6015c03a806b091101d6029808b13b1015e02b805300e72bbc038c5ab14e501ae02d80010096014c08c8a7500ae0004025805314f226d40388a7280af0014000804b00ea014c2b3836508ce0b7c03982bb00d6015a039c05300e6027202bc57f06ca14842cd8567057602f435d83f703b6157c26088bd046a052c207845500ad02062c785950b02005203ac075011a012c02980ab118629e45348a751436073c0408233136a20ec5c7819e81571e5c05585ab15e502ae046804b00e602ac05a85ab147d02d600285ab0366037457740ab8b562572046c0050b3623ca039c0050b3601cc029808d14f202ac17989d8815701d4261808d11be276466586270a5a0acc162838100a629e40028ac315e6301c25a8e8115a20e5426280b30c1a104c24083e4811b023402985ab14d1023602982c500ea0014272805b0b5629d4040883b0fd61a5434b80d50b6e174c14881b502e902060298a75096a130c0028395016a131424080b306ca1f1c4d3808d14dd01d6002859b0ba9014e002859b0baa014a01fc005000e11fc240803f0165014e2cd800500a601ce479804a80a701cc002800700a62344002848111a6036c097405380e601d402d8053000a27545798ccb056615e4310862d05da0404076407580e6016c0298005000e119c19f89d515e62afc66583470c4e28ec031802f109a021c6ed80f70d4d01ce029800904a9014e004859b000a014c19280010baa012c27284b500b601cc4ae8893123e05442bc8251056e18e431d85dd0bbe018c265844f05d501ce0028009009601cc2bf805b000e0ad48bf8e81179a188430c86390d4218b403a89d900ba22a203ac04b096a01d41198251189e14741fe8ac280eb0ad402d800511be23441a382e5136601d4469407380b601cc15a821b1d02141c58e89d311b2016c477862122620942039c11f123d014e0028053000e119c004859b0ace00042ea804b03ca139403982df0096016c233800508fe120405983a500ca03cc7578219021e0b3c313862900c617042db8c41156a272c46986c5006101ce02d8005134624c451782b305ca12045184053801200142cd80010baa012c03984e5010215fc5c3859b0baa000400481e5000e159c055837322aa09e402980cd069102ae2cd80aa81030014003859b0baa000400481e50096139404080730ace17fc055c36d22aa) (ReplayFast.packedGroup 6 0xf201fc00100d6002a00cc01900920004002806b007d00660028018819f120c0a285e4806737ac00080530015006e089812b0c2a006c04984110002029c0058deb0106026402980330cd217240b9816f01aa04fc09c80e9120e01040738143093e033c2428e54803700040058113010637ac04c805300360e940358e5c8037002c6f58053082204cc25780e702b604b4278909900360594090810d19ce209c672412d9ca2396c72c8b7f089a381a095c36119510016285800482530f2c002412787b20012001c4430005047e21f8002823b129c001411b82aa000a08cc597000503c62bb80f0822f008c5d3411580b6151a089c00f1951042e24285f281f737ac07d8a02820f013400541059a06084c75440b99e0e35a408a8f66809b013405c801310761a542da8105000637bc07541058d220f8405c804d002620ec34a85b507fe03aa05cc005072a0e74122408d98fe039203ecce106b6133c33a85411afd01360e481cf01ee01340e88ca8809b14840468003009a31bc20b8005073a004c2888df101aa0b6c08282bd01d602e4154807d09b9010e05780a7025e02aa007c5210046288c1568aff19b60a5405681ab001d004e0218cb08017004c0054035802600d204ac0130129040e009810681ff004c09840838026020a07dc01309ed02e600980b88033004c00c40f9802610ea07bc013119903d6009845c81db004c0a340eb8026333a074c0130e39039e009898281cb004c51540e180262c0206ec01313c903660098b0a81af004c54140cf802624da066c0131259030e00989f0817b004c47a40bb8026246a05ac0130e0502ce0098ab2815f004c59140ab80262d1a053c013133d028e009883c813b004c446409380262282048c01310e10206009882280e7004c433404380120004009800b04aa2c7c002801300862852038c41d0005004e000842500250116207800280831eb4001403f954616ac5b8403787320012011c00102ba016c01b8041007e09940118610807f00240208049007e0574040823f016e085c0fa404182ba002402d8037063e0dd41408265008900de00480408017016c0058a5916ee075401b8a0d068e2a9c048809300e60ad4202862f013a2cec0388b530a9a062c45f8bc6813b00dc0ea8aa7001629645bb8a0d068e01cc048809300060ad420b809d0d0604e40bc81e1014d02760ea8037141a2a9c049800300e6002c52c849d095e119c0f84037806e2cec0058a5900e60ad402d800501f203d201bc09d00060dec01b8910813b01cc02d800b14b221fc06b91910c5216c4310867d03aa2a9c5bb8143046e05b42d1907b16a500de1268073058a016c0058a5910fe035c8c8862700c600dc58b808703c20962039c09d1325002e03a809d1326002c43f8911162e28342c4862700c601cc14f8037006101ce0ea8aa70f9e03fa005c00b03aa028c553400b813a264c0058491030e19fc312807310fe1624506407396a6002c0ea8aa716ee2c5c0018b7300e62834233831c813b07540048aa68017075455380af001201d420e80ab122221fc58b808700b6264c01b809d0cb60b3c005843e815f075455380ab00ea21fc59d80d90012051c1d280f3006e0794757409d813a02ae5bb8401012700241b080910125029e06a810281272a9c4c9891100b628341598037063e315c1ba83710c4e188414f833f00c618b412b89b3096208b45a98a59094e316a048c09301021ad415690e101220b64895834e814701d436680df08f6030a050c0eb02f1027606b887e81271484046403f807e029a047c03f0719023601f87ba811700fc16f4081807e30da03ac03f10c1018601f865480bb00fc5dd405783a2023a022c03f0b3900e621c8004802711ac00480af0b52004c211803f16ea14843dd8c3717761ad400183c12256049c58c4013807e004c21180050b522dd429087bb00060f2458c912b03920fa401c842d22860a3a01cca0f11022cf458c82f908e60eda009c00908463172001c0010072042c54d89bd002601740018a93020201841ca80450226015a030c10b007226f4002805d00062a4c080846f0026395c07388c9128214fc2b8809f0345017600280610a2200e40858175073a11d41ef86530d1e2eb454e405780b60014030831902ba3492022c10b00720014009805b002a0b740c18061026e05d2001c70f000500e600480030026001c23f809f090200e4002804513d62c9403081011a6614440008b2e808b017400283990102000c02d80db000e119c60586750ba6464423f80750b72011402b8061026a022c0808a010b8e26a2045c003000e11fc52585c71691011600280450721020600480030026001c23f809f090200e4002892512f6018408081a3017634a203ac0db039a31c202ec003000e119c004847f0902277c4b18af9160a0acc06d805b02022d6c2f18135009701840024045915e040447c4003808a012c072800300022d7c02587f28007012c4c68b0f00022d7c002839b0006295415a8e8116d1000e01f8599186e242403a8a550006012c4c6800116be017402580e480eb001401f80751666004c0008b5f05be119c2348b4d01be32d203ac03f0026012c4c6800116be24240e98b0f05be2da402d8005073611bc3f58649169901ce25780e30955014e1cd80048097000c2d58009153d00b61ce80048027))) (q (q (ReplayFast.packedGroup 6 0x7c01b802d00fe278458381011a3900d60018023000200ec00481e500920e940ae882f013e004402580351a06326c82e403b803e002402480568067016c1ba91550502018200fc049003e00041d2401f8012012401980f30022012c00f91551a19007e00180090096001c01d801f0b1a012401980f3008200448aa8d170252343c1bb808f0162032c021403b8012012401980f30022016c02591551a1100ce0018041009205740088009003e027c3088033008a00ec087800102d5011600180410022007c3088033013e0574000804380820024024806b009625944be8971124e00dc0a04033800605740048049000e13c458a80330d160222020c00308fe001a01fc947000500f60b88104805301ac0008bbe803f000c2cd80d322aa02dc0148023003e0a1c0948283117e2472014c04901e6000402480ad02c1007e00185590b36034c2a885e50052102c1d8801f004605740f2836707c2098487184628053000c1d88119000e4264628836706960f8424385e9005204f442a90e300460144231403584f202e409381291ad500ce35b817e805f405c093901c804f0024013402b970e000a010c021001200548aa805b009600040af806b1b5d00860048021004f00541ab40218006251c010811100de048c2e640219752455401540158006009c2c08015129644ec00180270b020054010800900b201b4063402780060084013809b1295009e00182d50bc90086001809b0379006e283815e80271654001400b81a2000e0008003002604ac162805b007a002a009c0130256006c04640038006009c095805b0069000e0018013004209340c4801d002900860958ca88027016c095801300ea023401080130256002c0018c8301d6014c0178571028631ac612909902790086009812b00ea002c089802101ae00cc07240218026044c095800b004200f6075803380a6002c074806b08550086009807518fd004e09580f7025603ac0058053004200cc19f812b0016073c2d585a1002620ec346852900d61b9c70f80e5045a31a40274021804200ce04e80bb015e021c001812b0166002c0e78053006601c400984b510761ae42e2869507c20dac2d88471023d00ce005812b00a600ca010c12b0016000c00e802701ea320c0e780eb00a60084019c10d00250086043857700a60084019801310761a3434b86cb0ba2028a019c08700a600cc35c4021800601c424e859f0082008409c83e10d4a12640094027825603da010c0710089000e01f831f007e009c007800300020792001c05b007e009c000801101d23ab401e80f3001e000c02d800101d20044756800b06820dd40358407048e008201ec013009a00fc00080e9004e004401e80e7082a002c22f8dea807b004c01f800101d2016c0138011059e1884005812f096a010c06c803d05660372026c03f000203a402d80270022002c636801301da1faa01fc009004d00f620a8577092d00d603a8034806302a408a402798de009c009402f82321b52013c001001603ac01780f5082a11b40358cb88007000c131801a800700bc000800b004e0b1400e8011000600c406e80e1015e03ec15984170af21884019849680630044000800b003a00c409780bc80630044005801d03a600c415980c3073e01f2018c00b03a60044162801d007a0b34039862700c600c414f866e807b0e7c1668ce10c5216dc0324033896a004a013c027001200be0268096804f0074049841118da32a400880031bd600cc1ad86710a9237d41f48012803b1c3c00e800b00d61c3c0528027005e016c00e870f001e040a017c70f003a002c004804c804f1c3c083801d920e062c01384d5003200742164027804e2ce421e8477136d009e0c583a3005e00f416b80c10192009c077403d8e1e0292017c18b0746199c06083a10afa01a42ab855d083606740cb803f004f009c5d340219f423eec02980fe803700f400d800b00ea008415d8095015e004c01780810106106423680ab00a603f405040218016029c02d801b03a602bc045801308ce008405580f901b61faa010c01300a61fac74080d50042150c4738332807b002c03a802f08ce01e408d803d0102158c15d811f07ee326c0bc40818236178203cc00b00ea00bc233808101d601e4041c00b00ea00bc2338081009a03d2040c4af01be038c344407980260fa40058075005e119c25a844901e222cc15886810b5e2e0c116814d0d1212ba01ec071023e24341f2401b80ea03dc0718075016a042a001c119000601840d540038006016c0088009063e00040f2803d1d5a01a4782801b0236045a00dc08101e60404048811d0265000e0b1807900060024041400380f2000c00480cc800701e40b1805b00220484004831f014e000c064801b0266026200dc05b01e6006c2d18ec6824304745fd800902c6016c18f809981ce040404c8e0480f30b1418f811900c20dd2001c0790005025e000800a8023003c004800103ca025c024801102422efa056c009177e01ac05b409781aa05e4011817f012e318400680ad00c2433c01440ad81aa05fc01181cb02f2295c1b98199015a0a5c09d4049809204ae000800b0012003c0f2803d024301ac02584e88147169c28b8258809f18541eb80a2807f083c0274019807e0abc00c402180e20082086c4b501ee073c07582a7190503a600581d10226) (ReplayFast.packedGroup 4 0xe2011c0090799008600485ea803b0024012401980120e9200bc009166d004e00489f28023002459e400b94920026004800b07ca426400e80351752006400b400b8aaa002a007cfe5186a30b402f400d801e00fc000802100220424618800d00562f9c0b44011a2aa004c004803f0022017406780550a72031a008c0130042016c004803f095a008c008803b009601ec12e8d251936113482e8da8802300440178da4804701ec009802109e1007e012802d0065006e011802d006e007a003c0070035000e0038153000500ee00380be806b06d40014033800e057a014c0070109009600380c48047001c0ba401f800e2a02008c00706ad003e0038318801312040014007801e000400f8007001200ec01b807e8013001c00481e50092008c07980110052049c8aa8d02802300240f28049004603cc0088eb4800f002401981e50092008c07982f1003e001c01a909900ee009475a8047177e04940c64025804a0024024802301e600a401e822303ee3aaa01ac0090092008c0798eaf00523eea012c0090092008c0798d03005235ca003c003004600cc178801f000e119c0048067007608241e740238006007c0048049105e008c04f815d009600041d281e5006a34a405c80670202009201ac0030012008c00081e5009600d40ae882f013e)) (q (ReplayFast.packedGroup 2 0x12c6e34005800200640068027000a003c0169024801f0014006802722aa007c0f9800e803f0064006802722aa278402580371b61005e00680150052009c8aa801f0002012c00b8019004636c200fc00d002a00a401391550002006400f8021809636c200fc03700410026004801e8037002400d40258012) (q (ReplayFast.packedGroup 1 0x548aa8029000e002402580191b8d00160018017000a00040068015003a16ac0088013001600940184005802e003400a91550002006400280070012) (ReplayFast.packedGroup 0 0xa003401391550006001c000801900360082003c001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29112 : (runProg 6 (evenMask 217) (s29112,get4 s29112 0) p29112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29112 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4942,(R Z7658 u116 116),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),(R Z5482 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6194,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3472,Z6904,Z3472,Z3472⟩⟩,⟨⟨Z261,(R Z5046 u127 127),Z261,Z261⟩,⟨(R u7 Z1145 7),(R Z5602 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u112 Z2280 112),Z6464,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3738,Z7056,Z3738,Z3738⟩⟩,⟨⟨(R u12 Z503 12),Z5283,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u20 Z1403 20),(R Z5715 u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2664 u116 116),(R Z6733 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4246,Z7202,Z4246,Z4246⟩⟩,⟨⟨Z705,(R Z5386 u117 117),Z705,Z705⟩,⟨(R u65 Z1689 65),Z5958,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z3047 121),Z6811,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4490 u100 100),(R (R Z7472 u80 80) u116 116),(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4962 u91 91) u117 117),Z7769,(R u65 Z31 65)⟩,⟨(R u20 Z988 20),Z5512,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u121 Z2119 121),Z6256,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3563,(R Z6938 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z317 7),Z5206,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1183 20),(R Z5631 u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2425 u48 48),Z6534,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3805,(R Z7075 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u12 Z557 12),(R Z5317 u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6752,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R Z4313 u91 91),Z7250,(R Z4313 u91 91),(R Z4313 u91 91)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5418 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z6004,Z1746,Z1746⟩,⟨(R u64 Z3220 64),Z6835,(R u64 Z3220 64),(R u64 Z3220 64)⟩,⟨Z4556,(R Z7510 u116 116),Z4556,Z4556⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4991 u100 100) u102 102),(R Z7830 u116 116),(R u65 Z67 65)⟩,⟨Z1060,(R (R Z5538 u102 102) u117 117),Z1060,Z1060⟩,⟨(R Z2185 u110 110),(R Z6328 u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3610,Z6976,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z415 65),(R Z5234 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5661 u100 100) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2548 121),Z6620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3861,Z7125,Z3861,Z3861⟩⟩,⟨⟨Z606,Z5344,Z606,Z606⟩,⟨Z1554,(R Z5782 u127 127),Z1554,Z1554⟩,⟨(R u57 Z2946 57),Z6772,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4372,(R Z7296 u80 80),Z4372,Z4372⟩⟩,⟨⟨(R u65 Z851 65),(R Z5438 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6056,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z3337,Z6857,Z3337,Z3337⟩,⟨Z4642,(R Z7562 u116 116),Z4642,Z4642⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5015,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1108,(R Z5580 u127 127),Z1108,Z1108⟩,⟨Z2238,Z6392,Z2238,Z2238⟩,⟨Z3671,(R Z7025 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z472,(R Z5258 u102 102),Z472,Z472⟩,⟨Z1347,(R Z5685 u100 100),Z1347,Z1347⟩,⟨Z2613,(R Z6712 u116 116),Z2613,Z2613⟩,⟨(R Z4076 u100 100),(R Z7168 u116 116),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨Z651,(R Z5364 u102 102),Z651,Z651⟩,⟨Z1606,(R Z5827 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2962 121),Z6794,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4448,Z7367,Z4448,Z4448⟩⟩,⟨⟨Z910,(R (R Z5458 u91 91) u102 102),Z910,Z910⟩,⟨Z1871,Z6128,Z1871,Z1871⟩,⟨Z3428,(R Z6883 u116 116),Z3428,Z3428⟩,⟨(R Z4732 u127 127),Z7599,(R Z4732 u127 127),(R Z4732 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4948 u117 117),(R Z7695 u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z975 20),(R (R Z5487 u91 91) u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u7 Z1992 7),Z6208,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3509,Z6913,Z3509,Z3509⟩⟩,⟨⟨Z268,(R Z5052 u117 117),Z268,Z268⟩,⟨(R u71 Z1158 71),Z5609,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6484,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3756,Z7061,Z3756,Z3756⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z5290,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1407,(R Z5720 u102 102),Z1407,Z1407⟩,⟨(R u20 Z2675 20),Z6738,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨(R Z4256 u91 91),Z7211,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨(R u7 Z714 7),Z5392,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5968,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z3088 64),Z6817,(R u64 Z3088 64),(R u64 Z3088 64)⟩,⟨(R (R Z4500 u100 100) u117 117),Z7490,(R (R Z4500 u100 100) u117 117),(R (R Z4500 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨Z35,(R Z4967 u100 100),(R Z7785 u116 116),Z35⟩,⟨(R u20 Z994 20),(R Z5517 u117 117),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u121 Z2126 121),Z6272,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3569,Z6949,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5210 u91 91) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R Z5642 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u112 Z2434 112),Z6560,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3823,Z7082,Z3823,Z3823⟩⟩,⟨⟨(R u12 Z561 12),(R Z5322 u91 91),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5757 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2839,Z6756,Z2839,Z2839⟩,⟨(R (R Z4324 u91 91) u100 100),Z7258,(R (R Z4324 u91 91) u100 100),(R (R Z4324 u91 91) u100 100)⟩⟩,⟨⟨(R Z782 u48 48),(R Z5423 u91 91),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6020,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6841,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,⟨Z4590,Z7518,Z4590,Z4590⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4996 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),(R Z5550 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2189,(R Z6348 u80 80),Z2189,Z2189⟩,⟨Z3644,Z6988,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z424 65),Z5239,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5666 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6644,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3875,Z7137,Z3875,Z3875⟩⟩,⟨⟨Z621,Z5350,Z621,Z621⟩,⟨Z1568,Z5790,Z1568,Z1568⟩,⟨(R u121 Z2950 121),(R Z6779 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4390,(R Z7301 u80 80),Z4390,Z4390⟩⟩,⟨⟨Z864,(R (R (R Z5443 u91 91) u100 100) u102 102),Z864,Z864⟩,⟨Z1820,Z6078,Z1820,Z1820⟩,⟨Z3375,Z6862,Z3375,Z3375⟩,⟨Z4676,Z7569,Z4676,Z4676⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z5020 u127 127),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R Z1123 u94 94),(R (R Z5587 u100 100) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2244,Z6408,Z2244,Z2244⟩,⟨Z3679,Z7041,Z3679,Z3679⟩⟩,⟨⟨Z484,(R Z5266 u102 102),Z484,Z484⟩,⟨Z1361,(R Z5696 u100 100),Z1361,Z1361⟩,⟨Z2632,(R Z6716 u80 80),Z2632,Z2632⟩,⟨Z4092,Z7179,Z4092,Z4092⟩⟩,⟨⟨Z657,(R Z5371 u102 102),Z657,Z657⟩,⟨(R u64 Z1625 64),(R Z5833 u117 117),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6798,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4456 u117 117),(R (R Z7409 u80 80) u116 116),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩,⟨⟨(R Z914 u84 84),(R Z5464 u91 91),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1879,Z6138,Z1879,Z1879⟩,⟨Z3441,Z6888,Z3441,Z3441⟩,⟨(R Z4925 u100 100),Z7612,(R Z4925 u100 100),(R Z4925 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4953 u91 91),Z7714,(R u65 Z23 65)⟩,⟨(R u20 Z979 20),(R Z5501 u91 91),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u7 Z1997 7),(R Z6228 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3519,Z6923,Z3519,Z3519⟩⟩,⟨⟨Z290,Z5195,Z290,Z290⟩,⟨(R u71 Z1167 71),(R Z5616 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2334,Z6500,Z2334,Z2334⟩,⟨Z3778,(R Z7066 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R u12 Z549 12),Z5301,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R (R Z5731 u102 102) u127 127),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u20 Z2682 20),Z6742,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨(R Z4272 u102 102),Z7217,(R Z4272 u102 102),(R Z4272 u102 102)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5404 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5980,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6822,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨(R Z4514 u102 102),Z7495,(R Z4514 u102 102),(R Z4514 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4978 u127 127),(R Z7801 u116 116),(R u1 Z39 1)⟩,⟨Z1025,(R Z5522 u100 100),Z1025,Z1025⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6296 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3575,(R Z6957 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z336 7),(R Z5216 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R (R Z5649 u117 117) u127 127),Z1235,Z1235⟩,⟨Z2507,Z6572,Z2507,Z2507⟩,⟨Z3833,Z7091,Z3833,Z3833⟩⟩,⟨⟨(R u12 Z566 12),(R Z5328 u100 100),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1487,(R Z5764 u117 117),Z1487,Z1487⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6761,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R Z4336 u91 91),Z7265,(R Z4336 u91 91),(R Z4336 u91 91)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5429 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨Z3319,Z6848,Z3319,Z3319⟩,⟨Z4614,(R Z7529 u116 116),Z4614,Z4614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5001 u100 100) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5561,Z1079,Z1079⟩,⟨Z2217,Z6360,Z2217,Z2217⟩,⟨Z3651,Z7001,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5247 u100 100) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1316,(R (R Z5671 u100 100) u127 127),Z1316,Z1316⟩,⟨(R (R Z2586 u54 54) u58 58),Z6660,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨(R Z3927 u100 100),Z7149,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩,⟨⟨Z628,(R Z5354 u100 100),Z628,Z628⟩,⟨Z1581,Z5802,Z1581,Z1581⟩,⟨(R u121 Z2954 121),(R Z6784 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4408 u117 117),Z7320,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5448 u91 91) u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1827,Z6100,Z1827,Z1827⟩,⟨Z3384,(R Z6867 u116 116),Z3384,Z3384⟩,⟨(R Z4696 u117 117),Z7581,(R Z4696 u117 117),(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5027,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5592 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u12 Z2252 12),Z6428,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3712,Z7045,Z3712,Z3712⟩⟩,⟨⟨(R Z488 u76 76),Z5271,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1394,(R (R Z5703 u100 100) u117 117),Z1394,Z1394⟩,⟨Z2655,Z6720,Z2655,Z2655⟩,⟨(R Z4108 u117 117),(R Z7189 u80 80),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5376,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5856 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z3019 57),Z6803,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4466 u127 127),(R Z7444 u80 80),(R Z4466 u127 127),(R Z4466 u127 127)⟩⟩,⟨⟨(R u20 Z922 20),(R Z5471 u91 91),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1894,Z6168,Z1894,Z1894⟩,⟨Z3451,Z6893,Z3451,Z3451⟩,⟨Z4929,(R Z7630 u116 116),Z4929,Z4929⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4957 u91 91),Z7734,(R u65 Z27 65)⟩,⟨(R u20 Z984 20),(R (R Z5508 u91 91) u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u57 Z2095 57),Z6240,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3530,(R Z6932 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5199,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u71 Z1174 71),(R Z5624 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2345 u110 110),Z6520,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3784,(R Z7071 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5309 u117 117) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R Z5742 u102 102) u127 127),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6748,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4300 u117 117),Z7234,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩,⟨⟨(R u71 Z745 71),Z5410,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z5992,Z1723,Z1723⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6827 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4532 u102 102),Z7501,(R Z4532 u102 102),(R Z4532 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4985,(R Z7817 u116 116),(R u65 Z63 65)⟩,⟨Z1044,(R Z5527 u100 100),Z1044,Z1044⟩,⟨Z2164,(R Z6310 u80 80),Z2164,Z2164⟩,⟨Z3593,Z6962,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z342 7),Z5222,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1251 57),(R (R Z5655 u100 100) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2535 121),Z6592,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3854,Z7096,Z3854,Z3854⟩⟩,⟨⟨Z599,(R Z5340 u100 100),Z599,Z599⟩,⟨(R Z1497 u94 94),(R Z5775 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6765,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨(R Z4352 u91 91),(R Z7288 u116 116),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5433 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z6040,Z1788,Z1788⟩,⟨Z3325,Z6853,Z3325,Z3325⟩,⟨Z4630,(R Z7537 u116 116),Z4630,Z4630⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5010 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5575,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2223,Z6370,Z2223,Z2223⟩,⟨Z3663,Z7009,Z3663,Z3663⟩⟩,⟨⟨(R u12 Z453 12),(R Z5253 u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1337 u94 94),(R Z5678 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2608 u116 116),(R Z6696 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z4064 u91 91),Z7155,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨Z646,(R (R Z5359 u100 100) u117 117),Z646,Z646⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5812 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2958 121),(R Z6789 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4422 u100 100),Z7326,(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩,⟨⟨Z899,(R (R (R Z5453 u91 91) u100 100) u127 127),Z899,Z899⟩,⟨Z1834,(R Z6112 u80 80),Z1834,Z1834⟩,⟨Z3390,(R Z6872 u116 116),Z3390,Z3390⟩,⟨(R Z4716 u117 117),Z7590,(R Z4716 u117 117),(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5034,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2262 12),Z6448,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3718,Z7050,Z3718,Z3718⟩⟩,⟨⟨(R Z492 u76 76),Z5277,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1398,(R Z5709 u102 102),Z1398,Z1398⟩,⟨(R Z2660 u116 116),Z6728,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4204,(R Z7195 u80 80),Z4204,Z4204⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5381 u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5864 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3031 57),Z6807,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4474 u100 100),(R (R Z7459 u80 80) u116 116),(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩,⟨⟨(R Z966 u84 84),(R Z5476 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),Z6180,(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨Z3458,Z6898,Z3458,Z3458⟩,⟨(R Z4936 u127 127),(R Z7641 u116 116),(R Z4936 u127 127),(R Z4936 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4944,(R Z7665 u116 116),(R u1 Z16 1)⟩,⟨(R u20 Z972 20),(R Z5483 u91 91),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6196,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3473,Z6906,Z3473,Z3473⟩⟩,⟨⟨Z262,(R Z5047 u117 117),Z262,Z262⟩,⟨(R u7 Z1146 7),(R Z5606 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6468,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3739,Z7058,Z3739,Z3739⟩⟩,⟨⟨Z519,(R Z5284 u127 127),Z519,Z519⟩,⟨(R u12 Z1404 12),(R (R Z5716 u102 102) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2665,Z6734,Z2665,Z2665⟩,⟨Z4248,Z7204,Z4248,Z4248⟩⟩,⟨⟨(R u7 Z707 7),Z5388,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5960,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z3058 121),Z6812,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4492 u100 100),(R Z7475 u80 80),(R Z4492 u100 100),(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4964 u91 91),Z7772,(R u65 Z32 65)⟩,⟨(R u20 Z989 20),Z5513,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2121 121),Z6260,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3564,(R Z6939 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z324 71),(R Z5207 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),Z5638,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2426 u48 48),Z6536,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3806,(R Z7076 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R u12 Z558 12),(R Z5318 u91 91),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5752 u102 102) u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u126 Z2816 126),Z6753,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4316 u91 91),Z7253,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5419 u91 91) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1758,Z6008,Z1758,Z1758⟩,⟨(R u64 Z3221 64),(R Z6837 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩,⟨Z4566,Z7513,Z4566,Z4566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4992 u100 100),(R Z7832 u116 116),(R u65 Z68 65)⟩,⟨Z1070,(R Z5540 u102 102),Z1070,Z1070⟩,⟨Z2186,(R Z6336 u80 80),Z2186,Z2186⟩,⟨Z3613,Z6978,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z418 65),(R Z5235 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2560,Z6632,Z2560,Z2560⟩,⟨Z3864,(R Z7126 u116 116),Z3864,Z3864⟩⟩,⟨⟨Z609,Z5346,Z609,Z609⟩,⟨Z1557,(R Z5784 u117 117),Z1557,Z1557⟩,⟨(R u57 Z2947 57),Z6773,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4380 u102 102),(R Z7298 u80 80),(R Z4380 u102 102),(R Z4380 u102 102)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5439 u91 91) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6060,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z3339,Z6859,Z3339,Z3339⟩,⟨Z4644,(R Z7564 u116 116),Z4644,Z4644⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5016,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1114,(R Z5582 u117 117),Z1114,Z1114⟩,⟨Z2239,(R Z6396 u116 116),Z2239,Z2239⟩,⟨Z3674,Z7037,Z3674,Z3674⟩⟩,⟨⟨Z473,(R Z5262 u102 102),Z473,Z473⟩,⟨Z1349,(R (R Z5686 u100 100) u127 127),Z1349,Z1349⟩,⟨Z2619,Z6713,Z2619,Z2619⟩,⟨(R Z4080 u102 102),(R Z7170 u116 116),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩,⟨⟨Z652,(R Z5365 u102 102),Z652,Z652⟩,⟨Z1614,(R Z5828 u117 117),Z1614,Z1614⟩,⟨(R u121 Z2963 121),Z6795,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4450,(R Z7398 u80 80),Z4450,Z4450⟩⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5460 u91 91) u102 102) u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1873,Z6130,Z1873,Z1873⟩,⟨Z3433,Z6884,Z3433,Z3433⟩,⟨Z4921,Z7602,Z4921,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4950,(R Z7703 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z976 20),(R (R Z5495 u91 91) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1993 7),Z6212,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3512,Z6918,Z3512,Z3512⟩⟩,⟨⟨Z269,(R (R Z5053 u117 117) u127 127),Z269,Z269⟩,⟨(R u71 Z1161 71),Z5611,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6488 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3763,Z7062,Z3763,Z3763⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z5291 u127 127),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5723 u102 102),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R u20 Z2676 20),Z6739,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z4260,(R Z7213 u116 116),Z4260,Z4260⟩⟩,⟨⟨(R u7 Z716 7),(R Z5393 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5970 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z3095 u58 58),Z6818,(R Z3095 u58 58),(R Z3095 u58 58)⟩,⟨(R Z4506 u100 100),Z7491,(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4968 u102 102),(R Z7792 u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z995 20),Z5519,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u121 Z2128 121),Z6284,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3570,Z6950,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z330 71),(R Z5212 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),Z5645,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6562 u116 116),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3824,Z7084,Z3824,Z3824⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z5323 u91 91) u117 117),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5759,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2848 u56 56),Z6757,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4328 u91 91) u102 102),Z7261,(R (R Z4328 u91 91) u102 102),(R (R Z4328 u91 91) u102 102)⟩⟩,⟨⟨Z811,(R Z5425 u91 91),Z811,Z811⟩,⟨(R Z1762 u100 100),(R Z6022 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6844,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,⟨Z4592,(R Z7520 u116 116),Z4592,Z4592⟩⟩⟩,⟨⟨⟨Z88,(R Z4997 u100 100),Z88,Z88⟩,⟨(R Z1075 u117 117),Z5551,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2198,Z6352,Z2198,Z2198⟩,⟨Z3645,(R Z6990 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z427 65),Z5241,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u58 58),(R Z5667 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6646 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3880,Z7138,Z3880,Z3880⟩⟩,⟨⟨Z623,(R Z5351 u127 127),Z623,Z623⟩,⟨Z1574,Z5791,Z1574,Z1574⟩,⟨(R u121 Z2951 121),(R Z6780 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4392,Z7308,Z4392,Z4392⟩⟩,⟨⟨Z869,(R (R Z5444 u91 91) u100 100),Z869,Z869⟩,⟨Z1821,Z6080,Z1821,Z1821⟩,⟨Z3376,Z6863,Z3376,Z3376⟩,⟨(R Z4680 u117 117),Z7572,(R Z4680 u117 117),(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨Z194,Z5021,Z194,Z194⟩,⟨(R Z1124 u94 94),(R Z5588 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2245,Z6412,Z2245,Z2245⟩,⟨Z3707,Z7042,Z3707,Z3707⟩⟩,⟨⟨Z485,(R (R Z5267 u102 102) u127 127),Z485,Z485⟩,⟨Z1363,(R (R Z5697 u100 100) u127 127),Z1363,Z1363⟩,⟨Z2634,Z6717,Z2634,Z2634⟩,⟨Z4100,Z7184,Z4100,Z4100⟩⟩,⟨⟨Z663,(R (R Z5372 u102 102) u127 127),Z663,Z663⟩,⟨(R u64 Z1626 64),(R (R Z5834 u117 117) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6799,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4462,(R Z7412 u80 80),Z4462,Z4462⟩⟩,⟨⟨Z915,(R Z5465 u91 91),Z915,Z915⟩,⟨Z1885,Z6144,Z1885,Z1885⟩,⟨Z3443,Z6889,Z3443,Z3443⟩,⟨(R Z4926 u102 102),Z7614,(R Z4926 u102 102),(R Z4926 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4954 u91 91) u100 100),(R Z7716 u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R (R Z5502 u91 91) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2083,Z6232,Z2083,Z2083⟩,⟨Z3522,Z6924,Z3522,Z3522⟩⟩,⟨⟨(R Z294 u72 72),(R Z5196 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1169 71),Z5617,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2336,Z6504,Z2336,Z2336⟩,⟨Z3780,(R Z7068 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u12 Z550 12),(R Z5302 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u20 Z1412 20),(R Z5738 u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u20 Z2686 20),Z6744,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z4276,Z7220,Z4276,Z4276⟩⟩,⟨⟨(R u7 Z723 7),Z5406,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z5984,Z1706,Z1706⟩,⟨(R Z3120 u128 128),Z6823,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4518 u102 102),Z7497,(R Z4518 u102 102),(R Z4518 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4979 u100 100),(R Z7806 u116 116),(R u1 Z40 1)⟩,⟨Z1032,(R Z5523 u100 100),Z1032,Z1032⟩,⟨(R Z2160 u58 58),(R Z6300 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3579,Z6958,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5218 u91 91) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5652 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2509 57),Z6576,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3835,Z7092,Z3835,Z3835⟩⟩,⟨⟨(R u12 Z569 12),Z5331,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1490,Z5766,Z1490,Z1490⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6762 u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨(R Z4340 u91 91),Z7269,(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5430 u91 91) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1770,Z6032,Z1770,Z1770⟩,⟨Z3320,Z6849,Z3320,Z3320⟩,⟨Z4616,Z7530,Z4616,Z4616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5002 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5562 u117 117),Z1082,Z1082⟩,⟨Z2219,Z6362,Z2219,Z2219⟩,⟨Z3653,Z7005,Z3653,Z3653⟩⟩,⟨⟨Z436,(R Z5248 u100 100),Z436,Z436⟩,⟨Z1317,(R Z5674 u100 100),Z1317,Z1317⟩,⟨Z2596,Z6664,Z2596,Z2596⟩,⟨Z3966,(R Z7150 u116 116),Z3966,Z3966⟩⟩,⟨⟨Z631,(R Z5355 u100 100),Z631,Z631⟩,⟨Z1582,Z5805,Z1582,Z1582⟩,⟨(R u121 Z2955 121),(R Z6785 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4416,Z7322,Z4416,Z4416⟩⟩,⟨⟨Z882,(R (R Z5449 u91 91) u100 100),Z882,Z882⟩,⟨Z1828,Z6104,Z1828,Z1828⟩,⟨Z3385,Z6868,Z3385,Z3385⟩,⟨Z4704,Z7584,Z4704,Z4704⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5030,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5593 u100 100),Z1129,Z1129⟩,⟨Z2256,Z6436,Z2256,Z2256⟩,⟨Z3713,Z7046,Z3713,Z3713⟩⟩,⟨⟨(R Z489 u76 76),(R Z5273 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1395,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1395,Z1395⟩,⟨Z2657,Z6722,Z2657,Z2657⟩,⟨Z4116,(R Z7191 u80 80),Z4116,Z4116⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5377,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5858 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z3021 57),(R Z6804 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4468 u127 127),(R Z7449 u80 80),(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5472 u91 91) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1897,Z6172,Z1897,Z1897⟩,⟨Z3452,Z6894,Z3452,Z3452⟩,⟨Z4931,(R Z7632 u116 116),Z4931,Z4931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4958 u91 91),Z7738,(R u65 Z28 65)⟩,⟨(R u20 Z985 20),(R Z5509 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u121 Z2112 121),Z6244,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3531,(R Z6933 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z298 u102 102),Z5202,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1175 71),Z5626,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2346 u110 110),Z6524,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3789,(R Z7072 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R u12 Z554 12),(R Z5312 u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1442 u84 84) u91 91),(R Z5745 u102 102),(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6749 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4306,Z7244,Z4306,Z4306⟩⟩,⟨⟨(R u71 Z746 71),(R Z5413 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,Z5996,Z1724,Z1724⟩,⟨(R u126 Z3197 126),Z6829,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4540 u102 102) u117 117),Z7502,(R (R Z4540 u102 102) u117 117),(R (R Z4540 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4987 u117 117),(R Z7821 u116 116),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5528 u100 100) u117 117),Z1046,Z1046⟩,⟨Z2166,(R Z6312 u80 80),Z2166,Z2166⟩,⟨Z3594,Z6964,Z3594,Z3594⟩⟩,⟨⟨Z387,(R Z5223 u100 100),Z387,Z387⟩,⟨(R u121 Z1268 121),(R (R Z5657 u100 100) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2541 121),(R Z6596 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3858,Z7100,Z3858,Z3858⟩⟩,⟨⟨Z602,(R Z5341 u102 102),Z602,Z602⟩,⟨(R Z1498 u94 94),Z5777,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6767,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R (R Z4354 u91 91) u117 117),(R Z7293 u80 80),(R (R Z4354 u91 91) u117 117),(R (R Z4354 u91 91) u117 117)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5434 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z6044 u80 80),Z1790,Z1790⟩,⟨Z3326,(R Z6854 u116 116),Z3326,Z3326⟩,⟨Z4632,(R Z7544 u116 116),Z4632,Z4632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5011 u102 102) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5576 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2224,Z6376,Z2224,Z2224⟩,⟨Z3666,Z7013,Z3666,Z3666⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5254 u100 100) u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1339 u94 94),(R (R Z5679 u100 100) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2610 u116 116),Z6700,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4068,(R Z7156 u116 116),Z4068,Z4068⟩⟩,⟨⟨Z647,(R Z5361 u100 100),Z647,Z647⟩,⟨(R Z1603 u127 127),(R (R Z5813 u117 117) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2959 121),(R Z6790 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4428 u102 102),Z7329,(R Z4428 u102 102),(R Z4428 u102 102)⟩⟩,⟨⟨Z907,(R (R Z5454 u91 91) u102 102),Z907,Z907⟩,⟨Z1838,Z6116,Z1838,Z1838⟩,⟨Z3415,Z6878,Z3415,Z3415⟩,⟨(R (R Z4718 u117 117) u127 127),Z7591,(R (R Z4718 u117 117) u127 127),(R (R Z4718 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5035 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5598 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 Z2269 112),Z6452,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3719,(R Z7051 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z493,Z5279,Z493,Z493⟩,⟨(R u20 Z1399 20),(R Z5711 u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2661 u116 116),(R Z6729 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4224,(R Z7198 u80 80),Z4224,Z4224⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5382,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5868 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3033 57),Z6808,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4478 u100 100),(R Z7461 u80 80),(R Z4478 u100 100),(R Z4478 u100 100)⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5477 u91 91) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6184,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z3469,(R Z6899 u116 116),Z3469,Z3469⟩,⟨(R Z4937 u91 91),Z7646,(R Z4937 u91 91),(R Z4937 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4946,(R Z7671 u116 116),(R u1 Z17 1)⟩,⟨(R u20 Z973 20),(R (R Z5484 u91 91) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6200,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3501,Z6907,Z3501,Z3501⟩⟩,⟨⟨Z265,Z5049,Z265,Z265⟩,⟨(R u7 Z1148 7),(R (R Z5607 u102 102) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,Z6472,Z2295,Z2295⟩,⟨Z3750,Z7059,Z3750,Z3750⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5287,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u20 Z1405 20),(R Z5717 u102 102),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2669,Z6735,Z2669,Z2669⟩,⟨(R Z4252 u127 127),Z7205,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5389 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5962,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6814,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩,⟨(R Z4494 u100 100),(R (R Z7484 u80 80) u116 116),(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4965 u91 91) u127 127),(R Z7774 u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z990 20),Z5515,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u121 Z2123 121),Z6264,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3566,(R Z6940 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z325 71),(R Z5208 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1194 20),(R Z5639 u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2427,Z6538,Z2427,Z2427⟩,⟨Z3808,(R Z7078 u80 80),Z3808,Z3808⟩⟩,⟨⟨(R u12 Z559 12),(R Z5319 u91 91),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1447,Z5753,Z1447,Z1447⟩,⟨Z2825,Z6754,Z2825,Z2825⟩,⟨(R Z4318 u91 91),Z7254,(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩,⟨⟨(R u12 Z770 12),(R Z5421 u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6014,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z3231,Z6839,Z3231,Z3231⟩,⟨Z4572,Z7515,Z4572,Z4572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4993 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),Z5542,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2187 u110 110),(R Z6340 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3620,(R Z6980 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z421 65),(R Z5236 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5663 u100 100),Z1288,Z1288⟩,⟨Z2563,Z6638,Z2563,Z2563⟩,⟨Z3866,Z7128,Z3866,Z3866⟩⟩,⟨⟨Z615,Z5347,Z615,Z615⟩,⟨Z1560,(R (R Z5785 u117 117) u127 127),Z1560,Z1560⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6775,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4384,(R Z7299 u80 80),Z4384,Z4384⟩⟩,⟨⟨(R u65 Z856 65),(R Z5441 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1815 u100 100),Z6068,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z3372,Z6860,Z3372,Z3372⟩,⟨(R Z4646 u127 127),(R Z7566 u116 116),(R Z4646 u127 127),(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z5017 u117 117),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1118,(R (R Z5583 u117 117) u127 127),Z1118,Z1118⟩,⟨Z2241,Z6400,Z2241,Z2241⟩,⟨Z3675,(R Z7038 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z476,(R Z5263 u102 102),Z476,Z476⟩,⟨Z1355,(R Z5693 u100 100),Z1355,Z1355⟩,⟨Z2620,Z6714,Z2620,Z2620⟩,⟨Z4084,Z7174,Z4084,Z4084⟩⟩,⟨⟨Z653,(R Z5367 u102 102),Z653,Z653⟩,⟨(R u64 Z1615 64),Z5830,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2964 121),Z6796,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4452,(R Z7401 u80 80),Z4452,Z4452⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5462 u91 91) u102 102),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1876,Z6132,Z1876,Z1876⟩,⟨Z3437,(R Z6886 u80 80),Z3437,Z3437⟩,⟨(R Z4922 u91 91),(R Z7603 u116 116),(R Z4922 u91 91),(R Z4922 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4951 u127 127),Z7705,(R u65 Z21 65)⟩,⟨(R u20 Z977 20),(R Z5497 u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1995 7),Z6220,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3515,Z6919,Z3515,Z3515⟩⟩,⟨⟨Z270,(R Z5056 u127 127),Z270,Z270⟩,⟨(R u71 Z1163 71),Z5612,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6492,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3775,Z7064,Z3775,Z3775⟩⟩,⟨⟨(R u12 Z547 12),Z5298,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u20 Z1409 20),(R (R Z5724 u102 102) u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2680,Z6740,Z2680,Z2680⟩,⟨(R Z4266 u100 100),Z7215,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨(R u7 Z719 7),Z5395,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5972 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z3107,Z6820,Z3107,Z3107⟩,⟨(R Z4508 u100 100),Z7492,(R Z4508 u100 100),(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4971,(R Z7796 u116 116),(R u1 Z37 1)⟩,⟨Z1023,(R Z5520 u127 127),Z1023,Z1023⟩,⟨Z2136,(R Z6288 u116 116),Z2136,Z2136⟩,⟨Z3572,Z6953,Z3572,Z3572⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5213 u91 91),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u120 Z1223 120),(R Z5646 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z6564 u116 116),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3825,Z7085,Z3825,Z3825⟩⟩,⟨⟨(R u12 Z564 12),(R Z5325 u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5760 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2850 u56 56),Z6758,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4332 u91 91),Z7262,(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5426 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u102 102),(R Z6024 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6845,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,⟨Z4602,Z7525,Z4602,Z4602⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4998 u100 100) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5555 u117 117),Z1076,Z1076⟩,⟨Z2207,Z6354,Z2207,Z2207⟩,⟨Z3647,Z6992,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z428 65),Z5245,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5668 u100 100) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2584 u58 58),(R Z6648 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3881,Z7141,Z3881,Z3881⟩⟩,⟨⟨Z625,(R (R Z5352 u100 100) u102 102),Z625,Z625⟩,⟨Z1577,Z5794,Z1577,Z1577⟩,⟨(R u121 Z2952 121),(R Z6782 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4404,Z7309,Z4404,Z4404⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5445 u91 91) u100 100),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1822,Z6090,Z1822,Z1822⟩,⟨Z3378,Z6865,Z3378,Z3378⟩,⟨Z4686,Z7575,Z4686,Z4686⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5023,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5589 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u12 Z2246 12),Z6416,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3708,Z7043,Z3708,Z3708⟩⟩,⟨⟨Z486,Z5268,Z486,Z486⟩,⟨Z1364,(R Z5700 u100 100),Z1364,Z1364⟩,⟨Z2635,Z6718,Z2635,Z2635⟩,⟨Z4104,Z7185,Z4104,Z4104⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5373,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1637,(R Z5837 u127 127),Z1637,Z1637⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6800,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4464,(R (R Z7421 u80 80) u116 116),Z4464,Z4464⟩⟩,⟨⟨(R Z916 u84 84),(R Z5467 u91 91),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1888,Z6148,Z1888,Z1888⟩,⟨Z3445,Z6890,Z3445,Z3445⟩,⟨Z4927,Z7622,Z4927,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4955 u91 91) u102 102),(R Z7728 u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z982 20),(R (R Z5504 u91 91) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2086 57),(R Z6234 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3524,Z6925,Z3524,Z3524⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5197 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u71 Z1171 71),(R Z5621 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2342 u110 110),Z6508,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3782,(R Z7069 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R u12 Z551 12),Z5305,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R (R Z5739 u102 102) u117 117),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R Z2687 u56 56),Z6745,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z4280,(R Z7225 u116 116),Z4280,Z4280⟩⟩,⟨⟨(R u7 Z725 7),(R Z5407 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5988,Z1712,Z1712⟩,⟨(R (R Z3123 u116 116) u128 128),Z6825,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨(R Z4524 u102 102),(R Z7499 u116 116),(R Z4524 u102 102),(R Z4524 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4981,(R Z7813 u116 116),(R u1 Z41 1)⟩,⟨Z1038,(R Z5524 u100 100),Z1038,Z1038⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6304 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3589,Z6959,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z339 7),(R Z5220 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R (R Z5653 u100 100) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2512 57),Z6580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3837,(R Z7093 u116 116),Z3837,Z3837⟩⟩,⟨⟨(R u12 Z570 12),(R Z5336 u117 117),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R Z1495 u94 94),(R Z5767 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u120 Z2908 120),Z6763,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4346 u91 91),(R Z7270 u116 116),(R Z4346 u91 91),(R Z4346 u91 91)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5431 u91 91) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,Z6036,Z1773,Z1773⟩,⟨Z3321,Z6850,Z3321,Z3321⟩,⟨(R Z4620 u127 127),Z7531,(R Z4620 u127 127),(R Z4620 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5003 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5564,Z1088,Z1088⟩,⟨Z2220,Z6364,Z2220,Z2220⟩,⟨Z3656,Z7006,Z3656,Z3656⟩⟩,⟨⟨Z440,(R Z5249 u100 100),Z440,Z440⟩,⟨Z1328,(R Z5675 u100 100),Z1328,Z1328⟩,⟨Z2605,(R Z6668 u116 116),Z2605,Z2605⟩,⟨Z4056,Z7152,Z4056,Z4056⟩⟩,⟨⟨Z635,(R Z5357 u100 100),Z635,Z635⟩,⟨(R Z1600 u91 91),(R Z5807 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2956 121),(R Z6786 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4418 u127 127),Z7323,(R Z4418 u127 127),(R Z4418 u127 127)⟩⟩,⟨⟨Z895,(R (R (R Z5450 u91 91) u100 100) u117 117),Z895,Z895⟩,⟨Z1832,Z6106,Z1832,Z1832⟩,⟨Z3386,Z6870,Z3386,Z3386⟩,⟨(R Z4708 u127 127),(R Z7586 u116 116),(R Z4708 u127 127),(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5031,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2257 12),Z6440,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3715,Z7047,Z3715,Z3715⟩⟩,⟨⟨(R Z490 u76 76),Z5275,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u20 Z1396 20),(R (R Z5707 u100 100) u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2658,Z6725,Z2658,Z2658⟩,⟨(R Z4120 u127 127),(R Z7192 u80 80),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨Z683,(R Z5378 u117 117),Z683,Z683⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5859 u117 117) u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z3022 57),Z6805,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4470 u100 100) u102 102),(R Z7450 u80 80),(R (R Z4470 u100 100) u102 102),(R (R Z4470 u100 100) u102 102)⟩⟩,⟨⟨Z943,(R Z5473 u91 91),Z943,Z943⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6174 u80 80),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z3454,Z6895,Z3454,Z3454⟩,⟨(R Z4933 u117 117),Z7634,(R Z4933 u117 117),(R Z4933 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4960 u91 91),(R Z7739 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z986 20),(R Z5510 u102 102),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2115 121),Z6248,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3534,(R Z6934 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z305 7),Z5203,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,(R Z5628 u117 117),Z1177,Z1177⟩,⟨Z2401,(R Z6528 u116 116),Z2401,Z2401⟩,⟨Z3799,(R Z7073 u80 80),Z3799,Z3799⟩⟩,⟨⟨(R u12 Z555 12),(R Z5314 u91 91),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5746 u102 102) u127 127),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6750,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4308,Z7248,Z4308,Z4308⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5414 u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,Z6000,Z1726,Z1726⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6830,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨(R Z4548 u102 102),Z7506,(R Z4548 u102 102),(R Z4548 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4989,Z7822,(R u65 Z65 65)⟩,⟨Z1047,(R Z5530 u100 100),Z1047,Z1047⟩,⟨Z2177,(R Z6316 u80 80),Z2177,Z2177⟩,⟨Z3595,Z6965,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z392 1),Z5227,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z5658 u100 100) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2542 121),Z6600,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3859,Z7101,Z3859,Z3859⟩⟩,⟨⟨Z603,Z5342,Z603,Z603⟩,⟨Z1499,(R Z5778 u127 127),Z1499,Z1499⟩,⟨(R u57 Z2940 57),Z6768,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4356 u91 91) u117 117),(R Z7294 u80 80),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5435 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z6048,Z1791,Z1791⟩,⟨Z3328,Z6855,Z3328,Z3328⟩,⟨(R Z4633 u117 117),Z7548,(R Z4633 u117 117),(R Z4633 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z5012,Z141,Z141⟩,⟨Z1103,(R Z5577 u117 117),Z1103,Z1103⟩,⟨Z2233,Z6380,Z2233,Z2233⟩,⟨Z3668,(R Z7014 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z459,(R Z5256 u100 100),Z459,Z459⟩,⟨(R Z1340 u94 94),(R Z5681 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2611,(R Z6704 u116 116),Z2611,Z2611⟩,⟨Z4069,Z7160,Z4069,Z4069⟩⟩,⟨⟨Z649,(R (R Z5362 u100 100) u127 127),Z649,Z649⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5816 u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2960 121),(R (R Z6791 u80 80) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4434,Z7332,Z4434,Z4434⟩⟩,⟨⟨Z908,(R (R Z5455 u91 91) u102 102),Z908,Z908⟩,⟨(R Z1840 u40 40),Z6120,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z3425,(R Z6879 u116 116),Z3425,Z3425⟩,⟨(R (R Z4720 u117 117) u127 127),(R Z7595 u116 116),(R (R Z4720 u117 117) u127 127),(R (R Z4720 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨Z247,(R Z5043 u117 117),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5599 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2271,Z6456,Z2271,Z2271⟩,⟨Z3733,Z7054,Z3733,Z3733⟩⟩,⟨⟨(R u12 Z496 12),Z5280,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u12 Z1400 12),(R Z5712 u102 102),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2662 u116 116),Z6731,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4232,(R Z7199 u80 80),Z4232,Z4232⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5384,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),(R (R Z5871 u117 117) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z3034 57),Z6809,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4482 u100 100),(R Z7465 u80 80),(R Z4482 u100 100),(R Z4482 u100 100)⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5479 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1931,Z6188,Z1931,Z1931⟩,⟨Z3470,Z6900,Z3470,Z3470⟩,⟨(R Z4940 u100 100),Z7652,(R Z4940 u100 100),(R Z4940 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4947,Z7691,(R u1 Z18 1)⟩,⟨(R u20 Z974 20),(R Z5486 u91 91),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1990 7),Z6202,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3505,Z6909,Z3505,Z3505⟩⟩,⟨⟨Z267,(R Z5050 u127 127),Z267,Z267⟩,⟨(R u7 Z1149 7),Z5608,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,Z6480,Z2310,Z2310⟩,⟨Z3754,Z7060,Z3754,Z3754⟩⟩,⟨⟨(R Z541 u76 76),(R Z5288 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u12 Z1406 12),(R Z5719 u102 102),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u20 Z2670 20),Z6737,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨(R Z4254 u91 91),Z7207,(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩,⟨⟨(R u7 Z713 7),Z5391,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z5964,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z3071,(R Z6816 u116 116),Z3071,Z3071⟩,⟨(R Z4496 u100 100),Z7489,(R Z4496 u100 100),(R Z4496 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4966,(R Z7780 u116 116),(R u65 Z34 65)⟩,⟨(R u20 Z992 20),Z5516,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u121 Z2125 121),Z6268,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3568,Z6946,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z327 71),(R Z5209 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),Z5641,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u112 Z2428 112),Z6556,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3809,(R (R Z7080 u80 80) u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u12 Z560 12),(R Z5321 u91 91),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1461,Z5756,Z1461,Z1461⟩,⟨Z2836,Z6755,Z2836,Z2836⟩,⟨(R (R Z4322 u91 91) u100 100),(R Z7255 u116 116),(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨(R u12 Z775 12),(R Z5422 u91 91),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6016,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z3237 u61 61),Z6840,(R Z3237 u61 61),(R Z3237 u61 61)⟩,⟨Z4584,Z7516,Z4584,Z4584⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4994 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),(R Z5547 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2188 u110 110),(R (R Z6344 u80 80) u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3642,Z6983,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z422 65),Z5237,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5664 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2576,Z6640,Z2576,Z2576⟩,⟨Z3868,Z7134,Z3868,Z3868⟩⟩,⟨⟨Z620,(R Z5348 u117 117),Z620,Z620⟩,⟨Z1566,(R Z5788 u127 127),Z1566,Z1566⟩,⟨(R u121 Z2949 121),Z6776,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4388,(R Z7300 u80 80),Z4388,Z4388⟩⟩,⟨⟨Z859,(R (R Z5442 u91 91) u127 127),Z859,Z859⟩,⟨(R (R Z1816 u100 100) u103 103),Z6076,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z3373,(R Z6861 u116 116),Z3373,Z3373⟩,⟨(R Z4648 u127 127),Z7568,(R Z4648 u127 127),(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5019,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1121,(R Z5586 u127 127),Z1121,Z1121⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨Z3677,Z7040,Z3677,Z3677⟩⟩,⟨⟨Z483,(R (R Z5264 u102 102) u117 117),Z483,Z483⟩,⟨Z1358,(R (R Z5694 u100 100) u117 117),Z1358,Z1358⟩,⟨Z2623,Z6715,Z2623,Z2623⟩,⟨Z4088,Z7175,Z4088,Z4088⟩⟩,⟨⟨Z654,(R (R Z5369 u102 102) u117 117),Z654,Z654⟩,⟨(R u64 Z1616 64),(R Z5831 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6797,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4454 u117 117),(R Z7403 u80 80),(R Z4454 u117 117),(R Z4454 u117 117)⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5463 u91 91) u102 102) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1877,Z6136,Z1877,Z1877⟩,⟨Z3439,Z6887,Z3439,Z3439⟩,⟨Z4923,Z7608,Z4923,Z4923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4952 u91 91),Z7708,(R u65 Z22 65)⟩,⟨(R u20 Z978 20),(R (R Z5498 u91 91) u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u7 Z1996 7),Z6224,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩,⟨⟨Z271,(R Z5193 u91 91),Z271,Z271⟩,⟨(R u71 Z1165 71),Z5615,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6496,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3776,Z7065,Z3776,Z3776⟩⟩,⟨⟨(R u12 Z548 12),(R Z5299 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1410 12),(R Z5730 u102 102),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u20 Z2681 20),Z6741,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨(R Z4268 u100 100),Z7216,(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5396 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5976,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6821,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨(R (R Z4510 u100 100) u127 127),Z7494,(R (R Z4510 u100 100) u127 127),(R (R Z4510 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4975 u117 117),Z7799,(R u1 Z38 1)⟩,⟨Z1024,(R (R Z5521 u100 100) u102 102),Z1024,Z1024⟩,⟨(R (R Z2157 u46 46) u58 58),Z6292,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3574,Z6955,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z335 7),(R Z5214 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5648 u117 117),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z6568,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,⟨Z3830,Z7087,Z3830,Z3830⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5326 u91 91) u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1485,Z5762,Z1485,Z1485⟩,⟨(R u120 Z2858 120),Z6760,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4334 u91 91),(R Z7263 u116 116),(R Z4334 u91 91),(R Z4334 u91 91)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5427 u91 91) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6028,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z3318,(R Z6846 u116 116),Z3318,Z3318⟩,⟨Z4604,Z7527,Z4604,Z4604⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5000 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5558 u127 127),Z1077,Z1077⟩,⟨Z2212,Z6356,Z2212,Z2212⟩,⟨Z3649,Z6995,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z430 65),(R Z5246 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5670 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6652,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3886,(R Z7143 u116 116),Z3886,Z3886⟩⟩,⟨⟨Z626,(R Z5353 u100 100),Z626,Z626⟩,⟨Z1579,(R Z5795 u127 127),Z1579,Z1579⟩,⟨(R u121 Z2953 121),(R Z6783 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4406 u117 117),Z7311,(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5446 u91 91) u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1826,Z6092,Z1826,Z1826⟩,⟨Z3382,Z6866,Z3382,Z3382⟩,⟨Z4688,Z7578,Z4688,Z4688⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5024,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5590 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u12 Z2251 12),Z6424,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3710,Z7044,Z3710,Z3710⟩⟩,⟨⟨(R Z487 u76 76),Z5269,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1365,(R (R Z5701 u100 100) u127 127),Z1365,Z1365⟩,⟨Z2637,Z6719,Z2637,Z2637⟩,⟨(R Z4105 u117 117),(R Z7188 u80 80),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5374,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5855,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z3018,Z6802,Z3018,Z3018⟩,⟨(R Z4465 u127 127),(R (R Z7442 u80 80) u116 116),(R Z4465 u127 127),(R Z4465 u127 127)⟩⟩,⟨⟨Z917,(R (R Z5469 u91 91) u117 117),Z917,Z917⟩,⟨Z1893,Z6160,Z1893,Z1893⟩,⟨Z3446,Z6892,Z3446,Z3446⟩,⟨Z4928,(R Z7628 u116 116),Z4928,Z4928⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4956 u91 91),Z7733,(R u65 Z26 65)⟩,⟨(R u20 Z983 20),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u57 Z2089 57),(R Z6236 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3525,Z6926,Z3525,Z3525⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5198,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u71 Z1172 71),Z5623,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2344 u110 110),Z6512,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3783,(R Z7070 u80 80),Z3783,Z3783⟩⟩,⟨⟨(R u12 Z552 12),(R Z5308 u117 117),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1433,(R Z5741 u102 102),Z1433,Z1433⟩,⟨Z2735,(R Z6746 u116 116),Z2735,Z2735⟩,⟨Z4284,Z7232,Z4284,Z4284⟩⟩,⟨⟨(R u71 Z742 71),(R Z5408 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,Z5990,Z1717,Z1717⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6826,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4530 u102 102),Z7500,(R Z4530 u102 102),(R Z4530 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4983,(R Z7815 u116 116),(R u65 Z62 65)⟩,⟨Z1041,(R Z5526 u100 100),Z1041,Z1041⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6308 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3591,Z6961,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5221 u91 91) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5654 u100 100) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2518 57),Z6588,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3840,Z7095,Z3840,Z3840⟩⟩,⟨⟨(R u12 Z572 12),Z5338,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R Z1496 u94 94),Z5774,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6764 u80 80),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z4350 u91 91),(R Z7276 u116 116),(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5432 u91 91) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z6038,Z1787,Z1787⟩,⟨Z3323,Z6852,Z3323,Z3323⟩,⟨Z4628,Z7535,Z4628,Z4628⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5006 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5565 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2222,Z6368,Z2222,Z2222⟩,⟨Z3658,(R Z7007 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u12 Z452 12),(R Z5252 u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1336 u94 94),(R (R Z5676 u100 100) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2607 u116 116),Z6672,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4060,Z7154,Z4060,Z4060⟩⟩,⟨⟨Z644,(R Z5358 u100 100),Z644,Z644⟩,⟨(R (R Z1601 u91 91) u127 127),Z5809,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2957 121),(R Z6787 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4420 u127 127),Z7325,(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩,⟨⟨Z897,(R (R Z5452 u91 91) u100 100),Z897,Z897⟩,⟨Z1833,Z6108,Z1833,Z1833⟩,⟨Z3388,Z6871,Z3388,Z3388⟩,⟨(R Z4714 u117 117),Z7588,(R Z4714 u117 117),(R Z4714 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5032 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5596 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2258 12),(R Z6444 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3716,Z7049,Z3716,Z3716⟩⟩,⟨⟨Z491,(R Z5276 u127 127),Z491,Z491⟩,⟨(R u12 Z1397 12),(R Z5708 u102 102),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2659,Z6727,Z2659,Z2659⟩,⟨Z4200,(R Z7193 u80 80),Z4200,Z4200⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5380,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1659,(R Z5862 u127 127),Z1659,Z1659⟩,⟨(R u57 Z3030 57),Z6806,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4472 u100 100) u102 102),(R Z7453 u80 80),(R (R Z4472 u100 100) u102 102),(R (R Z4472 u100 100) u102 102)⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5475 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),(R Z6176 u80 80),(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨Z3456,Z6897,Z3456,Z3456⟩,⟨Z4935,Z7639,Z4935,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4961 u91 91),Z7755,(R u65 Z30 65)⟩,⟨(R u20 Z987 20),Z5511,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u121 Z2117 121),Z6252,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3550,(R Z6937 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z314 7),(R Z5204 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z5630,Z1182,Z1182⟩,⟨Z2413,Z6532,Z2413,Z2413⟩,⟨Z3801,(R Z7074 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z5315 u91 91) u100 100),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R Z5748 u102 102) u117 117),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6751,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R Z4312 u127 127),Z7249,(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5417 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z6002,Z1729,Z1729⟩,⟨(R u64 Z3219 64),Z6832,(R u64 Z3219 64),(R u64 Z3219 64)⟩,⟨Z4554,Z7508,Z4554,Z4554⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4990 u127 127),(R Z7828 u116 116),(R u65 Z66 65)⟩,⟨Z1049,(R (R Z5531 u100 100) u127 127),Z1049,Z1049⟩,⟨(R Z2183 u110 110),(R Z6324 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3596,(R Z6969 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z398 1),(R Z5231 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z5659 u100 100) u102 102) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2547 121),Z6614,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3860,(R Z7105 u116 116),Z3860,Z3860⟩⟩,⟨⟨Z605,Z5343,Z605,Z605⟩,⟨Z1553,Z5781,Z1553,Z1553⟩,⟨(R u57 Z2945 57),Z6770,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4364 u91 91),(R Z7295 u80 80),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5437 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z6052,Z1805,Z1805⟩,⟨Z3333,Z6856,Z3333,Z3333⟩,⟨(R Z4636 u117 117),(R Z7550 u116 116),(R Z4636 u117 117),(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z5013,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1105,Z5579,Z1105,Z1105⟩,⟨Z2236,Z6390,Z2236,Z2236⟩,⟨Z3670,(R Z7020 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z465,(R (R Z5257 u100 100) u127 127),Z465,Z465⟩,⟨Z1346,(R (R Z5683 u100 100) u117 117),Z1346,Z1346⟩,⟨(R Z2612 u116 116),Z6708,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4072,(R Z7161 u116 116),Z4072,Z4072⟩⟩,⟨⟨Z650,(R Z5363 u102 102),Z650,Z650⟩,⟨(R (R Z1605 u91 91) u127 127),Z5826,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2961 121),Z6793,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4440,Z7366,Z4440,Z4440⟩⟩,⟨⟨Z909,(R (R Z5456 u91 91) u102 102),Z909,Z909⟩,⟨(R Z1844 u40 40),Z6124,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3427,(R Z6881 u116 116),Z3427,Z3427⟩,⟨(R Z4730 u127 127),Z7598,(R Z4730 u127 127),(R Z4730 u127 127)⟩⟩⟩,⟨⟨⟨Z259,Z5045,Z259,Z259⟩,⟨(R u7 Z1143 7),(R Z5600 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 Z2274 112),Z6460,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3737,Z7055,Z3737,Z3737⟩⟩,⟨⟨(R u12 Z499 12),(R Z5281 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R (R Z5713 u102 102) u117 117),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R Z2663 u116 116),Z6732,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4240 u117 117),(R (R Z7200 u80 80) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5385,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1675 1),Z5956,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z3046 121),Z6810,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4484 u100 100),(R (R Z7466 u80 80) u116 116),(R Z4484 u100 100),(R Z4484 u100 100)⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5480 u91 91) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6192,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3471,Z6903,Z3471,Z3471⟩,⟨(R Z4941 u102 102),Z7654,(R Z4941 u102 102),(R Z4941 u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29112 ok29112)
