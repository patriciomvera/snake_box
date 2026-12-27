import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s37280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85768349646855) (lf 7969885235038023893014) (lf 90117)) (node (lf 2751766563) (lf 1117012562409111592) (lf 2751766563) (lf 2751766563)) (node (lf 98530627489893313900199942) (lf 1103458883646619656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859763) (lf 7010510420318724866056) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 116553870278667) (lf 7305793446681575456800) (lf 614411)) (node (lf 1351139265060642852) (lf 8634103141776224976940) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 119311307530437) (lf 1103489670777962516) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 6124994649384040972300) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044239291965446) (lf 774704903586414620) (lf 1044943976341749798) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 9150539925943575281722) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 1130507971215212582) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 1044943974596919308) (lf 3408183) (lf 3408183))) (node (node (lf 86322065875085) (lf 1116978477548699676) (lf 7969885260326791331908) (lf 86322065875085)) (node (lf 864796144299327646) (lf 15704342600) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805726941383) (lf 6051162634893771505672) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 1044942875622146068) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597573) (lf 119855827861544) (lf 828752501724708890) (lf 1597573)) (node (lf 125355399856260) (lf 7084369473998944649260) (lf 125355399856260) (lf 125355399856260)) (node (lf 1477229061188648968) (lf 1103486371437723656) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 136356019617974) (lf 855785093397463048) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 647199) (lf 14228185172) (lf 7231916400593078714404) (lf 647199)) (node (lf 4228259887) (lf 864791190456238134) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151126) (lf 1130512368188047382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 6493974566855176880140) (lf 3227925) (lf 3227925))) (node (node (lf 12416458901) (lf 8486322014807327686684) (lf 1044939578966261808) (lf 12416458901)) (node (lf 105015642742935) (lf 126456320278586) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401323098144) (lf 1103500667773452336) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3408193) (lf 6125012668180596998164) (lf 3408193) (lf 3408193))) (node (node (lf 4228128799) (lf 1035922479140667432) (lf 1071984269562069086) (lf 4228128799)) (node (lf 106115557171377) (lf 8486529211176512684116) (lf 106115557171377) (lf 106115557171377)) (node (lf 13355992207901063921738) (lf 828743704423596040) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3539307) (lf 7305604289999667413014) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483200005) (lf 94563771711499) (lf 7305793443383040573466) (lf 2483200005)) (node (lf 819750800901554310) (lf 864785692898099244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810573) (lf 1103463281961631756) (lf 1810573) (lf 1810573)) (node (lf 1007707) (lf 7453367386077380771848) (lf 1007707) (lf 1007707))) (node (node (lf 5570207763) (lf 125353386082400) (lf 7969885242734605287460) (lf 5570207763)) (node (lf 35737416622121) (lf 116560447045686) (lf 35737416622121) (lf 35737416622121)) (node (lf 16644776148) (lf 1130522264061280282) (lf 16644776148) (lf 16644776148)) (node (lf 3490077) (lf 6494001588452941152268) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 8412580074508629049372) (lf 972881985465417790) (lf 50031738724379)) (node (lf 12819341499) (lf 12885606464) (lf 12819341499) (lf 12819341499)) (node (lf 1876069) (lf 1130512370872401982) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 8781370836397368541204) (lf 3408201) (lf 3408201))) (node (node (lf 14966579351) (lf 102261024309288) (lf 14966579351) (lf 14966579351)) (node (lf 6644392003) (lf 15301640278) (lf 6644392003) (lf 6644392003)) (node (lf 16040943791) (lf 7969669054559328321544) (lf 16040943791) (lf 16040943791)) (node (lf 3506553) (lf 7969732112650693017622) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 12214919222) (lf 7305658338692754096160) (lf 188423)) (node (lf 15772000419) (lf 9150539918246993887276) (lf 15772000419) (lf 15772000419)) (node (lf 5839151123) (lf 1130514566540247052) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 5682263784414951669772) (lf 3187075) (lf 3187075))) (node (node (lf 5704491029) (lf 819740897712603164) (lf 909828290939273254) (lf 5704491029)) (node (lf 3691405347) (lf 9150639002936354357302) (lf 3691405347) (lf 3691405347)) (node (lf 9224371956933029675210) (lf 1130494776941264932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391789) (lf 855785093665898508) (lf 3391789) (lf 3391789))) (node (node (lf 981886983818403986) (lf 9150539909450900865052) (lf 127557845844056) (lf 981886983818403986)) (node (lf 35738356244527) (lf 14227767368) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 1103500669518282826) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7305703368091958116372) (lf 3359063) (lf 3359063))) (node (node (lf 105563922088092) (lf 116554004594728) (lf 105563922088092) (lf 105563922088092)) (node (lf 11953868501719538221060) (lf 1035953265466703968) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 811059) (lf 7305631303900850290696) (lf 811059) (lf 811059)) (node (lf 125353386082315) (lf 891813891356016662) (lf 125353386082315) (lf 125353386082315))))) (node (node (node (node (lf 155655) (lf 1035913685262712860) (lf 8191327228716233981974) (lf 155655)) (node (lf 55528357437477) (lf 136347495694376) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356253318) (lf 1103464381204840456) (lf 13356253318) (lf 13356253318)) (node (lf 2007269) (lf 7969741112153366380552) (lf 2007269) (lf 2007269))) (node (node (lf 9887652990688889487364) (lf 126452897726536) (lf 7453376406470775062560) (lf 9887652990688889487364)) (node (lf 12685025453) (lf 9150638997438796218412) (lf 12685025453) (lf 12685025453)) (node (lf 9003002018649834406084) (lf 1130525562193559572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 7969669056758351577100) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 8486276978811053899804) (lf 8191327237512327004198) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 12482953274) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690001999) (lf 1130514568285077542) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391803) (lf 8191327223218675843084) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638221) (lf 9150611967044938924060) (lf 1044953873959813188) (lf 103914654638221)) (node (lf 1581121) (lf 1117009263874195540) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 7231754255613330292744) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 8191246162823429537812) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 125351036780555) (lf 7231871359099246788634) (lf 1335443)) (node (lf 30239321546787) (lf 8412535047308448284716) (lf 30239321546787) (lf 30239321546787)) (node (lf 12175328513094792527882) (lf 1103490769484300296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 206716307161176) (lf 972878683709308936) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433735) (lf 126452897726550) (lf 855785095276511268) (lf 1433735)) (node (lf 7449600047) (lf 954863182198407222) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 134705744887830) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 7305631306099873546252) (lf 3227927) (lf 3227927))) (node (node (lf 14564139157) (lf 7084387479601361141788) (lf 1044942877501194288) (lf 14564139157)) (node (lf 9076626847213796245654) (lf 105558888218688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806307) (lf 138004279984176) (lf 6778806307) (lf 6778806307)) (node (lf 3547567) (lf 7231817312605183361044) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 837769590141796392) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118368) (lf 9150621005030519259220) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1126030764498763978) (lf 8191020976244990836744) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3342703) (lf 6125039690877872898070) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 1053936877918584843) (lf 8781650062872800903194) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 105564659515436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 1130488178260787212) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 8191246156226359771144) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 1106016) (lf 8191327236412815376420) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 12214517814) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905947) (lf 1130494776672829472) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244321) (lf 7453232280287582666764) (lf 3244321) (lf 3244321))) (node (node (lf 102815008792731) (lf 105563585773596) (lf 972885284000301124) (lf 102815008792731)) (node (lf 12819325083) (lf 1053947873035288640) (lf 12819325083) (lf 12819325083)) (node (lf 59930162274341) (lf 138004280098878) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195211) (lf 7969732111551181389844) (lf 3195211) (lf 3195211))) (node (node (lf 53328528793629) (lf 12482723880) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 16643981398) (lf 15235326147) (lf 15235326147)) (node (lf 16040927409) (lf 5903651732698609958920) (lf 16040927409) (lf 16040927409)) (node (lf 3375485) (lf 7231871356900223533078) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1237127) (lf 102260353220619) (lf 7231916398394055458848) (lf 1237127)) (node (lf 15772115107) (lf 1035922479141011500) (lf 15772115107) (lf 15772115107)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619))) (node (node (lf 14295408787) (lf 85767678656540) (lf 1071957877524906022) (lf 14295408787)) (node (lf 12550824099) (lf 7822284280641524072506) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 101166076616740) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 972878683977744396) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 1026906483659030556) (lf 130857454469230) (lf 18143888236557)) (node (lf 11732417495893935505438) (lf 136347495612488) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 65428391780391) (lf 1103503968992739416) (lf 65428391780391) (lf 65428391780391)) (node (lf 3277145) (lf 8781442893991406600212) (lf 3277145) (lf 3277145))) (node (node (lf 3422871587) (lf 1035944469373550632) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182403) (lf 1117019159478976608) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056437) (lf 1044923083607244808) (lf 2056437) (lf 2056437)) (node (lf 85764591550475) (lf 127555698081814) (lf 85764591550475) (lf 85764591550475))))) (node (node (node (node (lf 548875) (lf 10469212171) (lf 6051252716781923729434) (lf 548875)) (node (lf 6778363941) (lf 1117018059967332392) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 1130491476527284232) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147479) (lf 828759097586614280) (lf 8121147479) (lf 8121147479))) (node (node (lf 11610988677) (lf 116557292945492) (lf 8191327234213792120864) (lf 11610988677)) (node (lf 12684992653) (lf 7822257256844736544822) (lf 12684992653) (lf 12684992653)) (node (lf 9003002018649834291348) (lf 1130493676490096662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 828747003226963980) (lf 3162383) (lf 3162383))) (node (node (lf 14563860629) (lf 6863008536317934354460) (lf 855785096081817648) (lf 14563860629)) (node (lf 105015777091751) (lf 1035930175722487866) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967062686) (lf 138004279902246) (lf 14967062686) (lf 14967062686)) (node (lf 3522875) (lf 6124994653782087483412) (lf 3522875) (lf 3522875))) (node (node (lf 8117288054694580748428) (lf 128653330300956) (lf 1044946177512521798) (lf 8117288054694580748428)) (node (lf 175926223028256) (lf 8486484175180238897236) (lf 175926223028256) (lf 175926223028256)) (node (lf 136904835916005) (lf 1044912088490803208) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539301) (lf 1044946174157078548) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1089541) (lf 1105960) (lf 7305703371390492999706) (lf 1089541)) (node (lf 30239724199971) (lf 7822257251347178405932) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314768067) (lf 1103500665089097736) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905775325369) (lf 7231979435594699227144) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 704523) (lf 972878685588357156) (lf 2214731789)) (node (lf 16040468655) (lf 1116992771199664182) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 1130493676758532122) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 6125057699778824273932) (lf 3162395) (lf 3162395))) (node (node (lf 14564139145) (lf 8412553052910864777244) (lf 1044943977012838448) (lf 14564139145)) (node (lf 136902151184567) (lf 954868679890862144) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 138001998348358) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 6125039689778361270292) (lf 3342661) (lf 3342661))) (node (node (lf 10805829787) (lf 100062001020968) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 136353669906516) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 5903633718300100444168) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 7305631311597431685142) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074117765) (lf 100064618414134) (lf 7010501426313609642016) (lf 11074117765)) (node (lf 26940786647049) (lf 1116987273641525292) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1130494775330652172) (lf 7449862223) (lf 7449862223)) (node (lf 208915397443676) (lf 1044946173351772168) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12013723795) (lf 15301640203) (lf 828759099599880230) (lf 12013723795)) (node (lf 12953460909) (lf 119858981978166) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357961242) (lf 1130507970812559392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162407) (lf 8781397853597086302220) (lf 3162407) (lf 3162407))) (node (node (lf 120409073885339) (lf 1116978477548503068) (lf 909835988728627270) (lf 120409073885339)) (node (lf 12685107373) (lf 8634103152771341254720) (lf 12685107373) (lf 12685107373)) (node (lf 13134568224772871192612) (lf 1130525565414785092) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342667) (lf 7231871355800711905300) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293649) (lf 1026926274868150312) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 1117012562409160794) (lf 14161633475) (lf 14161633475)) (node (lf 1007735) (lf 7453178234893030866952) (lf 1007735) (lf 1007735)) (node (lf 3473789) (lf 1044926383081701398) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40134925950981) (lf 1053944574500093963) (lf 882806692772347936) (lf 40134925950981)) (node (lf 128655344107682) (lf 8412697176895033917484) (lf 128655344107682) (lf 128655344107682)) (node (lf 1744981) (lf 738671711003901972) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 7305577262904345001996) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 1053928081825529884) (lf 8781505954281794551846) (lf 14295408773)) (node (lf 20669939748) (lf 105565599039546) (lf 20669939748) (lf 20669939748)) (node (lf 6241869853) (lf 1130525563267301412) (lf 6241869853) (lf 6241869853)) (node (lf 3309873) (lf 7969849200743446724620) (lf 3309873) (lf 3309873))) (node (node (lf 51129505521677) (lf 10469687324) (lf 7969885257028256448574) (lf 51129505521677)) (node (lf 106115691405487) (lf 125351037239368) (lf 106115691405487) (lf 106115691405487)) (node (lf 13208400238163494748198) (lf 138004280311896) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490139) (lf 999900282278887444) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 119852807929896) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 16643981408) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056439) (lf 7010501413119470108680) (lf 2056439) (lf 2056439)) (node (lf 837755296490422283) (lf 7969849206241004863510) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060286504) (lf 7231844337501482516506) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1117021358502264872) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061188665412) (lf 1103478674856214536) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7986667575) (lf 7453277314084833198088) (lf 7986667575) (lf 7986667575))) (node (node (lf 647185) (lf 1026937269984591883) (lf 7305658340891777351716) (lf 647185)) (node (lf 103915460010125) (lf 8412553067204515938358) (lf 103915460010125) (lf 103915460010125)) (node (lf 47834326425623) (lf 138001058545686) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 7969687071156861091852) (lf 3293455) (lf 3293455))) (node (node (lf 12416376969) (lf 819740899860201500) (lf 127555698294832) (lf 12416376969)) (node (lf 135802102669479) (lf 8486529196882861523002) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690018337) (lf 1130511270421233712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309887) (lf 7453160227091591118868) (lf 3309887) (lf 3309887))) (node (node (lf 8117414157133615890572) (lf 864785690750451752) (lf 1071984267951456326) (lf 8117414157133615890572)) (node (lf 106115691421857) (lf 1035944469373648980) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925227) (lf 5903624711100845686792) (lf 1925227) (lf 1925227)) (node (lf 3539303) (lf 1044957169273520148) (lf 3539303) (lf 3539303)))) (node (node (node (lf 4630585349) (lf 864785690750451719) (lf 909828290133966874) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 102266124582956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663117) (lf 134705744773128) (lf 1663117) (lf 1663117)) (node (lf 1121531563521802424) (lf 8191210127429340741640) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288604689) (lf 1117012563415990362) (lf 7305766427282834440228) (lf 3288604689)) (node (lf 12819226791) (lf 8412670160794827784246) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 1130507970409906202) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326235) (lf 7305649320498383061004) (lf 3326235) (lf 3326235))) (node (node (lf 972878684649324680) (lf 864776895194464284) (lf 8781623053369664536624) (lf 972878684649324680)) (node (lf 1531963) (lf 8634031095177303195712) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 138003608961118) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7231844334202947633172) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 1116992771199516712) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 136347495694422) (lf 5033746499) (lf 5033746499)) (node (lf 1648378493627121710) (lf 828744803935240200) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3408249) (lf 6493992586751244533782) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 100064618610742) (lf 8781388857392947822624) (lf 13221798021)) (node (lf 11745468579) (lf 954857685445673004) (lf 11745468579) (lf 11745468579)) (node (lf 5704933443) (lf 1103486371706159116) (lf 5704933443) (lf 5704933443)) (node (lf 2007229) (lf 8781623031379431981064) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 15704580202) (lf 1044931881713664038) (lf 7748434236364146507923)) (node (lf 483379) (lf 12214599734) (lf 483379) (lf 483379)) (node (lf 122610245066955) (lf 1103500666699710496) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 7305703363693911605260) (lf 3309863) (lf 3309863))) (node (node (lf 120409073868947) (lf 954848889352650780) (lf 1071965575314260038) (lf 120409073868947)) (node (lf 12684992669) (lf 136352327729216) (lf 12684992669) (lf 12684992669)) (node (lf 1099005867797004484) (lf 1103500669249847366) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424597) (lf 1044926382947483668) (lf 3424597) (lf 3424597))) (node (node (lf 10805829789) (lf 12885426216) (lf 10805829789) (lf 10805829789)) (node (lf 46734143692867) (lf 9150621008329054142554) (lf 46734143692867) (lf 46734143692867)) (node (lf 1007715) (lf 6493974564656153624584) (lf 1007715) (lf 1007715)) (node (lf 85770966892555) (lf 7969786155846221561878) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 79791760605864921497911300) (lf 1035933476472012864) (lf 127555698163744) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 1053936877919010860) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544200349672429731908) (lf 134702523645972) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3547567) (lf 1044916486805815308) (lf 3547567) (lf 3547567))) (node (node (lf 47832446984211) (lf 6862963500321660567580) (lf 1044942876830105638) (lf 47832446984211)) (node (lf 1499191) (lf 12482838586) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1130500274633703462) (lf 14832853205) (lf 14832853205)) (node (lf 3473717) (lf 1044942875085275148) (lf 3473717) (lf 3473717))) (node (node (lf 10478164982626875768844) (lf 119857237147676) (lf 1044953873557159998) (lf 10478164982626875768844)) (node (lf 105015911309487) (lf 786504) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777063) (lf 5460866824533992112136) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 1044939577087213588) (lf 3318163) (lf 3318163))) (node (node (lf 15235080355) (lf 136347495612456) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 136354743648356) (lf 56629748359235) (lf 56629748359235)) (node (lf 2056419) (lf 8191093033839028895752) (lf 2056419) (lf 2056419)) (node (lf 85770967367708) (lf 7453367393773962166294) (lf 85770967367708) (lf 85770967367708)))))) (node (node (node (node (node (lf 155653) (lf 85770967449628) (lf 8191246163922941165590) (lf 155653)) (node (lf 3020202019) (lf 14630469672) (lf 3020202019) (lf 3020202019)) (node (lf 98531217785703672605851654) (lf 1130480481410842632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1728691) (lf 7231871349203642138632) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 9060401224) (lf 7453367399271520305184) (lf 1155085)) (node (lf 1351139264859242508) (lf 9150611975841031946284) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 117112149942421) (lf 1103490770289606676) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 828744804203675660) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 8043555121041219354652) (lf 7969903258232626429990) (lf 84023517546408279781031942)) (node (lf 65425170161687) (lf 116560715481146) (lf 65425170161687) (lf 65425170161687)) (node (lf 1810589) (lf 1103489671985922086) (lf 1810589) (lf 1810589)) (node (lf 3424567) (lf 8191264172823892541452) (lf 3424567) (lf 3424567))) (node (node (lf 103914386186389) (lf 10469769244) (lf 1044943978355015748) (lf 103914386186389)) (node (lf 864796144299262110) (lf 16643981384) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870068535266394310) (lf 6124949611188743929864) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 8781532965983954173972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 119852807553035) (lf 7305649328194964455450) (lf 1204359)) (node (lf 125355869642884) (lf 7822239236948668891180) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 1130507969201946632) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 882806691161735176) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 14227767307) (lf 7305703376888051138596) (lf 647215)) (node (lf 7449485359) (lf 8412580088802280210486) (lf 7449485359) (lf 7449485359)) (node (lf 103367511405016791359471638) (lf 1130514567211335702) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277077) (lf 828750301761896460) (lf 3277077) (lf 3277077))) (node (node (lf 14563942549) (lf 8633895967397272535068) (lf 7305793455477668479024) (lf 14563942549)) (node (lf 7010591510958326464662) (lf 128655343566906) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 1130522265537675312) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 6493947549655459119124) (lf 3440961) (lf 3440961))) (node (node (lf 6375612447) (lf 1053936877918584872) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 8634103163766457532500) (lf 106115557171361) (lf 106115557171361)) (node (lf 13355992209000575549514) (lf 7305577260705321746440) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3162479) (lf 7969687076654419230742) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 981879282806915083) (lf 8191246166121964421146) (lf 4630683653)) (node (lf 1035923583015338118) (lf 8412580083304722071596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832672909) (lf 1130484879725854732) (lf 14832672909) (lf 14832672909)) (node (lf 1007675) (lf 8191237149027105013768) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 126452897726560) (lf 8191246171619522560036) (lf 1812127763)) (node (lf 35737416605737) (lf 100062001283126) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 1130525562596212762) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 828753600296828940) (lf 3522845) (lf 3522845))) (node (node (lf 85231410240267290920763402) (lf 8486367050803601473564) (lf 127556101013566) (lf 85231410240267290920763402)) (node (lf 105016045559963) (lf 119859653066816) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930162520133) (lf 1130514569895690302) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457353) (lf 6125057704176870785044) (lf 3457353) (lf 3457353))) (node (node (lf 14966841503) (lf 1026922976333217832) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1053968763756265558) (lf 13356277955) (lf 13356277955)) (node (lf 16040911023) (lf 8191029983444245594120) (lf 16040911023) (lf 16040911023)) (node (lf 3539321) (lf 1044925283570057238) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 102259413696523) (lf 7969741125347505913888) (lf 319495)) (node (lf 15772115117) (lf 116559775957036) (lf 15772115117) (lf 15772115117)) (node (lf 102157552558725185994768402) (lf 1103500665357533196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3195139) (lf 5903624713299868942348) (lf 3195139) (lf 3195139))) (node (node (lf 5704425477) (lf 837755296490520604) (lf 972878685722574886) (lf 5704425477)) (node (lf 12550856883) (lf 128655075131446) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 1103478676735262756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457325) (lf 882806691430170636) (lf 3457325) (lf 3457325))) (node (node (lf 981886983952621714) (lf 116558702215196) (lf 1071975470918910040) (lf 981886983952621714)) (node (lf 35738356244511) (lf 6443155528) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808365639) (lf 1130525565817438282) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424599) (lf 7453277320681902964756) (lf 3424599) (lf 3424599))) (node (node (lf 1335331) (lf 981901273039798312) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 1053967664244621408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 679987) (lf 7453205256490795139080) (lf 679987) (lf 679987)) (node (lf 128651921014795) (lf 909828289865531414) (lf 128651921014795) (lf 128651921014795))))) (node (node (node (node (lf 548871) (lf 1053928081825431563) (lf 1044953870872805398) (lf 548871)) (node (lf 2751766533) (lf 786472) (lf 2751766533) (lf 2751766533)) (node (lf 126457193447558) (lf 1130485978969063432) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007253) (lf 8191102041038283653128) (lf 2007253) (lf 2007253))) (node (node (lf 9887652997286160605194) (lf 136348502523976) (lf 7969885240535582031904) (lf 9887652997286160605194)) (node (lf 11879686285) (lf 128654404042796) (lf 11879686285) (lf 11879686285)) (node (lf 9003002018649834406036) (lf 134705744871444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 1044917586317459468) (lf 3244301) (lf 3244301))) (node (node (lf 10805764245) (lf 8633850931400998748188) (lf 1044953871946547238) (lf 10805764245)) (node (lf 11437512780695877238806) (lf 8634058113476532584506) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105784551419033653416149022) (lf 1103500667102363686) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440955) (lf 1044953870201716748) (lf 3440955) (lf 3440955))) (node (node (lf 103914386137229) (lf 125354795368476) (lf 8781623064364780814404) (lf 103914386137229)) (node (lf 35738356162593) (lf 14227783764) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266164902) (lf 7305541231908302716936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 1044943975133790228) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 126452897726504) (lf 7969741122048971030554) (lf 1597587)) (node (lf 30239724216359) (lf 8633895976193365557292) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504387) (lf 1130512367248523272) (lf 14698504387) (lf 14698504387)) (node (lf 25233924184) (lf 999900281473581064) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433759) (lf 126450683002891) (lf 882806693040783396) (lf 1433759)) (node (lf 1450159) (lf 100061330079798) (lf 1450159) (lf 1450159)) (node (lf 66526426882133) (lf 138004279771158) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 7453205258689818394636) (lf 3277079) (lf 3277079))) (node (node (lf 12416458889) (lf 837755297430192156) (lf 8781532981377116962864) (lf 12416458889)) (node (lf 9076653869361651826838) (lf 981890277923422272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 1130534360165761072) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 7305604288900155785236) (lf 3178821) (lf 3178821))) (node (node (lf 4228112407) (lf 864791188308672552) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305052832) (lf 126458065109076) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315742821) (lf 1044916486537379848) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 6493974572352735019030) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 1116987274648551468) (lf 6125057710773940551712) (lf 11074084997)) (node (lf 26940786663461) (lf 94564443029548) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 1130491476795719692) (lf 7449731147) (lf 7449731147)) (node (lf 1007725) (lf 1044943974328483848) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 786443) (lf 1044953871812329508) (lf 12013707411)) (node (lf 11215908654132681310224) (lf 981884780768084022) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909840411) (lf 1130500274231050272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 7969741114352389636108) (lf 3277089) (lf 3277089))) (node (node (lf 120407194837147) (lf 954848888547246108) (lf 999906881764573252) (lf 120407194837147)) (node (lf 12550824091) (lf 1116998268757999680) (lf 12550824091) (lf 12550824091)) (node (lf 1603340847750594628) (lf 1130534361105285182) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3244363) (lf 1044925283435839508) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293663) (lf 954868679756480552) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 1026940568519573594) (lf 13624729795) (lf 13624729795)) (node (lf 1958065) (lf 6051225685288554807304) (lf 1958065) (lf 1958065)) (node (lf 3391869) (lf 7305658333195195957270) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1368199) (lf 981886979388424203) (lf 7305703374689027883040) (lf 1368199)) (node (lf 102266259734690) (lf 1116987273641639980) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698569923) (lf 1130485979774369812) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 828743704692031500) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670547) (lf 981870486713860124) (lf 7305766428382346068006) (lf 117108525670547)) (node (lf 12550824083) (lf 864793389479493690) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 138001058660388) (lf 1810525) (lf 1810525)) (node (lf 3211569) (lf 127555697999884) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 1035913683047989276) (lf 7305793463174249873470) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 704584) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 1130525566756962392) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 882806691967041556) (lf 3359067) (lf 3359067))) (node (node (lf 10699552943005363372067) (lf 1053958868151468072) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 15369674949) (lf 15435874400) (lf 15369674949) (lf 15369674949)) (node (lf 2007267) (lf 8781370829800298774536) (lf 2007267) (lf 2007267)) (node (lf 774704900767711243) (lf 1071957876451164182) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 286739) (lf 94560953106443) (lf 6125039693076896153626) (lf 286739)) (node (lf 6778298373) (lf 15301640232) (lf 6778298373) (lf 6778298373)) (node (lf 40136939708425) (lf 1130493675550572552) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 7010555456314998652936) (lf 8121147447) (lf 8121147447))) (node (node (lf 11611119757) (lf 116554004594699) (lf 1044957170078826528) (lf 11611119757)) (node (lf 103915728511141) (lf 837769592020877366) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232775721031) (lf 1130494776001740822) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7010456379322219577356) (lf 3211535) (lf 3211535))) (node (node (lf 10805764233) (lf 7084369465202851627036) (lf 882806693846089776) (lf 10805764233)) (node (lf 105015777091735) (lf 1053944574500405306) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967062686) (lf 1130534359494672422) (lf 14967062686) (lf 14967062686)) (node (lf 3162431) (lf 828744804740546580) (lf 3162431) (lf 3162431))) (node (node (lf 8117414157133615939732) (lf 136349911810076) (lf 8191327255104513048646) (lf 8117414157133615939732)) (node (lf 175926222913568) (lf 9150566961834990714964) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712016103) (lf 8781280757807751200776) (lf 16712016103) (lf 16712016103)) (node (lf 3359079) (lf 8781559987581718446100) (lf 3359079) (lf 3359079)))) (node (node (node (lf 872488965) (lf 327691) (lf 7969786158045244817434) (lf 872488965)) (node (lf 56628540137507) (lf 8412553061706957799468) (lf 56628540137507) (lf 56628540137507)) (node (lf 128657491845314) (lf 972852294557827080) (lf 128657491845314) (lf 128657491845314)) (node (lf 136904835801273) (lf 7305766411889671651336) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288473613) (lf 119853210615819) (lf 999900283352629284) (lf 3288473613)) (node (lf 1433767) (lf 12214403126) (lf 1433767) (lf 1433767)) (node (lf 53332287332425) (lf 1130494776270176282) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195163) (lf 6493992581253686394892) (lf 3195163) (lf 3195163))) (node (node (lf 828750302433935496) (lf 8633913981795782049820) (lf 7969903263730184568880) (lf 828750302433935496)) (node (lf 16711622839) (lf 954868680561950784) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 138002266783818) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 6493974571253223391252) (lf 3162439) (lf 3162439))) (node (node (lf 10805829783) (lf 1026920777309929512) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 14630469718) (lf 4765294659) (lf 4765294659)) (node (lf 61030076833871) (lf 6051207670890045292552) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539315) (lf 7969714098252183502870) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221601413) (lf 954863185621057590) (lf 7305649331493499338784) (lf 13221601413)) (node (lf 1333091880732508196) (lf 11543314476) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728595) (lf 1130500272888872972) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 8781559980984648679432) (lf 2056413) (lf 2056413))) (node (node (lf 14161207443) (lf 1117019160485757030) (lf 7231916401692590342182) (lf 14161207443)) (node (lf 105564995961004) (lf 1026920777310273590) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584816600607743361050) (lf 1103489671583268896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211559) (lf 828759097855049740) (lf 3211559) (lf 3211559))) (node (node (lf 102815008776339) (lf 10469572636) (lf 972886383511928902) (lf 102815008776339)) (node (lf 12685107357) (lf 125357211287616) (lf 12685107357) (lf 12685107357)) (node (lf 1603340847750348836) (lf 134705745264708) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3277139) (lf 7305658332095684329492) (lf 3277139) (lf 3277139))) (node (node (lf 10625612834976808796176) (lf 1035933474257109032) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 14630518874) (lf 15235375299) (lf 15235375299)) (node (lf 974947) (lf 7969687068957837836296) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 828759098526138390) (lf 3506557) (lf 3506557)))) (node (node (node (lf 40134926016521) (lf 12482723851) (lf 891813892027105312) (lf 40134926016521)) (node (lf 128655344124066) (lf 119858310889516) (lf 128655344124066) (lf 128655344124066)) (node (lf 51132995625029) (lf 1103473178103300116) (lf 51132995625029) (lf 51132995625029)) (node (lf 3326211) (lf 7453151215494289850380) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670533) (lf 1116978477548240924) (lf 7305793449980110340134) (lf 117108525670533)) (node (lf 20669939732) (lf 954865381221662778) (lf 20669939732) (lf 20669939732)) (node (lf 6510321749) (lf 127554355683364) (lf 6510321749) (lf 6510321749)) (node (lf 3375413) (lf 1044939576550342668) (lf 3375413) (lf 3375413))) (node (node (lf 10478164982626875818004) (lf 981870487116922908) (lf 8191246185913173721150) (lf 10478164982626875818004)) (node (lf 106115691405471) (lf 126450683084872) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108608643271) (lf 138004280361054) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539291) (lf 127555698065428) (lf 3539291) (lf 3539291))) (node (node (lf 15235063971) (lf 6443155496) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 126459138850916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023651) (lf 7305649318299359805448) (lf 2023651) (lf 2023651)) (node (lf 85770967253020) (lf 8191210135125922136086) (lf 85770967253020) (lf 85770967253020))))) (node (node (node (node (lf 1106053) (lf 116557292929064) (lf 7305631313796454940698) (lf 1106053)) (node (lf 94569074278532) (lf 15704342568) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477220814650114056) (lf 1130500272620437512) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16712130791) (lf 7969786148149640167432) (lf 16712130791) (lf 16712130791))) (node (node (lf 253963) (lf 1035944471588290644) (lf 7969741127546529169444) (lf 253963)) (node (lf 846773498580074636) (lf 9150422830154240180278) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641372183) (lf 1130507970141470742) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 8191048000041778364428) (lf 3326223) (lf 3326223))) (node (node (lf 14563860617) (lf 8043600157037493141532) (lf 1071957878195994672) (lf 14563860617)) (node (lf 135802102669463) (lf 8634103149472806371386) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348696) (lf 1103490772168654896) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326271) (lf 8191029990041315360788) (lf 3326271) (lf 3326271))) (node (node (lf 1302559) (lf 954857684640038952) (lf 1044953874362466378) (lf 1302559)) (node (lf 106115691389105) (lf 1053958868151566420) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030211084363) (lf 6051198663690790535176) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391851) (lf 1071984264596013076) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409392645) (lf 864785695515344940) (lf 999900282681540634) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 864785691287486508) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624713357) (lf 138004279656456) (lf 13624713357) (lf 13624713357)) (node (lf 1121530463204868280) (lf 1044939576281907208) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1204243) (lf 14630469639) (lf 7969849213937586257956) (lf 1204243)) (node (lf 16040452263) (lf 8486457137089800208438) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210438565960) (lf 1130511268944838682) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3375389) (lf 7453223273088327909388) (lf 3375389) (lf 3375389))) (node (node (lf 972878685320429704) (lf 7822284264148849655836) (lf 882809992917844030) (lf 972878685320429704)) (node (lf 1414197357364863026) (lf 116561118134336) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15772442819) (lf 16443572408) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 7305631310497920057364) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 12214255656) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 786518) (lf 5570617411) (lf 5570617411)) (node (lf 1648378493358686254) (lf 7231799291609604079624) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3424633) (lf 828752501456273430) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7231862348606289805445) (lf 100062001020939) (lf 6494001599448057430048) (lf 7231862348606289805445)) (node (lf 12550791341) (lf 8412670155297269645356) (lf 12550791341) (lf 12550791341)) (node (lf 5704933395) (lf 1130507969470382092) (lf 5704933395) (lf 5704933395)) (node (lf 1810621) (lf 1044957168468213768) (lf 1810621) (lf 1810621))) (node (node (lf 1220629) (lf 15704342539) (lf 855785095410728998) (lf 1220629)) (node (lf 417827) (lf 8634103147273783115830) (lf 417827) (lf 417827)) (node (lf 122610245066907) (lf 1130525562998865952) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408169) (lf 7969786150348663422988) (lf 3408169) (lf 3408169))) (node (node (lf 837756402579759250) (lf 8412670146501176623132) (lf 972888582535184458) (lf 837756402579759250)) (node (lf 864795044787617948) (lf 116554004594760) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1099005867797004452) (lf 1130525565549002822) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3473749) (lf 8781397857995132813332) (lf 3473749) (lf 3473749))) (node (node (lf 106113677910173) (lf 6443040808) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042021443) (lf 126458467762266) (lf 55531042021443) (lf 55531042021443)) (node (lf 1007699) (lf 828750301493461000) (lf 1007699) (lf 1007699)) (node (lf 9060024331) (lf 8191147084731138834454) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 9195012228) (lf 1116998269764829248) (lf 1071957877122252832) (lf 9195012228)) (node (lf 59926672416781) (lf 1116987273641721900) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544200349672429731860) (lf 138001058529300) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3383707) (lf 8781316788803793485836) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856606773254) (lf 7084324429206577840156) (lf 8781532975879558823974) (lf 10256632915856606773254)) (node (lf 34638307680295) (lf 8412670162993851039802) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810651) (lf 134702523793446) (lf 1810651) (lf 1810651)) (node (lf 3506485) (lf 7453376395475658784780) (lf 3506485) (lf 3506485))) (node (node (lf 88521223397525) (lf 1026906483659112476) (lf 8781623061066245931070) (lf 88521223397525)) (node (lf 105015911309471) (lf 1117018059967332424) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805324288199) (lf 5534653800828964536328) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342687) (lf 7305793440084505690132) (lf 3342687) (lf 3342687))) (node (node (lf 1466531) (lf 704552) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 128658296356966) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056403) (lf 1044925282630533128) (lf 2056403) (lf 2056403)) (node (lf 85767678558219) (lf 7969876227838769135638) (lf 85767678558219) (lf 85767678558219)))))) (node (node (node (node (node (lf 286725) (lf 1026906486007955484) (lf 1044943975268007958) (lf 286725)) (node (lf 6778298403) (lf 125351037239336) (lf 6778298403) (lf 6778298403)) (node (lf 98531217821735768226848774) (lf 1103463281693196296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224480056518695862450) (lf 7305658325498614562824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 80999653353768227677749252) (lf 9060483144) (lf 1044942876427452448) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 125355869110316) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307415701) (lf 1103500665894404116) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 7231799293808627335180) (lf 3293449) (lf 3293449))) (node (node (lf 12282159251) (lf 774704904257503260) (lf 1044946175365038118) (lf 12282159251)) (node (lf 65424633159703) (lf 1026922976333447226) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 1103490771497566246) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 1044946173620207628) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186381) (lf 8486529180390187106332) (lf 1044946177378304068) (lf 103914386186381)) (node (lf 864796144030826654) (lf 116554675699796) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870068535266394278) (lf 6493884492663606050824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539297) (lf 7453376399873705295892) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335431) (lf 9060483112) (lf 7453223280784909303834) (lf 1335431)) (node (lf 1368103) (lf 819749695953223724) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1103489669972656136) (lf 58829979639883) (lf 58829979639883)) (node (lf 206716307161176) (lf 891813890416492552) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 119855827861590) (lf 7969786163542802956324) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150449851752004452406) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 1103500666028621846) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 7010483400919983849484) (lf 3162391) (lf 3162391))) (node (node (lf 12416360585) (lf 9150404801462079504412) (lf 7453367408067613327408) (lf 12416360585)) (node (lf 9076653869361651925158) (lf 136351925076026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 1130525564072607792) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 828747003763834900) (lf 3506497) (lf 3506497))) (node (node (lf 2080595991) (lf 1116987273641295912) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 9150611997831264501844) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040943819) (lf 7453151213295266594824) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 8191048005539336503318) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 94564442800139) (lf 1044943975536443418) (lf 4630814725)) (node (lf 1035927981061849222) (lf 8486367059599694495788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120959836651660) (lf 1103464381473275916) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056427) (lf 1044942874816839688) (lf 2056427) (lf 2056427))) (node (node (lf 5570224147) (lf 128651921014880) (lf 1044943976207532068) (lf 5570224147)) (node (lf 91880723694654925561987088) (lf 1026920777310191670) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398278219) (lf 1130534358689366042) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178785) (lf 7231871351402665394188) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 8633941003393546321948) (lf 891820490707484740) (lf 85232590831888008332066826)) (node (lf 12685107379) (lf 1026926274868412480) (lf 12685107379) (lf 12685107379)) (node (lf 59930162520101) (lf 1130525565012131902) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490121) (lf 828752501322055700) (lf 3490121) (lf 3490121))) (node (node (lf 8191210140627843104918) (lf 1053944574500093992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 15435874390) (lf 13624713411) (lf 13624713411)) (node (lf 131407344877742) (lf 1044917586049024008) (lf 131407344877742) (lf 131407344877742)) (node (lf 3187075) (lf 6494001593950499291158) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 954865381221548043) (lf 1044926383752790048) (lf 581639)) (node (lf 12550791331) (lf 94564443144236) (lf 12550791331) (lf 12550791331)) (node (lf 14698586323) (lf 1130525561656688652) (lf 14698586323) (lf 14698586323)) (node (lf 3219847) (lf 6051198665889813790732) (lf 3219847) (lf 3219847))) (node (node (lf 10182981046450943836164) (lf 864776894657396764) (lf 999900283486847014) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029609626) (lf 1130500274499485732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506477) (lf 891813890684928012) (lf 3506477) (lf 3506477))) (node (node (lf 1286173) (lf 981870486714236956) (lf 127558248497246) (lf 1286173)) (node (lf 35738356211759) (lf 125351037157448) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808365607) (lf 134705745313866) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490135) (lf 7969786154746709934100) (lf 3490135) (lf 3490135))) (node (node (lf 2617548835) (lf 116554675683368) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 1117018059967332448) (lf 14295802051) (lf 14295802051)) (node (lf 13651140118577370775602) (lf 7969714090555602108424) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 136348502523915) (lf 972878684648833046) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 155659) (lf 1116978478555529244) (lf 8781623039076013375510) (lf 155659)) (node (lf 6778331173) (lf 1035953265466703912) (lf 6778331173) (lf 6778331173)) (node (lf 15436669062) (lf 1130488177992351752) (lf 15436669062) (lf 15436669062)) (node (lf 2023543) (lf 1044926382142177288) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997285959254020) (lf 1105992) (lf 8191246169420499304480) (lf 9887652997285959254020)) (node (lf 12684992677) (lf 136350985551916) (lf 12684992677) (lf 12684992677)) (node (lf 9002984002601856041108) (lf 1130488178931875862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260685) (lf 8781325796003048243212) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 9150359765465805717532) (lf 8781623047872106397734) (lf 10134659209)) (node (lf 101717107957927) (lf 119859250413626) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913148743045081579550) (lf 972868787232243750) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473723) (lf 1044957168736649228) (lf 3473723) (lf 3473723))) (node (node (lf 121506572181645) (lf 8634112140179386712092) (lf 1071984267817238596) (lf 121506572181645)) (node (lf 1441187619047604256) (lf 981901273442500692) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870067985174806694) (lf 7453115184498247565320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 8781541973183208931348) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 126450682626059) (lf 8191102050933888303130) (lf 1597603)) (node (lf 56628003282983) (lf 9150404810258172526636) (lf 56628003282983) (lf 56628003282983)) (node (lf 15772246211) (lf 1103492968507588616) (lf 15772246211) (lf 15772246211)) (node (lf 136905775456473) (lf 127555697967112) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11678236806) (lf 136348502523990) (lf 891813892295540772) (lf 11678236806)) (node (lf 11879702695) (lf 100062001168438) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 1130534358420930582) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293463) (lf 7969714092754625363980) (lf 3293463) (lf 3293463))) (node (node (lf 14563942537) (lf 7822257242551085383708) (lf 7969885249331675054128) (lf 14563942537)) (node (lf 9076653868811560468630) (lf 105559559307328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 138001461477438) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 7453178241490100633620) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 954863182198259752) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 9150639019429028773972) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315742765) (lf 8781316786604770230280) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 828750302432985110) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 11543085067) (lf 6493992592248802672672) (lf 13221568645)) (node (lf 22542605918217) (lf 1035922479140896812) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 1130493675819008012) (lf 6375989319) (lf 6375989319)) (node (lf 1007709) (lf 8781541966586139164680) (lf 1007709) (lf 1007709))) (node (node (lf 14161191059) (lf 1035953267681312868) (lf 8781623046772594769956) (lf 14161191059)) (node (lf 11879702701) (lf 8412697182392592056374) (lf 11879702701) (lf 11879702701)) (node (lf 50033349713947) (lf 134702523744288) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359011) (lf 8191102043237306908684) (lf 3359011) (lf 3359011))) (node (node (lf 102814874558611) (lf 85768350007324) (lf 127556503666756) (lf 102814874558611)) (node (lf 9224227824150620029082) (lf 12885688384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1603340847750594596) (lf 1103490773510832196) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3260747) (lf 6494001592850987663380) (lf 3260747) (lf 3260747))) (node (node (lf 53328528777233) (lf 105558888153128) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 1035947767908532314) (lf 14161600707) (lf 14161600707)) (node (lf 1908913) (lf 828747002958528520) (lf 1908913) (lf 1908913)) (node (lf 3416479) (lf 7969741119849947774998) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 102263641866298) (lf 7969786161343779700768) (lf 1630343)) (node (lf 128654538801314) (lf 11543429164) (lf 128654538801314) (lf 128654538801314)) (node (lf 14698569875) (lf 1130488178797658132) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 7010429357724455305228) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 85768349745180) (lf 7969849215037097885734) (lf 10537312389)) (node (lf 837769598262853778) (lf 8412580091001303466042) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321755) (lf 1130514568150859812) (lf 6510321755) (lf 6510321755)) (node (lf 3244337) (lf 1071957875780075532) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 1053928081825906716) (lf 7969876249829001691198) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 119853210615880) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13208400242012121219142) (lf 134705745428568) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391835) (lf 891813891221798932) (lf 3391835) (lf 3391835))) (node (node (lf 11208532131) (lf 1117009263874179112) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 1117021358502264928) (lf 14295801989) (lf 14295801989)) (node (lf 2007251) (lf 6493992579054663139336) (lf 2007251) (lf 2007251)) (node (lf 819740903148535836) (lf 7231979443291280621590) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 548883) (lf 100064618266664) (lf 828750302701420570) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1053968763756265512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 1103473177297993736) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798679) (lf 7231916385199915925512) (lf 7986798679) (lf 7986798679))) (node (node (lf 94568470126724) (lf 116557293027412) (lf 1071984265401319456) (lf 94568470126724)) (node (lf 97318390243469) (lf 8043618185729653817398) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 1130500273559961622) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 7231817308207136849932) (lf 3244303) (lf 3244303))) (node (node (lf 12416458903) (lf 819740898920677404) (lf 891813893100847152) (lf 12416458903)) (node (lf 135802505339063) (lf 1116994970223116346) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826974) (lf 1130507971886301232) (lf 1826974) (lf 1826974)) (node (lf 3244351) (lf 7231799298206673846292) (lf 3244351) (lf 3244351))) (node (node (lf 8117414157133615939724) (lf 819749693805658152) (lf 1044953874094030918) (lf 8117414157133615939724)) (node (lf 106115691421881) (lf 119860995244116) (lf 106115691421881) (lf 106115691421881)) (node (lf 16712016101) (lf 5534689829625983565832) (lf 16712016101) (lf 16712016101)) (node (lf 3408231) (lf 8191327227616722354196) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409359877) (lf 819749693805658123) (lf 882806692369694746) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 8633913990591875072044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663173) (lf 1130522262853320712) (lf 1663173) (lf 1663173)) (node (lf 1121531563521933528) (lf 7453340364479616499720) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214731785) (lf 1026940568519524363) (lf 127555698196516) (lf 2214731785)) (node (lf 1564847) (lf 954863182332723254) (lf 1564847) (lf 1564847)) (node (lf 66526963769429) (lf 1130500273828397082) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 828752500785184780) (lf 3244315) (lf 3244315))) (node (node (lf 972865490509791368) (lf 9150422815860589019164) (lf 8191327243009885143088) (lf 972865490509791368)) (node (lf 16711688377) (lf 8412670166292385923136) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 134704671424600) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 828750302298767380) (lf 3211591) (lf 3211591))) (node (node (lf 12819112095) (lf 1035927976698888232) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 125351037239382) (lf 5033730115) (lf 5033730115)) (node (lf 61030076833839) (lf 6124994647185017716744) (lf 61030076833839) (lf 61030076833839)) (node (lf 3252619) (lf 1044923084546768918) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 954863182198259723) (lf 7969732118148251156512) (lf 11074183301)) (node (lf 1333088032240467976) (lf 954857684774584364) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5839167571) (lf 134702523580428) (lf 5839167571) (lf 5839167571)) (node (lf 2056381) (lf 8191327221019652587528) (lf 2056381) (lf 2056381))) (node (node (lf 12013756563) (lf 15436144742) (lf 7305703377987562766374) (lf 12013756563)) (node (lf 1466419) (lf 1035927976699232310) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 1130512368859136032) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227943) (lf 7010555458514021908492) (lf 3227943) (lf 3227943))) (node (node (lf 120407194820755) (lf 954848888681562140) (lf 999907981276201030) (lf 120407194820755)) (node (lf 12953559213) (lf 126456722931776) (lf 12953559213) (lf 12953559213)) (node (lf 128108474425541) (lf 1130534361507938372) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375445) (lf 7453232284685629177876) (lf 3375445) (lf 3375445))) (node (node (lf 10625756950164884652048) (lf 1053947873035026472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 8634103167064992415834) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974931) (lf 6051252706886319079432) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 7231916392896497319958) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740061023700435124228) (lf 954868679756480523) (lf 909828290536620064) (lf 9740061023700435124228)) (node (lf 1417261) (lf 1026915279752134700) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 1130494775867523092) (lf 46734814781461) (lf 46734814781461)) (node (lf 3416479) (lf 7969660049559096819724) (lf 3416479) (lf 3416479))) (node (node (lf 954848892909928580) (lf 10469310492) (lf 7453367402570055188518) (lf 954848892909928580)) (node (lf 169328146415636) (lf 102260353335354) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510321693) (lf 138004279885860) (lf 6510321693) (lf 6510321693)) (node (lf 3391797) (lf 7305793435686459179020) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875817996) (lf 8412697168098940895260) (lf 1044943977952362558) (lf 10478164982626875817996)) (node (lf 106115691372719) (lf 128649974775880) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108608643239) (lf 1130534363252768862) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211615) (lf 1071957876316946452) (lf 3211615) (lf 3211615))) (node (node (lf 1368227) (lf 125351037157416) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 9150639028225121796196) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 7453223270889304653832) (lf 2023635) (lf 2023635)) (node (lf 954848891969896476) (lf 1044939577221431318) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1204357) (lf 116553870016523) (lf 7969714100451206758426) (lf 1204357)) (node (lf 125355869642914) (lf 16643981352) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101460469257547055112) (lf 134702523547656) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16712130743) (lf 1044931879700398088) (lf 16712130743) (lf 16712130743))) (node (node (lf 385035) (lf 1053958868151468043) (lf 1044926384021225508) (lf 385035)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 1103489670912180246) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178773) (lf 6051252709085342334988) (lf 3178773) (lf 3178773))) (node (node (lf 14564139159) (lf 819740900531290140) (lf 7305766433879904206896) (lf 14564139159)) (node (lf 105015642841255) (lf 9150611983537613340730) (lf 105015642841255) (lf 105015642841255)) (node (lf 12986944728738600517664) (lf 1130512369932877872) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 1044917586854330388) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 94563771711528) (lf 1044957173836922968) (lf 2214846491)) (node (lf 106115691389089) (lf 1117009263874277460) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076801099) (lf 6124985639985762959368) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 7010456384819777716246) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483134469) (lf 954857688062918700) (lf 127555698114586) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 7822284272944942678060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1810629) (lf 1103512759717183496) (lf 1810629) (lf 1810629)) (node (lf 2056315) (lf 8781505937789120135176) (lf 2056315) (lf 2056315))) (node (node (lf 1543675923) (lf 14630838362) (lf 7969876235535350530084) (lf 1543675923)) (node (lf 16040583343) (lf 8634031089679745056822) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449987498056) (lf 1130512368456482842) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3391773) (lf 1044925282898968588) (lf 3391773) (lf 3391773))) (node (node (lf 972878685320413320) (lf 864776896133988380) (lf 891817192172601406) (lf 972878685320413320)) (node (lf 11585104751532957909018) (lf 105559559422016) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772442787) (lf 138004682702958) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 7453205263087864905748) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 954865381221548072) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 1035953265466703958) (lf 6644359235) (lf 6644359235)) (node (lf 13503516619794991923246) (lf 7305586267904576503816) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3449251) (lf 7231862349700968775702) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 1035927978913873974) (lf 828753601639006240) (lf 1105927)) (node (lf 15772016813) (lf 8486457131592242069548) (lf 15772016813) (lf 15772016813)) (node (lf 6107619411) (lf 1103490769752735756) (lf 6107619411) (lf 6107619411)) (node (lf 137455329837244) (lf 1071984263790706696) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1946329107) (lf 16643981323) (lf 882806693175001126) (lf 1946329107)) (node (lf 417811) (lf 125356540198966) (lf 417811) (lf 417811)) (node (lf 122610245001371) (lf 134705744969760) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 8191147079233580695564) (lf 3457321) (lf 3457321))) (node (node (lf 981871590655615122) (lf 8486457122796149047324) (lf 127556906319946) (lf 981871590655615122)) (node (lf 1564735) (lf 116554675683400) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 134705745281094) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490133) (lf 828759098391920660) (lf 3490133) (lf 3490133))) (node (node (lf 12953329823) (lf 136347495497768) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 128657491050586) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007667) (lf 7010483398720960593928) (lf 1007667) (lf 1007667)) (node (lf 9060401163) (lf 1044931880639922198) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 106507) (lf 12885426187) (lf 7305766425083811184672) (lf 106507)) (node (lf 59926403915789) (lf 11543511084) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200348022960848916) (lf 1103486372243030036) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3178761) (lf 5903633720499123699724) (lf 3178761) (lf 3178761))) (node (node (lf 10256777031044682629126) (lf 774704902646890524) (lf 7969885243834116915238) (lf 10256777031044682629126)) (node (lf 34638307680279) (lf 8486457139288823463994) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853149) (lf 101166210834470) (lf 14832853149) (lf 14832853149)) (node (lf 3522869) (lf 7969885229540465754124) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397517) (lf 1035913683048071196) (lf 1044957172092092478) (lf 88521223397517)) (node (lf 7084410014100092207262) (lf 15301640264) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805324288167) (lf 5682227753418909384712) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408225) (lf 7453367392674450538516) (lf 3408225) (lf 3408225))) (node (node (lf 1859747) (lf 119853210615848) (lf 1859747) (lf 1859747)) (node (lf 56630151028807) (lf 136354877866086) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056371) (lf 6494001586253917896712) (lf 2056371) (lf 2056371)) (node (lf 981870489734168604) (lf 1044942875756363798) (lf 981870489734168604) (lf 981870489734168604)))))) (node (node (node (node (node (lf 548869) (lf 1026906483658555403) (lf 7969903249436533407766) (lf 548869)) (node (lf 3020234789) (lf 126450683084840) (lf 3020234789) (lf 3020234789)) (node (lf 98531217821735768159698950) (lf 1130484879457419272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040053) (lf 7453232278088559411208) (lf 2040053) (lf 2040053))) (node (node (lf 9887580933094851559428) (lf 125353386082376) (lf 8781532972581023940640) (lf 9887580933094851559428)) (node (lf 11879686309) (lf 126455380754476) (lf 11879686309) (lf 11879686309)) (node (lf 121510330671253) (lf 1103503964429336596) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 7305586270103599759372) (lf 3178765) (lf 3178765))) (node (node (lf 12282224791) (lf 8412490002516081475612) (lf 8781559997477323096102) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 1116994970223034426) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 1130512369261789222) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 8781559983183671934988) (lf 3359035) (lf 3359035))) (node (node (lf 103914654638229) (lf 8634103132980131954716) (lf 8191327254005001420868) (lf 103914654638229)) (node (lf 860289795624386718) (lf 1026937269984608340) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8781695141208057757862) (lf 828739306377019400) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 7969885233938512265236) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597575) (lf 125353386082344) (lf 828753601236353050) (lf 1597575)) (node (lf 25841275035683) (lf 819749696624312364) (lf 25841275035683) (lf 25841275035683)) (node (lf 12175256455500754599946) (lf 1130511267736879112) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 25233924214) (lf 909828288926007304) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302663) (lf 9060483158) (lf 1044931881579446308) (lf 1302663)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 1130525562327777302) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 7231844329804901122060) (lf 3211543) (lf 3211543))) (node (node (lf 14563844233) (lf 100066027552796) (lf 7969876242132420296752) (lf 14563844233)) (node (lf 9076653869361651925142) (lf 954868679756546112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 134705745100848) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 7010456383720266088468) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 11543085096) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305118384) (lf 125358553464916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772442827) (lf 7969660047360073564168) (lf 15772442827) (lf 15772442827)) (node (lf 3309935) (lf 6051252714582900473878) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 1026915279751708683) (lf 8191327230915257237530) (lf 9463472261)) (node (lf 1035927981531652230) (lf 8633941012189639344172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 1130485979237498892) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 7969885227341442498568) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 136348502524000) (lf 1044946175230820388) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 1116992771199778870) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133398212635) (lf 1130493677161185312) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211553) (lf 7305658327697637818380) (lf 3211553) (lf 3211553))) (node (node (lf 87421711769747) (lf 9150449837458353291292) (lf 909834889216999492) (lf 87421711769747)) (node (lf 12685107355) (lf 1035933474257371200) (lf 12685107355) (lf 12685107355)) (node (lf 55531981545509) (lf 134705745215550) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162443) (lf 7231862348601457147924) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 1116994970222805032) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 15704342614) (lf 14161584323) (lf 14161584323)) (node (lf 1958121) (lf 8781325793804024987656) (lf 1958121) (lf 1958121)) (node (lf 3219847) (lf 828753600967917590) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 102263641784378) (lf 828759099197227040) (lf 1122439)) (node (lf 15772115119) (lf 1026915279752052780) (lf 15772115119) (lf 15772115119)) (node (lf 14295916739) (lf 134705744805900) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 6124985642184786214924) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 954848888546983964) (lf 127555698212902) (lf 10537312403)) (node (lf 12282388627) (lf 864793387868880954) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 134702523777060) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522861) (lf 909828289194442764) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236565) (lf 85768350122012) (lf 1071978769453793374) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 128649974693960) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65428391780423) (lf 1130534361910591562) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178841) (lf 1044931880505704468) (lf 3178841) (lf 3178841))) (node (node (lf 3422855203) (lf 1026937269984591912) (lf 3422855203) (lf 3422855203)) (node (lf 15369543875) (lf 15301640288) (lf 15369543875) (lf 15369543875)) (node (lf 2023669) (lf 8191075019440519381000) (lf 2023669) (lf 2023669)) (node (lf 85770966990876) (lf 999900282413105174) (lf 85770966990876) (lf 85770966990876))))) (node (node (node (node (lf 286731) (lf 10469212167) (lf 1044957169407737878) (lf 286731)) (node (lf 3020201989) (lf 1053967664244621352) (lf 3020201989) (lf 3020201989)) (node (lf 126457193447558) (lf 1103469878763061256) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147495) (lf 8781397851398063046664) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246853) (lf 589835) (lf 1044943975939096608) (lf 10537246853)) (node (lf 11611185293) (lf 837769591081353270) (lf 11611185293) (lf 11611185293)) (node (lf 9003002017000365523092) (lf 1130491477466808342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 6051225687487578062860) (lf 3293453) (lf 3293453))) (node (node (lf 12416376981) (lf 94568469331996) (lf 1044957170481479718) (lf 12416376981)) (node (lf 101717107957911) (lf 1026922976333529146) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827034) (lf 1130525563401519142) (lf 1827034) (lf 1827034)) (node (lf 3506491) (lf 8781650055176219508748) (lf 3506491) (lf 3506491))) (node (node (lf 6936696433977169445004) (lf 126454307012636) (lf 7969903275824812474438) (lf 6936696433977169445004)) (node (lf 175926223028272) (lf 8412697198885266473044) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257893) (lf 8190984947447971807240) (lf 15638257893) (lf 15638257893)) (node (lf 3506533) (lf 7969903248337021779988) (lf 3506533) (lf 3506533)))) (node (node (node (lf 873787397950718084) (lf 136348502523944) (lf 7231916395095520575514) (lf 873787397950718084)) (node (lf 56628540153895) (lf 100067101294636) (lf 56628540153895) (lf 56628540153895)) (node (lf 15772377291) (lf 1130514566271811592) (lf 15772377291) (lf 15772377291)) (node (lf 136905775456441) (lf 1071957875511640072) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140957193) (lf 1106006) (lf 909828290805055524) (lf 1140957193)) (node (lf 12819243183) (lf 1035927976699035702) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 1130491477735243802) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326231) (lf 1044923083875680268) (lf 3326231) (lf 3326231))) (node (node (lf 14564139169) (lf 837755298369716252) (lf 8191246178216592326704) (lf 14564139169)) (node (lf 12953526455) (lf 12885491776) (lf 12953526455) (lf 12953526455)) (node (lf 15772459235) (lf 134703463465030) (lf 15772459235) (lf 15772459235)) (node (lf 3293509) (lf 7969687075554907602964) (lf 3293509) (lf 3293509))) (node (node (lf 6375858207) (lf 100061329932328) (lf 6375858207) (lf 6375858207)) (node (lf 869298094524989600) (lf 128657088397396) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315693613) (lf 5682272789415183171592) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 7231844335302459260950) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 864791188308672523) (lf 828752502127362080) (lf 10000375941)) (node (lf 26940786663433) (lf 1053936877918814252) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 1103473177566429196) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 7969903241739952013320) (lf 893021) (lf 893021))) (node (node (lf 10403111059) (lf 15301927012) (lf 1044957170347261988) (lf 10403111059)) (node (lf 12953460911) (lf 9150566945342316298294) (lf 12953460911) (lf 12953460911)) (node (lf 104576584825608357357961290) (lf 138001058627616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178789) (lf 1044926382410612748) (lf 3178789) (lf 3178789))) (node (node (lf 120407060603027) (lf 1053928081825792028) (lf 1071964475802632260) (lf 120407060603027)) (node (lf 12953559227) (lf 8486529200181396406336) (lf 12953559227) (lf 12953559227)) (node (lf 1603336999258325028) (lf 1103500669115629636) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293515) (lf 828753600833699860) (lf 3293515) (lf 3293515))) (node (node (lf 53330676293661) (lf 981890277923356712) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 1053962166686449754) (lf 15235342531) (lf 15235342531)) (node (lf 15973810352) (lf 7305604282303086018568) (lf 15973810352) (lf 15973810352)) (node (lf 3441021) (lf 8191102048734865047574) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 1026922976333217803) (lf 1044931881311010848) (lf 1122313)) (node (lf 128655344124076) (lf 981879283209945132) (lf 128655344124076) (lf 128655344124076)) (node (lf 981901281160872082) (lf 1130491477332590612) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293443) (lf 7231790286609372577804) (lf 3293443) (lf 3293443))) (node (node (lf 14295474325) (lf 1026906483658653724) (lf 1044939578295173158) (lf 14295474325)) (node (lf 3422855189) (lf 8633941019886220738618) (lf 3422855189) (lf 3422855189)) (node (lf 6241869909) (lf 1103500666968145956) (lf 6241869909) (lf 6241869909)) (node (lf 3260721) (lf 7305766414088694906892) (lf 3260721) (lf 3260721))) (node (node (lf 51129505521685) (lf 1116978477548617756) (lf 1044942878440718398) (lf 51129505521685)) (node (lf 106115691405495) (lf 14630469704) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400242012121219110) (lf 127557845344344) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440987) (lf 909828289731313684) (lf 3440987) (lf 3440987))) (node (node (lf 1351843) (lf 14227767336) (lf 1351843) (lf 1351843)) (node (lf 15369543813) (lf 15704342624) (lf 15369543813) (lf 15369543813)) (node (lf 2007219) (lf 828752500516749320) (lf 2007219) (lf 2007219)) (node (lf 819740897712504843) (lf 7305766419586253045782) (lf 819740897712504843) (lf 819740897712504843))))) (node (node (node (node (lf 548899) (lf 102258474024971) (lf 7010483408616565243930) (lf 548899)) (node (lf 125905692565667) (lf 15435874344) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1130494775062216712) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798647) (lf 7305703361494888349704) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 116554675683339) (lf 828753601907441700) (lf 253969)) (node (lf 103915728511117) (lf 837769592691966006) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106488855) (lf 134702523662358) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 7305604284502109274124) (lf 3260687) (lf 3260687))) (node (node (lf 14563942551) (lf 7822239228152575868956) (lf 972878686393663536) (lf 14563942551)) (node (lf 101717107859607) (lf 12483035194) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967062686) (lf 1103489672657010736) (lf 14967062686) (lf 14967062686)) (node (lf 3277119) (lf 7305586274501646270484) (lf 3277119) (lf 3277119))) (node (node (lf 8117414155484147122316) (lf 837764092583575592) (lf 1044957172628963398) (lf 8117414155484147122316)) (node (lf 106115691421873) (lf 1026937269984690260) (lf 106115691421873) (lf 106115691421873)) (node (lf 136355080093924) (lf 5682263782215928414216) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457383) (lf 1044953870738587668) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 837764092583575563) (lf 891813891624452122) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 9150422824656682041388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1810635) (lf 1130525561388253192) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933496) (lf 7969849198544423469064) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3288473609) (lf 1053962166686400523) (lf 1071957877390688292) (lf 3288473609)) (node (lf 1958063) (lf 954863183003811894) (lf 1958063) (lf 1958063)) (node (lf 66526426865737) (lf 138001058578458) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 7010501415318493364236) (lf 3277083) (lf 3277083))) (node (node (lf 972878685320429716) (lf 102265050841116) (lf 1044953872617635888) (lf 972878685320429716)) (node (lf 136352328261814) (lf 8486457142587358347328) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 138003206307928) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7010483405318030360596) (lf 3227975) (lf 3227975))) (node (node (lf 14966595743) (lf 1053942375476805672) (lf 14966595743) (lf 14966595743)) (node (lf 5570601027) (lf 128649974775894) (lf 5570601027) (lf 5570601027)) (node (lf 13503516619794991923246) (lf 6493929528659879837704) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 6125057705276382412822) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 100064618528822) (lf 1044925284241145888) (lf 13221666949)) (node (lf 1333091880732491784) (lf 8043735273822407524396) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6107603027) (lf 138001058463756) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 1044953869933281288) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 15435874315) (lf 7969786164642314584102) (lf 14161240211)) (node (lf 450611) (lf 1116992771199860790) (lf 450611) (lf 450611)) (node (lf 122610379350171) (lf 1130514567882424352) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 7231916387398939181068) (lf 3260711) (lf 3260711))) (node (node (lf 120409073901723) (lf 8043735265026314502172) (lf 127556637884486) (lf 120409073901723)) (node (lf 12953559197) (lf 128655746220096) (lf 12953559197) (lf 12953559197)) (node (lf 128108474179749) (lf 1130514570432561222) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391829) (lf 7969741118750436147220) (lf 3391829) (lf 3391829))) (node (node (lf 10625756967207516225552) (lf 1116998268757737512) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 125358956118106) (lf 1613893) (lf 1613893)) (node (lf 974899) (lf 6125039683181291503624) (lf 974899) (lf 974899)) (node (lf 3383707) (lf 7305703369191469744150) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205138888510980100) (lf 105562176667712) (lf 972878685319921696) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1035922479141093420) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 1130500273425743892) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 8191020978444014092300) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 6715389547731715719196) (lf 7969876236634862157862) (lf 1237015)) (node (lf 20669825044) (lf 981886979388538938) (lf 20669825044) (lf 20669825044)) (node (lf 6241820701) (lf 1130534359360454692) (lf 6241820701) (lf 6241820701)) (node (lf 3424565) (lf 7969876222341210996748) (lf 3424565) (lf 3424565))) (node (node (lf 10478164980977407000588) (lf 9150566931048665137180) (lf 8191327250706466537534) (lf 10478164980977407000588)) (node (lf 106115691372703) (lf 136347495694408) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407277777095) (lf 134706148212846) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277151) (lf 7969849205141493235732) (lf 3277151) (lf 3277151))) (node (node (lf 12013854883) (lf 126450683002920) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 128658162139236) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023603) (lf 7969732104954111623176) (lf 2023603) (lf 2023603)) (node (lf 954848888546885643) (lf 7305793441184017317910) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 1335429) (lf 9060401192) (lf 1044923084815204378) (lf 1335429)) (node (lf 1026915284114751620) (lf 6863008545114027376684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061188665352) (lf 138001058430984) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16577781943) (lf 8781442887394336833544) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 1117009264881107028) (lf 828759099465662500) (lf 385055)) (node (lf 3288719399) (lf 864791188845625398) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 1103490770423824406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 6125039685380314759180) (lf 3195157) (lf 3195157))) (node (node (lf 10805747849) (lf 8412535038512355262492) (lf 7969849220534656024624) (lf 10805747849)) (node (lf 105015642841239) (lf 125356808634426) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457315872) (lf 1130514568956166192) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375425) (lf 8781325800401094754324) (lf 3375425) (lf 3375425))) (node (node (lf 2214846487) (lf 94564442800168) (lf 1071984269159415896) (lf 2214846487)) (node (lf 106115691323553) (lf 14227865684) (lf 106115691323553) (lf 106115691323553)) (node (lf 13355992209000642732130) (lf 6493920521460625080328) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3457387) (lf 7231817313704694988822) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630618117) (lf 954857684640038923) (lf 8191210137324945391642) (lf 4630618117)) (node (lf 127005875298467) (lf 864785692227010604) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613965) (lf 1130534357481406472) (lf 1613965) (lf 1613965)) (node (lf 1007723) (lf 7305793433487435923464) (lf 1007723) (lf 1007723))) (node (node (lf 1812111379) (lf 14630469643) (lf 1044942876695887908) (lf 1812111379)) (node (lf 1450033) (lf 9150539923744552026166) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 1130514567479771162) (lf 16711885013) (lf 16711885013)) (node (lf 3440925) (lf 8781388846397831544844) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 864776896805077020) (lf 909831590682116158) (lf 1269787)) (node (lf 1414197357163462682) (lf 1053947873035206720) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 8634112179769926238370) (lf 1130511271360757822) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375433) (lf 7969714097152671875092) (lf 3375433) (lf 3375433))) (node (node (lf 12819095703) (lf 102260353220648) (lf 12819095703) (lf 12819095703)) (node (lf 5570650179) (lf 1053967664244621398) (lf 5570650179) (lf 5570650179)) (node (lf 16040943847) (lf 7453160220494521352200) (lf 16040943847) (lf 16040943847)) (node (lf 3473785) (lf 7305649325995941199894) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 1116992772206690358) (lf 7231871362397781671968) (lf 73735)) (node (lf 12550774947) (lf 8634031084182186917932) (lf 12550774947) (lf 12550774947)) (node (lf 5839151171) (lf 1130512367516958732) (lf 5839151171) (lf 5839151171)) (node (lf 3162371) (lf 5534689831825006821388) (lf 3162371) (lf 3162371))) (node (node (lf 5704425491) (lf 774704900767809564) (lf 891813892429758502) (lf 5704425491)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 1130534359092019232) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 1044931879968833548) (lf 3522857) (lf 3522857))) (node (node (lf 981886983952629915) (lf 8634031075386093895708) (lf 999917876880851032) (lf 981886983952629915)) (node (lf 35738356244535) (lf 1117009263874179144) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099005867796758692) (lf 1130534361642156102) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3539285) (lf 7231916391796985692180) (lf 3539285) (lf 3539285))) (node (node (lf 12953329821) (lf 589864) (lf 12953329821) (lf 12953329821)) (node (lf 55531042021381) (lf 136354072559706) (lf 55531042021381) (lf 55531042021381)) (node (lf 811091) (lf 7231844327605877866504) (lf 811091) (lf 811091)) (node (lf 9060483083) (lf 882806692101259286) (lf 9060483083) (lf 9060483083)))) (node (node (node (lf 221195) (lf 116557292929096) (lf 1044939577892519968) (lf 221195)) (node (lf 1351106279510409228) (lf 8486529189186280128556) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12544200349672429617172) (lf 1130507970007253012) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3211529) (lf 6051207673089068548108) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044238822162438) (lf 7822194192156302082076) (lf 8191246172719034187814) (lf 10256777044238822162438)) (node (lf 30239992635415) (lf 8634031091878768312378) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810645) (lf 138001058676774) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 8191246158425383026700) (lf 3359031) (lf 3359031))) (node (node (lf 103914654638235) (lf 1053928081825988636) (lf 1071984267414585406) (lf 103914654638235)) (node (lf 864796144299327662) (lf 15435874376) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 128108608413863) (lf 5903588682303826657288) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 7969876226739257507860) (lf 3440993) (lf 3440993))) (node (node (lf 1351717) (lf 1053962166686400552) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 136355146301546) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795)) (node (lf 981870486713761803) (lf 8781532967083465801750) (lf 981870486713761803) (lf 981870486713761803)))))))
set_option maxRecDepth 524288 in
private def p37280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113c97dcd0923ea341a97cc061014a4a9408152f7816e4bd60958c16a5d702ec06192eaa5e7191c24d85171a1d4bc6178922106794bbe3eb8706a5db02dc059843918054bae93d8cb298bf191c32291f50872317a974c0b9016e3042973c2f125cb490431352aba5561a22971c19f034a32ba955d2ab058d4b8601a8074a4fb19242fe85f1036a49f419483869aaf34242b58d56a5bf1f1c3445259a4b20b1a96ec6470c8a32cc65f856b23ea32f28e1c5e50ca2470c3d652db8a9a49be2f2926f0f0d4b660288094a5474a8c36a52d7833a05a4052808725ab1a443e28686a5a702cc13b82c6a5a3011c04a46718caa194c0238049032d1986225844f1aad001e36886d90cc219c433e873b000d1cde34a80a48cd3029434886950cc219a433e8737000f001c03c52cf8f6a1cda966c6d90ef21cea965c06300ca341a964c1e304e54b1e32a86490bfa17c419483af06fd4b163238516a587491c960c2b5005209ca95fc2b504e54af69468ccaa577191c322844b089e4ae668f91f51a394ade8fa8d5aa56b4a2493152b3997a47d465f52b180ea000c07d52af80964752956c68925571f1c37552a9a54a0292336c66d01494a9e3da86a8a54b1aa4951c7b50d2919b63368696a5430ae403580ac8593029434c82c90de319c43784007800e100a94fc7c50d494a760308037016a4a6e03a9257814a495c33e5299857201ac1888240a52f0ae494b46b78f4a1ada94bc6490c8a4a5a634c6490c8a31a415c929783ea09ca948c38903a534f61068bb498d34a4467b8c691a2634f41268c3f252b019c92fc04700f534f69488cf71a260794031926304ea192469e8097013e066c92f8cdf250a34ac15a838707064a2e17c8389251549461c1839b24a202b269ed26318d234f41458d2a8cdb19b435580fa9a7b4a4467b8d1303ca498c13a86490c8a0ad4139802924f6331403f9295252602e466f927d1a794a5632482b50c8a09cc0129253015a070c6ba5293853e018c32480a524b61a541c4866906fe1b5417c8234a52331a41479262a4e749cc368528f834a03ea946c17d25014a2e16291f1046949b63e286d08d671f1c3594c6998d2498c944928519be02c492f82af00fa09d432486470c8a0a1c1398cf7005200b401e927b198a05a404286870cc21ac49368383038606fc2198d75195a359c06184cb028949b6931926d25131954324864505360ad43a6528785361d360f782728e671f1439946658f8e1a4a005c1450d661adc332866d0d261d34052800b084d4a160da8649055e0e7c1c1528383a6029492b86c4a5031924323815ea4ff0e1c15783aea4a317f42f8806900d60ca4928527d8c9206d41ce8382a4f706ec92352798d561e9436b527781f601d493ac6a524e71f1433e52718f8e1a7a937c7d70f5949b61cd8d3ca4c719243229262a4d719c436c5269825630fa3cdc7cd0f35499e36c80a50ce21a62932c6490c8e4972931c2b504dd087610e801f044549863248313073a0dfa92fc19b0c92191c0ce819f195a331492ec0cf02c5496e1629259814a1ba492bc7c50d2149560278094a4a7191c322844d0892357c8fa8d66a4a3192405380a9070d493e0f68240a49b01ac15c81ed0485492e010802d0435492602691d48f931f2432852478c92191c0b143818386145a1bfc38101560dfa382c2bd0b8919e633c8704a48b0cf433dc7070cf61edc3135221a4421c1a0fcc1f703f21812921c60f0c49485690a8706a4831ee437ac7cd0de919de3dd86770e460e3a91fc61507fe127a91ec607066618e291dc1c30a2948e630e8607066218e2914d2290a39484e3039212a46f07cc017471f8cf61c7a91ac71f0dff1f5c37f52338a021972916c353245948c61a9922f8c0e48b632491c6a45713f432e52298eae1f343be5227839e0e42912c0ef0325488e2578a668def1bdc1c886770e4548863eb86f2a43f0bcc8f2c65123ca1bda90ec4fb0cb91d663de87588ed71dac3eb86baa4371dc43c1870ea4331d5490bc7d70ed548563eb87b6a427164c31a47618fae1d82908c649069a0ba4136520f8f7a1bda906c2cf0159482e0fe82b704d947262fc85eb239148261ab865ca40f0ad41355205856609b2901c6250a3648063dd87bd0efd15663048558a3ff12a48fec45508f13bde77b8277224d47ee1a681ef23f30ad413651f783de0a3413551f5879610ca8f9c2c723e31b443e286e88e271f1438951ef86aa19728f6c73923d71e943554573881615cc2bd8604a3d3154c8f3c6510f1647963de87ce83e707c40f98604a3c701b420451e1819a11ba78dcf951e36125c7c451df814e078231dc6070c75477605581e0a3b719143248b22a3b330bc2658c36a3af01b41e1840aa3ab019c03d51d3836e144a33ac7cf0cee1bdc3e586750f7246ba8e8c5fb0bda473e28191cd86b219728e5c5fb0bda47261ab91c78a0619728e2c4cf0ca21dac8e1c7d70f91470615b826ea37f07d413551bd8c4e15348ddc7b90f131f343c451b98c0617d40dc81bb064d46de27684d0a36b035c0ae51b3897218aa314c6130c5146c62338469005d46be31491ad8bae0bc28d5c64305be0d7c19d424983ea0acc12451a989da1904283845d099d469e8d384af09622cb28d3cb2909722cf2555d1a7155612e456151a7895e12c455651a5845e094a8d1c3ff0831) (ReplayFast.packedGroup 6 0x326c15281b1191e02d40cd805f01564e5c05286910f8a1b1434386470c9231ac0b0816503a602141c4827505a531ae93281b1191e0324635816d010d4a4693281bd194e4e4c0dd8c9b054a06c464780b50336017c0559397014a1a443e286c50cfa4c4c635803500ea09346489291249d4e5e03e9395a70e311a9c9c6470c8a11242268ca323ea328204ec1b1037602ac02f86470c8a1924180931519a202d403a867d0cfe1f143e386910d4a1a249c9809d053e345498c938704e609d462d8029010a05940b05393837606c466880b5037a35140cd805f0c8e19149c98c7f017a03f424d8d4123ea350c040844901494e4e0dd81b119a202d40de8d450336017c32386492626032462d816100fa05940528449089a4c1c6a153419a2a0c0464a529182ca06c4932819b1922323c9489340a7231924157931a8ccb006405286650cc5339632286490e9a33929c7c31326894de60f79378a71b10cc68f538b83de088239ec71d0e794e2614e93878c8a1924145826ea70b4bf42e48d12a5ab4b54052538380a20a3c9c0c1ef04354dfe34980a4a62f02d40578cc9262e31429bec0bf017a32cc9328c92a6f732ac1c953798c8a19241438270a6ef05940e95375a5fe074a94cc1ed25314c3602a930ca6e7017c057808500ee4dc697b868aa6df030c07d536d89da117428384d0a6d7141c5f353698c9206ec1578382a6cf491c0648198a6cb0b0c1c952f18caa194c3238649003a0154028816102c606c40cc4707844619143248b230e0e49940a385fd0be218f4978835d26aa0cb29b1c2ad01594cbe13a93188e0f088c997864503fe1c1c0d89247251a00a49b0820715154d8632a86450c924d7e14d935d855609ca9aac6450c921b72383c63d028e088c03793550c8a1924591833317fe499416c935d0fae1c1c19f535d8de61edc179862b01b6129409a5355a4ca17f42f88133261e0c9a384c7cd0e114d4e02f80b5033e074c07d92a70d914d46033804900f54d2e03683c308114d0e3bc868ea67b32c4990c29505a5493e14a92d8a3b74a1465a4cab8f761c8a36ec1f5056609ca0a3c147044719143238bdd17de143c9a985071985051e997933d23b64d2c990864515c6499432a932315de0d740e383ab26a2191436e81471926493c9aa8c90828f499436e93430caa4c8c577835d038e0eac9a886530c8e1914324822f17f6051c0b08199044632449ae824d008e302a111d2650caa4c8c577835d038e0eac02882950446163c6554147a4ca31ac322801d028e4d744c8816d188e0a5404a5343a4ca1b7432a932315de0d740e383ab26a2491c014801d26b6324c9a1935d9922093403d8c0aa6b70ab412053598c4e4ca632887b90f9a1f2a36ec30105be19549918aef06ba071c1d582bf26b24ca410382f10df21eac36e8252a6b34c8c1688aeea6af1be499bc7ab0db94c8699e935126462bbc1ae932f0caa19149909337075632bc9328c8f060233249278cc726ab081c1688a8aa66f4d2c99e9351266e31b493281b1248e31ac014830118ea0acc1205337a67a4c8c57786470c924cdc99e934b26462bbc65b86530bd219142fd81df132204bc24580e1175d4d3e00e8047033205829a5d33d0c8e19249a580c902c2491c0bd81bd269d4d4e3228bc6a69f19549918aef06ba0ea4323864501de0cd40948bdd175e2ffc5e38bef0956141c6b5534ba67a0d749918aef2696323406d8cb7066a4d3a9a8c64511b14d3e3228ae323b64cf432282df06062ffc9a6d2e505e54d2e32a9349821e042c1d4524f855a493a9a3d2010a394cf699e91daa683195432980ab03624d0416953458c920e6c1bf53438c8e19240b1815f0caa194c014801d0192086c9a0c29503314cfe9308cf88edb1f343b6533da65e17a42fc863d0c8a4c8416f833d0e0e1f5c37987b726764cf417881ff041a2fdc2ca855aa67b19145ff533b8c26189a99cc5b10b9d4cde0d8933583be057a3ddc7bd0f754cce34c80a4a66332e49328c9aa65f191450d47578f9a1d5a996c2d905e54cae2198d42a6470e2499191da95df1914324932315dd4ca63228a8aa64f018c992c6450c924b2411a53238c8a4c841af8b56a6431914571531f871e1c7e38f8706a63b0b6417853198c8a192498c531b83760e1a98cc27104de00a405592468ceb19d4328531783624a32932c1b924c94c4e323864926254c563238649006600d462d8c7f262703240c081608d3f1a7c3e3867ea48b0b6492251d9a3b2303297dc44d08924bea988c25119c14c3e064927aa61b07b410d4c6f98de4c34621816718914c360b6816918d931be6378caf02d6312a985c649070e0cbc1c152f185b24bc2971d2e3191a0674647530998be00cc03a5293856a1924322826f04e609d40f19292a60f317c0198086a60b1ed436a5303816e02cc60153018496093c60952ff8d924bde3da8680a5c3059c0e952c38c8e191461791f518554a0e031824f25c1498663482a3252e192497e92f725864bfc0df926506264984659837f19920e240ce8119021e305c63a805f02ce4a0a961c6490c8a01fc65981bb25854bde05c92f719914bfe97f92970c92191415a8273003e00940f78ce104a201ec60b52ffa52e324c0308c6925fa0a8c3248645056a09bc139927d04ea00a4664927b0172067c659807f24b14bf632386450896)) (q (ReplayFast.packedGroup 6 0x19246598cc924fa06dc1968d011a1e102434084cb1a121a96219802d04e51a063238649274e0d7c586440983ae33240db8d0f25f602ac07b927d1a020274659807f0336017c32386450c9209cc137802d04ea10cc68484cb047a0b4467c80b705420b2211ec6471685075e4278c7503ae08f420482f9268a33fa204c23d109e31d40eb92eb013a32cc055935302d24e1c628423d98ea213c0eb81c701ee33e496392610473171c68841d7838602d404e819b00be191c3228239047a4c4c0eb86c90d961ed43d286670d021aa434b86ef081201d4127822b045232d4692807f0186029400c844907624e32204c0b50336017c0008003006603f4204824f04563494052849b0892317c68f44098156339405a8c7683af08f411c80b500be075c35286ab0f8a1e9433e86e90d2e102403a8033007231b463bc29f059531b6629843f1a31102605a809d0336017c127822b196a34a403f80a52576171c69541d7833602d40e981d70c9208e417c837f0caa071c11e83af03860274204824f196a34940b3851918ee04a46914409833602d40e981d70c9208e417c837f0caa071c11e83af0386027402f8c6d018605a464480fd0dda10243da8c650d0201d401c843f1aa131b666185190812330407e80bd025231b2989c649047a02d404e819b0156017c322824d271219f434087c50f6a1a9436486ed03ae074c6448cb5053e0b14698c27504dd32260b281c30336030c0b3816901fa10246928c6519120a7c162827524a910263238507140508f611c82f9038602d404e819b014e017c9a28cb71a7201fc061937919d600dc0f293890cfa1f1432f86a5003203f41d8849b081234c211cc09d033633d411c819b19ea02d402f80c326de4d4c352816502d21f1411e867d27124c4c1cd933ca713017c126803700e94cf662b924f19d54c5e16883aa9a7f4bdc376484f8c920e2442782f906fe31d2670c0330072316c21f8d3e98eb02740e380f7038a191c287484f871202d407b809d033602ac02f884f047a32cc03f936f0d4a1aac3e287a50d0e19f434b8c75014a4c5c670803700ea094467c82d3271209d499e8c50a62f02d402f931700ea00c40198c51270b0a3c04a5317813a32cc03f8389016a02ac1608cf9249e0b4c6288275256300cc99e4c758156191c2fe85f90be2191497e92fb1a26343c2e281c3065a34049d3838b2646109467c8d09270a47d42c4423d813a066c67a823d047332d411c9379196108e605a809d033602ac02f8645049a079400992b1054e1de466286d9047108f60cd8cf518ea02d402f936f0d4a1f1433e823d18a64c4c019824d00e933d605a824f053e004a11ec05f03364dbc35587a50dae1a943e2867d016a02ac322823d002601d41538005006e4c5c11cc2390ac2171211ec0b500be09349be823d054e4c5c2e4937919e94df605586450c924b2299ec169010908f634b807f0336029436b80ab0c8e1914324823d0ac2171498b85b317ba2c8c0a08990a62f4de467b531381563392427c389109e195432981c7013a065463ac05f033631d49b786a50f8a19f4989824d049e02ac67280ab270d4c4e05a819b0156017c0098075053e00dc9c38ce498eb02d404e819b015631d4009829f270e32d263ac09d0156093c126933d1969213e32a8653038e02740ca8165016a03dc0cd805f196601fc061936f0d561aa43d287b50d2e1ad40a18145109e10e4684484f80fe066c2fe85f10996343c0e1832d1a024c8c1b08425014902760cd80ab0c8e17f42f886450c9249940dd81bd0362027442793af26aa0cb498b8d011a1e33249d1931904e609d4014802d02c210cc0b28d09010231d41c593a719f24e949c387a518a21a340424c75a7464c5c0e993530d964df43d28c750d1a4c4c0428c50a763172c6a553af813a06f49d793551a1d4ebe04e81b10376066c055805f0c8e19143249355262e340466492fb27464c641398275005200b40f78161086633840b28d0901024ebc3e38689010a31449c38cf907160a84128925aa75f1a4c36380a506ca074a9d6c5cb19f14e8e019803518a24c4c63a52fb8c8e191497d53978b96337a992c38b0595213e04e926526aa324a04ec1b1037a06ec932819b0156017c04e9325191e326c65380b5054a4e4c4279397014a1a543da86d524ee09349ced3791921213e93281bb264a326c15281b1191e02d404e85fd0be20894196805f0caa0eac64a824f0716213c9ce5325836201bc9d19325016a4ba46655325a74602ac99293a9849e09346725325813a066c9d482a5002549de05593248027017c95887790db208d4009800524ed4ac602f86850d5a4ac29d5c45124a54e8e9d1809d24ca06ec2fe85f1044a0cb44dd52a3a54608ea9d4c09d24ca06ec2fe85f1044a0cb40d881bd00be191c98a8cd11a8a02d403a86830f4a4e9456853a3849a4e8a9d3c64715a135ce2e68d7299ab335c8fa8cd4a74b1b2c355819b00be191c32480fb020202ec283816102ca07529d1d3790b9a33d29d0c7a50e2d31ae9bc8cc6813b06ec6358301013a4e7e1278d499a2a17346a44c6b836206ec932805f0caa323c64d80b5054a31ac1d59341049e0e2c43e939da4ca06c464781bb19360e2c0de8ca72726066c9cdc0a527331a443e286e905954a462e58cac98d749949488c47006606f465393930376) (q (ReplayFast.packedGroup 6 0x10cc3778081197d31d63238645089211349594c6b98be312c0558645077e17142b084090366066c02f864700fe31ac9be8c750dde11242268cd498eb02dc2e58cca98d702d403f8c5f03ae312c1df819b00be172c63a8c6b014a0e2c9cc4c75815619142e28649089a31d4644c38b25921bb263acd290aee347262fc3bf049e317a635c3bf18bf172c2e38d2883af312c0558645077e17142b08409036606fc1e081d70336017c9988cd126fa351403f80b518d61bbc1278c5e98d7191c3228449089a350c8fa8d4098970efc20481bf18960a9414f8c5f8b963452625c3bf081206fc68082a127590efe20481bf077e311e62382a705523402623cd13054a352a1dfc3bf078202740cd80ab00be19143248c471a2633146ba925300fe029434887c50cfa09cc0f7938919ed311e1df83c1188e312c6874c4da56e358a625c09d198601fc0cd80ab014e017c32386450c9209cc01681e303de10cc6788d63049a112c37785610ad6102c6ad4c47877e10240d981bf0caa191c62583ab189a311c62f8cc91a0234246358cf898db0e2c5a14c5f81564df49d48c5e98d70e2c2658b4298bf11440cd805f00fe029434a87b50daa19540df81b307561bbc11a856b05f231b462f8c6b19ae132c3404c6d8ac202ac05386450c923504139802d081d317e635838b18be1a02635c07f08a2191c5a18c8918bf132c68f4c4d8caa10240df81b30756114404e819b196632e46578cb5049e0e2c43e8c88989711441df809d189632cc04e819b0156029c02f86450c9209cc9c39379005a078c6248cb100fa093437785610ad6102c65e4c4b88a20efc20481b30336017c03f80a50d221f1433e8c4b19924e246354c4b88a20efc0cd805f00fe029462386910f8a19f434384090366027405586450c92312c62684cb04de4e1c13a92b118c131361df84090366027405586550ca6191c9c39379032a25e40b493891899312e32a86530c8e34242659387032a31440b48978988f02ac32386450d1f192435243bf881206cc05580b5016e02bc1df8cca88130f040eb809d033602ac02f86450c9232346498ca700fe4df49c98273005a07bc648824d081232b4153868f0dde02dc057939519291a3e05385610ad6103c650440983ae027464683c1194e191432480ab04e6324c0f78c91049a4e4c9be807f0336017c2e285610d1e1bbc14f84088ddf499c11b468f816e10262e58c948783075c0e08c930782093c126939d19290f060eb81c11926070c64d81b7191e17f42f8832d07820e2c9918681192a4a449be809d191a01fc15280b50336017c20486d90ef21a6434280a5084a113c9848ca288130a94324823506be27221e0c1d70382324c9be809d191a01fc0e18c9b054a06dc64780b50bfa17c4196819b0156017c3238645078208dc2b0868f0b8a3254656856b194247d4651844b014a1a443e2868708111a3e9be809d191a01fc64780b51936066c02f8655057e0eac57786ed195a16cc64443c180be075c0e081c3193602746468c93036e323c05a83c1054a1b443e286e90d1e0b2c9a0468f83ae1b643bc868f081302740e08c8d00fe06dc64780b501561914324826f270e09d49588c46878301fc152819b0156191c322864924ee1b6436887790f8a1a6437480a504e609bc016827508660b146518c9508964a421dfd38718950e360cd86ee83af075c204838d077e0c0407b85fd0be20d7419683c1054a066c05593270ddf1b543da871506d50f06126824f18be09341278301015633941e083a5154d0f069bc8cea877f10241e0939f013a0f0465c81d719a210249be80f701560efc377838d00be31d46968c6d19c2352c6679341016e1bb2667c6450156171432385f90be21724667858899c3027465c807f26fa03dc0cd80ab00be0a9c2288c892682338411b86d90ef21a6405280af270e316a670c6470c8a15ac6a08ccfa3ea350c26589ce99130a9c02f80b7273531b604e8cb900fe4df40cd80ab00be191432483a5268202dc14f86ed1a961144698925a8ddb0a7c05586450b8a158411b91f105950f0605580f703ae0efc377838d0812027493e8caf18da32241e0829f19961b5e168926287830274657807f033602ac02f86450c92333c1cd8ccb016e0f0466f85c50ac20b2c37687b50daa4b2411b43c199961144949438d83ae03dc04e80ab0dae0efc1c68cb924fa32ba1dfc1b7038633421c6c6d70812075c07b80ab071a093c1268d4924fa317a1c6c0ab01ee075c36b86ef071210246448c75071a0a7c15393b126810e3663a830505fe4df4061805f077e08dc36c87790e760f046a1844907190f06323864523ea10cc6a083b10936113420343bf8156029c32285610b8a352c2b5840d1a810e3603f819b00be18f434c866f014a02dc670838d00321c841df83c10f5f1f343d785e498eb4df40cd805f1a2231d411a4d11853e0a9c9d88d14991310240eb80f70156192493e837f05f2322414f82a7272e332a644c05f033649dc63ac6d90ef21ab49b746ef9a8a49f466d46d78812075c07b809d0bfa17c41ae8301065a1bbc42786d718ea26ea63bd3430db131d61278d731a491b5e18082a50336017c0db936f0d561e9436b927718db093c1268c5f98d6332a427ccc3036e32ba377c301274e2b642838ac88813075c07b809d0156191c2fe85f10c8a) (ReplayFast.packedGroup 6 0x339411c86450c8e027432485171157058c383c02b0865145e18186690846022c02f8cc5196a32cc96e844f016e093c34783c51976104c6678007001e08da11cd3550471102e28b8d628473022c04e86471a3233946258239188e22ac6299265081635146a0440b9896311c67282391156022c3838c511912112422584250815314698c82750102191c324809d02c602ec940816518a6499402f80a50d221a543e287b50d0e19f43548c95194e4e8c0428c5100ea0a3c9884ca78102352a64ac05f192a329c67c48ab811602746628cb5197e32f465980810896347405b805f014a1a443e2867d0dd2093c05b86450c9222ac014827119db09d416348ab80da022c02f938900ea32c4018803903de00bc1e18cba84734d5411c43f58716074a11ccd2b0c8e027428b8c4b188e33946a1926518a6191c324809d02c602ec1fa823900be22ac05286950f6a1aa46768c4b19ca311c6a192651156191c324809d02c602ec62983f5047234a498c8d4b84ea352a455c5f107ea17e42c680811ace328c6b18d57093622aa6a5c24f00be4962694cd1f26823254694808125f1350e1fa85f10bf216340458cc5196615ac0458cb5049e285a650cd431941352615d80ac9a8b34246518d43849e004a695c08b013a34763238d198a2e1a62629c09d016a02dc95e8c5299db324c97980fc99cb4d5466fccdf013a3394045809d19da32f266fc5cb013a337c672c2ab139d337e2f885f907ea1634045809d198a32cc2b582ab11aa02b24e7c6470c92273a656c3010cd9329e18080fa939f058c45ec02301591dde399867c8d3306ac0d78ca724ca330a162c1150659022e045864714060b14045864700e62dba162c08b117a1a641628c4b18d24a5c644877725f908f6340823c858b1a6445e808b18964eac644840b089e112c16289ce989b0e2c11e49cf8c8e1914626440b8caa191c2058d7526aa474c68983ab19be093c1c589ce99134aec6954699813a32249aa86988dab01ac2bf840c8d331b5436c807f00be312c62380a50d321de43d38cad1a26341c0368d42995b32b404587778c8e093c50146d59896311c36c8cad00fe017c32286490daa3404205824f0ad61bbc0f1827104ea496236ac08b189617c42fc83f50b1a1b6403f805f188e029434b87a50eee191c36a82c519ca343a36ac08b18961b6403f805f188e029434a87b50daa1a443e286e9195a1914324824f24b20b2c13a868104e20be40f182348db3069c0ce86d91a3132b604e8cad19130ad46444cad917a01fc02f8d15034e312c69582a9014a1a643bc87a7195a34740368d151a560aa46a1c5bb0ac21032656c8bd1896022c9aa8cac9a83191c32292b89a634b146924cad87ea17c42fc858d0c8e33e46568d2a9a53349424d8c949a33069c0d48d449a234a8c0524cf18a2e3512676c06d19a933ae0b483be917b022c04e88bc99cb14345ed83ff16dd338639a87498f8e1d2245ec647117a335615580ac999f017c05286910f8a19f403c80050ddd32b62b58bda9937102c15e809d0c920e0c323865523a64c2c1d74c6b814a4a9407e46d98c8e474c66846d1855e31aa347c6470c8a10ca2b4c06b26c5022e162808a80270c04009430385420a9467c42fb856e3222162c647013a145a045cc4b011635d4322864705f647d46ad844f00fe4d5468782a70ad615a41628d45034e0c0a2b4c08b0ad10c0e9aa8d0f0da2191432391f51ab61a3c181824f1a491b46322864723ea356c20984351aa11a3e04e82ab18d50bee04582fb0ad302dc0578d2518ca1596155938685f7312c0458d751ac6112c17d8d45058b01fc04e805f0c8a19249aa82b524c6343c1398387070609d415381e303de0be41c48cf1049a08d436c86d10ef21f1434c86e9014a0b140ce8d25250a336a17dd3550116343c6258d75089601fc0d3805f0552029426384cd0d1e349412782a9014a1a543da86d50c7a1914324925904ea09c40f181ef0dde08d467885690aca0bec13c91c28d1f1a443e28687011601fc322864905564e1c1378c6504ea3242205cc691a95022e9aa840b0c8e19143478433005a0a7432482ab04e2022c21c8c52811709d462586450c8e102c8fa8433078a4eac0d4807f00be192405286910f8a19f464d843901162c5c2838b08811701fc02f80a50d221f14343814101164c1c628856b18c1326e02f8d131abe34ac6aa824f0072104c03c468f8c8a191c347840a992300cc044440b98964eac03f81a908160a7402f84cb0556347c05b93551ace02a46308561081a355a630c0a50d321de43d385ba8817312c2658d67275606a403f840b016e02bc68f938718c1102e02f86450c924d541398d09004a00b40f181ef054e33b412686ef0ac2102c6ab4c53816e02bc6294c6b8c8e19146354c898c8a192463ac273004a02b2635c433004e02b2625c6450c92312c01280a904e5317e15e80ac9897027434dc2b7015919a63248645056e09cc01686470865198634d80a48813017c07e43c186be074a1dfc647099625e204ed35501390c0e02f866885fb0c0c17e91c2847319846af84471acd075e34880a4813b0efc11c80ab0c8a0efc20481b30782017c32481d7013a336c05a8c5f0b963224692409d989602ac32283bf0b8a158420481b3013a066c02f86470c92317c6358caf016a31d4139802d03c6)))) (q (q (ReplayFast.packedGroup 6 0xe3432386490362058c05d928d010217a413782fd0606474c09686990c72326407d86ab0f4a1a5c052859d0166315a2cecd251a4612545558ac6899b08e403d808b06d604ac6178c23071b02040d8928102f6059494692650116191c60d8c0b2606300c60382a100c206ac01d932f010a1a243e38693014a11248e98c3686d74d5403d808b071a01ec04584cd06d630ba266c07b047249942fe85f1065a19541d5836b047a04fc0a3842501020c0c932826f0116191c3248c1718364ba46058c11060206ac1c580a50d221a543e287b50d8a1aa42638c0701924ddc0b044c7817a03ea11cd35500f6191c32482390362058c014840b8c8a19249ae42fd85fa32621dfc08b183d08e603d823901160e361b58c22847301ec11c836ba3aa012432a86530c8e19249a742fd860233fa164c20d237909be0308063192508e60458c17185e304403182a5010206842e58c3f08964c649bc856504ea304c60180b1007a027203dd35500f5088e08280d880f7088c03d8cb7011604ac606422380f632cc0318cbf010208e465c8303196a19541d58caf034202e41118cc50896029434887c50dd209ba111ccb91966088c164842518990b2604080b90342018c1c586450c920b2413a91c084df4c940458c0d04964abc658407b84de08e40458c2300ce19543228649255e01ec00f8047053609c2162c2b70b8909be323826f23a60b1217dc4cd098e470a162c26f058a022c34042c585f609bc11c808b058a314c61b42c58bfa17c4265882d058a08f217dc26f0472022c32a83a705f604ac61742fb847219541d3826f05f6022c97a82fd071a0e24031836b0256022c8ec864714064e0c980436b88960e3418181a700fe04ac98180a50d2e1e9438b836b05f204544e7438d811604ac60d42fd811649a2137c2fb04720c0c32a85fd0be20eac1df826f1a12347c66b8063071602e43688d6303820cb42058ca284df0efc055865504720eac17d85fd0be21914324838d03820cb4137884f051e0bf46648ccb191e331c180824b13750bf613a85fd0be20cb411e84c7099a0c0c0d3807f0c7a1bb41c580b915de1094624859d0b36319464982fd154d319603182c89893344c67b80630496496a376c5fd0be20cb43248cf926822a7411e81410126249a205c301154d0e3632a82390756022c1c68c4918350efe32a823907560bec1818647077e342468f8cd700c60e2c05c840b0da3335c0d3807f0c8e19249d580a516862bc434881410f8a1b140e943bf847231a4962838d8caa08e41d5838d252a022c3238c1123b231b21c6c6550756194c0ca86d1071a195432981950da2336c26583bf105a0494637438d87161bb41c68c648da3022c60886d1186d31a632a83ab0116306c3768d30909f19543228649250e09ba376c5fd0be2213a1c6c16912910bee1c682fa8d0331a4617438d8caa08e432282b70c9209bc13981ef05361bb40f18025060617f42f881b30b8a0cb42b08c7524be06dc0d9808b182e47649808c0b00c61a0411b830107191bb611c8645056e192413981ef03c6009400f82fb18ea01ec0458c1718224ba4980806307161bb263ac025003e022c03d8c1a98d304ac6994c53825634e2628c697014931262fe85f11a4a213e265882d047a0464196482d8caa17f42f88325074e08f211cc08b0bfa17c43228649047202ac0cd882d197232fc6068cb30102018c15285cb198a4de42b2826f089632c46248275007a0274058884f195e06cc096832d191a33041808495159120b611c80ab01161914324882d18a2308a416c2390156022c3228649105a30bc628c6a304e520b62e58c47047202ac3228649105a06dc9bc856504e61a8c03f808b182e30fc6088c131806018c225803d189702c496b482d8bfa17c4416832d047202ac322864904e61a8c4e7c08b0c8e305c60591d906022b42416c2390156191432481b3038220b44e7801f04e5273e053807a905b022c32a8653186e30442b281950da333ac60146a3804a007c03d42398c9219141558c74813b4b54044408b8d4608e4045809d139d1a8e11c8c89011708e404e86470c8a1924625808a8a2f1e94351408b99be145c04b809f0472022c04e805f0c8a19246598cb5049e498c15a827304ea0e0c1c381e32515145e28b86d1105a325404e851704721b4463f882c8da308e404e8c510da2314a416c517013a191c32286491156145c66f86450c8e47d411c808b0bf217c46598cbd196a093c3348c690b1a113c2b5882d2525326e0ef83ae8a2f08e428b809d2541325604e8239139f0ae44e74c89813a31fe32482b9070e0c440458cb68a2f08e42fe85f10a2e31449328c5318b74da49c8839b0651314605b80b50472022c8ed8cae8a2f08e404e86470c8a192428b8c4ba582058a28bccdf04720d740458cb5197e32cc28b84490896326c6614517849e022c65f8081252608e6045809d0c8e191432482391972058c015932b0472145c9aa8d008a2f02040458239266232e43238649013a058c0648c7f250205946728c53262a3454941867f0f8e1a2428b819f19a24a340438c5a8a2f339411c8d15011632e43238649013a058c0648c7f18a64a0c33e87c50d220a7c040805f014a11246784239a6aa191c045809d1a32339418186450c8e08e48fa84230116145c6a08cbd1a0e02dc9328ca08a2f) (ReplayFast.packedGroup 6 0x35d616c92ef067d35ce16c833e9acf07bc1364d638102350a6afc7bb0f39355e99486249aab01fc03e8d51839e05d26a2c82d1a8a1dba6a5c33f0e1635163dd86249a87149c2d04d4188ae134a69cc2b506924c6a699c0630e764b3c935800f8e6e003c11b4d318102112c0eb4d2d803a086a695c4fb09cd34a602a82209a4b34a40d28d249a5334a47ce81ad207d34a60d581a7035e3e92692c1a9034e3fca03cc4030eee01e2691c1b70159347e01d8061016234642638d1da53e1a1a68cc16d01090d9e150838b06cd345630482209a2714d42d44d118166342601f809c9a0f00e420984030eee01da680ccf9225a105c8914cf9882610548934cf79e0e15ac77d4cf599ea378c0578eaa99eb02d40588d8c99e306e4067815a89b7136c8da4c95810a32540ea4ceb83560c0407d4ce5819206c40bd815a985b056c0af80d709c114f6616865c884b14f42124cdf8986144266dc53f0c09335e1e783cd0c0933462e68f04847b08f489f4ccf8d6e1a340434ccb83ca4e249398234999301a40df80ac998f0e8432e4cc38a5e1562660c4ed0ea532ee15882d299731a1c0434cb7852e197265ac373015932c61578caf838602b2653c1c318bd328e1d984009943031c0844c9983aa021c64ad2df0d8d324e1e483f299231a843454c8fa4e20392646d2ff03a932260a38144980f4bdc35092a7180e01da63fc03300e931d616c833a98df488419d4c6d85f20df2634c4ff09153196016822098b71b140e98c5785e21bd4390838e98a747ac3354c4d85321972624c2f9066d30fe303865c987703f494f869c8207126c0814c3788ee039261ac0e50a2f145c3354c2f804a086a615c4ff0cb9309e33986f29847062404a4c1f857a0e1260dc55707e51d963b286cc982f110432e4c138186067434586870d1a4a9c0a386cb01f6050c0e982f906720e241be4c11810a303634592f700e9302e1e183f2980f039425480fc98071944393839087930f241e386048faf01d493a8aee8fab19fc96f80868657140c0c4865c86470c8c2fb832a8fa74b3420147d188a216ea005c0810015027603e809c8ddf018c37747cf80c634423e6c613248915ce0368572800f019400347cb833e4a723e3c2a126491f1603e93728f7b19248fd44c7833e131a3dac06d015910260cf84088f63067c67a47ab80fa32423d4c08b23b11e9e02a821a8f4b4a5c99f407980be01e203ac05f00e901de02f80768b4718fc2d145a18c7e16822cfc63f0b3d135632084d4899f1904267414380fe050a11ac0630469022603e8088811b01f4046414580fe0512201c0650805021603e808488530204214440180ca1002203c065080d10160328404846f018c11b423b80c608ea081c061020503f603080fc81ff018407f410180c2040207dc06101f5109e0408426810f01f4043433b8c860cea269c64109a5134632084d08f4719048db433f8c860cfa19ec64306791d8e3de87628e071ef4381478b8f7a1e2a3c1c7cd0f611b863e686e08d7b1f3435e46678f6a199a350c7b50d41075e3e281d68cbf1f1432f47478f8a1e8a394c7c50e8d1c9e39487268e231ca438846fd8e521bf2373c7290dcd1b7e39486de8d871ca436147818f061e023b8c7830ee11d963c187648ebb1e0c3ae47458f061d12360c7830d811e7e3d5879e8f2f1eac3cb47438f561d0a3c6c7ab0f1919ce3eb867283d71f5c0f547938fae1e4a38ec71d0f511dee38e877a8e631c7439847798ef21e9a231c7a508c51da63d287688d971e9436546638f8e198a396c7c70e5919463ea86508f671f4c32847b18f9619423d6c7d10ca11d4e3e786508bcb1ecc2f246cd8f621792339c7ad0bc9118e3a9846283d71b340f540198ce60062337c66f003119ae33580188ccf199c00c46638cc6006232fc65f0031167605a805f0b392bbe0618061251d13360ce84cc939f01ac9ad482d8c824db22adc6090ab509060358240848b01ac122424380d6090a123c06b048d0d36324834c8c6b181c31a448b8c16122a271c64709c5139632384e489cf191c27344e18c8e1382084c0690211157e304855e8abb18242ae44918c161242246c60b091912263058488891f182c24745a98c8a16a231bc6070c6d18e6303863889d3191c274440d80da1032052c42301491a660d386988ea3022c96147198c36484a38bc3cb23c5092603582488e2b022c61f46ed811630da371c08b18691b5e0458c2e8da3022c61546b18116309a355c08b18351aa60458c168d2f022c60946958116302a349c08b180d1a460458c028d13022c60646818116308a2fec08b187517a629883d48b3b4dd403a456584ea086a266c07f017e059c0a144258a7600ba207c6f908171eac3714191816e4a0a0c7c1910cb6063a1c6c1a700c60c049b7436b80da103a181d2a70e290bf60db851484df1de438c423da1c20c047f140a580f617f42f880a524ca316a052c07b0c92029436b837e814b01ec15785fd0be219240528329037e494211cc71d0ea1029603d9285055e0204324839b271e0e0c97181c3014a4de42b29263081609d400f91d50116303460891d91826300c061803d02d202c404281450d0e051e3e286b0814b022c03d938f18161a8c205407b899a34cc03d84cd1a5901ee9aa807b027e17f42f89265099a0c9c0a382390caa0e9c11e842506d6)) (q (ReplayFast.packedGroup 6 0xe148bb485d849e4674428c5cd2269206638188af119a221c036806b00d2233c7e79003082a0ccc40c88510e32217246ac72d07c1233e443833500d601b4457849721fe1c0c46688870152029c19988cf102a0c041c29172919f01ac03690ff049e465c2e6912e919b01b403480671caa370c24b8e4890af0ccc40f8857049e0934180888985fe315a443c06710c238ac381886100d201b48af91551fce105424b888290f322a442b822f103d2186053851490b3191c90e482b80d2019c6e183011c71209e88791970ad64682381c7030c66029c035851521ca1c0c41380a70a2a18cc03685c722aa15ac8b348278e0618cc05384bf0a2a009c00d85930b2a222444d88cd07e60f748a54703894a12fc46a83350c620ccc094812f104e21644308703105622ba381c8790e0520ae30c806d00d620ac2c485230a6a232445088cf11b213cc22a82d7280d21662b08703045e2164429888710ad23560538515282218dc30d88af111a0ffc46a541180da4552a07c64906a213ac32e540d84963872a05c35901260a6a975c35925d5502627e81510325501e2d5863f238550169c7932ca80701ac0338dff21a2094484b487f849e093484f485d845e2222381c06b00ce1c0c44488c3113622a442e84f308aa186428d877d0efe1d5c3b18479093e104c706470380da01ac034887f1106229c3ee889110ae21dc279861705ae41947e891011eb2146c0e881cb017a0ff43bf8c6b0e060d94183487fa806221443f888789e6221c28d540380da01ac1ff9100910f11543be877f0dea1d5c3b18479247e0f5c42882d705e207fc106855f110d21e6461889b10ba21e427982d70a361df43bf87850dea1d8c39382f104960e3c45484550c320c04250482b80da01aca00482780da01ac412881f1032206c27984550a361df43bf87570ec647fc91f83dd1056209ca00c52d0b114ffe03680671c4a093c88a53fd8036009411047658c2a1d9491f436783420d9a9fdc29f1a654fe614f86ee800f001c11b5235a46a0e429fbc27304da4fd617193f386a20d329f8c4fd03314fbe1d9841108014fb60f293eb854e08da9f4c57f26e94f9e837824f20c94f9615180b30e6d4f8e0fc82408e9f10a42db87790e9d4f8604a93df86a6471a9eec1af05520db29edc3d30c094f661f880550ab94f5e8db862aa7ab060c966476b8f721e242a541758ed605d29e9c649069e19729e8c3dd279f149c2a5539d8baa175c9ce53cd836a4c52947c3dd251d4b0e29792c30b514f2e2178444a79316bc10482c305094f1e8a78e2f082645629e2cdff21ba104c86f53c38f221b7c12953c181b60bd29dfc753241e0bc29dec4b909ea355a9ddc61b0c6d4ee6991851ca76f084417a53b58d9a4ece3ae84789e6b16fc2e74f259e6a3c940b48e6aa7631ee437a932ca75f15349d6c78d0df14ea616b82f2a57b4af432853a7840e47968f2931ca74b182432e53a38a4e15329cfc45708f54e7623d939b85e64e3e37e875e8e1b1e7c38653498f5a1e342a5503fa07e167a80bd3970c4d3cde32187829d4b196c9a44e939d264e3c79b816b1d493a4e7499016a73318949cbc6790f854e5616c921ea72700cc03b93710f554e460ef83a8a4bf497c3a94f27a53a11e2749cf2702da3a4a9c7c16702d239b2756c16b1d594e3615981f504854e1e93a80faa6fb0ab49ba427d8dea1e0c13e82f6a6f307ec0fe8604a6ef46a425785070eda1df428e537583da090a9b9c06303ca197a9b7c3a505a54db622583b90ad6101a9b4c56b08094d8e0618c6aa6bb020422481d6a6b702cc05c8d7ea6a706ec1a4815aa69f16641365345836a02b29a1c2ab050e4d060f7826aa67f0e4439087230dea1eec8d7533da376189a998c5270aa14cbe11c80189eb70a7c1518f5aa657132c2135327834a030c0a15325855e0df2991c7810f654c6e057803303c205940435319a1ae443405b844b18d530de0218c36a62b0ad405653138572090234fc41708ee1a7c03b5311817a030c730469f8d3e0392984c0d502c54c1e331867e98d70184635530380b2155c110530180b200ba29bc53725ff187c30252fd8372033c08452a9833e4aa408052fb8692481a97ac4f30a361df43bf87570f7611ec2ea8624a5e7483c39152eb8a06024c0cc52e9855e0e1a971c5250a994b7622a84a708f54b6e3c98786a5af149496d52d58c3a165431b52cd8192056a964c2b507094b162328488a5870adc8fb52c187960daa95ec6c302ed4aee323865ca573181c8e652b78bf21972959c6350be6156a958c5951e0d4a963af92a385ae4a8637e82f0a53b1d743d9529789da1472949c4f908ca122a948c5ab1ac54a3e3ab87890a96177c23c528d88ca123a945c6450cb94a1e27d809302a2065a942c46525070fac24752818f5a1e7c2d0527d87d61572930c4ab24c211ea93bc52f0b5149ce27d842f09c1499627e9264a4d31b043d952678efa146a932c15109c5498e299802ea4c31d743e08624a4bf1d6423d5253856a0e0a928c7b90c494916079848ea42714cc298802e9aab13d46aa51fb896a11ec06d819923e3071c29051db88ca13828ecc2cd015947061a8865c9a8313bc6a051b799560e428dac0ef091544fe0708176a2471b9c141503f8f3e1eb27f1d2ef0d753e9609481929f3b19442e886249e0f14bc2ad4efb8f92) (q (ReplayFast.packedGroup 6 0x15ac12580b90fb64fe2721c0c50b9a0e147218f31097212cc44f4f3180d6019c7048e1b049650fa721c38501de13fc7988e4307ae203425c862b08421d163a287c0901b20340e7887a9c87029c033848908ca144472a84111c853cc627f94190c161974054802527a63c461aa826a8da701fc62540c59e2203140948f6e818b3cc479e8413082a031431587b90f821bd43c0851f0a3613b43698f3383fe0bda369c06b0ac6171c2e68d0d05ee02d4035806900ba00dc36990f7221a3f3421a82a3033e01d48818d310cf91b4e7998ffb201a10d4227856b200e4fb41dc84270e921b4a686c06b00d2435c89391391fb2429421a844f054e44cc613c0810f95234e1528012818b3cf420a84131e623c447b7838500d6009468688d3018a3d046138f478aae34a27a0c5c72315343603580250b1e34a4613c82f0ac7158c12682510b9a435a2b1d09b049e173485240c5889e16c41c287e5082a104c03583ff0ad6158c2b390f70b9a10d486b9103054601ac86b80b700d23f34686805d0242418c0cf92a926320b5c0628c2705e53cf61c294211e620e14036806b21fa1734896824f105e01b403590fd0b9a44b403490010c561ee43e086f50f02147c799c7b105fe0bca791c4151e453cc67888f6f1e620e14a10806d02524652798c4151ede3c440948f2390c2467278fc8d325ea18ac44d87c101de1e0440484f50a353c467888f1990c23e6278bc6f505ed162e053806d0a2a3e222c3c58b0be6161a788c38500da3c442e38f8d284201b42e68f61016e3c640ff8f171e3e196c2208e71053609dc4254f1f80da17347b0806b1ea6093c78f4f17806e01ac0368f53054e01a478b805d0c561f043c0851f0a36067c27a93890cfa19fc69892df1f0a021c790c4391ce13c7e417862b0f7e1f043a187810832146c1eb84f309da206c94688209e3301ac0368f530b9a3d8412780691e2e20bc31587b90f821bd43c0851f0f620bfc1784f119ede506420984150dd633d6013801b0c1618241f98c808dd717342e3806b0036009467a8f511f063d7c22780b7049e3c4478c8f7d086e10e432e93d31cde0d4c1a8807d23be1bac13b821b1e8d3c660358f510ad60a9c22780691e2a02a4053805d0046009404083b90e9e1664136827506a2496432e8859034a140c0ae8f289e2301ac7a88f830ad60a9c22780a9004a3c447be83b9289a1d3a788c06b1ea217340548025086e10e432e8e6f00fa3c8267ac5cd086a10fc21e865d1e323c447918f8f1ce63e4c03e844f1e3e04bc67a4f239e3202a40128081088e3c861358f1f814e0174011827506b20d540ad81e10dd63ccc7348f691e4600cc1538c4a8dd701a402e80b7049e0a7c92c82c70dd64b7c3d58e63033e397a788c0a700d601a402e80231e9a3c447aa8e67016e3d6c22380331e3e09d41ac8355013a056c0f081a5033e404a78fc0a9004a09aa78cc0a700d601741a98351069e078467a8f311e9a3d547338f5b0102111c0198c4b068e3c8267ac06900ba33d478f8f691e823e4c73d80b7049e0a7c0cf8081088e00cc94d4cf580d2019c02e844f22b633d479e8f191ec639cc0cf824f00fa00cc7ba515b8ad60a9c22780a9004a0ee49a7874e9eeb01d497b93e49edf5064054806d00d600948ad8f6d18f23d3c2098f6b1ee610d421e85c71ede19747ba844707720a9c2b5874f0b3209cc1a8826ca2b7510c09194190152029c036806b004a5124a258d3521c6454c20985c72292458c21a843d0cba113c153856b22b6061c1dc81e10e9e0d3ca26c59904e5512e1c29420a893458420a9156a88701a4033813b070a01b426084852886511e8a6841322ad510e03585cd288e50ec2099442a88f019c03685c7278e173405394450a2a452aa22c06d00d601a402e84130072437c7f09073222a0a9c05a819f00ea19f433f86851a624b7c3789151059610e40e780871dc9510e86e9441849e444a60dc0270036306aa01c87f280550fe41792f510354fee9fd8011080d50f60c58094a87701b403590df27fe17348ab54398046006c0c180f4a86f1214260543581ca50ce23884c0a863155c9fe542f80fa00cc043868b0d0e4bdc95381d700ea08ac07d51a182da468280dd42f203605ac754542f82da059c74b542d8cba05940c480871df9127e2f185d7093d50ae27d8754a85313fc9415427885e16a2a12c29705a5508e18082a52551508625c84ad1159507e2328510a83b0e14260541b8772109a9b1c1a526c51d56053802302ba4f7c0b1436188ae11e43aa921725de13440b384cd03a60d8419d5419814e019c32394178a261bb2a0ac7b928271bd41785411841a4c729d8d3b10c55365ea048d991af205a46cb5409a81235fc0b58dc8a81305b40b38d7ca80f08442d78552a343021c648cc9101c9459e03380691b7206940cf8dcd1bb605fc8ef50ff854e0a7c71785c91c2101e600b800500f1400e1a994089fcf115491f4fcf86aa0b441d748798b2621e2724c61d066218da62bc2d718ad341e2ca83f291b3125c7db48cf8766341a466c06d00d6019c7028887a132094486a48839106221425488a69107129c2598882870b21841c2485d8496093470d4819a75a0bc240ac06d00ce39642b58e468e070d5c42c4385910e0cd4381881900d644240349009115e233444380a9014e0ccc42e88150602) (ReplayFast.packedGroup 6 0x61c3d88da100ce38b460d81230b8e17346f787db1bb51f76a1c865c8f630314226843f086a01ac034805d0f6245747f490e71dd602040d6849b015e1f7400191188fbb01ac87380691fd210d48ae805d0b9645a41538f6326d91ec6013801b060a0fcc1eb8187094a306c2ca85cd2806206c41788250c5613cc430430580ce061c062806d00d601a42428da11eda3c4c7a78f730b9a20547ae4187830e0c143d8843d00da019c3e5c7cb1c4a105c8a247cb882a104471147b1860a061c03680671c52454c21e841322910ff63088624860b061c0348067087a13fc28183fd0f620c1409a833523bd1ec603680671b4e3e1c2098f7e87fb3d540c343059106227c4484187984a03140c38305011602a4053806d00d601a440f83fd1f0e44b46ac900121fa02dc127829f0cba06b4090908b0f62004c17c9171072a0d041be43fd9152171c40f808b0826462c375812118660ff4226806b00d200947e690f7221a418c24d8f4705461f742b187cb21350ff605b841300d20174012824f102a3ecc7fd81a31e8e10fc7e08e89006e0ff2619c41300da01ac0128d0120da3d1c2b18d0c800702dc127829f03ae31ac33e800300e922a640f806b00d222a489b910b102a402a454c81f00da01ac034805d225a400487e93f9016e06b4127829f086a10fc8c78efd26ba00cc43cc67d00e9207e036841510f2229c40f85191f1604848474879882a01b40358069092a12b47eb8e431f95207e036806b114e309c28c8f5302424182182c18700da3094062806b00d20c148a98fe521c6445c40ac49b049e207a182c06d018a01ac03484151fc2437c9ff8495103d061e062806d00d6019c7cb8305077e38946ff8e29183a124c716806900ce229c32e813b0972061c45691df247221e2182cf97184a03140358067060a048440a8493283e229c61385191bad2056036806900ce50da182c06d00d2019c70d8e471b8211340d6849b1cae1f74033806b1c1230cc0348dc100da391c02e85c70242396440a8de5115202e438c83051159456e03680670da219727cbc0c500da01ac03480671b4636846ca8d9d1b4e126c6d58c27914e12e4456833310f130960338c25184e17346d54c27984a309c20a85cd1f2d309e03685cd1f1530960628c2500da506498c806d00d601a4012915b024217342e58587184e1054885900b233e126c2b588a8984f01b49fc843500da01ac0349199218a4404802908f23221144153824d184d5066036806900ce506409085cd0b96508472394379b7a378424a8519114d5086035806d0b0e01a4033941f1b82382440a849b1151507e0338493114e14646f4541980ce173471653f9a306105c8ca4c2580da4fe47ba8c250b9a4624a06cd59082e35328c4c413082a46229fccf190cb94e7e24d88a6a6331734a2452f58ad64fb292cc5af04220bdc2a9d3ad0aa5462e7ba8d4ea2b70a4c3d3489f896212a444f5099a24e02dc036806b21323b1c01b8c0d84ee30343d55127857e093c46650138356004a803c35102b5391672584111c890ff614f81e504ee0ff27c9c01b28790ff604e808907fa1a2c9828236984b01b40338c31185210446124f8fa5ca4ea27c1c74308413dd6013801b0c1618241f94f1980d6019c013868f014b029436b48c389de4e7a2c5cc8d271103160628f750b163e3c461458b818a162c7ba8f191f263e0c0358067200e37fc2e6858f1c22209412593fd1bdd401e78c81290b153e4e7c18067025238b27c1c38500da3e0c0949437288d3e0e013801b1f0612142c783f29f07104c0358825025243742e694409e333dd4062858b1e3210547c48f831e453c6605380671e32145472a4f8f87fe229a7bec06b1ef93e26209806b231243dc2e68e4319f13dd60628385118e01b403580671eea225425b941d1c8e43f48ca85cd1c8644b27bacf8f0b163e242528f75018a0e14463806d00d601a40948123288e437c7f09073114e173430891150c4a3da43d84f8f8b163e240368067025238927c4cf75014e01b478c919309fe507c2444f8380d600947a38f7d8ac620927bac0c5070a231c1eb8f1908321d043a186f50f7e18947b7c5d705e53c6606283851e32231a7b4c7b90dea4ea278cc4b1114d21863dc875708fd162e2c58f1910c2105420980c519ea019c349806b0dd617347a78f5d1c87093c41243bd86a619721ddc07d010235e421d8da4860b15ac1538737259e101c00a83bd07764be418282ff1b53189433987b690c3019c43040c580ce0314721886190c236a27adc06900ce36540cf806b1b3a01b46d1805d0b9a171c6cf8dad1eb602e4227856b1ec6101c008801518d53d8e39c92cf23d61cdc00680fc9c87512c062806d00ce390c71281291c8d390e1c294211c853c7e37c933704a9390e1c280c51c8601ac0338f631bfe37bc71685c71c5e15ac78f858f27f93d8e06280670252218472a4f318a4e16ac2a64e43818a0e14721942100ce3cc471481231bb53cc609481211bc9390e062838500d6019c7218f310b9638b47068e1d049620bc25c81291cad3d7e296855a9e63019c2e78e2d28320e1409480671e623d5461c865c9eab008c00d84ff0a0603d2798c3a101520b4c798835910193cf6a068e0c9e63019c25c8e569c8703142e385cd1c8604a43edc06b00d2019c6ff8db91c5e38440f2819f089e))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec21e815d20361f643fa8c0707b2312434588831e02173476c824f0fcd312605a803500da01a402e92f700ea064460990050b9a3f5a609d2a7017a131c1148666980f02a4053806d00d23bd47fb9041110602f4609868b22d64a9c675486791064dc40c8480581b601b403486090cae3dd464f8d4d18ba066405e816d23420f74402480d80da10fc220915b0c16181c6a68417098235623fec30500da019c36880c500d634143fe8c171d8d1ff6034806d00d63f2c05e8d05016a00d403386d102da220c8d0868b0d1a11c49538c070d96102487e81d509820e14283865d10b2140c3fe43bd860a031405a80350152029c036806b00d2017400d8025077a219c64c85cd101a3f2c76390d502da220c84c81d30d160e241c592a7043643ac263835118d920362e6806d00d23434a1d824f049a233476c8fd7101a4ff413a83550b2a312468f4d0d816a00d405480a700da01a402e80750cfa19fc342929f028e4b7c37888831d0e3b6426387c7053e0b2c17c8eef07120df41a183391b293266036806b22020ef418280c5016a00d464c80750cfa19fc0a392df110601b46868339068e36562668e969a1b02a4053806d00460094135835902b6406c3f34c9980da50ec127824d101a44c414990c4901b196c32c806d00ce1b446178c3b21450ef618280c5016a00d41de8c990d061b2c0e98389077a036c05480251a1a20343f392eb1b170d4c135480d8cb6196403680670da220344664d0d81525092466d12700da233467ac24d2145326632d865900da019c36880a900ea50ec4068c99198e509264cd12700da3262433c305018a02d401a86c925ee01d436392df00da019c36886590cb6219c68c8275287630ec6179127193323349c490a2985f006c6174c3b8152331c169486780da01ac76381911db2173478043bd82ca006c1488094860b019c03680691b7a0314712830510ce37840cf80bd01fa1ab437886a700ce01b46f083bd187600ec0218d8b087e38fa61dd2df00ce01b44418d8b0036025413a806b00da019c7028c3b051637cc70b824b053e02e4163488382da220a61dc01b27090ef6033806d18521b4406d80a9004a4bac28183bd04d5229601d88838162021a433c06d00ce219c0978e4690cf220c033806d00d2129406d80a7004633d461d8d8b10ce373c0ae817d0269219e033806d01b633d461d8d8b18521b4400d8c99012a1fe422088a5028247044334c9980ce01b40348c3b1b16129406d813500ce01b461486d1065530ee033806d00d236f405e8d0d1b9e069461d8c989a1b00ec033806d00d236f405e806b1c0a029c011815d02c60594072869d253e33ac1a48e3299eb12949498890993300ec0b580e4991b1a8435a4c4d814e008c0bf834302b523260b68c98901b006c0128c4d04351f9601d873f81624682182c0c500ce01b40348dbd017a01ac7028e2518521b4402e83051c8e04bc6f0819f1192323431985c70b9a107c2608e4d1c2e1d0439f874309fe0a9c05c86f50ec21efc32e862b0fca203417c866d105e1144125849f05e12036035806d00ce38140348dbd0152029c42f83011c660e54454880c991b019c0368e4a8fbf1564375c5ff091d0c1624a8187895a12c41c288c6818b01b403380c5030e1bac18287df191a019c0948daa991b01a4033812f025236546cc849b1eb50c163758305018a01b4035806900ce01741df8c1d1b4238946ff8db91c46113471681ad09360ecc2e385cd278e38442b584070e7a32346c384410cba0a447c94c8d80fa0a7c05986608fbf04a46d147dd8a0a029c0348067004e008c32386950d1e491c24d87a911491bae0c3806d00d61bac3ee90df02523d4a3eec6eb030e1f743ef806d025e04a479d48b98a06123a3efc6eb030e01b47b6812320e51f7645c80390dd60c140c380c500da01740e380b503461f74a23943b0b8e173403a9159288a19f422882a70fbe075a3eec1a3016a01b402e81291f161f742e385cd1f1a3d84228824f00ea19f49ae81d71f0a01f47904c33991a01d2612c277011122e603683050dd645140c381291ef522a61a9837c913f14b42ac48618f7e18aa40fc29f18951bae20980c5089a0c140c3806d00d6019c02e881f035a126c375944721ba171c2e693c7222615ac05b824f27f6000a375c187060a104c2528129011633d43758f80903f01a47ef81291e290eee2e69112860b0c140c3812907751d160348067034606b46d843bb80ce1a4c3a283051eea0f5c0c384a5018a01a41dd849b1b2a1bac78e43bb80ce1a4c0628745060a3dd41eb8187094a0eec375881e904b02a46638cb705a520862ab821e903f0eec226806b00d201747ac8f1d086a10fc0d68f911cf202041dc881f26da3e6c2e580031ecd207e05780a9004a1cd43a492df08521eac40ac59904ea09b21ddc067089a01a46ca83bb086a10fc0d68da51af236ac033806b1b3a01742e385cd1b5a367c9b692cf27c91f76035806d1ea60a7c1538f610b923e323d8c0a70046058c1a9815c8e8b061c0628505060a01b409484351f0a1ec47ba843d0902138425f83d7094a1f7445c862b0e8a10623eec06d00ce1b4426587551e551ec609484c100da18cc7c543059eea03140368067077e10f418284350f623db43ee806d28764544282903709ca132c41047db8dfa0bda3d8c30500ce) (ReplayFast.packedGroup 6 0x147a2dbc06b00d2019c60d8563103613cc8f88134877b03141198305006a105405e80db00d2019c453862b026a1f040e387810a3e148440684f309ea323c353423384660c1424b88ae877710e46c44233818a036c0348067046604d211ec395100908ce0338c3100d63824371809b018a08cc1ce83a31c6e1974180832f03be13fc42980e10fd908ce03380a703c2317461886e30152009432e83591b1508c62fa860306590626371865c8137026c11881890d5e1cf418280671c460ecc71680691b7201ac6ff80a700da171c9e3844f0ad6101c24d85151c550626182806700da08c404d8e2d0ffa171c9e3844f0b9a38440358dff21fe01a46dc80c5017a33ac7108e23008630741df80a700ba06246c3807d046602cc21b865d0732459c0f081d702ca32e20c4c4410cba06241cc91de84670c14033809b1c4e111c04080c50462388c02183b31c5a01a46dc80bd00d637fc60e83bf00ba020c11984450cb643fc2e687d91c22373405981a526fd08c6062806700d2026c6dc80bd00d637fc60e83bf060a017421f8d87007610d421e8e27088e0ee41138ddb04661a9c67582311c4206946e68c4d0cb908ce03e806b00ce37fc054805d004a1d2496f8663085207942cc8def04da09d4143808901663842118c09b00ce0174062806b1bfe01a46dc8c1d087e361c18284351c4e111c1dc82271bb602f467580fd1c42125c24d8e291c560e148e984c108ca34ac6268858844f00ec03e80bd033e220c058868b0d0e4a9c33381d7046203ea04dc06d013602bc1139447087e3baa113c09b016e02bc18284130b9a444c21f8ed28137031404d8305082601b40358227288e43740c883ba844f031401a809b00ea089c2e694312805089e7ba8227086a4572113c3050136031403590e7032244649c490b500d23fa405e803500ea019c1df805d0102111c1dc82270d4e33ac8a1823320f2131c0cf8c1304561cda119c0a9014e0e7c0f08c5d239a0b4a113c0691fd201ac87380a900ba198c11482270cda0a1c0cf81ab05a641e41cf914281370c140628035015201b4012867d0cfe1ca496f809b288e10d421f915d1dd6111c1dc8429102a022204dc5b70ffa19fc96f867d0e8e031401a8305015201ac0348025087e026c7e38e830b8e17347f580891fa6113c2b582a30779026e7ba867f24e219f494f80c5006a0c1403383bf00d601a405e8821086a10f432e88a901fa03fc04d80a1034a08cc81c8c4d047908ce33e87290e6619fc03383bf00d601741dc8427080e198c26182330eaa409a454c0c5017a0c1401a80a9004a126c1c284c108e203940b291df069e3c42410c067018a036c0348138901b06b424d80fc8b6f0c14209806b21ba1a14378867d0e8e02a40368067004a171c2e693c72226113c2b582a3049e0b1c1dec8150b6d0c1606280a700da01ac03386d1060a00d41de880d1a5e437c41094470b8e50ec2e69159222a0a8c05b81910cfe1a1496f86f105960e240f08c5d02ca197404381891dc92086036880d22ae03144068305077a00d403680a7087e171c772943b0b9a45640578075222a0a8c33f868525be1bc41658389263520361de8305018a01b46248c99104244c4036843f1db202bc03590d5101a19fc9c4943121452036057806d00d23f5c03590d5006a008c96f8087286205940b588cd214640c44068ccb26a60c0488e482199320ef40628305087e208405e80a700da01ac4548f012202064433e867f253e4b7c6759175073a4c6a454c821189222a4a1888cc915310f405e80b71eea00d403680670da202a405380750cfa19fc94f92df2862426414f8ceb1a023bbc75c839d1996078417c88a90cb934060368025010e02240b58c2504ea340497d9022904302dc01a806d00d601a400d80251f96093c03a90050cfe4b7c21f8e87011209d413b88211f7d341613b80849a0301b40348fbf217202f46754c99877a0c1464c80c499db0f7425491809933312464c839d00da01ac034812f1a0202dc68284171fee43cc676916a9a0b02dc036806b00d2400487e917119db093c14f90129933312401a806d00d604bc68080b7281a326487e81910cfe4b7c03680670da2477c62e942c993302dc01a806d00ce1b44035841721e6064433f92df23be31740b2865d010e062477a4c49993217346244c9f852630ba64cc3a518ba01b403386d1014e19740f0835901524dba636c1ab11a53176053850303c131260368d5c877b01b41de8c4920d601b42e6908e989303140368069077a3ec405e806b20c20c1401181910cfa4a7c675907d1892059462e9353203531760628305077a01b4624816500d641840c886850de20a7c12780b7003633b404a4c4980da01a47d880bd00d641840c8867d0cfe49c496f80b7006a0394624908107b2021c754938320a64dcc040843921113126036843f010e3aa2603c19f017a02d401a805d0cfa19fc341929f03ae49c4365840901ca07542388509283920360368023053e0a949a9911c900b02a4053834306f91ff606280db00d2019c09947e7814e008c00d8185200e02521dec0a9014e01b403483bd033e06740d08fe11f423fbc3f383950feb0d0c1c147e7877a067c034806d033a3e84034806d193e019c36887d9a85619721dec305018a02d401a80a700da008c1de87fd101a20148ad84ff0a06)) (q (ReplayFast.packedGroup 6 0x1ac033805d004a0df46f18e071c8238640cf83b3008602e414f823d0d664b7c33181e51bea159497d826b1ba20ce40b393268acb09d41478d191b1910261a091f686fb026c20483050466003c09780c50152029c033805d088e0ee42b283950fb21f9c3fc837d05f21ff435384c715de37223fec749085216640548025052209b23fcc65900360d449f047d98cb6111236bc19f017231aa341c21b0ab91596182809b081208cc007812f018a019c2b284450cae140c27d84ff0eaa5024341838509361fe2341c4c1046516de033940900d601746eb8dd91bd237249ad829f0c66069416345658882197429ec60b0c0e1302204c0a9014e4c2c03d436180ce009c04083610d1e1b5a1b0c40906c202040338441087214f2204c361010201f40338c010d2236341fcc4370cb90d8603f807d0152029c0338023004a0d846be834704d60d640ad436180fe020403387e70872374211ec6a7047a4dfa163c0bd03ae1a74a1a42978d921b1495381d7047b0fec07e409f801e08cc04d8305013e0312114d1ed080d027e78c812f00da01ac03385cd1872172c2c38e5d013e196c42c87550a061104a0488090ad6383204fc0670b9a30e42e5806b00da161c097808b1e32036c32e809f097e0e142db849b18764bac07087f8813f3c640338c39198e30ec0338275052e0cdc17c8d1f1b21022e03385cd1bd1003e119809b025e0c140628413001e027c21f908501161734834408b80d6022c21f905f19a6017405b8191053e19f42e384410872197484390830fce34c40d29018813f003c1828413018a00d4119809b025e01ac04f906520be3a7ca1880af2096173482d82511819027e00783050826031401a8233013604bc05e8229013e1734842409f811604bc02e8f75087a173475780af013e415c32e8293187508a60078233013604bc18280c5045208f405780b71d4108f621a812f047a00d405e805d1d4241bc04f9431209908f601a80bd0322093c14f867d0d0a1bc4163823d1d5e3aaca18808107724dcc74e423d84ea02f40c8867d253e33ac33f92df006a01740118025013e021c0b2816b047a50c480f92fb20fd08f68289353202108a60078305082608cc04d812f20d2093c418400f860a104c0628035017a017405a819f045210f422084370aca003c1fc8ed7224a05b4223942e845302d41828413018a00d40458233013602a402e802506c2003c114843f087208f42e685cb1aa646148c6865d088e0ee42b582a70e9e0a5c9a7423d887210fc0cf80c5017a0c1402e91291a2e44942e3865d0102111c1dc912b0fce0a9c817866d26fe075c0b3830105fe198c0f28c5a8453017400780b5082600d405e823d07f23b5c114809f21410fe60cf80b5017a17342e58ef9231a05b4227942e847b017400780b5006a022c7ba823d0d4e47ac96f868311064e241fc85cd0cba30ec1498ebc87f33b7ca188eb2847b10d47ba805d001e022c05e80a7101a131c2048ceb070a0be41fb83fb0982089c24083f90a22139c32e87d9047a3b523ecc5cd198e201477943f99e1a173476e4361860a104c06282330136067c05a8035094a02f4035805d07f2159421a88150fb23b3c882816d05c3220c8d0844707721a2c343868d254e199c0a3872903ae1b2c40684c705c2109c0ea84ed06c11f6621a8f75033e02d401a808b017a01ac31985c70b9a197440d87d91d8250cc8d047d980d6205405a80350ffa1f6240dc44f088e441a40ac07d01023b223fec0a900d6009c00d802505420a8c8788ed123420d04238827324ee0fca3ecc0b5006a01ac02e937f0e6e4b7c97b8883286201d41288eb08acb01ac02e90f91d8a171c2e6807d110643ec8698687089e0a8c0eb43f9833e02d401a808b017a01ac02e843f087243e468190f50c66171c412865d0102111c87d90d30fce0a8c814937f02ce1f62007c19f016a02f40c8824f053e19f497b929f24da10241ff83fb001d08a60b6807d03fe02d401a805d003600941fc807504521a9c96f8565010908a60cf80b5006a02f42638409045608a41fb83fb0cc91f66938943487f305b403e819f016a017433e8683180e4a7c365829f054a131c44481d2813f01f40f2809f27120fdc983409f83ca093403e80af271219f494f926d26e603f41fc809f046d1d1e3ab84788b6f22441ff889a877b11bc30243a382da059c74c4233818a08cc1828413006a105405e809b01b6029c035806900ce009c00d83bd0746126c40686a7115a04d4938833503c221dc0b280e510ae11c48858d0721ed0e8e18283bd0b6e08cc20a80c50136036c0348067070a04d40e3851f0f0a1c9c1d18385082a104c8c5808b0cba01ac62e843d073a0cbc87b916d0602217a1d1c1c7014e0e8c43d81e106b2212c9b2882e8b6f231c9cf8384877b0c1411984150826462c062808b0136036c053806900ce0ef47c48135087a16dc32e83a303c20d4c315886d0f720b6437a82f103fe3df22dbc305077a4e7c7918232877b0c141198415018a02f4035805d0c561f043c083bd2312442c21a843f23363c2c22383b9015e089c28f8521035a13d4a1743bd818a08cc1828413082a01ac2e683bd19f243dc7a08191053e113c2b5867d0e8e16ea1dec3050466105431587c10f02031406d80a700d6017421f85b7252614441de83f709360fec8848f09044e) (q (ReplayFast.packedGroup 6 0x16bc97147fd855a091a3fcc029003a08823fac34d06a2482a3f3c30d04891f660f682448f63180c1944079994204f2003c079000d1dae02a80f4894712ac22a84a287470e8c756901c8eab187c29685828b6f00cc2db423583ca0a9411a421f83de087a3a3c46509c51d160de92cc8e7f18141e48539005d1a562bb836a8d0b07d490245b7815e30422b2c0d709be058a1ddc887049e33d21c2c4dd0a250d8629d842d0b510c161828207041a241a182c8df042223ba0c3c035016e01d2062c2ad0485026e30785250ed6189a045c2d72385003e2b593ea801701ac03480c5060a026c007800b0116105401a84131f9a3fec805843f0b9a3a247ec80af049e171c806856b28623f046128c7727d9022e034806700d637046da8dc5184e124c0c3400b80d2019c007809b060a002c0458361025e36c21b0c41306c201a4097843d1f5d022e005806900ce003c34a8305018a022c01a8413070a0eec32e838500d2019c34a806b00ba13ec3aa843d086e3f247fe8e851f3e3fe42e6807d088e207c7ea43bb88820d8620983850ac9022e062800f00d2019c0458d7b02da00ec604800b0d2a0c14054802511061a1c0a3872906c210f427d84371b761d546df83b31b5e111c21480bf033a050c2cc85b686c3019c0348c0907750b8628181988117003c005806700d2302434a8c168017003c04d8305018a029c035806900ce04bc04583d70826010c6da8db11b8a17342e38db71b8e02e414f844f05c21f9c21c8daf1b7e02fc0b3819d0016132c26185131b850b86033806900d636d42e68db7053e36c405c82e10cb601746bd844502da312c1b08daf0e8a1ec426e8dc28117026c097806900ce003c18280c5015200940458db11b7610fc21a8d7b1b7e00ec0b684470772220c34381470e52109c21484c30b321ec46d780bf033a050c2dbc33904e506460b68d04811700d4034806b025e16dc21f81911f523ed473e85cd286202bc7d58fa704a209dc14f808a832301a421f803500d602d43428e8b1fa2220c34592f7271206447e18c9f1fb91a16034843f00d61734a1885c70d0a1cfc12682511f891cfe05a803500d601a403a867d0cfe49b496f88831d024bd47464685806a01ac0348e7f1f6e219c7dc45b780d204bc054806b1f5e3f247fe80b50b9a171c7ea8fff049e06442b5867d0d0a49b437893ed0f8e3ef42048fec8acb01a403383bb8d2a19721c2c0691eea32721bec24f053e4a6a1b0c06700d201ac6da805d0b9a36dc14f937f25be34140428db304ea30ba170c0a900d2019c012807d00fe35ec6d78291068e09aa163c4ff091d08f6277845708f108ce3ab877d0a41028e3dc84ef08ae1d1a04fc03b1191022e9558c24801f08cc062809b060a003c04f82c7025e0b841b0801b004e0fcc23880bd00d6019c01d808b0e7e375a045c083014e019c02e80a31bc6111c1be808b1bb24d6c11e81ad0a2a379a1bec29f054e37642e58dea85c30df41eb812f00ce01741f582e10b9a0e140518de8872b4c8c290438580d6019c70642e1807601f425280bd00d6019c02e83851bae381c0cf816d01620b821c2c08300ce01740518dd91bc64d6c14f8447047a06b4a0e423d80ba028c01d808300fa02f403380230cda08f418092df1bba021c0b293532811028e01d807d017a067c05880a311050df60978361817a029c035806700ba10fc6c68d7f1b06020422383b9033e0d846c280b9053e1b5c11e849b0e92363c66f842686c3019c21f85cd1b210b1e21a809e81471a2c96f92a7047a03f405183f7044d0a5e26e815c813f003c119809b025e031405e830500d6019c02e809f06c20df414b8565033e10e41638e031c2a362414f80b902da229496f823c858f10e40cf80bd00ce01741d980430b6e14141c282c701460264227823d25be220c6c885c71b250b1e21c819f017a01ac033805d0fb2360c6c28c01053e02e41dd866d058e0e5417c880528111f660cf806b00ce01740b680b1044e0b1c7068dfd05461ff22dbc043076601ac033805d0b6e126c1fd8d8f044e382a2dbc19f017a01ac03380fd0d4e4b7c4418d831b0a363c14f844d0dad159614b80671bbe010c0338c0f1bd20eec1ca80a9014e171c21c8deb089e1fd42db43bb804e1a3c1fc4297817a019c02e83bb07661f6405180a10132113c1fd829701fa1ab413787f9101215946f485c71bd520260338e1d0b8e387a2b2c06b00ce159470687fd8b8e383a3fcc0671c76171c71e4565814e019c011838b06020d9c0e9833902ca05b40b3815b087235f21ddc0bd00d6019c02e8e031bbe3854718829f033e02e41c5829703a605b41dd437d860a08cc0078361013e026c09780c5017a01ac033805d06fa159422383b90fb2380c6ef8e151c620a7c0cf80b919591f6605e806b00ce017402187d91bae37646ee829f035633ac180866d0d4e4d6c33181e5270637523ecc043017a01ac033805d033e1f647098dfd19d60c0415286a70cda198c05881e51b0a4e0c6f647d9833e02f406d80a700d6019c02e80b90fb23834700863307160a8436b82970936074c705816d098214446c1844125191f6605c819f017a029c02e829f0cda1b5c24d851510551596035806700ba378c7038e191c6a067c05c829f06023944336844f0b8e394a1bec3050466003c1b0809f013604bc06280bd0152) (ReplayFast.packedGroup 6 0x6e4067815c999312d46ab4c0d8c4a1ee437a87571819331e9c7847a998b46a490c8824997f50543154cbd82ba4fca65cc7b90c4d32ce3c187530f72483c7b78626995b16442968c949957073c0bc489f8b22227a650d29d08f9327664e87c8993f18cc6ed4c9da42e46a45e34c9996ae26445d78233178d325630d8582991f483c17b4c878de60bc263eca1b041a2fda5adc4af09722d6a63bcf170f7107362839192804f006c0e68c77086e009a58ed2f30725009e219802723b200ac01080f5163a0d4412d8649187e19742f791d527e60dec9e68b6799922d9a0e6c01b086600ac01080f506a219240ae81b9036231f40e64c838b56149c1644c81872632ac3134c7d886e30fa63bc01b04be0d4432484390536313c639c60907f1304e22a8c1298b716ac5a24c4f886630ce010822096cf0cdc0994b1d86a2096c1688433004e00ac58e84370c9202b48f783730bde4fca58ec34902ba06c41d5401b8296006a26fc45516cd01e603c813a8297024c1ac842b084630ec58e813f029e052c26f8c4f04e630bc155829b03fe08646198c5918222bea619cc5915fd2c7627d8c3289bf10ac61d809306b213ec3238423027e053c0a58c4f04e630bc155829b03fe015410c91cd0c0e316c97581c7182231645878b1d09be317629092010c55316e5918c599ae6488498e4c4f804a07bc8ec829a987713ec0a88c33a3a2138a00dc4fb0036138c2f685ff18662ebc32384fb084619741468c3b0a7d31361ff856c989716542ad4c3380362dec27d84e308da17fc2f68c330856312c4018c2f03de30ea625c64709f647bc2118c1116a62f044c5823317cd31260708824988b0f748ff4c33803613ec27185ed09f6191c32e835518662d5a61dc4350ab930ce5e38bef132208ce25380e1039e08cc4124c2f84e602a6054802e9843129431c4c1381c22d9a5bdc4fb09c617b432391c096cf18449304af59ed218a2497c75f0dfa4ea2462c1cf112b46dc314480387de022e10c855c80bb483c179401b811613ec323801b19e2307c60d805d0c1219741aa828d0fda07342ca84350abd01762118bef18222f9a00dc08b09f6191c21183510cba182400d8b9718222e6a00dc349011609d421a88af0c1204fc00d805d00ce01ac0368803112a306c07088c49253018495448c98c7e4a02460c32f0645229e25984b516f5137e25984b518222dea1a5c0e108fe4e3c17b4227839e05ca045c43909be13ec215864708460d2c21a808b044e179c2f9865d051a1574450cbaf0a7f18fc4648ba6844f1b7460f8c1b182633c43238227183e306c67886470f8a14fc3f681cd898203568ea813481170d2c36e8c1f086a306c6098cf1087204fc27d842b0c8e09d406a85e70be618348f1865d06aa0a2414687ed0aba022c5b484c1039a30844c5892911be24cc45389348117183430e8c2f11422304610898b1252237c4998911125e18fc2938455011524a62d58990918312cc2538b6516ce230457a48a19142073649480e11e7e3d5c7ca8f771eca3d247c381cd0392018c152824b089a496a617c6311653475409948a18966129c59440d58dba307c60d8c1319e2191c06a82278c1219741aa828d0fda15742af86010b2a228206ac6dd183e306c6098cf109be191c3e287ed0a7e2da4113865926f209cc054802f01aa228619688a0844f1b74323865d23c613046a78c8518c635646858d69194a336403283b3089a089a494c941125223044a24c27898204d229fc6070cba4de429f828904e6164c612c2b70b9d1f1616887c48a7f4de4139853f0152181406a802e984303840e78f3e8f8b0d543e24c1f803e007413980ab02b5228626088a09837032407a4b69896612d42538b6891430cdc09b47ed836207823e2d38b05350d2e21c84fb0c8e09d41a8815906960d2432e88af0bce006c034806b01ea0cb421a88a100da01ac033805d0fda2314070800b0f8923166438c7d190231cc6418c05035e00fc152844d015e02723f6c06b00d231646208c45189e038418087ec8f8b01ac03480670f8a1fb46108c1506023022460c5ab11bd22be12d81570159225646088c5100622542d5863f115d304e15a9353037622f2608c63f119316ac4644c0d88f6301e2f182f291bf190c77d48cd8f761afa464c5272501231e16c8d4a915f038495e48ada65218aa454c3371a69229e31f8d56914b12bc6ab4395839e0e5244dc0b518651d3e225874e912302c464a4889838204223e6c6430f99064605c8190813f02c404f47f58c021fd2251c611094500f601e8c24910f46249fc48838b564f4243dc4fb279521de2279368855f0abc9a2486d80763462417c353250d1f1e05c87c68f8b00cc3e247e789fa20ba3a3c4f90e8d07de0fb87e690cf06f41c24297837a0a5a42fc03b1105215e2d5933090a7070c60f482589e64b723eec1b703c1131e03084c68f5702bc3d5466980fe19143238081197e47d465e9355196619a466285f90be22092368c6470c920584015864502be10cc0dd807a814f029c033806d0da2191c3ee941688130ad420444db837a136a425c2b3237d1e8603e880b0fd61e8440348318ad6001a417c15109c920ae03f8d72904b15ac2c688d690430844141474782a21d1a40fc1ed04811e866b1821122461e8240dc2e3064920561068812901317d431a48058412)))) (q (q (ReplayFast.packedGroup 6 0x1ecc37e875d130613cc4a9859512e238648ff892707ae36b46f34dfd987638543de8c99121e260c4a98993132213cc259863f0b5a19443a98dfd0dfa1eec6ca81ff235d1ef61a984fb02a2138c2ff86030f7a0d342ae82b5087609b40ca80252799326661d84fb1c2a18249e980e1193238d2497c92f104938d627b8b5714922d3431f85ad0f661d74709c8251681326661d84fb1c2a108c64c4dd188aa331e66393a8993318249e98c9917de384c53e4c999c6a326425984a716d532660e780e11ba213dc0b28c989ba313dc31f85ad0ca21ecc361875d02e6374423d4e3594da13dc1194e1986664b525b1c4ab096e2d8a701c61d1c05385670a84fb1c32371c4c84e1d8422052e0a586289c33385427d8c3b1b8e13ec70e8e190b5618fc3d6878d110623f470fc2110d7538764c58dc78c92371a70dc4ab096a259a70cc4f31305357e6a18d5f0c51385661d8e1517ee2a2c10885af01c20bdc07084f7192a0f745c04a0f95022f8c0e78a0f040e4d9497982f69c2b30ec27b84231822108c5428e138c7e13dc2d68753241e0384707c2f30bc223226ccc0e109ee36f46cc8c0c9c1b071c1c94e0b8c0e4f4a703c5931c070ccc31b4e018c1e189a6fec98f1306183c6644deb8422379e16b82f09bc711dc42b4de187a24f6a3edc7db0ca1377e0ff8d949bbb36f453e4dd188a604fc2714dcf895612d45da4dc984220bda1e9c02d00420f4a6e3c35302a2138c6e1c5ed0cb9370695186509b7f0d3c171836f06990f4e1e983c50d0536f625a8dbb81c230326dccdb91b7a2e7a6dcc4f309ee260a61dc01b187636e46dd8dbd89ea258a6ddcb9f1b73006c27b84f31876260a6d8c2d71b4d300e0e78c029b5f4eb417a4c0da73a30326d6c1ff0abd369e0ff82f09b2b14b42c7855a9b1b11b40ac84e29a6308349714c8f841a323a64ac6fb0dfa1d7432885db08f9301e603847c912f164c64a48858c920b8c29b47e38b561e0a3f0c6091a1d1c1e00588848d7718fc349c5270b5619a68f3854c82970b5ca0a401b80361a4c0a587e31a9616cc38381630cd234c20a5c14b0d271aec3f086928d77006c3f0864709f61f8c30491ef0d7621d444b88650fee31ce4158fe31aa91aee408807f00fa44fc35d92ef189f20ac43947e38036108c46d8c1111a11f861a8864918e61f8421c843706a2192400d807d0fc619745bdc5cd18cd1f8e12f8351189e0a6a3f0c3510c9213ec9d28b7b0036108c45787e118221f8a6c4c4ff086a12242338465086536163dc876d2351360e99682f305ae2a626bdcc770c49356e27f860b1a1f19248e04d05a48218aa67cc613159133d6900862498fb2f049bb8bd6985f0f1433d4c1f89fe0fb492248c786aa30fa33dc4bf091107f623284ff09c607f40648435091d07f623284ff09c6228460f842b0c16191c61793790c1a07bc0fe927d027e108c32e828918fa19ec6088d8b16fa2f9c25c88c7163d19ee5ff8b230cf635ca63ec4ff0c360b142e7862d086a12225dbc4b909622eda452c35f1129228632384ff0c164702446c00b1119222e005888a8d4b05046b946998c2222922d9c0ab0d4914fe15a81bb070513263b69266804f04fc6b9401b803614fc36e802723ea108c2d98699114233e42c78d31175e2e545cf8b0316c22eac16c91b30a5634643dc87090f3635cc2d184c91a1d1a6634c8cf517611a662118d051b1a2eb22d9c01b004e0d64049853f0dba47d42118c7d1ab6360c67c858f1a6216cc22b8d7b05b234645f5869916fd35ee58b8af90d3334bc8d945b3a5962c345e98a0317b62dbc16c852b0c1e46cc68c8d7b0f72115422c845b0402082c384879b003231d42d1877b0d32343c2d9850c9b07024c1ac84231b2a36126adcc7d0846356c6c18cf51a6217e44018bf1170612cc6c491d50dc604bc1df4d83884631f46088bf91a0b024c1ac85031a09356e2118bdf19ea361263ec09306b231f45ee84571b0531f663e8cf517fd31f65ee845718f9341661f8d051ab609642198c3326c1356e04985cd109d31f65918bf717de31f45c083dd09664c749c784789a1f356c2b58d0e9b4b077c1d54d9381b60bca6c4c45701260d6428192eb032a036c09f847b243235026bec2d705e914fe00d80271a9635f46c4853f1b25368e9bd86249b3f12bc5c34d9989562ed229fc4230a7e024c1ac84231b2b115c6088be7096a34bc31286111781364e1ac85030c9230fc2118d8a9b1b30445d24d438b56350a6c5cc1117f136266a584231b0b30445eb4d7d8036009c5ee8baf08ae35f404983591b072fbc6bfc4b51a5e18aa6bec3590a06192461f8bfe9af712d431287b91a5e1bd42f182f09ac707640564d4b8a060d6432493a49a6318248e74d2f8a061ee43e087570f0247ea013c01b004e1a4a68cc63f0a56183c3d78cb89a0f190c9ca469388461a4c68c8c11174e1a4c68c842318222f5c4c584231822341c58f4d19975e2f744c884231a0e2c8a686d26f0a9d341e0a08d41243635ca682cd010b9e0aac3524d038eba1e3a680c2b70d491a4e30486dd23ea09d435280ab053a0ad415582b702be10cc015802107a60f1407a91d50aba0a3c14684370cba1a2434986ed25961aac34892ed27561b6401d809c99f310cc1e983c50ab133d62ca8ceb04e60aac6124ceb83fa07bc2ad4cdf865e0e9a669c3271997) (q (ReplayFast.packedGroup 6 0x2c00d888b0e8e29045f74a45930e16bc4854a4196ae2ffc4c88b81039e13d433dc4b918b9002e005801b0cf613fc21983d1185d19ee00d800b086a19ea383c61d097e48f233dc4f908ca19ea29cc2ad0b9d0e5627c846507d619ea005c01b0c1648b400541fd8422370202ec61f0a721812005c01b00ba002c0fe8d5b0e0e28fc2d5863f0ea61e2c1ca83d710ae25de108820d13490e5644584ff0912129451f863f0f92485c2118b5917e20e544bb91a912dd28fe51f8bd109e2260251fc4ed09ea25da51dc60b2459102e2ff85f5081523ee8fc834c80bb006c445805c91d72b4c2768acc919b08344d0488b8c1613fc9e9405d83fa006c005805d0c1648b444548c98c222eca445c01b1ab6222c31f85ab0ea61eec9078e971d06260a457c4ed11d5222e4c184ed12f107f600d8d5b001607f444548a189722d92445c63f08463a245f38bd7150a16b43e4921723522f023f9c60f0c222f120fec1fd09da1fca41dc4ff107303bc24747f39d122f5a205c23f0b1907f67448be680bb006c205800b03fa16ac31f84ff0e0e10d402e470788ce10ca205c00b081514260e78c808817006c30584ff1a1e07f42118e1516a62f9c0e78c7c83fb13c40e4c4f517a5002e00d860b09f24f4c0054173a3761892005c01b08ca13e4271800b081605cc44588ae82e705cc3a38b59132613e41f58465091e036c271813f0c7e2fc411386c30ca216b454641738e8e2fc427a89928017102c00d846509f2138c3a38173001613e41f58465091e036c24484a5121a1d1c0e484f503fa1ee4464862483fb1bd417b890f040e23d20e4c90d03921ee43f9862483931bd417b817794fa081c505400b915e1c1c27a800a82e7102c31f81730036119427c83eb00bb123c06d8489094a355c3a985d700b905ce205801b07d6243423284f9091e036c24484a50e8e138c0ab813f0b5a22840fe88fb147620e441d8a451482490c3dc87bf0f821af43a1878102ee05cc05881c9147e146c056850923460a7468441fd80361d1c0fe48a18b5a006c23284f90e8e138c20583eb121a123c06d8489094a04fc450890f0b5a29f45438227119a490a486c52d0b1e1562464c60f131d1fce3078bea8817006c464840b0e8e264a205c01b114223243f9890d09ea29ec2058b4a93131c5c2c3440b84223a7439084f508164d94504440b842213d40b7817105ee1be420593c9141124363a3898909ea2f923f9c01b0e8e22844648d89121a2d6427c846509c604fc74f8a7b042216ac27c84650c7e1d4c907878b0fe53a7e2d5863f0f661b0411380db091612941ca4d8997f2232600d88c9084636243a3898a9193006c21188c91b1336242528e9e9d3b13e42328e9c9d3f18ac3dc879b1a85232674f88c89d43081c5024e9f89ea2f9a74ec7890dea1fce42b87f305ed232645088c9003538f62d585ad120d383e2d58e3c9193108c74e846509f2383c06d848b094a2322707c63f0ea6483c70748c98c7e232274ec5ab1d3316b45424e97a35e08444874e8d842229f23f9c3d701b6123a005c00b0fe52286450801a9d0712bc4b8473f8c3e1cfa5c6c0db094a122a3cfc4f908ca016402a848e8037006c3cf8bae94b32e9c70f8a6294af295c2768a5892b32e3427684f112b12e365c684f512ad19de33b86268f3f1e7c7418e898c1210dc743c4331a1e0f4a741c01b0f3e3a0c5ca84231d0e13b45cf4e878b5618fc5cf87b30ee246a45c54e858b564cf49e74e8380362e9a706c2bf1c193a0622e8b889cff16bc3c14e7d87ba390672093ce91070f744418e41a7661e3a4ccc211041a26624b9c4f712e536166c28624998b479c9e74bcf83be066200dc01b179e33143038e7c979f006c662879f1c822f3c3048e7da45a26425e7cbf70ceb2f3c5ee8a8b17fe2fbc32085af042212d433a4e5d8dfa46b25e7c4ef09e62f3a6c5c4b307ba11e200dcd8b198a1e7c00d8e150c0e48b44c5890f1c3e25ce27784f312e5006e6c586071a1e13ac00d490d921a387c4c447238f161c8a728c05907e5362e3cf8d8b1ca23852729c60f1aad39466c58cc50f3e394400d84ef1a9625ca728c4f30035393622b8f269b530b5c6d44e47841246f2721c1df0325362e720879f084638fc6c58e3f182218fc5428be70b5a12d4464cd570ba62322720c79f003638fe27784f317a533163cf8e3f1c2a331427b879f1c7e03847204a0f941e2d42720cbdd17ee2a2c32082110b5e1f6a71fc4f70035331627b801b0f3e385427b801b01c21e7c66284f70c7e16ac3a9878b0d76220c1088a52998b108c5eb8be7198a2f026eec4f71bb938f62d68a429c6b179c2f585829c2b0f4c2194dc7840e279a6c6d39b08fd326610689a6939f007c4e74c3b89e6247241ec2d70c2e19ca3dec22f07fe43523cfc7bd0f3e13ec6e389628f3f1ef427d8c990c124f4c61d8d8d0f3e2cec71a84a5107a2ebc5cf863f0b5a37f627a8394907b10ac2ca883d1b5a07fc52c81cf09ea38d425284350a4215643be85f30dea18dc6f3833314451e7e3de8c3b08461e7a6d6c55f0ab60fbc931479f975e298c5cf8bb116c218fc2d684f50f5a4ef43cf85d30b4132663de8c3b1931367e6cf8b9699332ebc5318ba7173e084427a86ba8f7b30ec70a87bd193236b46fe4e358b2a18d42f984350ab136b64878983132216b4279863f0ca2) (ReplayFast.packedGroup 6 0x434443f8e1085db0bb41e44e9995f22c248ff8b028197032c06686049d0f06d41c14e818a061112723c32d064a041c08a810f02c6063a70fc4fd09c1378e19983249b930b6416b8a969b13379c54e4d5f8c120d646a2c645238d2fa6504822f17d1342623684e2996b1fcc3134c5786be315a1b8c3711969320659d936513dd154e2a982f09787054427345b784ee16da5b8c4230b4127c623c845513e12d8e31f8bae94833bdc85e4a3b9eee0a123f3c75d23f91f2622b8e80804b28ec01287c91d061f9c5cb84ef17862f2a3f3c0250f923a0c3f3923117ca2ed42588b708fcf009474187c917c618fc53a85ad24622f945208bb48f933a0c0128bf7004a3a0c3f384ed16c61f245eb4b6389e600947418ba68fcf1f9c31f80251d063a6434c8bc090af0b5c64084a510ae122a012cef90049215e06d921e8e8f1d1c2a64025947600945f78b631a8a215c29385ab1bc600940a88dbf1d6234226a2cd4516c7378c0128b629a8b215c7ba84531bc600940a88dbf1d62149c2d5863f059236a44d84857804a378c42b8b638b5618fc5cf8a7d1c7e1d4c907878b1b91215e6f1802506a605441a6835d16c6215a684c2c913ca12ac4f94b6396c62e7a42bc4fd14fa2d345dd82110c22215a64cc3e5091d29662d78a5890c321842a64c2f89e6278a5e1cfaf1ee9215e99f8d091af5206640c8856804b28ec0124a5984221d4c2a8c78b241e0bdc17880db0bc2154424747e79476378a3e4c4651ee919d62d58f9e83fb12bc6a240259bc63a0c012867509e612d43f38c2f1b1207f41b78a5917ba1e0c3e487b9242e490c1978bc294b312d452c8c991f3929662798e1e83fb36242798a59151607f45714a599b1212d427985271c3e29cc22b8a58985f3a0c3f38de30cea12d4279802502a236fc6178a8b1d822b8a617cf7508a605446df8de3096a13cc31f85271c3e29666d48a2e8fcf16ac61746759d062ebc33a8f8714b119d65d785271f42298c0128de302a236fc56086131c8e27ba012cde3246200946c487e70cea16ac7d54c118846133a3f3cf8714c6387c5d740259bc63a0c01284f3096a1f9c5458c2f1f511f9e6f18025096a13cc1a9815109fa18fc2d5875318221d6421184e70fce114c2828f40804b0d4c0a888fb069a357c560837b0049357e5d7835302a213f417c8f231d0e13945c58423095e357a6f1cde324623a0c5fc4de3a462378c5f84faf8bda48b26f1d231151a48c45ff92311bc62a2478c84f30f5a1e34108885707ba2e0a544c5af0b562a2277cc5ef2459378e9188bb09b9316bc1088dc91bc63be27d5c4b509e622b27d4c2111df13e96394868690c31e344304f9d9f3a18aa6d4c6131b513b0610882d705e21bf47604fa18b5e16ac52f4f9f8c4a3e768dd93a29f37186c2c986369f2f18645dd4f499e921bca7c9c61905ae1b3271fce3f173d3e4604782e09f1313f47c44f8d842232627c4c3530c9230fa7c3c4f309da2e527c2c3352721381e30d8e069f03140c61f455187ae15427bfc4f314ad3df607784bf09153dee1068f68998b18fc6624f778dce1e427bac15106a649947438514971f13cc2768b8e9edf12cc1ee823c9ed3379c9d693a29ecb08447b0c81927452f56320863f17a915be117856e9ebb11f468193ce9eb708449df4e7d896639f263ec4ed18f93d5666b836a9ea7156402c821a9a8b18446a244c989da13242674f49a42e13427a3c053032d3d0623d8d0927713c8e964834c9e4304bc7d24f198c7e2ffa64ec13f19393c5615d82409e270b5c90f4f1183de3aca77dc6090a5a4bfa6c4c63f1b113be676086fd05e217742eb8d569deb17741784ef387ce157255dc6130c1e2aea5adcb5b173d3bbe56b84b315613b6616b8613060d2f4627984ef17a13b5676a8b32871f0b0c1c74ed589722c9a769cab7096e2ab25b4ced516d22d6c7694025804a09940564ed59db22d8c76a4b9389da2e4a76ccb85173a12c45ae4ed7a3c6161a763c4ed1d8d3b565bb84a917713b4e5c484ad16bd3b46309860f15bd1a0e01680210a621a0a763c82d0a0e1322762c1b503250bae1a682e985d20bac0174ec18f863e7275cc43308893ace155826c9d6318443098ac29d5f12fc19a863a9d5b12bc25c8b6a9d57141c26491a8978736fc09f8685105a206c30f8bc2979f03bc5e74ea9894a12426c9c4530bc6364a74fc6110962355a74ec2d505e13a5e2fa84810c693a2610382f08b13478c2c44e878156070c9084e838c1248b26c9cd93091d39360f9821a9b8304fc2694d898c822f72684c0db193b071c0c94c8f840e379a640c6131aad31f63208e4c98ef1c841c94179839e2d940bc4c5d84ee0bda5abc61315c529063088d56941f46f43dc85e128251d1e2eb8818872b036c252801b98ee18aa005c00b1ab6006a005c74700160e542118bdd17de30bc32084ed1939253e07784908e8f006c1ca84ff0c163a1a1caca41003613e43a3800b0c16343c1ca8a0f12fe261c4858211097e253c38c92c1131a25b410e84ad07fe4302507c88b09f21194271860b1a1e04fc5f78b57141e16bc62e8a47044e1afc64789a2941f31745074c2f951616bc5fb4b5789ea2d5c5458bf704223174617822698bb036c25f9292985f1afc361920f0ca2177417a4b658d7e1b0c90786510bba0bca566d3ad25c5089e27a82269483))) (q (ReplayFast.packedGroup 6 0x41a632182d90ce5418e37a864305b219cc3c184eb1b2541866ff856b1c49417e16f835f060d410616885ce8dd71bac2ae4191807606427bec0931d012f0e27e8bc292e714047be495992e62562680c5a51a0140e62d593ce807b02cc01e486d816221b2684c4fd1a1140c627c92c48fa30aa43e8502f80c6508a336c0610cd9162e05a858a9ec701847b147d38ad61f4c0075011833e1b8a62ec07f26c52c7613d8c5c84fb2c74996427b8c9609ec13e8c7698bb1e0c3a98721241e31741c94ffd81c24cb27f5d1b70c4d3bbe0e784f50a393aae425858c9caf221c72b4315862a1812558c53107d215623f0c6b30cfd0e760e1838281b30ba406c40a795623bba051c0a306b20e7405383eb1d561f844a792af077e0d6428093a49e17119423481629d5714040778199025e124274cc35f0ded036628091b101b200ba729c533042e156a3f0c5010fc1391e6758272990316fc2e1827298470b9c0b141f198462d620c4d0db049a3882053c0a3073a32040538609255e140c1ac84c116d20622053c50306b218244a781f107de47549af80290cba191c0538d4b877e048477b4c819a96028a530c02f029a0baa4a7c29b0aba0b34299852f04e51a660da8f228147028c252850316d20fac4a7440987fe2f22051c0a30e3a028c281839d0812298434c4c1f8c8618fc59144098146140c1ce86090c8a14bc530855d03fe34b4222887b084619741a9938d2702102460f85f50c06391c6408bf117be2f246c4c4ed1d55320631587b90dea3622530c3eb014520e6320864316191cfe1f48467091d1c761f5890c8d3311141e988391d7107c632293a48147028c0f880251e322ffc5468bb117e2287459285ad09e64e9a0f8cfbf01461c741ce8b59151a2ec45f88a1d040e13cc1618e8320462c94211842f263a2f7c37986fb0dea115c90b875d0e42350423d8393027e036c817417783860d32051c71d0c1205dc051890d1b2a14b41f383ef1a5a07c410d81ed249222342fe873e814705dc051802520220e7434c8a608e7f3fac39f4699898244dc78582771ffa432a138c4f313dd05de05180250c561ee437a858f0eae2984729817704e207fc98e82f116462c0c58b8b090bba1a62138c55d0a6609c20bbc3d71d324c740bb820713de32044fd4e9996062c5c2798e9894c30094530502f838e063a051cfbf0146408e2e3927681471c7431587c30e4e1f043c087b90eae1bd42c7852f073a10bc80f83531c7e408c05183d70aba07fc9c08055031e071c2908c7da63a2c5a051c0a3205e4c7499680db031e071c63e8a63047a29ca817cb0d047a2c0a814c4f30a41408e217852f086a157469691f70156058a80fc645203b140c9d24d89a63a362234cc4f30b5a1a626c4ca391392081c6c4473f8e7e0cdc26091609a13053c68450138cba4d9c0ca50118e3a403615582d2a0174d0c6ca5007855609aa774d0b11dd209dc88b4fbf8a5e156c7df8fff80b215627a9c58f1e69369605582d28e3b0d5c1ce86090e3a140c32e8f5305a24a246d24f5383be3d4a7fec1ef04e13d4e1ab819503323b4c3d341f18c0207c47a94e4f8376058a696c0291a59390e8818e4f049e44ca38ec357073a1824281865d0bf215740ef80a7814e06540cc8ed301924c3c02b807b078a00ba38dc9e5045e2e622cec24d0b3916e62dc871d0e351b8e05e80fc8d070b4414d439d8c1248b4341860906ae1b8c280865d252a0efc721839d244a17ec28081812505390e30483570a02197421c807a8dc71a0c721850306ae4a54304865d0bf20efc2ae843b00f60e747fe86e303253ff63228ed3012609c2721c68306ae4a543048e43031a19741df86e382522da43714e438d06140c02883570c12197472180930435390e1ab8e431da700b4014927b0d1e01ea341c683087e3b4c9c185010c124adc2ae4ffb8a0220e623288389da71a0c280843f0316123c2ff8ffa95633b4c25c8ab08def1bdc1784fc19c52445c12790e2864b0c9408e832c9eef02ac28a4683a7061a0a611cb2506be2b92341c5030c1210fc2ae85f9011e024c2998683252a19740c58c2309823ddc7e0802e9ff74e0c2ae4ff9a4ee07bc7e44683812610fc3414ff7a12245dc1c591349eef01a409a40d99eee03ac1a9814d01b2045c0c94ab195522ab425a8ab09fdb27744f684b314113fae2fa85889fc7187c7de86049fc300d403b4e5396c22e045bf8b7909e618fc2d68e5317053f7e4dd89c906be276262cc20718b138467088def10fe425a7eec2071fab0b0c13f4fd38586094a7e6c20704a53e1e103931c9c7f3e1c71f4fcb93de08f45014c8189e647fa63ed365072632045058a0304f231f27e4c5c104d53efe29793810ab53ef61728fbc94c3298c7df845514d929465288a7b096629827e0c13d066e041608281349f7f28e45468a8b150e0b6468c4fa194fa29cc2838a6c9c233e847084fbd85ce00ba7dbd1211c76093c8774dc59b8a126c7254fb18576090a7d7c5151f5702ac2e2400380c6000a7d4c117279a0c8a7bacf7502793e86128824b1bfd3e7e7169119049e439a7bbc501236200bc075848a9def06640cb81d902c52d6e77b8b5a9eeb0cdc7a0c10702693be630183249ddf3bbc55f4ed59daa12dc25a8b2c9def12dc25a8b7881472d645aa8b3b1686028c9214ec1a282445c1c590769c23) (q (ReplayFast.packedGroup 6 0x172c79f8583271916165bd8585182a1ed49328d0a8f6b04c467d45858b0a1ed403482d116f6319c08391d88f6b161408d811924ca34d22c2c275051616143da88a90262325c68f8127026231e2454c13118a91ed62c2828b05a209d493287b490ef067c24b81008f6b179c2f788a9194a049419445858b0a0a2c5bd85e70bde0b4413a8c67181230a46008329033e347c60281291862125c08086af0e7a17342e587b510ee30f22c2cb7b1916179c2f585cd0b961614654d1d500420daa652cc63194a347c6424b7b851632a413a901b16f5359622881d69a8f013c07a4cdd80ae03d2654c5cd0f6922a630388a89917173461c4c678c0e0cdc60e47b59916354c3da92490c0e182c2608c391aba10546b647b59e7e322c2f582cd05a209d46a98c3925c648cc76785cb00be10d400f803118ce35dc6b285a90f6a02bc2258273033602741bd82a91a8d322e168827525ca105c6b692e305f234ec08e8129025e32a46458cdd1a3e0a2c63352e58bd6179c2f782d118724b8c2e58f3f0b0635749c684111ada04c408d8328a5c7181c19b8d3aa40704c469d4ecf80a648ca6c8d0b521ce093471643a19dbe3b3c6c842338c8a181c11983a10cb947a69f38de89ecf04c479e4f59944e084456943a189f6143a119cf6724063d64783823306b20d4c4f78a0b134e277c4e48a1309e6190c2d783dd1f1a47a2119d2e30c6a480c31b8f59066a0e842e5813125fe3d9c4f78a0b25ca27ec47a8233260f13cc27a88e687434b8c31b83a10b9d4bfe97192ff0c6d3d9e97186371ece4bfe1d085cf0b7e0ccc90c4f67a5c618d431b81311ece0e861d08515051236927b3cf3d1eb30a347df821c9b573d9c6d5824f1eb14bee5608b0306be2cea97acb0915920d7c5a049d193322742901c5150a1e06f490152e59e7a2762971c5f50a1e4b7628a81bd231d4b263218af887830ccc191414381861a2c343868d254e051c3658aef0782050a90ac01f005a0fca255c455095611ea905c0e124153cbe314921523550e8e1d18f2e980713d460152c588ba134280dc0af27253a8e80d8ea2a57b0cd431b4775a4361dd286ac16903a93c7e78f82f49f6713fc1f586ea9ef716ac7bd4fad9f6643547d652ab805611ac954cd2b235a1382951cb3309ea24ea0b9c17320714a7632790a6839307244bc408b87e2022a94bc533042e49f2943c2dd01ba0bca941c4f50f05498e3049262a5034dc43d5527b822e0c9a938c78924df504c2f0854ea4cf13748e940ff817a03fa0f4c1e503d20bc2671c5cd19c54996303860b16d13a8630992e51bcd319602c8c6507e53a367468ea114e934f669e89f2a4c70a5410e52618a9e1e662f082f08cf319e43cc476782da0c12399c7330ecd496e0a88dbe8eef1ddc88e52058b5e4812923d26f0a9508de14f8236a48b4b7c42f524383561b8a920c00b09c133162d58cc4a47b184c7f54a51930203845ce48a78c0e182c3048a5104222e944538be4a46718243058c0aa44b038447652218b8602b290dc749084d43fe02190fe8adf185c2b75219941e1ff42e75217a1ce3fa41809142a4234d5c7e6520b89ee487a26cc60b06b248ca1e8c3d109b210ca682c0db265a129468247459a561d14270520584221d1a18ec6050b1a07e415c831d0481436615c831127c5429e1068746a13b13fc1f5848882ef06f40bb507d845e41f279ed09d1e7a37ea84ed09d049e0934853509da13a094486c520388ca463a8fdc60b0c8e13e432e50158c22141c9014997946608344cb4e91a3f6405474851f384ee02cc8f952018b7e344a8fdc16d1d213be62fa8ef89063113c41851f9856e09ca82fc617045e417a8fbd1ab06be4c7a8f8d0b52232092c873501989fe1242753c4f70f053a5674a816b02ce3a9a74ace9502da4062751cea31ce13cfe8f1802123a93cbe73a8f2f02d23cfa795cf2902d23ce2751cf3b02d23caa748cea302ce3a428f7c41108ee252a80ac16b2029479e106820714513b3e1278ecea36b00dc8da51df9bf6105486251cd818603f2694c1f31a51471e0618144a3830d5c0ca426ba6f209aa8dfc1f50af2090a7cccf9909363e2a8ddc43509c146de2ba8604a36b094403a46898da21a228d7c03300ed0cf616f833ca35b06f40ad42ed805a00ac1764daf9b5e501a8d1c91d11da08bc4be51a183ea467e1598240a333004400b86eea323114428d518580c2018c1854c53861646140308c52a31f10bc6954a0f8576091a3a3ca0f0ba61d1a507ca0f0c4d463607084f71819462e2839296847f08fc10d518989ea4ee28c2c307061606ac07e50778c8e41da8c0c645187d459e0ee83770759083e107931ca2b713c43c1514186aa4c5a899c56b22ad44ae0d880aca25306c40ad512783f209120fbc1f706d63d540168319048944960d684950dc5448e22693ee995f019c6575121856602b288ec44707721002883c0bf033a051234fc0350d3d44161cc865c820706b408150ff8766104423b83e09a3b217c68e84c6a10f421c39050fb8eae1d0287ad0e306024502879d32d21e34e3c41250eb8a0a147286ac6331f69434e0a88603069942e605780330fad428627e815106a63c8284cc35306991f4e22781e50fa5422628091b4a10f1c24840508381c24ea2840c2d9067941f616f8306a0ef13f461f506f89ee11fa835c1ff0035) (ReplayFast.packedGroup 6 0x2ec19c83491cda0c04081830306cd040600a800f1cbe06b40088e710936008c73081f5005600a412780970ad639ec08080811ce60adc2d2827302b210ca080c00f1cbe07d40d680111ce2126c05d8c6a812f34cc8cc8406804708a408080231cce003c72f8229018a39a400a809706020ad473640c5855608a204bc011055e39c2011c029061a008c00a80c51cd1008e18680230052025c0d44023802239c4011800d089e352473d430d9cf20c3400a8c66861b39e42bc8879002239c473d82af889e06a60078e5f00fe0694067c0bb03ea19b204bc2f90489004601591e2801f08a40808229001e0aac734400f801e399c01480d101a6310c6208e791cd60c5c122857d236d003e00b802b001e113c008400f802a025c03180cf1cc201fc0fa87370056478c7388c1d001d025e11480cf1cc207d40118097035206740d38e771cc639b46538403055e0ae473d8d791cd2399c127830d1ce220c420a8c3c861b00348df42b18ef216f211ac27327e609b2114c023001a02b20fbd3f30d0907d6006829d117906fe172840b00b903f605a807680cf347c73c8f3f1ce2019c00692af1cca03f473492491cde02b42b483b308220ac47338e7b06361f4a07ed2491e7e39c4033800d1cde0ecc20880ad1cd63c942018e630172046472f819f092e03f42278101856e39ea07ecf63080100360068e788023478c738400d820235e42018e630022399c2e68e69053e02e40088e67045239dc0fa81bf00fe003473081b90376397c73680fd060207da114c2290382397a114c1bd1cc2070c73680111cce0c041c681f7a4f207da0fac44d03ea39c20fbce6d0022399c0808d79255e399411a824b18cd06fe0808d790022399c031819b18a247ac60a8e5f037e39dc0e181bd1cda0e3473041bf820235e42018e630022399c07e9311037639b40df902e81fb04046bc819b01fa06fe24a8d1e820300447338063033639e40808e6d036a06ec0e18e631cc239dc05a807f037e39c40fa85cd269639a4737829f049e00e494d41f588a2112473d81f51ce506fe0808e6d0376398403f81c31cee06fc72f8e790022399c0cd844d0936000c63341019cf2040463341f587961a52080c1011cbe06cc73180b50372398403f81c11cee39e40088e67049e004473382a500c6066c2e387c71cf6359437441018022399c73c8101049e319a080c0111cce39e40cd88d3016e319a00ac0b9016e398c2018d788023468476780151cbe00440804015994a0052080ce63036a39b40db8e770362398405581f504860904935856105f239ec57786ad0ef21f42008c0111cf607d493540119af2322c0088037119e3992008c01110f202d40cd810100ea00349c3410180be00440cd80b510f21f5c94d8e61055206ec7364015802a100c6218c41026e0c3418c91d9080604dc73a8e5f002a0be47318e71092e21dc357873d020239dc2268c0e820339c400a8319062202ac0de81f5271a4fdc93585351cf604042c1401581561a8c1204011802a397c60a8010802b07dc00a801083ef02ac120801f23aa004200ac0151cf215e42bf8e7b1ce2040622782f90806398c1148e6d125202e4633401581561a8c1214011815635e473c801126ea48ca008ce791af2017c0cd85610af215fc73d8e71089e004472f81bf037206cc7368e611cc60aa403f80b518c1004673c85791cf615fc738844f1af204040088e77038606dc00a41019cf202ac12081ed1cca39ac0808593066d04066bc8e6b04a239a41d2839b002b07dc73140119ce2126c73d856103360be408086af0e7a101420380730022005433682a91d2239b2935c0ab048615e473c4405893610120fbce791af202ac0fb82f9103e48ce732825118cf173473441f79cf235e405a8e6d188631044678e6504a239a473585c91cf624a4738857f03ed24a60cd82a9089e24a424d8e77037a3984988807f0cd924a67b189290022101c2b0938c919f39e46bc80b5015607b49f493751ce215842bc8e7b089e233c9818e6e90f30be48d046ef8896319a002c6ef03ae001443c51bf80da4c52657c1bf021108a615c84031cc6067c92491d5195e39bc00f8e770766090c24d85610452040218dd2af1cca092c187ce690b9a39e2034c30f00d20454735430f823a39aa034c10700d2310c6208c15027a0c6c18791bf1ce2476666b91e2a37f113c34d8e7aa0370f249804f25853a0a7c1518e67237e39ea61ec1171ce9303e9f78c3c8e77092c607856b0e7649ac9f64ecf862e39aa4e7c9cf23a93a468d083111cd535de38b8e70987b492473747cf8336068c11dc5151ced000611d87cf24da000443c4403825639aa00bc24b049e30f4732400f8ad6113c96793050806005c0074d1f9cea32960988e6a992f171c73c4c8b889e112c7388c678e2e39ca61ed2af1af1004e0098e5e98530d4c1704c1d9cd6046408e8d79082a39d260ac1191cd5303e2b583b3089e101a604c48b21124b322f3c63f0bcd30167488f2498032d54590835f15bd2dee56e8b5306be2c7a585ca49145e0d7c51c48a98c522b723daca8d14fa12d453145e78c82190c585458596f616143da8c0f115204bc2f348a996f630743dac5850f6a04ac098926519b11ed62c28ccd24ca04b469a458585a2161417c85cd25c5161629e858516f6179e9328c308b0b16142f585e70b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d8e236846b005d3d8603080651fad3d7e84a908f0ad641927aec3ff095245c27a4c48323c130863b58cdd0ab9239630e833318422394703894291cb0ccc49e8707127624e430a83ff25aa23944a08f49083b0f74292875b0f1a1d0c3cb854f083a09342b84f49927624fc49c8c451279396e3218b248fc3308c3f08e729b8b371472d4f2589ee03843ed4ecf955a2b541ff8ac29a3f347c49b4e918a4a08342a74e7d8a0e2daa73dc60b185539e600582ae9cef068c0d68fb4862b3ef418a4e719ce2063a73ad1ed113539ce01a80b500e939c69f88c149cdf26c44dc84b51359338662f8ce1223939b611384f524d107d62d782c3041207d2735c493092a3fba5fac0931d712a265448a830b5a2fd2566c20d159a5042734c4a923fe43ec20c4e6783fe4c72689c42f1a2539968ec858c9cc742742ff927c8ecb04fc6eb42e7895a1174283876484470b9c1114e61a71e230a72fd23520bd39264a684f116d90a86150803d807a4ab49694e41a162445c12590e29bb3260c25a89629baf421c1c84dbd886a16a26ccc2df1b170bcc37e87c3267535e61a8835524a535de015802101e935966a482f69aa305047a4932c9a9324dc0708b02981701642ab8c0a9a3f347c4a44c7f815e31fa699cb1509ea24d268fc35f124d025e300809699eb0b645e8c20d17a1333e0e79188927f4a8c27b84f3127d3326059809c98b7316c5a44cad817a1f922d3c5a70c09329e9c782f4994b2e9c6cc898a81a303446574c998c322b9264bc0e901e200ba45ec19d1179324e2798d8a991710ac95542818b5a0a02633c4f7227d318627a8d5098bf111ca0d48318bd620c2621c4ff1931310605791ae987b124c8914c2382ce441a60ec32f22cd0abe27c91da82f705ec1574c1583724972607c12f1f5129861a98a6097a316ac7b04b9d89e639f25c9c5ab1eb92bbe2d58e40947716b47b248218b563da2341c5af10410b961aa868280bb0b9402e492989ee36f247ec3c3079a123a469c34f05d5233e02a9236917b02c486a489b834a473244ac1dd075921e603081ab26651ec62fa87b090ef06bc63048318be618042fc8f5485730ae4123481f89fe343a3ebd1d112e51f4e30c83ff0a4a08bc2b847d18c2e41f23e7c5951c911f1e2c9833527750ff69a383fc8577186c65694011ebe0aec40f479986ae47ea1bec35706f91cce402872326c91c361af833d02ce2252377c22f220101b61aa806c8dd30384837409b81360f5c70087b920c61eda34fc4fb08560f9c2224695849647ca33ccb3b01c225222f2c4ff0911170616c82f4864f13d447e4097864e0ca415c80968b7b050419e45838c264d622bcc6db04a915be106851a8ad3190c16f87ae8a371eb4328878d0dfa146a2a9c5af04221e2437a851b8f321532285c4f3199112ee5c18b79095e2daa23fd20d000d102e29286150bc9101616c8552880711942178745091d1006011887b00a24e121d2c579141d0e6e0ad8161037a13821c6c19f11350e1602b8c92869713dc1a5437d865e4e421b3c44d0a32124c20087330975026639a867f0802026403b433b86be2cba18dc4490a32142a18cc0bf0d3d0c5e224932a862301540288196861f017c1be430d8ea617642a54303a0fa19e42b743018b3e1c3419d42b386aa47ea157c0c90362057211dc20d019e0bda114c22904763764126905a847709441258dd6845341346ea824f2095051601f80b102d2333c0a241f5947615320d4c5c10159040e1f682c682030d640c940cfa75a153a062c4ed0992146c2ea8cf481430d3c1d4408f85c6308a036c2d1074d01ae1ab834f02b501a627b80e1280a11fa033c27f081e0bc200bc269005d00565e88b931739004e280808f07da1112007c2bd26890036927850324124c82003c3570755001607d9275236900060008e71001a01b40029315002500160078e73010200140008e710ac21032002c007061e01ac733829f00ce35e4127801500be0012009ce6d001a06bc11d400f800235da003c0011ce2001c3778e7a800f003c73b830f00d6399c14f801500ce35e41278007002639b40008e7100da329a007c30f00d6399c14f801500ce35e41278007002639b40008e7100da00342288c5f1cf5001e007800d000d0006007800d0002028400b800780d20422000c06b1cce03140338d79061e093c14f8001002a001c20a8e750f9e398c08b8e5f035a0bf473b400180d6399c062830f053e019c6bc824f002a003c006801702120be400040c58ad6031200bc017018b325c73d4017861e01ac7338e5f053e0054006844f002e126c11d406b80d60034890409783f2090a009ce5f0356004a011c52f0ab900460d1935c801f004473880231cc2003c22684471cee219c739400f801e0054062400f801e397c04b8e77019e067c17e8e62819f033c73682b50451033e0078e5f0202399c18080971cee008c730800d019e02041c28e72819f003c0678e5e82030acc1144097812e399c08080151cd20ab41144101802239c405d800f1cbe04040d6849b03ea22c497c4101812e399c17c8029233d025e04b80c5818a39a204bc00f1cbe06b40088e71093607d405d8015020235e42018e63012e39ec6358029010239cc08185a523f1025e00a800f1cbe06b40088e71093607d400bc56b002e025a081c0231cc20044738800f1cbe) (ReplayFast.packedGroup 6 0xd44015801d05d6096c0a980aca673002c27249f1847a27c26e7c6430c7e27126cfcdcf1b3d4cc6924855ea41318249044e3d969a13cc59d4c3b95b212d45604adb98762adc27a891690ef114443b4a2b95b628a42d58a2a95b716b42d78ada948b38f4522532b8c7e264298bd317260e279273fce7f14094c9e27b80e11b194c8e9cc8ed8a64312e431487c10f02073c98fc4f50a414c6621f848f025217922ead3190ba94c6e0a589baa633176c23c531789ee13cc4765315857e4ce261dc4f7187505567b181551a554c4625884b7170d4c3e091812907513dfe1f5855e94af3dfc52b84ef14dd4c2e1f38558a60b014402a81989ac7358c0cc53038a5a50041e1858887e30fa41f850b987d6156270fce1f19e1359e0558d669fc718fc50d43f18a5a0fc47f15009898204e27d8d30308f13c267848e55201242e4823453984863ec429c53038bc6115c22a86e912c936b62af83e71b594c062838beaa5ff4abc09c400fa082003c03652f995620fac3ef85590a66325a972c355087a4e925c8c4ed09e62e42653c643194d2f3e1ab8bcea5ab042c19152cd826e4d4409d5225a44a27923a2c46509f21d12964c30509ea3a32956c60b0c8e119430252ab814a4ad2189c135062604f27f1c60b23623f8a951c5350b7e509a946d18d13152e164b3918d17090de61bc837b01594a1627f9167091612241f28c96a2cf13fc23391b1192e0fb424850898a2a06f42734f99838602b21fec4ed07f9334e171836f19a636fa6a8c4f11aa102861b780a0982713dc6094e7f895e27d270ec63f17ed329e31f8b1a86ef0ddc0564b5d88aa0384653847a867b3e6419e894a82e305c414248c58a06459a080c101170512ee32284d8867b3e6427a8b5c82032acc309833d020231c45be895309762de427a93590c1616ac2d78b8114a6215e27f8355251512ee4a9861316c22da431284bb0f71150e22b854289771bd4841433d82020cec55984bb12a62cbc4628b78820304041ab833d10ae129484488a58bf639ea42bc50106ae182c9458c7115f22df45598b791702184c2d585270c4a1ee42b484531c3a215c52984ed05662dba19ecab316fa2da40a5820d13bd040619d8ab31cfe2be45be8b2f0976140431488a50f72071c384833d01de04fc0808e1d14a539fe559833b18e22be45be8b61165e2da45bc8629114a13cc3dc81c70e1239fc19e8a53027e49e61ac92758126140c0ca4989a34226226e0c0e126992b9e2818dc0867749b419d8a9e871b00dc1c6433ba4da0cec573526d95f20d7c559526b85c607040de81f7065949a6665832c86030d7c180525d86aa39ea1fec4af07f9493e1ad865c81371494307809a82eb05d42694ea987ae036c7545237a362122a51dc2d9147548d66f393a903fe48ce06d8e0ca4430f5c8d2cd931b51405627690149c1b4bac706940a9ccb17fc3018e649d8b06ec7624fb5a75a3a4236fc209100a0b0c3c886df234922364468fb49ecb22347b24f63911a3d8a467c88d119d325e4468c9691a722344694315911a0c5223fc88d08fd06a644681a8a037223480d400f911a003a7f1c88d1fc5484e4469212a41b2234910469b911a1a6a895c88d225529864468a609ac722346b140d9911a03621b8c88d06e1303e4468c0e9f7b22347de42e9911a0ba2175c88d05d536b64468daca3ff22349e64cd5911a33528f9c88d2629348e4468d229963223465851db911a4832056c88d015900be446802ea36322348d84f258b5e3c921fec50707f93c961088f249f3313dc279894c9e3b3e6478e51cd985a13928b3c88d0126459a2eacf270baa355a7c0c3571f01321e106852505ae20f464351b7a8224eb44024dc186b2024c7be819708463702755c5351d5546061ab90d38a0646027f7cfef1e61150e2b4854304793fbe7f7879098e3190431e863f25922dbc5c08c71192b18248e685f5236d31c631f8b810c822dbc9648c7108ca4732638c88d16fa18fc5c0864116de4b245b091db0bda17fc301942704c609a45298f6318e2055c0d44c718c822dbc31f8b81085e13ec96491f321a632544a983d710f60384108804f00a231c28f9c3412515476e31f8b810c822dbc96491cd911a463c0ab826701593256964864d0bba192c84c93f312a603845298c95276d434e1a990d31785471627d8d0ea36f22348df852f243a46dc20051bf86a648aa8dbc3ef04d20d147b24017911a463c0ac8016884b109430251b589f24a128d7c5051cf11096446842480f3078403c519f8c8247128ccc3e50bc9001605b8004a3132234049940b059a140c8b3d2eb2256065a8b1c3b307c144fe0ff814aa25f454c871856b22c5448e8648e55049a4422890c4552769441e27c928c9f8b09347e250fba3d205b41d04ff39ed23fca87ac4af07f9362e16b8d8aa1ab149411d509589363f627f2d0f51fc941be83790aca10f186c31c507da15a425c837c56b216d38261288e089fe33da47f84f4780ae3d1a832d09f0c6642923efc3eb09fe1f7a650cc9505e617742f18ca0a0bf165425f92b2a0b714cc0f6855a9c030d7c83e93971c01412e16c86f5263a1ebc0ff85230ab540be775816d20f13fbe37382808dd31ba40708ca69a230a8c6884cf98c2233e27dad1b1091d3ea624b8495225d3da67b4849b092a45c27b4d173092e45da7b2c6470c0a)) (q (ReplayFast.packedGroup 6 0x118430984c50c4e4d343dc86f5020219d40709386820319d416b86130c4e1ee4384934d0c46356c0808bb70e1a4c8458946758c26189c3dc86f5130e4dec47844c5898a2d422a3cdc11671131630986270f721bd49bd89d488bf117c4b6447d8bbe11f2230c61310ea118222fc45508be47f2239cfb307d64a5c231c2191119118600c8b3f06b200643098b49095e18940498461167211546974461895e03bc89f901488bf36a41eb85230ab9107e461823d01b62b9a19ed2951bfd061e31387b90f36149c9358e8482df2e5c5c784ef179503065e584f112f5006606080191d4207fc2528e6316b503765318c8f13dd03060c3816f0032037431f86130c4e1edc37f87b90dea1af431182d71d424ea48c281ff00823654260833701820f5c8eb915308be107c19e934f07fe08bc9838b8488bf184c99190e306ba1ff412391dd1d81107e30986270f721d5c20f918d23fa25ac11788e8883f184c31387c10f021c6c1dbc17303d3073c290417392aa25741ff894a818334dc9d486090a8215740b991490bfe148c2f98da9224e03041db90e307c607a438d872b0cbe35543fb41878d3a00620b9c55d2292148c23a8da882df0064022c6130c4e1ee437a93a901b64dc4750401988c6011400c8d9e808b118423180dd008a4a345d340459d42184c31387b90dea4ea402087b70dfe0b5c8c287bf0e861e6c31f852702e64a440228c83040a11cc3f18da9250e13c40b784c508be368c32f86670cfa1cac3a5818707c2107c62f8d4288c3037423086130c4e1f0c39387b90dea48d4012883c88c30594022c6130cea05cc02286270f721e6c94885270b561edc37f86f50c7e0b5c9d482051aae36a42399185098a117c2308c3488c7151c23186130c4e1ee437a801914ea323c73f44638a8e184c06e86270f821e043dc8463114220f47508e8d060a08547778a670a0a141c73c8a70914318fc30985ab0cea4b242c14463804a118c41ec6130c4e1ee437a8ea11e5e265c64789c28a8f20f406e88a10a8e182c30986270f6e1bfc3dc86f516fa13fc49d8a0526ee0d7c6878b0e92774c8430986270f6e1bfc3dc86f511de4ddc687835f1261151e30986270f721bd431f85ab0a8e05ca450c61310eb189c3e187270f721bd491a483d80321cc639888a117691cc62588b7c8d9f4a5c8b3909c8a2f18fc2939246842b18fc8df40dd8a2e469c39886cf127e150430986250f6e1d843df87970f721bd431f93a91bce1e0c0ff80410b5a365449d908301ba2c9c5988875166e14ac1ff8215107924ee49c893d127647c44a146cf8e62184c8d3862526de1ee210ac57108be08bc9b981e90d9e0852398c613234e18943dc8731234e13fc9108b528e6324fc39887e38c7e1f8a398cb45166a24a44a045178a2e1a7631180a28cd7322434e45178a2e19ac3098ed50c4a1ee43cd878916662cf45a28c5b08aa149c81c856907ae2bac5b880248cd7145c76a866b0c2618943dc86f50c7e1cc459a850b1bce383c0ff90148e63184c31287b90f361bd431f85ab2506142c51e466b81b62bd228bd1a70a2e03bc89f8fb28a2f2d4c231c5012441006630986270f721bd49d48ea100821edc37f82d7230a1e6c31f85ab0a4e4a4474282050a2e3a9c2c187af250e13c41db866b0032118c39884b107c1145e02086270f721e6c31f852725223a1410287af01820edc28b8c36a723092c4f05389842e157251ad38926ee323c51a5389a35627129c3cba313d64dee1068de6a68f18fc456934726f626c498588e0a70b149c9359038a6f7149c2d5820d10c14dde3098de70cee092c76c53759bce4dc60ff8fb2a6df1bd46f391a5275103ae07980eb24254d6e1279110a61713d44564a2b94561e0c9a3920526b518a62798f5888e716ac31487b70c7e184c16b84731aad28f659a8deb1479131602292910a4e18fc30982d7275208146d49185076e03043358463098a350a716c4131c594a0e2d59282a5372ae49028a22a3e3115430991f0a507149c0b9926b87ae2dc28f8c52b1a320ffc2b882ff0945479622a8d18a37f16b494145478b0613ac2a351a583fe036c7d9454782960f5c2a391a4a3130dac1e68488a0c70dec935503f8c9246fa80ac359231138063078e009933184464c4f49895e4052645c3c71e91310e27d8c8a863f14c498540d1863e0342338c4671885011e338801d0da2195432986490c8e011c0248ef69aff13cc6bf4d2f89e634ba34ac29f0d29291631f903e8607185c181430f80be4a6a0d3c0b7061d050e0d381428f4329143d042bb8b220aea18dc1a30635100e27d84029ecf3d9c8f84c099e1630225cec64323c928962d58b9c943f1e2490285272072289450f83d70c22418a5b8cb711ef928d61af8a34a44318ac3dc86f50f1218fc2939221207139962fa8e64a6db45d471d841322dd11ce2938e8508e619ca9b4c4b1096e2e2a9b3cbef09e62eba9b1cba709e62f9a0e4c1c909da13c44c1497589da13d44ba5357a6ae2f8a9aecab909e62b4a9adc8f709ea289a5cbcb8f172d2b9e1eb8ae6a6af13d44c3535389e62812974c1c325d14d1609d9345195d488e06d910694eb488c53a534fa69e13cc27b897ca69f2e6427a895c89570384255534795a613d448f5345827a031c09d5343a63a379c54c533f82ae4cf4272860302ed4cf60ab84e682a7) (q (ReplayFast.packedGroup 6 0x1524603430d861a174c2e89348973732cc2e885dd26991fde1f587f682ab00740aa48c586b223124bfc60b12fd2e66233919882eb13c40ba4b978c8a3252173c64105cd21de154887684f7193c13d4b5d89ee2d720a2c19d02890036931800c9723104c6a74b8f896e36ea5c4c2d705b226a25c2c1770a292d7e9d6940696a337bc20990ac9693269c9028a12968b49240928490800f077c0034b3f869e476c1b883a688bf0d6422f4b3d992e441a284c2c30a112ce622a9068966f11748344b3596062e54352896296670eec51e8df296630d5c1978c9a81d717fc07588b8812f17fc2fc8096961f36fc9c68b0e9557119427c8aaa95973ab45658b78964f14045e74b1381963082587cccb06452bae30492b70ab52ba61b792be959712c45dd4aab981224f2551c22f17552a860708cb2953342c47148251222d2a5e32189c8952b4a0463f4a81a5ea0cec1ff8c00827b196c14d4139827a04e40d9810894f349a49f94a75a71a3842538c5c7086a49da527c4b7047906260c490a8884b19142124a47933e13cc4cd4a3d877638141258e16946b07cc66d496587724cbc62f495792ca255422e895692cb115c22a896486c746d41b146ef87fe1bba4bac12f026223da060c975018128ae2818bf4881310245c14a279bc211124b5c3ff12d528865c48ba907fe2d7a50fce951e5600021dec3c90779270e2798b0e931b2bac2798ae893132e445e684ef1731261e1eb840292ff13fc9454945a5820dac0168944922744f4489817292db3d8c271496b8a4a15b496d854c92bb191c915494b962e2d341af8ad8928b14ec4a1493b92762faa4a1cfc90b5125069b58bd6927f4b541d6493d8a2a138a49dcbdb0a0e2f1248dcbf117be141c5e4491387ba44ea156c2ad27c518a63148e5691ef43ec6d548eb9d46365c2098e95000223ac0b48f2891d73ce42098f3a914300ac1f948878b7e262490048758b7e3aaa42ec5330ab920f68f18e56801f003c7e7482fa49a4df41d347f7a36217923e5c4ff088917563e585d48fc71f8c42e8df7049e42923f1d0d71c12426a39fc05707e501d614f80748af710342bd91e28e3732bc75242cb882e10548a24075816e093c1658d3f00e91c369a283a88dd70a1c788457b8af6335a33acb6f0cd739f45bc4629910e39122eac5d5229116462c893ba8bab38a420991528a8f0f7422a92468a871b6c12b44df8f5a1e341ee854b0bbe3c9a262cde9193e3792251c3ff1cd1117e32384fd27490d8e7d983eb09fe1cfc75c8051111a4a5c04a41718c9e4d94161820702e1061e47684f113f900660c3801915c50bae25b918c830f006455582eb0032061c1b1869d15b50d8e00c862b0f721bd427583eb06c6117c23181ff0946247400d84f101b6441c56544a389ea13b448d92230035118e7d9927d01d203c4909445f87d603bc0128fb3220e07fc22f84ed263a2a5a22fd31d15290d8e1f587b90dea4a5c22f8c9701b614c4799927c841f08241618fee830f0064555818705d6193c00c863f0c561ee43db8a2b004a0d8c107935d2536149c3148860841f0594107846286c7193c26184ed11d63d647ce420f88e21c2437a8a1f14522a646c18d73041e02fc63a80e506c619aa231ca1f1545061e17580191556061a230d0a71cdd061e32793470946118431587c30e4e1ee437a864f01de118c706818703fe23ac4179342894718ac3dc879b0f12193c56d938526b9118e30880ef1c1a2b140ff874688c318ac3dc879b0f12193c5508aa309ea149c81c926b12250bae23082eb0032188c2318ab71586304c051891c88c71a742318ab512522462231c69d187618ac3db87610f721d5c3118ac11826137c22a91fd01b60f5c48683371242346417784c1122a42c41ff92ff01ee128a230c0191556006417583eb09fe18fc45685ad08c611845134463803218ac3e087810c7e0bac45685ad0c46118c51080a303d223da231c3eb09fe118694b845f01b603a4078921320d649f222fc4630dd50bae00c863f08be0bac56985ab1d624d62175c4af05d616ac562445f803218fc45685ab15b90bae31f87530f7633e4313408391e203844f5401985d6006404186130c4e1ee437a87b70dfe1c2451a8a47191e2752175c01901060bac309862705ae4d3406d87b90dea379c0ff802508be323c23084c50032020c17586130c4e1ee437a8de703fe0b5c9a680db08be142e64788f0898b420c4f5446185ae184c9a680db05d6189c3dc86f526e9117e53c890b12523ecc52f42eb8032020c175845f0c263a8431387b90dea0094230898715024d5c5f181cf210614245d182790b062efc5ea91af21e911869028a7912164c84527445f8c26189c3dc86f50e121edc37f8a3485d700641758b50861b189c3dc87bb0f120c32175c0190106481452341018eae150a041c6130032151c31387c30e4e1ee435e8ea103fe0b5c9a68101098a117c0708b9b244e14241ae835f057e2bfc1a8829b01060244630813f27e60bac3008ef288bf00642308101098a257c4bf84b509e6184c31387b90eae3a840ff850b0c96117a285c01908c20404262895f12fe12d427986130c4e1ee43ab8ea103fe188c28585d507ae1574296898d04920cdc478822f19f9151e00c84610202131416b86130a8e2512262c2d70c261b3c252934d234a052a080c01905ae) (ReplayFast.packedGroup 6 0x37b485184152149304e25f871898134c7457c48f78432085c01743a1a3d223dc6d583a1007632444364c07a262392c12791009487236489649d1a55e1cde924855c8d2b019404084470e6d08de0f28695049608da4ccc99913a2081c5214bd99b8e296a567ce271c56132c6e64a0197b22b3c1178a00928325045e0462986d618a25fac4af1b09221e2c7888688c3085c27f8461192e11ca5f1cfb5282117262e48d9097ab0dfc03d4bcf84220b6440c4bad8a4a15c22bbc577081928f689a88d99f523f6c2498fd687772eb41dd88d9049628f424b8db491b337cc24b8db287770eec128824f11b12f3687e824b21812eb65d684971f723f146db4bc79cd63fca5e1c64906fe01ec211868115021d42470ca1311c227ba34cc69927e5228600e88a0901320242464bbfa36212325d6ca3d21452ea67728d8708263b8a5c8c05f00ca38925adc451089e45525abc36b22a52d465a890aa8f5f013c3d749d3a1be113487249cd8b4a1712251c9d31396128c4e64b4d943e0e8c2088ea287d312241f48c969693394c01782191b592cd62999388811717fc04591b0964f191c27d88c6961f35bc6ab44ab89ee12aa578c20716b92ba627d842f255108fe30f890d0b1e36549818059047d1e7e23286470c161e7c72648319062475c2ac4ab78c822f5a553c50320252a864c580e1174d29be22e919e948f282427a88f293fb2c3c30f8cd293cb2eb42798bec938327044f284ef13f927062768c2e93470d6483b49879d22340c622496b841a1aea470c9fb105a286a2cfcbeb039e263a138c64d0c9e4c5c916827113ca27cc503859f138122e6108820d148d167e16c859e915f08444d14883853607bc57440f38a0203cc7a388b890c32fc42798bb090b308444b54857885a3df2334c5af0cd120e625485da905b115425488828b3f11542cf40a185c60dbc93d80a086e30d5c0ef837081e303c42a54669842219a23e6cb5d1325176e22a8615276903c62ed80f10f1d1ebe04a87ca8b7b49cca13918f037a1a6a204c40917f9167e30a92d68b3b059c416458384e2282a23fca7d09e6298a078c75d1925016e04880f107da016a230c4ff07ca10b41478444884b00dc00c8a6f04c6020c53783590a0600dc00c86450a821094971865c884b024c1ac85030b9a0984a0588590ff208840768ef6870f04bc09492ea83b7140c32283531b86076a170c35705c247040738e4e832749fc1d440378106077c0c9803701060d5c73d91cb00f603bc593843b058d084e8d88424832700dc445808306ae140c01b80ef03263b145938f0b087e123a01bc08303be020c01b80930a06470469c9140806f00dc5ad8387115e0834309821324a10e1e2a08b4886e303b47c841db885e2f0a01bc083006e077c1b881da861b0dcc05641db8a060d5c94585ef2132052423f4037810600dc1868007059e348c0418037061a472c23f81bd231e143a01bc08323920d5c230859d056a0e1c0ed80370b060eba01bc59d01060ad41c381bb06ae140c76281db03364a2c1c481650a8204947908b5b043a212c01b459d8106472423080070b07172c21c85a888c3020c2818461056a0e1c0ed81bb2381118604191cb24e6140c1ab928b000e468423081db23b511862a0821d0106140c1ab838902ca0b848e083a9019204940b1930f03362d6c01bccef1a16336461880370b390f6e5c88d58861b070c164c2b5070d0abe0168c3284271e2437a8f311bce2b8a0fec35510b107261eb854e820345d42b590ee8107084c08081c90106006430584ff06a24a2a0e4c083055e040400c883903920c341ed81fd08c2073c2c186131d420b5c91e86270a8a0d7c3dc87af161a1c2422e82c88b07073c5688a9d07fa050497a8dd688c3249c49b8acb1e5d07f65a18aa712922bc40a081fd25ea1f321edcad91296260c58b8bd302821f32080c083042600641318101055f020c00c842f07b6119496e82ae87b7020c00c842f24023b4431387b90eae1c24109826307b611846c591ab1a91118656d8b3487b72d3459d86791c250b2697a8b090b7a25c2109c0830426189c3e08781240a29f44878a49039e13d456585208427184c4574083810618fc2d5821309fe0b243098ad9124e13d45d442c98426020c29385ab0c7e3a141eb86270f721bd427f8ba91b2607243d7903105ae129456c930b124d084e04182130a4e16ac31f83db0c260b2498b858287b716ac31f8623156e118448b42138a4e16ac31f88570c260b5c31391bd1d0a1ee43db8213040a0f6c3cd87af0dfe4a4422b845b230a199c6a1874b084e112c2cf48578a4e16ac31f8adb1542247425a885710c11186230930a90af0834470408394de020c42b899111162b8c5ab8b23183e2fbc3138ea109ea1ee42c185450ad22f1c159845d17b9215e041860b10ae29ba186c4ff17520c344c38838810729bc5df8ae30c263a847c7820d01052efe131835510b2040641c8959166a184c0808582966b249c61d8dbb158104064ac86270f721bd459a81011876420c6ec41019b76040259ac7091669040649b8963124e04044bc485989f610bc42c85ed0bd613846959427037a06a2537c8af1f1a3a82482c90f1bba298a457d205145d061e0c384f5115d240e48184ed09e22412481ca6f09ea240a5dbc3dd149d2ea6456830d1d522e6a5d1c0e105ee)))) (q (q (ReplayFast.packedGroup 6 0x3f1c0cf91e321be4f1403b8b6b0cfa126c0a3872921ca145428781bd0986409c8e38c5f02d243840bdc4391d85047e08f810b19fe049c6ff80b502f6062c0c68c3e82f700cc86e810b024e37fc01c8165023e3b0c043868b25ee310487393c50b264b04740411f82160434260410ba1c604345b4818321ca188c871803321ba042c82e8519097a1c6420690de8217047c0858dff1f8e105c24a8b6a8067015c9a590df0066438c18090e5092605ea180c0330307145417e81c1259900ce019810d07621302019d34b21be10d487083b9087e3b0c21e810d024e37fc180805719f633fc1f090e50cba03d40b281830066409a1f0c10d0e7e0f1c21a850f0a2a06f469543b18b2a439a180c10d1142031c7e3934b21be015c67d8cff0602438c26083b10196155431b43b18c5a439a19fc4351a550c0624b817b96d610540bd42df887e3b0a0bdd1d51bfd043616f810d21be4d2c67d8cff0bca17d430191d8821b0b7c5cc90e3021a43748188300821b05ec82e82df21c611c421a90e107720cfc0868dff082a0d9c34890e4861f1054187433f82f60b7c924813a82f70b7c871817b087e10d476190e1023e042c6ff8fc7082a125c187c777188105ee87190dd2062474c0bd810b21ca409c7e384951cea30f216fc48521ba049c6ff803908e204440918fc720ba067c05a82df278a439c8f18717081a15dc870858f21d2173404082af0896434470882a3061d0c068f190df08222dac24b84931f8e43940e0851285bf02d401c80770cfe1cb48b183e121be0ec48f142858b8e43a2138d34b21bd083e0cf81f582363f1a0ecc4490851065e82d8f14802b11fc6dc8275002a0094107416f85be14ac8fb931506010056322819705f211fc13a8db909d607641a9871503ea05bc2128c3f002907d66dc81d906a6407a0ecc47f04ea36e40ec8e3f085e4d8c297894315d633aa0ecce3f032e0cfc23f842f240207d471e81d923561c2c3c588050b05065e0cb86aa83b32fac2798baa832f38fc0ec81971c05083e19f847f26ce38f42c1828103eb2c5c2798b0283b336e4051847f10c248149b141979b72065c051858303ea07649b341f5832e36e4051842f2402165a0ecc33f08fe38f41079362832f181c2c985951172065c1388882832f36e423f82750e2a0cfc202898d050a065c292880503b207d2202c64f26c62b342028bab07ba2dfa358c72310090a166dc847f04ea262438a86b0829f0b0c103864f0f721f0c37086f5029e0a1219fce3f1b720d5c23f8275067e270c4ae821d11720cbc67348b988fe09d445c8e8d09e62f6219fc33f006e36e471f864706ae40749b149c39b7238fc32384eb24111d469e18804867f13ac6dc8e3f0c8e48243a8833f1b7238fc4e0c6471f01220e9a989e68ea313ac6dc83571c7e191c61f847f04ea1c543a891c9239628ec2de89e48d632bf42798b108d13220c1d3419793862bea013c027032d11fe344886108fe1ac46dc835909d625940ff940b0b0a4aec32790a713812596327874690af0b6431593b1197e30d43e1433f974a13cc5f2427da65a1bcc97782d906b2502c15f833f04fa04fc0e392748ea32c042798b148e2b076c01246d98c3a378a358cdb901924d8a355cac109e62b62348c1c10a291a2630386890d2236e427592b90c8e38fa348cdb912ba295a344cdb906b211fa2a3c64d0c9e151a0ecc7910dfa053e74482f705ba1c9c1c7936503421f94279809e829b12a47f340e780ca02044b240a58bf2200c052855b0ab210fc8ea843500f64aac94c83be814b194c32386450c92032413a86dd014a085c1438557051e4afc8fc8445188e108c8fa92af0ea24b2c35886890d561a4438a844f007e1b6466440a58c92191436e86550bf21574924843f053610d405240c98c120d6404980e725d649d4064814d245a473c5538ed3015609ca0a6c14d0a5e200c130802e829b0f9c42b40e79abe028c2ca8c611692318405181d9109e024c281835901ce065c0a6814f24a628ac21a807b187d3186049850306b2182401583e70a621a7c2ae92af0cba19246a5484f909e2bae2ca80a294c3024c172484f8a060d64575831f06b22d2442792eb019249d2427c093063e08647298d5f0a060a1c42782b72081213e304884f1c8e44145304c5b86b24a2a61dcffd1aea1bca3b2c35f0ec930d60ff872724651d963b280db265a1bcc9778c748ecb140c049835925d6065c0e38764986711945744bc784b602b259fc64709f64e92522c35512fd11f63ae847c942318fc52285e1243d0eee1dd87e28ed32f1c7f844bd8926104461e87390ed212f2019c033015e2842541c3b514230c5c4fecfa5010d25de8028633200121de24083f28ddb130c2874681a16e446c13b8eec8b730aa422885b927b90df61b7837d04ce36fc1d4815701590ea61b7832f13f906c6197834f1b7e0dbc1d481b1167d086e982821a8b1b25dc2c644d789ae143a2c6ca11040e2a0a031c021005a192432291d526aa018c95f807a80c71aa403186550c8e17e42f886450c92108c8fa8751087217f434885cd0b8e01f435592b50e2a163497686810ad6300443b83ab23a61bb244fc6511cba4d62050c61d0662028491c42bb913e4d2c15d4ba3991e0b0c908440f8eae1bd475384f717450a061618280860316b41804281840e0a042078f86985f) (ReplayFast.packedGroup 6 0x126c008405980663d3c7e380bd021a438486f84470012417486e93c5050a004617e90e48013023c05c80090346043487080331e9e042c02c8ec30162217c04f868b0d0e141c95380112022017c1078fc680b3023c05c80590012068c08690e100663d3c0c290df035e1a5403b92a7031a4f120c2c185037101de05c80331e9e016486e80430012068c08690e1035e1a5496792f700ed042e0dc810d21c2016486e83b500663d3c0048449035a3b0c0c290df2436087a03bc077223a042c6ff4185821a33ec67f8184835b0ed442f8fa5084d06168f183cd004200ac220865d030a06b210fc0b9021a438400484490346020403281af26fd06e608690e100b243741da800900663d3c81384cb18461ae411c8316835b0e6c6878094831b046c23f878a828b164c260408f821a438402c90dd0012071c0198f4f19f633fc871818d204e023c2618145199630541a98c170d95023e87180331e9e0434870800900b243740c6902708920ed40a2808f0eea0c6a047c1b90a0a043467d8cff09264bf486f91e3081a0f3429b88851c3e023a0c6c0bf02ce132c61b8c8d1845042e23f80088173439c042c5cd0b8e063202cc1c700660164924813280b333ec67f924900b2409c04284c319964f7c60a4085817249246ff90e700b2409c05a805f021a43840048449034602049a590df02160ffc04293330ef2171c2dd90e88217492402c9027010a043487092491bfe02d402f80090892068c04086610ef61432042c1b9035901666ff80b500663d3c01a805f00b2043487080090892068c0408cff09961f8461186b7028e1a3462886c5053a074c1c482c121a21734169810b04ea0214761420f823637fa0d6c29d015901660198f4f02da0b7a004c10d21c2002422390df0896016487441458066071c09b40fda492437202cc57721cd002600490e900b243940e380330d36070409b4009835a436c0d0810d21c202040198f4f0552002486e820f1d8600ec05881450602017c07e41458012437402c90e3043e05146ff421f841e3b0c0198f4f0162002486e81ad21b60aa40d0810d21c202049a590df00ca4dfc96f92af0e4621b207ed25701f9083e004843f21b900260d690db0552068402c90e3021a438404080331e9e11dc1078dff043e00243f280e4843f0434870808100b2438c0d690db03420aa41078dff00663d3c94a8ec3016249149bf420f80be105c05a925707c106b691d90e4828b105413840b980663d3c21f8ec302da1b8a02cc1ad21ca0434870814521be111c032808100663d3c02c93c5041e439c2e685c721a243a405c82a326fe4b7c42f80e5a52a3b0a02cd0e5021a43840a290df088e00cc7a7843d087e3b0c058816d00b2046c0728fc680b333ec67f90e70b9a19742db80590aae0a3410f41ada1ca00cc7a781ad063237fc01a80b500ee19fc96f843f0e150c6692481ad835a06be05880b5067a3b0a0d6c10d21c2051486f8447077243740d686c70d4e19fc0198f4f0086019404080771bfe083c9bf829d02363f1c05e80fb015a3e640de90db204e0d9497040e58da603920d6c749021a43843768426828b00cc0a2417ba112143a0a2d1e3081a143c27d88fd1f361302086c71708723b0c0bd905d00663d3c0b6843521ba010c0d781451bfe4f14086417b82f610d40d7812d035a1c5c9e241ad806606bc21a8f4f035a409c0b5812d1bfe4374021810c835b01f40d780331e9e045c7e380bd24ce43940d6912b053a1c5c86f89d3093631ac0578404850b203424d86af0e7a328a0d7c1af02f507561a88c3e835f06bc82e81d521ca0a144339026850b06bc82e81d521ca00cc7a7816d21c6160c0e082850d421dda142c6c907e906be87180331e9e0a146ff80af035e409c0b583190d5506be1428423035e499c87242858e2e1aac86f90e302263f1c24b80331e9e0ecc208871327de439c22782848e6b044c7e3471388ee00ec46a87348a2744948f68c3c83ab00cc7a790e30162068c0b6851903aa10d436490dd259e30f428941af9bfe02bc87090e31bfe00cc7a7803519f633fc21c8437086a3b0c86e841700ee043433e816502da05ac389929f20ba409c892912b0fda3f1c14e8389220a33c486d8339035e0da2391d09704ee43442e690e68dc71b8c18046d380c200cc7a7803b010e1b4c0a1829d1f32436a371c0331e9e00ec08645b79bfe425c8688e110b6d1b2e6658c29182903960198f4f02da00ec7e380bd033e1b2c37186a101ca217c04f8687094e1ca47638c5f1e7e437a371c0331e9e1a2c42f46cb80663d3c0fad011248a1a9a0a2c423086a10e439190dd1d861a2c34692df00fa02c495386cb028a409c38b86e2828b00cc7a784a5017e22f40a28d89113607d2371c8670dc51e2e8088fc68dc7437c03280331e9e43944e981a308fe4dfc371829d1f8e06e4056477780663d3c0b380bf21c630dc355472380663d3c21c870b90be3b0a1fac3f519aa43421fac19d015a0fd415a90da8d5710d486e4583838e00cc25281368a271c5c86f43f581720fd225ec0bd101911fe249849b03ea438a202c12d1bfd0f8601c80fc876305a45414301a49237fa0c6d0e90546434208fc5cd0b8e434487482a325a5043662080af0fa9042e0068d908067042c019812320b900ce08f810b024e37fc05a803321ba00e40868d770222)) (q (ReplayFast.packedGroup 6 0xa1c2e7416d8372424c786900f219e05b40cf858b0a72443a0dcce770372126c780908f218a05b41c68207112106e67458fad1f8605b42c585391fa106ce7ff855a835f0b8c53c418580523aca0c1c293014a4e920bec495232d05a61b591d7079e15720acc5310ab9051671d841522e9047e0a08c3a81fb4d6c7104079a0163d4a021c0fd09f6191c021821d274a2e5c03c8347267101e602180fd043a2e5c6b3851480c307bc08f404380ba2e5c27d805d0c124f4c74180fd028a010c0ab81591b5a165419b8061001639e427085ff0aba4924260807880c3365400c8dad0b2a2ff419b84fb0a0a136c030817d045e002412286a302d105f600c8aa515c228b44928ad70586073c10a8c7682d30cdc123824523ba14cc93e8c21111204ca030c019137228644d289d70c7e16b4030404389f6017430493d3028a00647418d950c8e03f499c817d066e2ff40b481850bfe17cc2988183224e0dac0048043031a155450c89dd11e626944eb82cb0c7e16b46fe8a0a830b365427d860927a600640be8bfd066e156c93e855d07ce0dac2e38185031a06b61248008831b0934837418587ae26e450c89dd11e627b431f852b05ae13dc41c89f882d3017427d860927a64ce40be8e8308c61f740b4417d8b2a312c2af85ff067d05a627d933900ba18249e9814500323a0c6ca833717fa05f4206816900ba13ec30493d3028a0cdc0c2873682d3376c6e68d871c4a05a405741859b2a13ec34f836b0c124f4c00c8bfd01fa191c2ff85f30306449c00480430b9a2da42608ee91c8226920bec05d1b2a13ec30493d300322ff474180fd25a205f46e6418390a61fd20bec0fd00ba3a0c9688ddb1b2a103471280af02ce49546d04145828a0b8c27d805d02fa15741bc85ff0be60cb40838515248105f627d864700ba4e9421a817d068e34aa0bec4fb0c8e01749d2843502fa17d4831851482fb0d1c272414580ba36549c64137a3ce265410889b281ff3e345098207150903d62c690b480bb05141a783450cb203fc2178137001603d407e805d0b9a191c21783d10d0a10ac2b9843509f6122488385c7024e12fc323859702fa06fc59e405d828a0d3c1a2865901fe10bc09b800b07a203d407e86850856191c0c280ab1b4a09b49bc801f0c8e15cc1f991d50306165c02e817c830718b43178182830b03fc2178515001505f600c83370b1a38445a889dc828b191c27d80ff085e03f409b865d0bde23ec132800b02ee02b209bc4dd001503d607e871501fe10bc27d842b00160f4408f826503f6007c3428647087210d40568f991a4605dc469865926f204dc30d861f1dae00642d885cb151203d424491071ece036c5238a11143103d6014801f01ea2da426083a3132504de08f826503f60b142e78177069e0b4a08fc26d1d66309207fc0fd09f6191c07f903f0cba4f4c1a28341068e139469585f508ca11ac09b84450fba0e141f9801f009a047a09bc4fb01fa03fc81f86470cba0d1c2728d2b08da11941a0834527a64b446a38095003e1f7408fc11f0b8e0adc34d826d038208cc613411f9a5617fc27d84e5284e3ddc11a40ff8bda13ec270933d0a2903f607f84fb06a24cfc28a80fc821b2d645f8810b839e264a07fc0fd06a213ec32384dd0cba0d442f7817723e64fca07ec263001613ec32383511b861382072c1d1205102e60648714816f08bc00440af92de0ffc4a8409f88ae107a013c50306b2024c0134099a3aa00740248caf026d023673d8e50810b41847174077814a4b92032ca0916962fb453d82811629018647982d71412291c9058f13199e2e344f6405983e2450a021d13322d100464f78aa315810026004905d00860194008404380b2478c1e6840d00c243740218dff0066105c87390e3058e0512032c05923c600840198f4f008637fc004905d19f633fc0328fe1188202dc76190d108820cac65b809480cb0434870844900c243741da867d0e5219ac2134061a6960162021c00920ba04b4924800920ba1cd487190dd21ce4abc84b80e500663d3c05e806108ee043487083b50086020403283e300ee19bc378820d023d01de08690e1076a00cc7a784770086019410283e280cb00cc7a780bd00c2043487083b500860204397872b0de2197c100811e80b30194004905d00b2043487090df077200cc7a781131bfe045c01a90e3061e10547618099087e1cb487f90dc80cb002482e80590366437c03290e30926145487240658012417408b8059a1be002482e8fc700b2019424b812d21c5019602c8fc721be0194872800920ba00cc7a7812d21c6144c07e4065801241740db869b21be043487083b9088e3f1c042840700ee1a9c3a484290a56317c356826f00b200cc7a780bd00ca020467e90e90b6a159c2cd92af212e010433181e7011a0bec813408d80ca0434870808100663d3c05e83b90082198c0f1800920ba06dc22387490852166462f84c3011e436c0d5809f03c200cc7a7804125be002482e816502fa3b0c101808c813f0e241b483392669023e1a492be80ef3f1c01980771e9d02160198f4f0e7247ac03bc0ff1136490c17c90271a72436a02cc07700b237fc7e3810d21c2437c22390e700663d3c05e800920ba0434870808119f633fc21f843d0cba021476180af18d631740d5902721b605fc88287ec80ef3f1c86f800920ba) (q (ReplayFast.packedGroup 6 0x48e44508138879b165431d43b58c7217c492e43b1806642cc1268e2a874f2f1456f8bab131e2dfc22a84f70952331a1c6cfcf23fe01b20d6d087035a0e3404c8395931e03845d5426584ca25f21c6c63901b60e520d6c63901b617d463483b1071a421c91c89ef045e06b215cc2b90ffa0e9a1d8c0e1076202644b843b181c20ec4253809913050ec6070838d074a026447a43a5a10e48e411780090fb209143fe801f23aa2a621d1c22f041a00243ec90b0813348e41ab81df1f0a026438643958bea31a21c6c63901b617c42fa923918d22b040708f81124d0e161038a6686e712c45e04369a65a2c5a11cc36301b608e417b43658a0e25e201fc03f07610d167c1875a868342040b3932c867f2f6c22e8bc4867b00a494288a086631494334432d8b5e216218fc59d23150c6e292937b041a4eba104c2c304121d4218cc6b1071d0c5e19883be85ff0384150c20d05ee08ec23e86fa840310bc0bd927282df1e24106926e828f14bc85c40b59c3212fc00a83170b2a0aec0a389df106205bc2ca85590be618dc0988129023a04bc15d84a5137616542ac85f30c6e14cc2918cc30632157c0ff82d70c3248646f386f30df619cc3c084550a4202d44f4416f93be165425283d704024ac462585230be618dc17f83190576181c0b789b5135a0a8441c416f86321654252861905ae0c6c89089e905ce278c850845f137a05bc4cd431b942a176c4f543198c8218fc6e78f8913fd0bfe4e589ab13aa11548fe863f05fd08061eb84a503fe080217fc75d1f250a869168b88840326ec4f792a523f9051e25f8015062e27bc47a82a113b102d61ff8f8b040225dc8808e4b0cfa02d494f814718da131c9b682ff05ce308c0479044862f16543e784a513760b5c19a84bf0c6e27bc2f885f30ab607fc5ae8f8111e90a860e780e1104a1d7c39386c30dfa0e4c1c88cab05420bda187ce6127510a2e2f6828a832f0e940cb430b878e21da183c61117e9025e2f980968607312c051421b818e1c6a0c1c6d10caa194c769821b25e2060c11042fb825225d216fc5ab0a2d0a2e2fd8e6484ef04c45a240978bd6025a105c4f504ee09e40bc41c3970606e65bc895312522d820b6c92915e5055616882e5252a29d2022c2bb17d6011400382df066e10340aa816d041600545cf81b90c2a185c56141b9962e06e42068dc91ca60914145837f0386040417d41c38c86148c2ef8c4b0ab2412c0ff83d70e024c740e187d10df612943f389f285f70bec18189f285f7190c22a883920d20f5c3798e670abd0a2e767837f22e9082e003804505be0cdc25f86ce83870c243e88f6913e506e63218aad13b62dac5b986170fa21c0437a81b92095055658b816d000e011416f83370466055455689db16d62dcc5ba86170fa214ac38086f50ad206e698e845503fe417c5cf4155800e01140dc816d0382143c729936d086a145418f8155169106e642981c3264a173a0b6c04502da330c0dc855e82db4d2c003804505be0cdc1eb835d05be394c122860912960d4468784eb060e312c958905f2566148c3008b9f094a04740988129025e0d3426b82fb17d60c2c4d88ac31e7a082c78e8dc5051605b2185c2d717de2de45dd863f10710bee1a582fb0ebe1bf46f38ad8860f252c13181b885f7252c11e91fd17a63e244b342df9ca6091400482df02a618dc2f98c4b05f606e616281b885f7098c1bf894b22850b7e00c8f0703fe098c15ecb17263a1bcc977894b18e9011600385950b1e0cdc0228b35048a00240a98019004607fc7508ad50c1e189c3dc86f505e2098c6e4415397d22b5a022c58f0b2a0f5c2aa855723420024022815315ae08bc5fe4153803249f41318b9f01922c5c8d1806901c236640534045808a03248d140459412276c93e8300800f0b4403b858f008a165456b8bfd141208bc16f800702a6191438287a482a7163c2ca8bfd15ae185c504822f05ae0d7418387010dea054c427898082a70d548418e7b173d001e03b85950b1e011456b8bfd141208bc16f824916ee0b441aa9141000e04bc090812b13021aa49d2815301c22e7c15e8b350116123215ec55708860b920a9cf571b3a3d3420b82511ea2155c7a14077a082394c17d831f169201dc15e8cc302a647e217dd0410b8602b4820830b2282394c1b98c80808b0bec022430b83ba4832022c2d104920c3c022800f25f22e7c15e9141000e04bc8d18e1b22150af682082bd0b8a19149728cc2808b0c3c022860f06160d74575891d2346405c76c430b861e0114307824905a201b48a08007025e0484095891d11da468c4a6830b08c61f8c25b8b9e86170d5435493a505ae200416882750432085c2ab9017177e3b641858b9f0b8e10dc22081ab1c36440c86b8ecb21ee44342258d10861f01143078355014a39ec5cf830101c23e3c5564045808a1a744be404596e62b540228301802a2e3c5cf42fd845e0b7a17dc90d0b1e49242fe92e485bf01b415c80088553050458b428d8eae1db404f4285a40216fc29a8717112d01e6131807884e31854626426f88ca441c43d84030302463a136d031072a441a132c0e1173d08e60ff8462846b13fc239421f841a0b0c2a98542841f1bd49bd42019f16423c7398e4a83f7423c84284131bd1079e16c8a9a83c7010c21941d186fa00da0e0d2af266106fe0708ca08373) (ReplayFast.packedGroup 6 0x202c633889c880f010c20243e3911610120bac7b90f361db438483e307a21014948840702e91016415886e87a31db4384807f0102101441583d0880f25fc3cd92910e121b8403e8355029b1a0c0a644058e1220ac43243e380ce01fc0408649069e0f8c94881d1116e350473d889c87c70d3c324807f010222d46a08e7b11310e961f181b1074a1a7403343a5869e192473d87b9074a1bd435e84051b6218249e9844105c90e961a786f50d7a019c31180a3074a14bc4bf84051bce07fc2ae8a711e0d0e9630493d300ce188c05183d30d0a0d3c32486bd00fe020403e8e7b08823c14764858f11ae101411783a50fd1101603f807d0fde319c42a43d387a6078a1d4c0430751100e1b7834f0dd6337a1fac8370eda1bd4370807f010201f40ff828305e2193c2d685e310e2134c7fc842f10d50f8e3dc83e18e12313a1e8cd4110d50f3e11a8864879b319c3f840b9907e20ac6338d41106e1fac05c884282eb20ac438414d80ce21240e8882b106d0256565862a80cf025443e817500ce204c1e6817500ce21146aa86bf0eb223740a688350e0e20fc6248840829b05d403383cd108a355435f920f11ba379c841937b03fe20fc82f884680cf20cc10382c3029a0f3403e827f0dca1b046aa806710b5053646e8e19029a08441038828829b05d41e7821d11ba0f340ba814d010201f438383331c0e33a48578eb5258210ec9688b5111023c945be43cf9c322372033c2d700fa0b0c1038066879b05344084175919605344088095079a01fc040807d117e21f40e7817508ba22c21e6c3cd10e60d4404a887d079e232c6aa91fb0d7e228c3ac80e1104a22c21e7c14d11ba0f343f8860723890f360a68811119631cc04a887c829b2374918814d109a21cc03f8c5910650926824902d0ad6410a0a6c9a3012605341e7808100fa0f44781414d879e0f344d1809300fa34040a6861d0c36235c960824907a20ec20a6c3cd1346181c1f083e3261215940a686450b4d0f8e1e789a3012601fc03e83d11d350f861e689a30b660d6486943d19162232c28388be879f268c28743cd86b248ba1d8cecd1e1e15ac77f414d8b6622aa04ac0951196237445f808d097e0cd4303807f00fa0ec43b986c30e2220ac0a683cd1126319c91687fa879b141c22e8335011a12fc1d8876f0ec612947cd88d7247e223a0a6c3b10ede1d8c3ac886510d2218c22b850719260534437859111ad0ec603f80811a8246a4449409591ba025427d8e0a812b0ec404a823324e617d495e4095964e181c381859311ae251421783cd0b8e509c04a85ff003a2ba21e6c08100fa212c2e38cf71d910ec64e088cb10e6191c1d883cd079e13ac27a88c70f410f3e03f88de879b165403f807d102220ac38786c125f2319c45143b191b616b4593884c874b319c40e4377833a068c81d437586ea0dda1d1c64917a90e7e0f7829a8733097c017438593ae23cc0e78a0886cb445489e838b20e506360c6808485fb31e463d865c809b1244026923685cf32645e442cb9d9a363c1278edc85930d944c1408d866a023215cc207041a3a344cb90f314b508ee27f88a50915086e5af8dea80a70fcc029829a836b08341c241ada21a44e4127812b1cb1026615c80b6811b18ec2ca821b210e48e404c8add14260bf431d8595043a02645be821b247202347468137040e0e942568a66811b18ec2ca809916fa023410d81ad24722b7416b822f074a3c7c20b90aa813318e42fa808d073e086c0d685f3210e48e404c81b50592083411d88050f1e1e443ae86fd1afa2acc5648c45059508ee517823b14a50b2617389ba836b01b47e78263036a0b22173c9df05ae14944fd8a0b05ce16f450140998c7217d4046839f0c7616540d6923901320e642f288e0873348e48438639035a086c2fa808d073e026411d8ae3159220b4165c5e5158108ee10682d7045e0e8c78f840d059502664ef8b81041a3cc43c886fd1afa2aca046c6390be248e431d92490b2a0cf409c809919ba121c463808d0c0e4f4c61f823b0b9a225428a8aab1282087407f90b284770e649a2408d8476150431c85f1247249241d8835505a246844dd8e11055e02321d8d0870c76475c91c92490476086c292854107ae06b431c860d043a04dc2a787870f221e4c37e85c107620d3c15c83cd1c2226ea1e6c5cd0c750ec654789a915260ffc2e6857110fe37ca11dc2d7043614941eb81ad05e608ec37c878d0a9e40e431c85f30be218ec2e383b11b7a22ba1d8c355087a30fa19fc3571f09086e31d85950c7217d410d839f035a421c91c833f04ea087456f8bf301fe0b5c2d78ce9243d0e7e275848900290cfe8438a17210e48e456f908717d60e7c10681ad1afa1be43c68f310df61d7410d86390bea421c1d88825150e2fec5d589732062263c49d833f17b6098c6a88b208763421c5e2439fa10e2fca10dc1ad0c76421c91c83d7043616541d8821d073e29fc5348a4d1342083425690b0873f18ec2ca83d7035a421c91c839f043618ec2ca821d2472421c0d683d70762081c92c8b7d216212b45de439f936a0e7c50643b5882a42b21d8cad517c229dc1cfc2d7042236ba10dc3550c7217c484392390c0e0ae492483b5079a0f3c4638b27239e110c10d850f1276337409d87f905360ec41cf8a0713d227dc4da84a71fc90f3e1e683b52492))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc62585591a5a010c27d84352551058e25f808c82bb16bc28d414d8c2a0cb20a1c24b222903c61ee85d90c9603c205fc2f70c9e1be43c68d30810f394c72391f9059a173a013c0270e3e3832040cb6f010e280c0408bdf0c561ee43c486f501722f5c106931d0aa63cc45868a7304c62f7205cc08117be021c31587b90dea02e46d880b9140602045ef80870c561ee437a8c8f14e603240a140b981022f7c04380b9017e050e4bc918d08c62e5205fc081014502e6501808117be021c31587b90dea07fc98e8b0d01722f6c3078ad103622d0c6bd80bf01b60b0c53980a312f2463411a8b94817f0004501808117be021c31587bf266e094c116825700e61ee437a931d0c1e1edc3b08797117632fc6d186770bc2178c0d0836d27422ecc628827108a248fa05ccad10b1e14b430f8a0301022f7c043862b0f7e4cdc3dc86f50ab607fc05c8b43263a32fc58682d50c923bec05f8b9508d2119c2c488f7044a3f4c53940bf81022f7c043918d014625e205cc1ff01022f7c043862b0f721bd498e81b11619020605c80bf097e2e5470382bb01022f5a05fc7190173021c5ed80b917ae02fc568833317660ffc0a184bf17322d5a0a1c3ff0c2a280c0438b95002a050a05fca0301722f5c5ed820f0f2a02fa0a1c41d1889044e117820f041a15e205fc7d3176502e65ed8a030b2a380c90c8ad1176620c4377408797a612b45d94081940611c40408015010d0206106847117be020485385af14e60d640498b6f096e2f4c65f85e31afd021e5018b6f07ba021c5688e0717b6261c5d94087940608349bd88210df22f743c682851d222f6a040cb9512f203844ac8bdf11922e6c313864b081e1ee203fd137049e442a03ec001252a3bac8ea92af2492012485a914d1ee601fc8b28f3f22ae113403e868b0d9202048b0811b025a3fa473b9079205e02f424d80b1032221b40e98c6b223209d41c4829d05a502061d984770822144c1b38fe9022641e203fd1d50042020495792952492475400e80210092021c03f914d216a34ec05c9161025a063c281922d037a058c26e8444817310444ef820d0abe2df2043cf73229a3bac0b2902f02d604b408981b7207a45847f4815d052e130c8ae91e322ae104424b8ce080ff4754010807f0103478c8ab407fa3aa01247b99249229a00c400e801f252a3bac1d9807f20f202c4040903d037a057414b84c322ba111c4fe84268103000494a8eeb23aa007c924914d00923dcc03f907901620ecc95790b5006202fc040916102363fa468e808705f21a1c0a1937322864c4c004408188ee1f9203fc12d22c24a148f7407da59e4a9c61e9161023612f47f440679b920bc2027d0f105ed00ae06d8026802f10d496085d48003019c00087b902e9000605c87090dc20e9403e882b0002005c41b8683080a14bc1fa927c802f000405c8709074a00ac0ff8017080a0fac01140178172000401587091056005a015c7091056019c238876d0dea1e241d2807f01020bdc17880db0bc2178c2eb83cf080a153c8de83d70c9e09bc269886a802f083440b4001839202e4000801707d6087200bc0b90dea053400081ff05ee036c17885e303921b8403e9107002e00ac4218fd5104500ae3b686e100fe020403e84d30c9e13c414187ea802f019c311801381460872000c0b909fe0e940e4860b0dea00041f680231b26004c217922d0eda1b8403f808100fa005a009c4ff0dea0fb46c9876d0dc201fc040807d00261f2c0279107002f00ac3418843002e1faa015c07f010222d4403801789e2134a000c6f5017209fc1d2860b000200b4015846706c210b429d83e507aa084c2c0840c800302e427f870910561db43c483a50b3201fc040807d079a17842f182d704d246c41e88fb3111a0f5c00b834700020bbc2a78ebb1d1e22d42d2834909aa3afc2dc8eb6868f13fc1d28269111a01fc040834708763cb4177902487a30e941348c96879b02e437a82f301b63ecc0e483cc868f0e941a3897e879b019c37a82f111a2481440a427f8c060b5417980db0ce2040c17441c984c60e9205cc709074a02e40e4882b04c621920e4c0b9074a09fc1f083d103fe0e94131842f0e121bd43c482f1079a10142f081c91ef90f861f083a507a3098c1e843e1874a020403e842f04c60f340498cd1281509fe05c80c9074a098c1e640b987c602e40ff840707c2020403f876d1a8207fc38486e1029a01f413f82c3104620ac02183f4880f1b840a6807d107e09fc161881c87c71b840a6807d11a20f8c41f93c910390f8e46886e100fa1a0c1f0c08100fe1db46a088430e121af41d2807d1056319c41b81db0fd502e63b687090d7a01fc040807d01721b840a6807d07c23f7440e43e1810201fc3b68d41074a14bc35e814d06060f3402188b31aaa1ffa1d2c3a500ce236c1f09290874b236c03383a507c31e743dd8094874b019c1d288d707c2174c2f086270f721bd44688da71b290f861d288d70102168c2d888d100ce05341c480190b1e24349a58754874b019c0a680810c1e14ac31385a111a21ee42d686bd109a232c0648d55102105360a6806702eb223c8d988ca829b21f43dc83a502ea1c241f082b307c61e6c38486e100fa4a440a643e18f361c2435e84072522107c1f043cd8e121af403f807d10560f3220fc067006e01fc03e925b03a2) (ReplayFast.packedGroup 6 0xe6003865b0072156c2af85ff00cf10d40bd4039800e0a4c2e780390a5a3eba01cc0070cb6156421a817b000e08647298f630a1d00ce00380030072156c2ac806700664c0c30d861f066e00641438a1d24923e7a033d38d2342001c2ad92af0ab21924729860905c6187c77d83f12036032c06b80d303ee4a647cd9008807314b4019c2c5000e182468785cf050e10f42af400b894a088c1a580b511d1001e0058acb006607fc00380c9074a07fc11a80db0035001e003800b012a1ee437a80c9014a00cc0ff859500060d4402182e3255e035401c820f098100e617b80db05c63dd418981051979002e00380c9014a00cc2ca858f0006002c1a8804305c6083c9c68b690982143c48d92af01aa424472a9109070a093c428400b8b2a2c942ca800316b216545f88595006607fc98e86fb0f020b640648557042e0864005806718862cf401c81b680cf28fc01c891b0a3900e625287f716d1002e2ca80c90215001e0648595000600cc0ff858f0fb20cdc004800b007200645fe800700ce2a9454d82d903e21bda033c22f05ae275c74c89c68073002c01c80030b1e03dc0194039800600cc10c8217001600e406481ff0c1e189c3dc86f500ce01dc75084610dea4c74488918d152101de25284b509721fdc59d89df155238045794039819200cc2ab84010006002c2c787d90b2a0cdc00481ff17fa280403b803905ae079a03bc4610065002e131800b05aa010c1a880330b1e1f642ca8003066e002406480a503fe00645fe8a01041e00e601c80b7124a029c0e48abe80733fb447981c913d9002e02183510066163c3ec859500060cdc00480c9014a155c10c82630032001c107800b00723c8c6658c1b255e0784099403983363eac95780d5050e41ec6ed907120ea419c2258039034d002e021800b02ee1442019c0770b1e4e3413185950006021400c833717fa00cc2528e631fda02dc05340338006163c2ca808500ee098c019938d066e157430085310bfe02940634007800e0e12063c01917fa18241628573007644ba042c0c900ee00cc2ae85f30b1e4e340218379035d00ce03b835104c6032405285950b1e000c304855507ce0fac1f7924905d203540a98c21019a306c063938d069a00cc18a803b027500ce00c83371e462ff40198fab23ae41bc042824d1439054e00180c900ee0fbc1f382e901aa4924021859502a6332c01d813482a7000c064807706a20fbc1f382e901aa49242ca834d0732096c5b3803b020903561a891dd2256078434c837b069901de06a885d07ae14cc014807708c6005406485950b1e000c2e685c702d2492421a8c2100762da49c682590fc602b450b912f066e0be40838f411a4644ac74382311e12246c04a87b913de1d5c4f840d580ee03242ca80030076054c011855d129e17fc298865b1d7209cc05591dd127a4f540ad8cf1003a03520a9c5cd0aaa01dc538935f13a2196c1f783e707ae16542318b690076163c9c680150192000c3f1802f04e64afc21a89df094602ac8ee8ec10a2a473419b8ff7020a246c06d8c0d13dd01de05286090522305a01dc4630981001e5fe8153045e2a940e78924800701dc2e3800305a20d5430480a507f2305c93b832f0d11000e03b80a50b8e0f54957828f043207fc1e88b350b1e4e345758595000e0c2416883550c121974186806d228204548e981dd025e048421b8bbf178e057c0e18d2516d202041f08e43035a112c01d85070996374c7d1902b000640ca01dc2cb1f2a395489a91090076069a186c60906aa19742e3830d086e49da186c2b507aa0c343a643e1943a12e498d43d587a20d5430482e50aba17e460b43d18aae10fc17243cfa52a0b921afc2b713990c261aa8b3e84630454895823109d103de56f8b55178a186416b81ff1bce1bcc37a86ff0e422c8462b835f06120e4407b83cf1abe167a1e7c2bf06be1f645e2801917fa16542e78a1706fe3eac7db92170a2a04c4654876884230844199870719d200540ae43cd991e4bcc9b243b38c8233021d3c395074d0576108815c868f45f428c907e85a716ac79b40b5816a23b212fc2d30b9d088e5cf80b513c106e623385e8834b0d8c3d787ca81f7242c8c68a5e8173088c32486090a5a187c1718605017208fc12f808a817308fc56582230c1214b430f82e30c46200c12f8f650982028c0dc80b912e246345c540b98a1e005432480c9068e1824171860508a60ce404a87b70ec21ee43b682f90c2202e41d984a122be3e5426880bd034a04fc19793f501f619e41ae86a727ae1acc26643b38a0e0c0416442238446032411f42239bbe088c1d2c0950f721bd41b6d31d1ac9088e11f80950f721bd4296927d03fe182430f82170116088c3298e9d0c09088e296927d042e1a740ff80950f721bd4045836d0da22b2c2c7890d156235c4242822311ed0db629686090c3e0fc4302860305aa4f042474367812a1ee43c18641010103c625980f109bd0d8644f85d10bba4b9a1a3c609162500060008878834f00040d3432d8002314a17ac0010cc90bbe00086d68007000400142cd800219b214bc00118d50a0e000937e83af00040eb427f8002199a138d14d1c5a455a116c3ed236102a60548242841f182461541d381160fa424541c981c2398417a41b797921f345d841918e8a441a0bac6070b2a18dc00787030bea)) (q (ReplayFast.packedGroup 6 0xff45e0415f85f2020c5f940eb82ee05b425281970cb203ac0af929502ee0a6c0b4816d81d64abc075815f0cae182432c929523aa0a6c02481ad026204ac0b68cef18c6066466c41ad82be196414d80eb0cae182469a8ce705fa31540968ccd033306643b3416d81d604c40b64177a55e03aa0b8c29f007905b60928c8481d74994075853d186103ae0b680eb0cae17b438b817a82db05c400d853d02d905c607586570bda019a075c6570c12181c30585ed02e2006c0bb853d01d605b41eb8435087e13845b48d591ac2318c22683b91282246c90280950f561ee434387890e5240e4214416d87b6105c20a8d4c81d705b429e8177003605c432b86090c1617b49a580eb23c60f2c27092651a9e1b544a08d0b07ba093c4f740eb81d635b20cbd26519dd05b629e801b02e2057c30486590c16348420a816d1a36349c1e18c0b19c6014c0b441778c0e182c29e8b691ad105c6303860b0a7a2da4618416d82be306420b8d1682d3006c3059369114d057e2e5815f0036182430381690b2e30e492491d51aa600841b58d5d0822480c6b641698b9a057c71a8f3f1871057e3058607003605a49a585cd01d6057a0b4c01b0c0e182c2e68d5d082a057e2608d6c81d7105c6a9408b824e04b494a8c04804f036c013401b803603ac199808b16fe3e6c00d40eb803603ac3e38b2f15662de4075801b0c0e31c416b800b050a2df45c085ab02be254c27a8c0324164efc9368b61103e3e320afc01b00162df455982d70712181c916833b15f21d94637817681d7022c5bf40998ac20262045c01b0116057c5c080eb18e216ac0b687ac82bf057c131816882bf277c57c82d902be2df42928c7117c650441eb86f30dfa2dac053840b16c21174137808082db1e3469889de82d3006c00580eb18e22df41988a5282bf002c00d40eb81d6057c04084ed16f1057e32384eb00362de427a92b912a503ae0af8a5305f203aa0afcab313be193c00d831b011503ae00d800b16fa277c40287910dfa09d47c3821d01d6084454740eb8036002c5be88050f221bf474482d50dce1c9c27586491c1630fc1a980eb02be24e418c820906ba089436c415f89d6006c705817109e2010c59540eb953e05c448a408b80162df200dc19716fa028c5c18169032e2df40d6801501d60d8c94b80db1596022c00d81af213903ae0b4819716fa06b400a8b83012a1ee43dd86f501d605b41b180db02be0bda075c0150c9e00941f581b701d60ecc93e8e67162d06de1f580eb24fa07fc98e826d15ed06b65c18169035a31c404a87b90f062e042d68a52835f07fc01d41ad832e2df400380c925f2070a0cbc169170631c404a87bb032e1d4c2d58b80832f2e0c94e89de82db0c9c525416982da254c0b484f516f105a65c1816d12a602540b48b2f0f821e045bc8acb03d105a60b6864502d20d5473d81c282d32e0c0b48b7d03a202543dc86f502ef3e34604416d970605a40b68a5302eb140c076c3590126316c12e858528160e7c6b180ed1a2903be0778d6282db02543dc855316f905a65c18169012a1ee437a817513be081c17b8275170602543dc86f513be3e1c0bb8d2d0146065c0218c3302d9065e5c180950f721bd44ef8f8715f2254c5c180950f72277c3e187270eda06c40cb80950f821e045b58675095e3d247778b2a832f2db47248b2d26ca2dac33a8167258905de051852f24fa070a0b6cb1702da24aa0baca53170602543dc86f50a5e001c2ad81ff04c630220b4c52f17062acc0b480a3038505a693e81ff1d41057e10389de82a713dc0df414584c6016209dc2d11661042e1068ef50add041632583608203329c3c140f7826201f207acc870c960c6a06bc21d01e9034e320915a819b184c3078abb12420bac55740c7a652025205bc01517960a345cf40b59d1a31f2029ce5100a502964838c8f11dd021e1e48a26810b24cc2d688f880730b6401c8e890b5a23c201ccacb01f6240447f91e512110036323860900860d6c90e400b9c3200e42ca800d0466002c15d851501563eac12f4039866a00340ba850e801b02140468087022e1f3c2ca92fd1d5e002c19a86370be6312c69685590be23e0466e8039059e00340ba8c05008a4592043c0850b2a3abc00583350c6e17cc6258d2d0ab217c47c08cdd00720704167813303ba02b2042c0390016165465d82ab04bd01fe3b48bc5020245fa022c2c912e100e600585950b9e380c15d8fbf0589002e005852f0072001c0434039810a002e0038e530ab615640d98077014a196c1ac82930072002c0228f63237501162e7855b086a057c9618e1901560aec2e2400b8072001c2ad80a50526173c2ac924926960a641ac865b0caa01dc00183d703660114729827512da02d470c81970016074c03f400b8b9e156c0ff819721720aec2528609002a002c7cf82fb180e18c40b986051f620b54950875e816b49242e783d70ab607fc30485f50c063a5c64586350c6e0ef400a8e19094a002c09780bb032e0e8417d8fb10ebe1bf498e8de7122100e60528007046600e203fc37f24924d2c287843500fe4bd45b5814522f102960038559087a029461f407f86fe01fc7db9179094e27ba03fcfdf25f6129c03f8e43010239542658dd2814f185459c404580ee386402240858a5e00ca03bc263006501660018033066e0064003837f00b1) (q (ReplayFast.packedGroup 6 0x68c0d0819d216642a481092fd064232c4708406b85064b7c42f843f1d690176924934b172208348568ce907ae067c24d849d09320a0c859874925be017405d82dd017a030c16f92591e8a40842148089090a33740c088671dcd017616682f505ae14a46864001a696006c1eb816f0efa1d0436d805f041a492434b8541000204a402e84a50246171c3198117097e106421080151e8a42dc7dd88a100e6113c05e843d086a06fc85783b9016601ac1ff849b0932147c5cf8aef0e9d01ae14b8c5d03364084035817f03c102ce15182a704a50176106801b2492017c9a5800102520f5c0b787410a82047411a8541041a006c02f83d702de1d040009249269604a408e833d0db6048408a83330c5e06ac2e6924900364d2c617808d0d2e0f5c21e8435087e06fc02e8b33077610545a082c1016506ae02f80010666083400d9249269604a408a81210a820f5c0b78741023a0cf436d8697053a10f48d08435087e06fc05984150b9a2cca059c2570836366c6d98df51b02125c05e844701660a5c62e81ab1b9637c40bf83432251047604692490d2e0f5c00d842121620ccc317811d23ba10f461f92b906a6212c2b1411da49217343f1805d848e072412083c7003e304c1f9400180ba0834827801b249237549a59053082a415408e8fa700be15042e6904d0b8e4164151844f0b2e08a42be80730ac21a5c260848104b2079c16a800120a1017602f85410b8e17342cb85612696006c1eb816f0f7202543a086db041a492434b823108321084039805d025e045c26090b7213e38447dd8481089e0a8c2be857504b207e416a90a900032f44158800080bb165c2e385630aea095402e94270db909568e9891b219108c69a59249003608c420a90ad024212945b4929323a6246c8614231894a09546f7822502422da41458c688253375482790530c66105482a405f841a42d412f90cb00be04bc82b405f841a006c12f90cb249237ec038805f216a4d2c862801b086a10fc8638ebd077233cc094811d1e963f0c42f80bd03ea347434587e504fe127416b85290461097e924801b041a4d2c8ef42598aea15f40d74235876a37ba119d14b228e132c81a423187ba12a422a8547276903ae040864703b900ae015932c810f03ac043421381d6084a111c0eb0af508660758a34842f03ac7aa421181d60ab2107c0eb119d080e07591d883f303ac18e41f781d634a20f9c0eb05d907c6075826a83cf03ac86c41dd81d6473a0edc0eb065507660759126819703ac06541d381d607e20e4c0eb27c5070e0759378838303ac0f941bf81d619720d7c0eb0c09061e16c8b24829713b43d18c9d0a39051654d8d331e25037e075928a81bb03ac92740cd86f2481a041c187147e4a740604059865e0dd449f404192c61a945814023806e188c00d80410146008c02c93690c561ee437a8015019a020c99588ad01ba248c28580fa81bb16b448740cd8602260a062c4fb0101020e8c687b901062af448b82151445020e3dc86f501b9008e01b86230a5e008c0018007028a1564443833706fe475c8a18a8122ad008e01b80830b1e031401186230082028c0ff801b26d2033431287b90dea052c06f8de71252249a0a5cde70602247206fcde71581031601b8a7101073efc01b4041806e037c041858f008214bc93e924b06d6155c0ff8ed10c46028c00d8401255e02040a59019058e129422986250f721bd43b693830f96108c0d78045018a379c48e41af810213c4269813f05ee23ac0b5812f1751052e29793d92701037e01b80410106163c31180a307d60d8c92a87cb1c2a118c310879e810703ac01b8ab10c4601040518f7f1a5a051c04185ff0bf217cc4678362810742e401b4041806e188c02c8007028d00de212803716a600dc020801900362b74041837301d6140479781af163d010601b801b0082020c48f82eb157101065a98019037e07049b488a90f721edc37f8add0eda1d5c19c85990c260b5c57a814b230a01045d38a8501be080c0ed8081156e115c11e84ef07b21e0c13f82790d6a1d2c6d184cd1a82076426841c1a6222b747978b1e837f06fc5bd936911521ee43848c75163d06fe1318018814b03ac9e94037959602940e1846509f600dc0df81c119f218943dc898b150a2f9c10a820117ed070e01b81c2814b00dc05281c383823292052c037038206fc67c888b15ba250439880c101022bd431287b90f821bd43b6878117824b14052831f05510706075850306e20d5c0df821d0cba475407f8696837f06fc01b801b0382070c25c8add1316184c16b91b3269a1ee43e0876d0f022f0418f82b30101070e01b8be6838300dc65241bf81260dc43e241a981d606a20dbd23b0376138a023c317008e47520d7c353251506b6075922c83530d5c6a2414985c60de484c8267029202b2013c02704f906962d78f5a83330f7400d419781d6343a0bbc03307a60fac0d2416d800e4be20b4ce631a0a3eca0afc0eb281d034e66586851181005e60e852f065e006c1d689d1035249dc4258c0f002d020e17c808316a6184c65c82f90106034c4c580190c261bd4384826316f62c7c1a08fea81a70be4041898b150a057c040933b0f721f0c37a80d30e4e379c13c8393039e2f9a0afc2f90106057c0218b1f1c02284a0afc2f9010600640af898b240210bc5f38081039e) (ReplayFast.packedGroup 6 0x2e605a803b003202e401980950f721d5c021801b010212dc46180e1121e16b44c840b9803200cc05a803b012a1f0c393805d02ee2cec5cf80b9039e4d9453140b991fe16b44af40b58d3a006201dc6230032028c04a87b900760d9c3c18043183d00ee00c80950f721bd43dd801506c605dc06d8369076600ec04040598c52006a01dc019001b02d40118465213a50a41f58623107600ec98692f90b9a016400640b580460fac94b80b9081a2cf421581b88033001400c898b012a1ee405a800517ee2a1410a8be6816b0064565800513162f9c01b80b5038e073c5a9832f1f9d02d60028be70c561f043c0931e81670014652408397ee2a1458f828116a500660d68083003204ec5658005163e215c5a940198032027604e81dc81070094002805d0106005404a87b901660402041c005004a017404a87b90f761bd405a80830f3202041d9809b0175020e04a800500ba020c059c0b301772c6c2d68a32816702543dc86f5000a026e7c38a8481071ee40028e1d00ba1e0c041809b16a5020e00280831465026e0028bf705022a12041c7b90dea00140a78f8715d901760598a0b013601740128a1b134e23d410a811c80bb282c00d84b900ba14bc2cc809b0672188c051802311ea020c17c8095036249f43df87c10f8627640ff80b913f61e5c3c08727197e489c50b87f31dde17841ff85b90ad902ce0598263013502ce04d803300b9026e02e809b012a1ee437a89c9263a07fc0b4409b8d3a020e50588f5125227ba02ec0051425012e88380808083027426c4005812a1ee43ab801b000a0104025805d00864da40408bb7010616ac5d74083a51e2d8c3c1405d8082356c061404b8186057c020c0950f721e6c3c480c30082012c327805d0a4e40e41eb8b71010606442118d4281070054025405d8096193c3a380950f724a7432680050e121bd406180830302109404a87b90dea02cc99680db0f120014025864f0082026c02e861f17f502ce06180950f721bd438480050096193c3a38083126613d458b4083805605fa025c04b000a307a025c005012a1ee402587830b562c8a025c0950f720b4c04a87b90dea4c74106800514350106002801b012a1ee437a87b70102179c020931d0096020c08185451d3d020e02080950f721bd498e820d13f5012e04a87b90dea010498e820d0e12030c0158081000a1edc278804b020602543dc87090dea030c015897080970204278852711e10106041820d0082030c04a87b9000a012c2f380b3138a16ac06340b3810213c44714083812a1ee400287891e622c8a025c4ff06b2024c02586711dee3ae401483d726be07fc938404b81260d6427f878901b63c5c0ff935f005a3ae41eb903902fd010604a87b90eae006c0408bb7160500160618541000a1fe404a87b903fe3c5c06d927107ae020c13182af0dea4c7400d8623162e12e40258c33255e0104260883c8097030c2a080050ff202543dc81ff1e2e036c041826302c20a3c9c5804b0a82001406180950f7207fc78b80db0106098c37a931d162e0abc02d801b12ca02543dc927107ae3c5c06d86f5263a19ec0e388eb126d020e12e88c480b70dac38b9200800b109404a87bf0e861ee40618623016604a4073854109fe1db437a82f904ba09840569285020e0014211842f085a10d40408083192e364c44684d3099e016c09f80450262022a002c54104c24a14252825d015a066c00d82752402165c206938d1ece05e41eb83e507da10fc9388421005e2a5405d8edf000a3a2a0bcc4ff00361114048929523624c6413840e7818613fc32281788167060c06180e702ea098c059419586b206fa059c01500364da415f80950f861c9c3dc87570dea030c2a0819d01020d9c5db8b3b173e0e4c0ca81cf263a02ca0cec64509f605e614481be81cf006c04a87b70186188ca05826326d200540208f35033a130c621842f04c205e41b587f3098200740188b0f1ade432c8ca919b15d208142a280e708a60b74339419d802a006c9b480c32816098c1b383a5032b02543dc8757041a15247e54041803602543dc87570e1215043118597240210bc0408bb70081060e32280c306aa0b9422081be830327ac20788f082ff08344e2417989f63d8c10041298976030e09480c3012a1ee437a8541240a2a2c0e88a3901fe4c72094c0950f721e242a080ff1e61048e27080808207184459b405d88ca441c338810307ae3ef402e854a818748140618a39023a481437a9411134d04763dc80948187030c0219205012a1f043c081159f4229f4565890f1dde2922061c503004a0d4c06f40b380362c5c4968f6f1261023e047818e813b2984329835703be02cc0ef86530c8e19241ab809d075502ce14a81830329027604982e0811301ac58e817880e707041104071895a0c7a035c64f04f632ac35f86c1241e1c9417b820b0725017e801808080bb148c956400180020f5c0b786db00be4924106807100ba02cc0354071833e02247dd405d841a150400d83d7249237bc9a590ad082a42c402e843f1d6a01cc0388b910002017c0618fbb03ea49647a2809d090a1cfc22383c5215d030e10692491bde4d2c8568415216201cc5c881111e8a217c34381d7089e01ae2e390b680bb083400d92491bde4d2c8568415216201cc0388b9100020fec1fb805d1f7604447a2806b0113)))) (q (q (ReplayFast.packedGroup 6 0x2ac056408f86fe006c68f8913011d02b6096811b06fe4a549248273015a071443d8160808b4924005861d1c06164c2e385cd23aa02f49579295003e1c1c199806d027a0a6c9c69361002a18e40cb92b9094a046c04b83c10f6235e415a92bf0a7e0e740db85a9011602044ab80450846467c26490b3229615244bd40bd8092002c10e861d0b26173465483330c72129408d812d01be02ac14e851501fe41948568f451f76413c859844d017a126c17740df8666187431c811b025a007c12183c106521ec496382e303e102d61ee821a811f247c477822f130901ee8398633211501c60fd801a80b30b6416b80b4806747fc1ae80030692098c01c863f24f2010c08080811ab600cc0a785ab00b2115c00d8a25000a053c1ee8b9280b32e7c59d8c0300e1014e147822100aa023a001c09d00da0d54001805302be01ec17282af01be10dc0b492010b2e01620b4c35500a601b4001807b05ca0abc06f84fb010219040ff8041002a053c349803881bf037c0df86471d7101ee1aa8439088206fc32386d100f602041c087a880a701041aa82d10006014c010843f0f89057e02084c080db4abc1e7404185a20d54159804100da02041c08e7b0da24a2421c92950f5101b6036914106aa0484097823a804f16ac16c8027018207fc5ce881902b313b41eb8ffb010102260e78088800b0014528414f800a2fe20a5c005030d0516002814481af001406b4149800a0b9a032c00500c902be00280ae821b00140864147800a2ff20a0c0050b1904ee002840882530014510411d800a2a2208ac0051cb5041600287c88207001478c4101800a28fa07dc005158d03be0028b0681cf00145dc40e5800a23ca071c0051439034e0028a8c819b00145ac40c7800a2c92061c005179103060028bf08177001457240b9800a2ec205bc005146d02d60028a9a8167001458040a7800a251a04dc0051269025600289c6812700144c94091800a29aa043c00512dd01c6002896080bb1e640404039800a2ffa01bc185195d008e1f3815880333424040400d88ca0202002c00d000a05d400c4005801a188c05180950f721bd402e80050136001458f81ad001b008c006800700460034001801b0032008c0a38037196a1ee43ab9369002a330c1eb852f00722e7c00d80190046051c01b8cb50f821e043dc875726d200542978cc323ae0f5c311803909822cec1db91948047008c0388087003229140064087800a01c400c800d131602543e087810f721db43ab86f506fa00140438b8715f64cb46cf8b9f063e07f40404087800a12ac7fe8b0480e3001465280950f721bd40388037000a188c5f9898b163e2d4c5e0932d01b619c400d859706d612c41ff9157232a04bc5f381cf211d01c600c8263001900e652784790102114c2de400d80720034059403b92d203845c34039801a00e40028a848073003410e80950f721bd431180370b2e001402e82071f0e0bdc01c80431282143c867403981b619c400d836b163243141ff8b04801b00e402e8207012a1ee437a803b18fa0bdc98e801b06da1f043c087b90eda003449b8b0900e2020201dc019007201741038023012a1ee437a82f701b60b8c01d852f006e010c040801b010e49f41f5901928524e342fa832503de0332043c05d040e02543dc86f505e2175c17b808701c20c042848b3a810f4da400a805d040e02543dc86f505e20b6c16e85d70bc20bdc3e187270f821e043df8797266e1d5c01b8949072a203c4b1898305860e3c9b280e3149e03947e68257054a072c1ec82f5082646442b6403b8362008a01cc039003214bc011809506fa1ee437a876d120a49f427f83eb1ff210046c98fa10846020448184ce8073006401b8cb50f821e0448283eb0802045201bc03b007200da042cbd901c20c1201dc039012a1ee437a870900760b8c00c85bf1a2602040428087000a2c5c6b9802b028225ea043c019240216fc6898081084600e400283071781021601d82d5012a1ee437a803900ba00147448a848077006429a803b0c3e19140d780950f721db401c80050406021495680870102114c30f920110ea108c26781490181021600c85350c3e19140d78453012a1ee43b68039000a00542df92011a26108c0408941099d00ee00c85350c3e19140d78453012a1ee43b68039000a097401d8469255a13fc040808501820984109822d010e02446088444810f00e40028940810b13fc1ac809301dd00ee29a861f0c8a06bc22980950f821e043dc876d000a367c05983590a06024c04392a30102250405b91e1029500e600c85351b2a163c0d980792701006600c869d012a1ee437a80390472006201cc0230076006404a87b90dea005402e862300723e1c10381050146000c04a87b9002a006c0428dbf06de010c0694039803200ec00180950f721bd400a86230d3a006c3da80fb0c7e029c0428783263a07fc6ca8a631ffa00e2053c3a90075021604287828077006401d80b50172017405d800725f202d405c80a7162e24dc4948b02814f00ec32780950f821e043dc86f500364da40538ffd060207a459d40a78032017401d80b5017202ec00380950f721bd498e81ff0ab6148c6ca932d0f6e0e544b180a712e102ee04a87b90dea006c05d80851f0e243c3dc86f51ffa298a042c08505d628c42d68afe817702543dc86f50471) (q (ReplayFast.packedGroup 6 0x1e60d6811509e60f5c03c814b277d01e60ff814115d6157a019c005009200cc05c80c101a602cc03c87db0112081c07240798bba030c0718093094e2bc2019c0b900660454024800501221d4c3ac8079013620940774079800a01e2048c033000a2c5c03cc0b302e1008e0018022800f053c2d780d2800b00140a785af01a6000c0198007018d008e01980c6800f030c05c8005029e16ac01c800702ea024a003c0e121e60302002c007007216b400280c901a5001605c80c10046030c32784a701721154002809301c243cc0634023800e00e42d6802300b7000c0694023800e00e42d6803301a5004606f92770a5e0adc062855d088a4d040d692d8800f13045b480a3000e01e4011805b0122021c008823f110d00465b4814702520134057801101c20df418780fa81233efc06f9022810f050c376919280f302e400380a316d214bc03c80ef010e047c03480df07ae3fe42ae40798c9e115400280b3009e43cc05b820701290016002807788f64e3c1b440118c9e192c0738091010e2d040708088800f14bc064800700f2156403b88310ab62da4260814707ae07fc8ca8129009a00420b4d31d01360bda0b0c39b01ed05268aa9037099645420a2d301178904160b48f6a806701dc0a78263007216ac08181ad006604fc6ad8093019a03040598e6c8067356c0d6804900ee053c13180390b5600cc1a8834d05aa040c32886fd01660bca079c149020a470a06ccf13017502d606f80f68167058405c40b1a276006c89e40ad8092341c08a81448137026c07080b28047492c011408186a61404058800d01ee09a407980b501b10066281825b06a602c493c83111a46006404080ad073105e60cc814e82e3012468341699b42006c7b6416181c2024a0afc43f031d055e04f812282a3002c509414d801a027c24541438182141c061413d82323bba07cc0c501be03e200dc413003504de20a801a8263105c00d41258822006a08cc4ad0035044e261846e8203130c0b0408189c6020207cc4e5010103de273808081e313a404040df885e020206ac157010102d621880808163054404040ad88d60202053c4fd0101027e27c8080811f191c040403f816200fa045c8e5014d01fe00580a280df13bc04f4049818213d4049401181de0b640438b690dd1003e9248045001e01fc65480110b8e17348ea92af003e0124045901924920114007807f195200442e385cd255e475400f808b048a00c494a801b001601bc04780ad016a02f47208119025603548328f6120da44b486b8edb1fb2079409b80b107f60fdc115819f01f20bd206ac08d01aa037c1618a4107ba2d3a06fca7f119a0f7485e40d596760b0c52e40bd817a006a05ac08d07fe03545e684a916760b0c05a40d587fe1ef48f390a2816b288c0898a5a815b006c05683ff016a02f625684a9173d02d686090fd225a05c477e40ad941a26844f483dd09522902047d249008a003c03f8ca90022171c2e692af23aa007c045800b011a475400f82450036023c0568bc5168202d42598bb515861b7c53240b5970e295436f8ab4815b006c00a899d13c227d44f985af01e1023e94a801b255e4924047899d13c227d41ee8a40811f4abc6548bc5036a4304866856b2135022e12292950036002c03784a50c6612fc0458009011e2f1483e822f04962ad456283dd2225023e004808f20fa0ffc0a1408f80162fcc00a8bab188a0f741a2408b848a006c00580090116285c00d907d07fe44547729159054600f2045cbc5133a27844fa868107ba15ac8a2407d978a267419889f4802301fc03e80f700fe01140458a0f0b9632a40079249001618d431d85f5024a1234008801b011e4abc898919523063e2c88090c508ee4e42047c63b024a4abc04780ad045e26744f080b513e902b6885841121f1023e09b8ab51e9642fc23b90ca80230044026c3ff0035010e8bc84971fe9004603f8ca9011618ec08c801122ea4654802923b02f9004603f8045141e32a4007800b0022006c95783ff0dde04dc8624011808a01347ef86350b6201fc654800f0016023c021808100360ffc00884ad0399023e2fb85f50a2a143c5c28fab037a196c2d284e681170134007900d0b9d01fe38c81311f3501f650b8bc500360134007800b00de4abc03e813100fe022c25680ff2195022e53b821f168d01fe0058bf2809b03dc046401193e6267c0a68a04801f0044026800f02620232026c01101ee01341a8864900220114924800b00de1c6431a863b195248642fa85f7024a12340ee804301aa2e1400d826302320b14045807f12763c6c13284ad2339022e5a08bc5015a3d7c0e78bba80ff209c1ff9005092a4652026c011008a492400591d5255e4a5400f801d004201248f1804d0b9603dc40489cf0b0e0dfc31d808f025604648bc916f1ef211dc8ba858700fe4bac00d91ad169a05ca026c5cf027a32041af844480230114924800b00de164c2e385cd23aa4abc654801b252a01b400f8049027a4e349b0819725720dfc045804d011e02f400884a91eba42ec778911f046e43b2008cb9f095a004487640bd86fe2f1406f80bd13c22ad40898b8681bf45ec8b690bb223e43b439d9170817b12cc69e82bc815b2464474811312d1023e00d92f515024bec6768b7a8117475400e801f0c6612fc65492490012023c04591ad02b6) (ReplayFast.packedGroup 6 0x27bc50589d909fe300c0cb87071fbd0066001801901c20134505800b13f643cc02789c9032e03fa00cc9fb11ea01345058455094e001400c863d152e00ae1a981be803301345098049141613cc92f875301b6483c00c80ff263a06b44e44019941613cc32887110ea6483c3d987710eba00ac037901500322722026c04d0002016c50584f313b2073c4fd84a72452312202dc9fb1416141c062404d8a0623d2024c0030b5e16ac4d38a1b0c8a4ae201dc00300162f9c01d804907ae13fc25f87070e3212245058ad917d6114c07a4049800600ec5dd800b17ce12fc383871914162b645f5816f1f2e01341178795175900ee001800b17ce00545cf81990076282c17f81ad130500ee001800b17ce2e7c0cc8b171416000c0058be717c633d45f5828517dd00de27f91d7231100d60f1835a801f000c0008b3b173e073c0078ac105ae27bc1e68a6300162e9c10686f71ef64bec1318bae801f27bc5cf800100062e2c08c8b3b039e005430e83330016381c0078eef0efa1dfc3c286f50ec61c9c1c8835d006a4e3440d403582322e9c106941105e22bf4026849e801f0004001800b167614142838ba7175625ac3998baf14c6098c06f80c501f2048c8dc8c2c8003000c19a800113f6000402489ef0006003c0008049002a00dc01a800b007500d601a8001006e1d7c37e908311e9003e00180350002012400a808d094a01740074035800600040248015011a129401a805b00ba2e7c4d88455014201da02dc035000226ec001805b0002028401b806311ea3ff44e44063800201244f7405b806e000402480150df61d7400289ef0077000c04684a500b500d60018001009200dc04684a511d227844d780a1137e01a40cc800513e9003e6e88b9e8003000c00580030002012c01b808d094a012401a806500c6003c1eb91d7114242b466e8f45007601344c2834b1741003e00180350096003c03c4063800601241038e8d036a2f64031892f0572028451440638092021201ac04b009200dc10e87f918ca0abc036876b06d62a840824001809600dc0248389041a018c000821d0ff231941aa806d05a21dac7b58e23105e444c01a8075001100061068063000242aa031c003009602340cc806300fe04b409392950236413c7a28eb5195a3eea03fc3d700f3103402c406580960552031c38d043901860cc82a08077012401d405d806e0124912405ba3fa31240cc88ee8043003c001401d803a00840ad836b143e3a8c00d8d9680b342b4855801b1bdd011e16c82d7153900fe0cc8d8c806f000c1ab8503230202747c08047067e077c1b883af00060cd403191d5006e00fc099404b9f36000a01fc003072e382c61f92e9007e023c34787a88093058c0014027804e08ca020c247048a02ac0148108807f06ec6728192807308bc0a24033806600e4719813122e100e6092801b1c6d00ce8b68e31026e45aa013cacf00360522011c0030c6612940788acf0466006c011915122aa3b9401f90368047376c001801b044601ea00bc0032186432409b800f1bf1004638c8002800b002c001c003002e05b400240038046005c00283eb0022027c047800300fe05dc06e4023802e0014001871d00fe030c376814301820434206813b023242348aa812f010d005e01180d3004e005c320804902ba053a011c0270045005e00b80050072356c00684ff0066047200bc0270006001401c8d5b001a012427f814f018603040698141021a046452c855102061dfc87580168073030c0608119004e000c04980cd022a053c02080390b5637f2020c04b0009009e02c81ad022a00140a780c70296030402d8039004e0104069405b800a06b40a5811509fe03b40608005029e034c0d284ed0095016600180cc8047000c002814f00460334061809301c6504467a86fb00721e04060804b028604f2020c1a502b22f3a001c05b0006001438e814f0b5e010401c92010352108c06f80490186050c5374041800a0104001871d0282053c35d80c1000a0124276805c809713fc006803381be05ec00bc0df0025001e04f81608007000c003801703de1e9a003c00708c6001200bc005000e3ecc002888b00c2001400380330aae012c37681431a5a2bac02481011ff2108ca148453099e1dbc9078007271a492c1b581ff15d6051c9c181ef0b8e401c90383b10492005c069805905ee3a240b580e480c30014003803315d60d8a019c0070fbe0012009c00d02ad001e00980050082001a009c013000a01040a3814f0a4a05042a687910dfa08742cb8147081a43140268de701f5004e0028041065e165c06b400580c200cc1ab806500c206b40098033065e016408a8015000600143a9920f05e207fc0a083030a4603ca032c08f014e06fa030c0b30066004c1978033000a02b405280c50c82005400280d8802700cc0018079043a004c00a807903fe00140328033000601e41a780e30122100c05d8099028e163c030409180660d3c1be80bb0132221c0a3401380f200cc001801280f3038c019800300f2081c069407980f233a400a800501661f6a03cc015000a06b45ce80c680cb045432886fd02d100ce03280330172005400286430f661d7406191fd094e0302032c065035a031a032c033000a02e40a980928067033405c803300ca03240bc406580660f5c002807902f206b45758cc300c9))) (q (ReplayFast.packedGroup 6 0xcb2005c0a70055002605880078012001c03f800a800f0034003805b26a231a2003c009000e001420684ff032e016c07f821d00b9003600485f50017016c0444009804213fc00280070022065c01b8009001a004c2444009843a008400886ed01fe005c01d814517820134013801915921b7c5364007804e002c0038009038e01e402d8029003e05343208037008201345e28ac91612397c027400b807a001c05180090166046402d801f006e0534376803b2325001e02d8007011201fc01b84ff0bea122401e807900ce002c05180b302324652005c34722f1001e27f80790036002c003801d006204d497e815f087e3a4c4b8401d803610d4057802303e6120c1f5833d00ae008c0e1802e8027019c21a80128017002c00d9249007a028c08c85070dda006c848801d1f2a04d497e904702ce057c04e401d807a028c08c8d6b004600b49a884831caa011405591232192076410882510afe007200dc02309fe00f403c8489092217ec301800d26a21bb401980a30232141c72a91870036080c8c94033840600ca01ec0a5177601e4003805b09fe02242fa807f091600dc01f400780f2008401184ff000e122424885fb0c06080c01e4007a696008427f807900620104006814d0122001a020c6ed007638e48bb813722e500fe8ba802d008500f69a880328073003c4af4035819e379a001c387000500c613b8002805b043c00140298256000a013c08d0005008e0438002804301dc001401f8242000a00eca43147a236484a4009800604bc00840038096006400480030042020c2e68a748007000c0104009800a002403182af255e016c632836b004e04440828117003a007c9c6802915410076031802101024abc1df821d00b601cc8e88aa08013018c02d85410ff20abc0048113043a00740628196803b00242a08021004e041c9c68ef9056a01ea004d38d0042150410e82af00c6020495783bf0106016c632836b0b9a01cc028802d006207040138117006a1a4408881070b8e1294004802919e20074045803906ee034410c802301f2108c01e8199229e388c8898b5b034d00f65cf8d8912a900e61b280b7033205ca016c08105c6098c10c402980a20874010808106b239c413180531035009e01082af255e0efc3fc802702664e348ff8322804f008404b8081041e01543d84021809600840318041023602a408b811100b6103400280090032009c014806500be029c0ca821d005a3842014c063094a36840828f73049a093c03685cd013d009e00c804b0042018c020800925fa045c088811b00b6103400286ed004e063c0328f710072023a013c439087e009a010c04b007e140c01083bf037e06540d68028805b172403a402980f2001410e8021077e018c01e8225048a486400f8029005a0214037836b061601f402c80ab0132025404d8209012500f603c8005043a008401e85cd1b2202ac8a1403d801201e41df803f1c2202ac88890a9053e00f477081db031604ca01fc06300b600fa03ac07900e900fe002801501420064047803f0163003c4b1403f80c6129416b80b5125e00fc05840b580c22f02050c04b01b6028400c8065801202d403280e1124d02d611783a68143091c12280a1003e2ca2058cad31ba22ed2047c06500322b7456d806080fb02c47104075801206240c6809880c702ec0108011011e02e420680b5087a01d42fa83bf086a05ec091864100fa122c06d83d70102001400c8a750fb208740cb806280fb01d40408011000a005405e8c651142485409c824519ba38440ca807c8173004405c80bb8b9a023a05cc0750102008400c8fc10fb22a6205bd13b22260e2c83840b5816a38940989144816b049409b8e228077141c01d40458aae07da001c0450005020e70180028003000404140b380022a02057c001074502b61428002815700047ef40a980022f0a052c0011295028e00092f4814300048ee409fa0ca000a045c001011502760008d1e813700045bd40998002300204ac0011615024e0008998812325cc001408f8c76000a046c3330005022631a8002810f18bc00140858c5a000a040c61d000501fe30d800280f700041c1407980020dfa03bc633000501d631c800280e300045a9406f83a602a202ac00303da01543ec80a90c3a032a036c55718c901ae007895a80d3003c4734065801e245a026c0011681002e001808f013e002c0ea809f001a013402d814d0912001e0748435000d018e001861b000600041bf862f001203f45bd90d5180100d600184a500e218cc03d84c5003641c2005c0030016013401a405da19637ec09b90c4806b027c047805d01be00d202ec05b013e0034244833d0026001c07b80d50a2900d6001800100b62e6401a8c3e80b712fc001404d80ba000a00cc019009327bc024804d11ea018c320805b152d018e001804d11ea00644f7804f00bb00344b9405b81020092027c003003227bc25f89fb1416141c37684ed0092269c08c915f066626ec16b81a502a101360018049003227bc4fd8a0b097e13fc02680db029a122c37685070bea17ec301800b0e3203fc10e8217002d0136000801913de27645058049134e13fc0e784f500d602245b286411fc6089c006813f01690126024801913de000c25f826125090126001801913de01243eb88f4809300040018a1b0016284c2d58fe30032) (q (ReplayFast.packedGroup 4 0x32003c00f0332002400884a5001a001c075823d0eb61e343af86fd00320834930400780120034056800b000e00640ae896b1515002e320863d0016307a007c009015a003c00c8013041a16ac79887910dfa001c08540098012005c0068009004e2fcc56f801903320b5c5e8821b17f605d45434007800e005200bc0071755004e0038bae801f001c5d3400d801a262c0138007001a01ac07084f70012003c56e90830df61d7423d84551781003e252801117e5003600680070012009c1d3400d800e02b400a800d00722d8c2d5856f00d1003600884a5015a06640068007002a3314478932705ae009c4db400d800e066400a82ff12d62642004c005001e00244c5800917ce001c0048ba7001a129c5e0400d800e00245d38027001a03ac56e830f05ae036c0ba80070c2e2e9c22b8641002a2fdc29586cd276a1dc4573400f801200140138add17ce001c0b2800f000a03844978bc0801b009c00c8009000a2a140388add045e2e8a004c00d0012012400981ad000e298c8db8b028027001c28181ad003203b45818cf5175d0036013801301c200344938019001a140c0d68047153a2f445668ae30b5e03b451740138032018410680be801b0064292820d006a03d422a845908b608bc106861705ae14941ef84751afa3c5c379870103d6) (ReplayFast.packedGroup 0 0xa003400480ad000e000c01280010031000e00480110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37280 : (runProg 6 (evenMask 217) (s37280,get4 s37280 0) p37280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h63 h64 h76 h84 h85 h90 h102 h104 h107 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4093 u112 112),Z7274,(R u1 Z4 1)⟩,⟨(R u26 Z866 26),(R Z5170 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1787,Z5954,Z1787,Z1787⟩,⟨(R u121 Z2962 121),Z6809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4475 u100 100),Z7461,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u21 21) u30 30),Z5299,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨Z2164,Z6138,Z2164,Z2164⟩,⟨Z3353,Z6904,Z3353,Z3353⟩⟩,⟨⟨(R Z518 u12 12),(R Z4928 u107 107),(R Z7616 u52 52),(R Z518 u12 12)⟩,⟨Z1358,Z5549,Z1358,Z1358⟩,⟨(R u126 Z2393 126),Z6416,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3574,(R Z7020 u52 52),Z3574,Z3574⟩⟩,⟨⟨Z683,(R Z5040 u112 112),Z7799,Z683⟩,⟨(R Z1602 u127 127),(R (R (R Z5704 u63 63) u100 100) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2656,Z6717,Z2656,Z2656⟩,⟨Z3762,(R Z7150 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4158 u84 84),(R Z7310 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5209,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5994,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6839 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4586 u63 63) u127 127),Z7514,(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z5436 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2212,Z6208,Z2212,Z2212⟩,⟨Z3415,Z6935,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z584 76),Z4961,(R Z7703 u52 52),(R u76 Z584 76)⟩,⟨Z1384,(R (R Z5580 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R Z2480 u40 40) u64 64),Z6518,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3615,Z7055,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z713 7),(R Z5068 u84 84),(R Z7852 u52 52),(R u7 Z713 7)⟩,⟨Z1643,Z5774,Z1643,Z1643⟩,⟨(R Z2744 u21 21),(R Z6738 u28 28),(R Z2744 u21 21),(R Z2744 u21 21)⟩,⟨Z3809,Z7181,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4219 u107 107),Z7370,(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R Z5240 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6030,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6857,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4650 u112 112),Z7548,(R u1 Z396 1)⟩,⟨Z1187,(R (R Z5472 u63 63) u127 127),Z1187,Z1187⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6280,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3456,Z6960,Z3456,Z3456⟩⟩,⟨⟨Z609,Z4985,(R Z7737 u28 28),Z609⟩,⟨(R u85 Z1475 85),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2560,Z6576,Z2560,Z2560⟩,⟨Z3653,Z7081,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5108 u84 84) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1678 1),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 Z2855 120),Z6760,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3863,Z7211,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4366 u63 63) u127 127),Z7416,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1056 85),Z5275,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u57 Z2099 57),Z6080,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z6885,Z3318,Z3318⟩⟩,⟨⟨(R u26 Z459 26),(R Z4906 u84 84),(R Z7591 u28 28),(R u26 Z459 26)⟩,⟨(R u57 Z1250 57),Z5504,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2342,Z6352,Z2342,Z2342⟩,⟨Z3528,(R Z6992 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z650 u69 69),Z5019,(R (R Z7764 u28 28) u52 52),(R Z650 u69 69)⟩,⟨Z1555,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1555,Z1555⟩,⟨Z2613,Z6658,Z2613,Z2613⟩,⟨Z3716,Z7121,Z3716,Z3716⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z5148 u84 84) u107 107),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R Z1734 u38 38),(R Z5838 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2946 57),Z6786,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3951,(R Z7250 u28 28),Z3951,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4102,Z7287,(R u1 Z9 1)⟩,⟨Z877,(R (R Z5176 u84 84) u112 112),Z877,Z877⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5962,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6814,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4494 u100 100),Z7468,(R Z270 u38 38)⟩,⟨(R u85 Z1104 85),Z5308,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z2183,Z6160,Z2183,Z2183⟩,⟨Z3373,Z6913,Z3373,Z3373⟩⟩,⟨⟨(R Z545 u107 107),Z4932,Z7627,(R Z545 u107 107)⟩,⟨(R Z1364 u28 28),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2406,Z6428,Z2406,Z2406⟩,⟨Z3591,Z7031,Z3591,Z3591⟩⟩,⟨⟨Z692,Z5045,(R Z7813 u52 52),Z692⟩,⟨Z1606,(R Z5759 u107 107),Z1606,Z1606⟩,⟨Z2663,Z6723,Z2663,Z2663⟩,⟨Z3776,Z7155,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4167 u84 84),Z7324,(R u65 Z31 65)⟩,⟨Z919,Z5216,Z919,Z919⟩,⟨(R Z1894 u38 38),Z6002,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6844 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),(R Z7522 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5444 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,(R Z6226 u52 52),Z2244,Z2244⟩,⟨Z3425,Z6939,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z588 76),Z4966,(R Z7710 u52 52),(R u76 Z588 76)⟩,⟨Z1391,(R (R Z5589 u100 100) u107 107),Z1391,Z1391⟩,⟨(R u57 Z2516 57),(R Z6528 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3620,Z7060,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R Z5088 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u128 128),Z5781,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2766 u118 118),Z6745,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3825,Z7189,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4239,Z7396,(R u65 Z63 65)⟩,⟨Z969,(R (R Z5246 u63 63) u127 127),Z969,Z969⟩,⟨(R u7 Z1992 7),Z6040,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6866,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4670 u63 63) u112 112) u127 127),Z7561,(R u65 Z418 65)⟩,⟨(R Z1206 u56 56),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2308,Z6300,Z2308,Z2308⟩,⟨Z3471,Z6965,Z3471,Z3471⟩⟩,⟨⟨Z628,(R (R Z4990 u63 63) u127 127),(R Z7744 u28 28),Z628⟩,⟨(R u85 Z1487 85),(R Z5634 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2579,(R Z6596 u52 52),Z2579,Z2579⟩,⟨Z3663,Z7091,Z3663,Z3663⟩⟩,⟨⟨Z762,(R (R (R Z5114 u63 63) u84 84) u127 127),Z762,Z762⟩,⟨(R u65 Z1695 65),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2911 120),Z6764,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3873,Z7219,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4387 u107 107),Z7436,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1067 85),(R Z5280 u107 107),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z6890,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4912 u84 84) u107 107),(R Z7596 u28 28),(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),Z5511,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,(R Z6363 u28 28),Z2347,Z2347⟩,⟨Z3545,(R Z6997 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z654,(R Z5023 u107 107),(R (R Z7768 u28 28) u52 52),Z654⟩,⟨(R Z1577 u63 63),(R (R Z5678 u100 100) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2631,Z6690,Z2631,Z2631⟩,⟨Z3729,Z7127,Z3729,Z3729⟩⟩,⟨⟨(R u1 Z825 1),(R Z5152 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1746,(R Z5845 u112 112),Z1746,Z1746⟩,⟨(R u121 Z2950 121),(R Z6791 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4051 u84 84),(R (R Z7255 u28 28) u52 52),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4119 u63 63) u127 127),Z7293,(R u1 Z14 1)⟩,⟨(R u26 Z882 26),(R Z5181 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1820,Z5972,Z1820,Z1820⟩,⟨(R u57 Z3021 57),(R Z6829 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4554 u107 107),Z7483,(R u102 Z292 102)⟩,⟨(R u85 Z1110 85),Z5421,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z2188,Z6180,Z2188,Z2188⟩,⟨Z3382,(R Z6922 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z576 76),Z4952,(R Z7688 u28 28),(R u76 Z576 76)⟩,⟨Z1372,(R Z5567 u112 112),Z1372,Z1372⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z6444 u52 52),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3596,Z7040,Z3596,Z3596⟩⟩,⟨⟨Z700,(R (R Z5053 u63 63) u127 127),(R Z7821 u52 52),Z700⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5763,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2694,(R Z6729 u52 52),Z2694,Z2694⟩,⟨Z3783,(R Z7161 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4186 u63 63) u84 84) u127 127),Z7346,Z35⟩,⟨Z928,Z5225,Z928,Z928⟩,⟨Z1914,Z6014,Z1914,Z1914⟩,⟨Z3107,Z6848,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7527 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5452 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,Z6240,Z2250,Z2250⟩,⟨Z3441,Z6946,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z592 76),Z4973,(R Z7716 u52 52),(R u76 Z592 76)⟩,⟨Z1427,(R Z5608 u107 107),Z1427,Z1427⟩,⟨(R u121 Z2541 121),(R Z6544 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z7069,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5095 u84 84) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R (R Z5788 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2825,Z6749,Z2825,Z2825⟩,⟨Z3840,Z7195,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4322 u100 100),Z7402,(R u65 Z67 65)⟩,⟨Z982,(R Z5256 u100 100),Z982,Z982⟩,⟨(R u7 Z1997 7),Z6052,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6872 u52 52),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4691 u63 63) u127 127),(R Z7578 u28 28),(R u65 Z427 65)⟩,⟨(R u120 Z1223 120),(R (R Z5487 u63 63) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2318,Z6316,Z2318,Z2318⟩,⟨Z3498,Z6970,Z3498,Z3498⟩⟩,⟨⟨Z635,(R Z5000 u100 100),(R Z7748 u28 28),Z635⟩,⟨(R u126 Z1535 126),Z5639,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2585 u58 58),Z6620,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3670,Z7099,Z3670,Z3670⟩⟩,⟨⟨Z778,(R Z5121 u84 84),Z778,Z778⟩,⟨(R u65 Z1703 65),(R Z5821 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2938 57),Z6773,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3877,(R Z7225 u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z157,Z4407,(R Z7445 u28 28),Z157⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5286,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z2136,Z6115,Z2136,Z2136⟩,⟨Z3326,Z6894,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z481 76),(R Z4917 u84 84),Z7604,(R u76 Z481 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5520 u63 63) u127 127),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2358 62),Z6392,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3550,Z7005,Z3550,Z3550⟩⟩,⟨⟨Z667,(R (R (R Z5028 u63 63) u107 107) u127 127),Z7778,Z667⟩,⟨Z1581,(R (R Z5687 u100 100) u112 112),Z1581,Z1581⟩,⟨(R Z2637 u52 52),(R Z6696 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3739,(R Z7134 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5157 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R (R (R Z5852 u63 63) u112 112) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2954 121),Z6797,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4067,Z7261,Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4142 u84 84) u100 100),Z7299,(R u1 Z18 1)⟩,⟨Z909,(R Z5188 u84 84),Z909,Z909⟩,⟨(R (R Z1839 u40 40) u52 52),Z5986,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z3034 57),Z6833,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4567,Z7494,(R u7 Z306 7)⟩,⟨Z1119,Z5425,Z1119,Z1119⟩,⟨Z2204,(R Z6196 u28 28),Z2204,Z2204⟩,⟨Z3388,Z6928,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z580 76),(R Z4957 u107 107),(R (R Z7695 u28 28) u52 52),(R u76 Z580 76)⟩,⟨Z1376,Z5572,Z1376,Z1376⟩,⟨Z2461,Z6504,Z2461,Z2461⟩,⟨Z3611,Z7047,Z3611,Z3611⟩⟩,⟨⟨Z704,(R Z5060 u84 84),(R Z7832 u52 52),Z704⟩,⟨Z1635,(R Z5769 u112 112),Z1635,Z1635⟩,⟨Z2719,Z6733,Z2719,Z2719⟩,⟨Z3792,(R Z7170 u52 52),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4201,(R Z7356 u28 28),(R u1 Z39 1)⟩,⟨Z941,(R (R Z5234 u63 63) u127 127),Z941,Z941⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6022 u52 52),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z3120 u128 128),Z6853,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4642,Z7532,(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z5467,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z6260,Z2259,Z2259⟩,⟨Z3449,Z6952,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z596 76),(R Z4979 u100 100),Z7729,(R u76 Z596 76)⟩,⟨Z1447,Z5613,Z1447,Z1447⟩,⟨(R u121 Z2548 121),(R Z6560 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7074,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R Z5100 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R (R Z5800 u107 107) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6754 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3859,Z7204,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4342 u112 112),Z7410,(R u65 Z71 65)⟩,⟨(R u85 Z1050 85),(R Z5270 u112 112),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u57 Z2091 57),Z6066,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3206 126),Z6880,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R (R Z4718 u63 63) u127 127),(R Z7586 u52 52),Z436⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5493 u63 63) u112 112) u127 127),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2332,Z6334,Z2332,Z2332⟩,⟨Z3505,Z6985,Z3505,Z3505⟩⟩,⟨⟨Z644,(R Z5014 u112 112),(R Z7753 u28 28),Z644⟩,⟨(R u126 Z1546 126),(R (R Z5652 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2607 u118 118),Z6638,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3710,(R Z7105 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1714,Z5830,Z1714,Z1714⟩,⟨(R u57 Z2942 57),Z6782,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3899,Z7244,Z3899,Z3899⟩⟩⟩,⟨⟨⟨Z164,Z4450,(R (R Z7451 u28 28) u52 52),Z164⟩,⟨Z1089,(R Z5294 u112 112),Z1089,Z1089⟩,⟨(R Z2157 u58 58),(R Z6130 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3339,(R Z6899 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z509,Z4923,(R Z7610 u52 52),Z509⟩,⟨Z1341,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z6408,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3568,(R Z7014 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5035 u63 63) u127 127),(R Z7792 u52 52),(R Z678 u30 30)⟩,⟨Z1590,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),Z1590,Z1590⟩,⟨Z2646,Z6713,Z2646,Z2646⟩,⟨Z3756,(R Z7143 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5163 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,(R (R Z5862 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u121 Z2958 121),Z6803,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4086 u107 107),Z7266,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4094 u112 112),Z7275,(R u1 Z5 1)⟩,⟨(R u26 Z869 26),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1788,Z5956,Z1788,Z1788⟩,⟨(R u121 Z2963 121),Z6810,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,(R (R Z4478 u100 100) u107 107),Z7462,Z247⟩,⟨(R (R Z1101 u21 21) u30 30),Z5301,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨Z2171,Z6142,Z2171,Z2171⟩,⟨Z3355,(R Z6907 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z519,Z4929,Z7619,Z519⟩,⟨Z1360,(R (R Z5550 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6418,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3575,Z7024,Z3575,Z3575⟩⟩,⟨⟨Z684,(R (R (R Z5041 u63 63) u112 112) u127 127),(R Z7801 u52 52),Z684⟩,⟨(R Z1603 u127 127),(R (R (R Z5707 u63 63) u100 100) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2660,Z6718,Z2660,Z2660⟩,⟨Z3763,Z7151,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4159 u84 84),Z7313,(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5212,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨Z3071,(R Z6840 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4587 u63 63) u127 127),Z7515,(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5437,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2213,Z6212,Z2213,Z2213⟩,⟨Z3417,(R Z6936 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z585 76),Z4962,Z7705,(R u76 Z585 76)⟩,⟨Z1388,(R (R Z5583 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2507,Z6520,Z2507,Z2507⟩,⟨Z3616,Z7057,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z714 7),(R Z5069 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,Z5775,Z1644,Z1644⟩,⟨(R Z2745 u21 21),Z6741,(R Z2745 u21 21),(R Z2745 u21 21)⟩,⟨Z3818,Z7184,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4223,Z7380,(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z5241,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1968 102),Z6032,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6860,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4654 u112 112),Z7549,(R u1 Z398 1)⟩,⟨Z1193,(R (R Z5474 u107 107) u112 112),Z1193,Z1193⟩,⟨Z2295,Z6284,Z2295,Z2295⟩,⟨Z3458,(R Z6961 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z620,Z4986,(R (R Z7739 u28 28) u52 52),Z620⟩,⟨Z1476,(R (R Z5631 u63 63) u127 127),Z1476,Z1476⟩,⟨Z2566,Z6580,Z2566,Z2566⟩,⟨Z3656,Z7082,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z751 71),(R Z5109 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5807 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2858 120),Z6761,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3864,(R Z7213 u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4375 u100 100),Z7419,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1058 85),(R (R Z5276 u63 63) u127 127),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z2105,Z6086,Z2105,Z2105⟩,⟨Z3319,Z6886,Z3319,Z3319⟩⟩,⟨⟨(R u26 Z460 26),(R Z4907 u84 84),(R Z7593 u28 28),(R u26 Z460 26)⟩,⟨(R u121 Z1274 121),(R (R Z5505 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2344,Z6358,Z2344,Z2344⟩,⟨Z3531,(R Z6993 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5020 u63 63) u127 127),(R Z7765 u28 28),(R Z651 u69 69)⟩,⟨Z1556,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1556,Z1556⟩,⟨Z2625,Z6664,Z2625,Z2625⟩,⟨Z3719,Z7122,Z3719,Z3719⟩⟩,⟨⟨Z811,(R Z5149 u84 84),Z811,Z811⟩,⟨(R Z1737 u38 38),(R Z5839 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2947 57),Z6787,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3959,(R Z7251 u28 28),Z3959,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4107,(R Z7288 u52 52),(R u1 Z11 1)⟩,⟨(R u26 Z878 26),(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5964,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6815,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4506 u100 100),Z7470,(R Z271 u38 38)⟩,⟨(R u85 Z1105 85),(R (R Z5309 u63 63) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z2185,(R Z6162 u52 52),Z2185,Z2185⟩,⟨Z3375,(R Z6915 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z573 76),Z4933,(R Z7628 u52 52),(R u76 Z573 76)⟩,⟨(R Z1365 u28 28),Z5562,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2423,Z6434,Z2423,Z2423⟩,⟨Z3593,(R Z7032 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z695,(R (R Z5046 u63 63) u127 127),Z7814,Z695⟩,⟨Z1614,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1614,Z1614⟩,⟨Z2664,Z6724,Z2664,Z2664⟩,⟨Z3778,(R Z7156 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u84 84),Z7328,(R u65 Z32 65)⟩,⟨Z922,Z5218,Z922,Z922⟩,⟨(R u102 Z1902 102),Z6004,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6845 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4603 u107 107),(R Z7523 u28 28),(R u71 Z330 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5445 u100 100) u107 107),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2245,(R Z6228 u52 52),Z2245,Z2245⟩,⟨Z3427,Z6940,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z589 76),(R Z4967 u100 100),Z7711,(R u76 Z589 76)⟩,⟨Z1392,(R Z5590 u100 100),Z1392,Z1392⟩,⟨(R u57 Z2518 57),Z6532,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,Z7061,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z722 7),(R Z5089 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1656 u128 128),(R (R Z5782 u63 63) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u62 Z2777 62),(R Z6746 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,Z7191,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4246,Z7398,(R u65 Z64 65)⟩,⟨Z971,(R (R Z5251 u100 100) u112 112),Z971,Z971⟩,⟨(R u7 Z1993 7),Z6044,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3181 62),(R Z6867 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4671 u63 63) u112 112) u127 127),(R Z7562 u52 52),(R u65 Z421 65)⟩,⟨(R Z1207 u56 56),(R Z5481 u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2310,Z6308,Z2310,Z2310⟩,⟨Z3472,Z6967,Z3472,Z3472⟩⟩,⟨⟨Z629,(R Z4992 u100 100),(R Z7745 u28 28),Z629⟩,⟨(R u85 Z1490 85),(R Z5636 u112 112),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6600,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3665,(R Z7093 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z768,(R Z5117 u84 84),Z768,Z768⟩,⟨(R u65 Z1698 65),(R Z5817 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6765,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3874,Z7220,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4391,Z7437,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5283 u107 107),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u121 Z2126 121),Z6104,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,(R Z6891 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z473,(R Z4913 u84 84),Z7598,Z473⟩,⟨(R u121 Z1280 121),(R Z5514 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2348,(R Z6364 u28 28),Z2348,Z2348⟩,⟨Z3546,(R (R Z6999 u28 28) u52 52),Z3546,Z3546⟩⟩,⟨⟨Z657,(R Z5024 u107 107),Z7769,Z657⟩,⟨(R Z1578 u63 63),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2632,Z6692,Z2632,Z2632⟩,⟨Z3733,(R Z7129 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z833 u21 21),(R Z5153 u84 84),(R Z833 u21 21),(R Z833 u21 21)⟩,⟨(R u102 Z1755 102),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2951 121),Z6792,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4055,(R Z7256 u28 28),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4123 u84 84),Z7294,(R u1 Z15 1)⟩,⟨(R u26 Z884 26),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1822,Z5976,Z1822,Z1822⟩,⟨(R u57 Z3022 57),Z6830,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4555 u107 107),(R Z7486 u52 52),(R u102 Z293 102)⟩,⟨Z1113,(R Z5422 u107 107),Z1113,Z1113⟩,⟨Z2194,Z6184,Z2194,Z2194⟩,⟨Z3384,Z6923,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z577 76),Z4953,(R Z7689 u28 28),(R u76 Z577 76)⟩,⟨Z1373,(R Z5568 u112 112),Z1373,Z1373⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6448,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3606,(R Z7043 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z701,(R (R Z5056 u63 63) u127 127),Z7827,Z701⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5766,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2697 120),Z6730,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3784,Z7162,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7349,(R u1 Z36 1)⟩,⟨Z932,Z5229,Z932,Z932⟩,⟨(R (R Z1923 u69 69) u103 103),Z6015,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z3117,Z6849,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z337 7),(R Z4623 u112 112),(R Z7528 u28 28),(R u7 Z337 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2253,Z6244,Z2253,Z2253⟩,⟨Z3443,Z6948,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z593 76),Z4975,Z7719,(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),(R Z5610 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2542 121),(R Z6548 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z7071,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z736 71),(R Z5096 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2837,Z6750,Z2837,Z2837⟩,⟨Z3841,Z7198,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4330,Z7404,(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5257 u63 63) u100 100) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R u126 Z3198 126),Z6873,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4702,Z7580,(R u65 Z428 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5488 u112 112),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2320,Z6318,Z2320,Z2320⟩,⟨Z3500,(R Z6982 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z637,(R (R (R Z5001 u63 63) u100 100) u127 127),(R Z7750 u28 28),Z637⟩,⟨(R u126 Z1536 126),(R (R Z5642 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6622 u52 52),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3703,Z7100,Z3703,Z3703⟩⟩,⟨⟨(R Z779 u12 12),(R Z5122 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R (R (R Z5822 u63 63) u112 112) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2939 57),Z6775,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3878,(R Z7238 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4419 u63 63) u127 127),(R Z7446 u28 28),Z160⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5291 u63 63) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z2141,Z6118,Z2141,Z2141⟩,⟨Z3327,Z6895,Z3327,Z3327⟩⟩,⟨⟨Z484,(R Z4919 u84 84),Z7605,Z484⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5522 u100 100),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2360 62),(R Z6395 u52 52),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3563,(R Z7007 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R Z675 u30 30),(R Z5029 u112 112),Z7779,(R Z675 u30 30)⟩,⟨Z1582,(R (R Z5688 u100 100) u112 112),Z1582,Z1582⟩,⟨Z2642,(R Z6704 u52 52),Z2642,Z2642⟩,⟨Z3741,(R (R Z7135 u28 28) u52 52),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),(R (R Z5856 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2955 121),Z6799,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4074 u100 100),Z7262,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4150 u84 84),Z7300,(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5189 u63 63) u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1841 u40 40) u52 52),Z5988,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u121 Z3046 121),Z6835,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4570,Z7497,(R u7 Z308 7)⟩,⟨(R Z1128 u118 118),Z5429,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2207,Z6200,Z2207,Z2207⟩,⟨Z3390,Z6929,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z581 76),Z4958,(R Z7696 u28 28),(R u76 Z581 76)⟩,⟨Z1377,Z5573,Z1377,Z1377⟩,⟨(R (R Z2475 u40 40) u64 64),Z6506,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3612,Z7050,Z3612,Z3612⟩⟩,⟨⟨Z705,(R Z5063 u84 84),(R Z7838 u52 52),Z705⟩,⟨Z1637,(R Z5770 u112 112),Z1637,Z1637⟩,⟨Z2722,Z6734,Z2722,Z2722⟩,⟨Z3803,(R Z7172 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4202,(R Z7359 u28 28),(R u1 Z40 1)⟩,⟨Z942,(R Z5235 u100 100),Z942,Z942⟩,⟨(R u102 Z1957 102),(R Z6024 u52 52),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3123 u128 128),(R Z6854 u52 52),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z387,(R (R Z4645 u63 63) u127 127),Z7535,Z387⟩,⟨(R u71 Z1174 71),Z5468,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2264 u12 12),Z6264,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3451,Z6953,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z597 76),Z4981,(R Z7733 u28 28),(R u76 Z597 76)⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z5616 u63 63) u127 127),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u121 Z2550 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,Z7075,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R (R (R (R Z5801 u63 63) u107 107) u112 112) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6756,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3860,(R Z7205 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z87,(R Z4343 u112 112),Z7412,Z87⟩,⟨(R u85 Z1051 85),Z5271,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u57 Z2093 57),Z6068,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3209 126),(R Z6881 u52 52),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z440,(R (R Z4719 u63 63) u127 127),(R Z7588 u28 28),Z440⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5495,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2334,Z6340,Z2334,Z2334⟩,⟨Z3509,Z6988,Z3509,Z3509⟩⟩,⟨⟨(R Z646 u69 69),Z5015,(R Z7755 u28 28),(R Z646 u69 69)⟩,⟨(R Z1547 u90 90),(R (R Z5663 u100 100) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2608 u118 118),Z6644,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3712,Z7106,Z3712,Z3712⟩⟩,⟨⟨Z787,(R (R (R Z5131 u84 84) u100 100) u112 112),Z787,Z787⟩,⟨Z1720,(R (R Z5831 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u57 Z2943 57),(R Z6783 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3903 u84 84),Z7245,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4462,(R Z7452 u28 28),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1092,(R Z5296 u112 112),Z1092,Z1092⟩,⟨(R Z2159 u58 58),(R Z6132 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3341,Z6900,Z3341,Z3341⟩⟩,⟨⟨(R Z514 u12 12),Z4924,Z7611,(R Z514 u12 12)⟩,⟨Z1352,Z5545,Z1352,Z1352⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6410 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3569,Z7016,Z3569,Z3569⟩⟩,⟨⟨Z679,(R Z5036 u112 112),Z7793,Z679⟩,⟨Z1591,(R Z5696 u100 100),Z1591,Z1591⟩,⟨Z2647,Z6714,Z2647,Z2647⟩,⟨Z3757,Z7145,Z3757,Z3757⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1770,(R (R Z5865 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u121 Z2959 121),(R Z6804 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4087 u107 107),Z7268,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4098,(R Z7276 u52 52),(R u1 Z6 1)⟩,⟨(R u26 Z873 26),(R (R Z5172 u84 84) u112 112),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1790,Z5958,Z1790,Z1790⟩,⟨(R u121 Z2964 121),Z6811,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z268,(R (R Z4486 u100 100) u112 112),(R Z7466 u52 52),Z268⟩,⟨(R Z1102 u30 30),(R (R Z5302 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨Z3357,Z6909,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z522 76),(R Z4930 u112 112),(R Z7621 u52 52),(R u76 Z522 76)⟩,⟨Z1361,(R Z5553 u107 107),Z1361,Z1361⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨Z3579,(R Z7025 u52 52),Z3579,Z3579⟩⟩,⟨⟨Z686,Z5042,(R Z7806 u52 52),Z686⟩,⟨(R Z1604 u127 127),(R (R Z5754 u107 107) u112 112),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2661,Z6720,Z2661,Z2661⟩,⟨Z3764,Z7152,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4162 u84 84) u112 112),Z7314,(R u65 Z26 65)⟩,⟨Z917,(R Z5213 u107 107),Z917,Z917⟩,⟨Z1885,Z5998,Z1885,Z1885⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6841 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4590 u107 107),Z7518,(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5441,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,⟨Z3422,Z6937,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z586 76),Z4964,Z7706,(R u76 Z586 76)⟩,⟨Z1389,(R (R Z5586 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u57 Z2509 57),Z6524,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R Z7058 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z716 7),(R Z5071 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z5777,Z1649,Z1649⟩,⟨(R u85 Z2761 85),Z6742,(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3823,Z7185,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4227 u112 112),(R Z7381 u52 52),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z5242,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6034,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6861 u52 52),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4658 u112 112),(R Z7550 u52 52),(R u1 Z402 1)⟩,⟨Z1203,(R Z5475 u107 107),Z1203,Z1203⟩,⟨Z2300,Z6292,Z2300,Z2300⟩,⟨Z3469,Z6963,Z3469,Z3469⟩⟩,⟨⟨Z621,Z4987,(R Z7741 u28 28),Z621⟩,⟨(R u85 Z1478 85),(R Z5632 u112 112),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2567,Z6592,Z2567,Z2567⟩,⟨Z3658,(R Z7085 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z754,(R Z5111 u84 84),Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6762 u52 52),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3866,Z7216,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4383,(R Z7421 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1060 85),(R (R Z5278 u107 107) u112 112),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u121 Z2115 121),Z6092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3320,Z6887,Z3320,Z3320⟩⟩,⟨⟨(R Z462 u12 12),(R Z4908 u84 84),(R Z7594 u28 28),(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2345,Z6360,Z2345,Z2345⟩,⟨Z3533,(R Z6994 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z652,(R Z5021 u107 107),(R (R Z7766 u28 28) u52 52),Z652⟩,⟨Z1558,(R (R Z5674 u100 100) u107 107),Z1558,Z1558⟩,⟨Z2626,(R Z6666 u52 52),Z2626,Z2626⟩,⟨Z3722,Z7124,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5150 u84 84) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1743 102),(R Z5841 u112 112),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6789,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3967,(R Z7253 u28 28),Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4114,Z7289,(R u1 Z12 1)⟩,⟨(R u26 Z879 26),(R Z5178 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5968,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z3018,(R Z6816 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4510 u63 63) u100 100) u127 127),Z7471,(R Z272 u38 38)⟩,⟨(R u85 Z1107 85),(R (R Z5312 u63 63) u127 127),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z2186,Z6172,Z2186,Z2186⟩,⟨Z3376,Z6916,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),Z4935,Z7629,(R u76 Z574 76)⟩,⟨Z1369,(R (R Z5565 u63 63) u127 127),Z1369,Z1369⟩,⟨(R Z2427 u63 63),Z6435,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3594,(R Z7034 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z696,Z5047,(R Z7817 u52 52),Z696⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5761 u112 112),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2665,Z6725,Z2665,Z2665⟩,⟨Z3780,Z7157,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4171 u84 84),Z7329,(R u65 Z33 65)⟩,⟨Z924,Z5220,Z924,Z924⟩,⟨(R u102 Z1903 102),Z6006,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z3105,(R (R Z6846 u28 28) u52 52),Z3105,Z3105⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u103 103),(R Z4614 u107 107),(R Z7524 u28 28),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u103 103)⟩,⟨(R u71 Z1161 71),(R (R Z5447 u100 100) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,Z6232,Z2247,Z2247⟩,⟨Z3428,Z6942,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z590 76),Z4969,Z7714,(R u76 Z590 76)⟩,⟨Z1393,(R (R Z5591 u100 100) u112 112),Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R Z6536 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z7062,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),(R Z5092 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u128 128),Z5784,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u62 Z2781 62),Z6747,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,(R Z7192 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4251 u63 63) u127 127),Z7400,(R u65 Z65 65)⟩,⟨Z973,(R Z5253 u100 100),Z973,Z973⟩,⟨(R u7 Z1995 7),Z6048,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3182 62),Z6868,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4674,Z7563,(R u65 Z422 65)⟩,⟨(R u120 Z1212 120),Z5482,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2313,(R Z6310 u28 28),Z2313,Z2313⟩,⟨Z3477,Z6968,Z3477,Z3477⟩⟩,⟨⟨Z631,(R (R Z4995 u100 100) u112 112),(R (R Z7746 u28 28) u52 52),Z631⟩,⟨Z1496,(R (R (R Z5637 u63 63) u112 112) u127 127),Z1496,Z1496⟩,⟨(R (R Z2582 u52 52) u58 58),Z6602,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3666,Z7096,Z3666,Z3666⟩⟩,⟨⟨Z773,(R (R Z5118 u84 84) u107 107),Z773,Z773⟩,⟨(R u65 Z1700 65),(R Z5818 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u104 Z2923 104) 120),(R Z6769 u28 28),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3875,Z7223,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4394 u112 112),Z7440,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u121 Z2128 121),Z6108,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z6892,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4914 u84 84) u112 112),Z7601,(R u76 Z477 76)⟩,⟨(R Z1282 u90 90),Z5515,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2351 62),Z6380,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3547,(R Z7000 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z663,(R Z5025 u107 107),Z7772,Z663⟩,⟨(R Z1579 u63 63),(R (R Z5680 u100 100) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2634 u52 52),(R Z6694 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3735,(R Z7130 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z840 65),(R Z5155 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1756 102),(R Z5848 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2952 121),Z6795,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4062,Z7257,Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4130 u84 84),(R Z7297 u28 28),(R u1 Z16 1)⟩,⟨Z887,(R Z5183 u84 84),Z887,Z887⟩,⟨Z1827,Z5978,Z1827,Z1827⟩,⟨(R u57 Z3032 57),Z6831,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4562 u112 112),(R Z7488 u52 52),(R (R Z294 u69 69) u72 72)⟩,⟨Z1114,Z5423,Z1114,Z1114⟩,⟨Z2196,Z6192,Z2196,Z2196⟩,⟨Z3385,Z6924,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z578 76),(R Z4954 u100 100),(R Z7690 u28 28),(R u76 Z578 76)⟩,⟨Z1374,(R Z5570 u112 112),Z1374,Z1374⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6500,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3609,Z7045,Z3609,Z3609⟩⟩,⟨⟨Z702,(R Z5058 u84 84),(R Z7828 u52 52),Z702⟩,⟨Z1633,(R (R Z5767 u63 63) u127 127),Z1633,Z1633⟩,⟨(R u120 Z2703 120),Z6731,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3786,Z7167,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4195,(R Z7354 u28 28),(R u1 Z37 1)⟩,⟨Z938,Z5231,Z938,Z938⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6016,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z3118 u128 128),Z6850,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4627,(R (R Z7529 u28 28) u52 52),(R u7 Z339 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5464 u107 107),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2254,Z6252,Z2254,Z2254⟩,⟨Z3445,(R Z6949 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z594 76),Z4977,Z7727,(R u76 Z594 76)⟩,⟨(R u76 Z1439 76),Z5611,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2544 121),(R Z6554 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,(R Z7072 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z739 71),(R Z5097 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R (R Z5796 u107 107) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2838,Z6751,Z2838,Z2838⟩,⟨Z3854,(R Z7200 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4331,Z7407,(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5268 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),(R Z6062 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3199 126),Z6878,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4706 u63 63) u127 127),Z7581,(R u65 Z430 65)⟩,⟨Z1235,(R Z5489 u112 112),Z1235,Z1235⟩,⟨Z2321,Z6324,Z2321,Z2321⟩,⟨Z3501,Z6983,Z3501,Z3501⟩⟩,⟨⟨Z638,(R Z5012 u107 107),(R Z7751 u28 28),Z638⟩,⟨(R u126 Z1541 126),(R (R Z5646 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2589,Z6628,Z2589,Z2589⟩,⟨Z3707,Z7101,Z3707,Z3707⟩⟩,⟨⟨(R Z780 u12 12),(R Z5123 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,Z5824,Z1706,Z1706⟩,⟨(R u57 Z2940 57),Z6779,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3879,Z7240,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4431,(R Z7447 u28 28),(R Z162 u12 12)⟩,⟨Z1076,(R Z5292 u112 112),Z1076,Z1076⟩,⟨Z2145,Z6120,Z2145,Z2145⟩,⟨Z3331,Z6897,Z3331,Z3331⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4920 u63 63) u84 84) u127 127),Z7606,(R Z491 u90 90)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5523 u100 100) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2364 62),(R Z6396 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3564,Z7009,Z3564,Z3564⟩⟩,⟨⟨(R Z676 u30 30),Z5030,(R Z7780 u52 52),(R Z676 u30 30)⟩,⟨Z1584,(R (R Z5689 u100 100) u112 112),Z1584,Z1584⟩,⟨Z2643,Z6708,Z2643,Z2643⟩,⟨Z3752,(R Z7136 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5159 u84 84) u107 107),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,⟨(R u121 Z2956 121),Z6800,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4082,(R Z7263 u52 52),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4151 u84 84),Z7303,(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1842 u52 52),(R Z5990 u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z3048 121),(R Z6837 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4575,(R Z7499 u52 52),(R u7 Z309 7)⟩,⟨Z1129,(R (R Z5430 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2209,Z6202,Z2209,Z2209⟩,⟨Z3412,Z6932,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z582 76),(R Z4959 u112 112),Z7698,(R u76 Z582 76)⟩,⟨Z1378,Z5575,Z1378,Z1378⟩,⟨(R Z2477 u64 64),Z6508,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,(R Z7051 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5064 u84 84) u107 107),(R Z7849 u52 52),(R u7 Z707 7)⟩,⟨Z1638,(R Z5772 u112 112),Z1638,Z1638⟩,⟨Z2731,Z6735,Z2731,Z2731⟩,⟨Z3805,Z7179,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4214,(R (R Z7360 u28 28) u52 52),(R u1 Z41 1)⟩,⟨Z943,Z5237,Z943,Z943⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6026,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3124,Z6855,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4646 u63 63) u127 127),Z7542,(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z5469,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2267 u12 12),Z6268,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3452,(R Z6957 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z598 76),(R Z4982 u107 107),(R Z7734 u28 28),(R u76 Z598 76)⟩,⟨(R Z1470 u30 30),(R (R Z5618 u107 107) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2551 121),(R Z6568 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,Z7076,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R Z5105 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),(R Z5802 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2851 u63 63),Z6757,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3861,Z7207,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,Z4350,(R Z7413 u28 28),Z88⟩,⟨(R u85 Z1053 85),Z5272,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u57 Z2095 57),Z6074,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6883 u52 52),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4731 u63 63) u127 127),(R Z7589 u28 28),(R u26 Z446 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5498 u63 63) u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2336,(R Z6342 u52 52),Z2336,Z2336⟩,⟨Z3512,Z6989,Z3512,Z3512⟩⟩,⟨⟨(R Z647 u69 69),Z5016,(R (R Z7757 u28 28) u52 52),(R Z647 u69 69)⟩,⟨Z1553,(R (R Z5665 u100 100) u112 112),Z1553,Z1553⟩,⟨(R Z2611 u118 118),(R Z6646 u52 52),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3713,(R Z7118 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5136 u84 84) u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1726,(R (R Z5834 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u57 Z2944 57),Z6784,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z3939 u107 107),(R Z7246 u52 52),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4467 u63 63) u127 127),Z7454,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R (R (R Z5297 u63 63) u112 112) u127 127),Z1095,Z1095⟩,⟨(R Z2161 u58 58),Z6134,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3351,Z6902,Z3351,Z3351⟩⟩,⟨⟨(R Z515 u12 12),(R Z4925 u100 100),Z7614,(R Z515 u12 12)⟩,⟨Z1353,Z5546,Z1353,Z1353⟩,⟨(R u126 Z2384 126),(R Z6411 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3570,Z7018,Z3570,Z3570⟩⟩,⟨⟨Z680,(R Z5037 u112 112),(R Z7794 u52 52),Z680⟩,⟨Z1600,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1600,Z1600⟩,⟨Z2648,Z6715,Z2648,Z2648⟩,⟨Z3759,Z7146,Z3759,Z3759⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5165 u84 84) u112 112),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1771,(R (R Z5868 u63 63) u127 127),Z1771,Z1771⟩,⟨(R u121 Z2960 121),Z6807,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4090,(R Z7270 u52 52),Z4090,Z4090⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4099,Z7279,(R u1 Z7 1)⟩,⟨(R u26 Z875 26),(R (R Z5173 u84 84) u112 112),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1791,Z5960,Z1791,Z1791⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6812,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4490 u100 100),Z7467,(R Z269 u38 38)⟩,⟨(R u85 Z1103 85),(R (R Z5306 u63 63) u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2180,Z6158,Z2180,Z2180⟩,⟨Z3372,Z6910,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z525 76),Z4931,Z7622,(R u76 Z525 76)⟩,⟨(R Z1363 u28 28),(R Z5557 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,Z6424,Z2402,Z2402⟩,⟨Z3589,Z7026,Z3589,Z3589⟩⟩,⟨⟨Z690,Z5043,Z7812,Z690⟩,⟨(R Z1605 u127 127),(R Z5755 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2662,(R Z6721 u28 28),Z2662,Z2662⟩,⟨Z3775,Z7154,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4166 u84 84),(R Z7322 u28 28),(R u65 Z27 65)⟩,⟨Z918,(R Z5215 u112 112),Z918,Z918⟩,⟨(R Z1893 u38 38),Z6000,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6842 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4594 u107 107) u112 112),(R Z7520 u52 52),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z6224,Z2243,Z2243⟩,⟨Z3424,Z6938,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4965 u63 63) u127 127),Z7708,(R u76 Z587 76)⟩,⟨Z1390,(R Z5588 u100 100),Z1390,Z1390⟩,⟨(R u57 Z2512 57),(R Z6526 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,Z7059,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u128 128),(R (R Z5778 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u85 Z2764 85),Z6744,(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3824,Z7188,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4231,Z7392,(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z5243,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z6036,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6865,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4666 u112 112),(R Z7555 u52 52),(R u65 Z415 65)⟩,⟨(R Z1205 u56 56),(R Z5479 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2304,Z6296,Z2304,Z2304⟩,⟨Z3470,Z6964,Z3470,Z3470⟩⟩,⟨⟨Z626,Z4989,(R Z7742 u28 28),Z626⟩,⟨(R u85 Z1481 85),(R Z5633 u112 112),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2570,(R Z6594 u52 52),Z2570,Z2570⟩,⟨Z3661,Z7087,Z3661,Z3661⟩⟩,⟨⟨Z758,(R Z5113 u84 84),Z758,Z758⟩,⟨(R u65 Z1694 65),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6763,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3868,(R Z7217 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4386 u107 107),(R Z7434 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1064 85),(R Z5279 u107 107),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u121 Z2117 121),(R Z6094 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z6888,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z467 76),(R Z4911 u84 84),(R (R Z7595 u28 28) u52 52),(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),(R Z5509 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,(R Z6362 u28 28),Z2346,Z2346⟩,⟨Z3534,(R Z6995 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z653,(R (R Z5022 u107 107) u112 112),(R Z7767 u28 28),Z653⟩,⟨Z1574,(R (R Z5676 u100 100) u107 107),Z1574,Z1574⟩,⟨Z2630,Z6672,Z2630,Z2630⟩,⟨Z3725,(R Z7126 u52 52),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z819 1),(R Z5151 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1744 102),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2949 121),Z6790,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4050 u84 84),(R Z7254 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4117 u63 63) u127 127),(R Z7290 u52 52),(R u1 Z13 1)⟩,⟨(R u26 Z881 26),(R Z5179 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5970,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z3020 57),Z6817,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4511 u63 63) u100 100) u127 127),(R Z7472 u52 52),(R u102 Z291 102)⟩,⟨(R u85 Z1108 85),(R Z5419 u100 100),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2187,Z6176,Z2187,Z2187⟩,⟨Z3378,Z6918,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4936 u63 63) u127 127),(R Z7630 u52 52),(R u76 Z575 76)⟩,⟨Z1370,(R Z5566 u112 112),Z1370,Z1370⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6440,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3595,Z7035,Z3595,Z3595⟩⟩,⟨⟨Z699,(R (R Z5050 u63 63) u127 127),Z7819,Z699⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5762,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2693 120),Z6728,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3782,Z7159,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4182 u84 84),Z7345,(R (R u65 Z34 65) u69 69)⟩,⟨Z926,(R (R Z5221 u63 63) u127 127),Z926,Z926⟩,⟨(R u102 Z1905 102),Z6008,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3106,(R Z6847 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7525 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5449 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,Z6236,Z2248,Z2248⟩,⟨Z3430,(R Z6944 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z591 76),(R Z4970 u107 107),Z7715,(R u76 Z591 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2538 121),(R Z6542 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3639,Z7064,Z3639,Z3639⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5093 u84 84) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1658 u128 128),(R (R Z5785 u63 63) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u62 Z2790 62),Z6748,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3835,Z7194,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4319,(R Z7401 u28 28),(R u65 Z66 65)⟩,⟨Z976,(R Z5254 u100 100),Z976,Z976⟩,⟨(R u7 Z1996 7),Z6050,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),Z6870,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4690 u63 63) u127 127),(R Z7564 u52 52),(R u65 Z424 65)⟩,⟨(R u120 Z1217 120),Z5486,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2316,(R Z6312 u28 28),Z2316,Z2316⟩,⟨Z3488,(R Z6969 u52 52),Z3488,Z3488⟩⟩,⟨⟨Z632,(R Z4998 u100 100),(R Z7747 u28 28),Z632⟩,⟨(R u126 Z1530 126),Z5638,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6614,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3668,(R Z7097 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z774,(R Z5119 u84 84),Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z5819 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6772,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3876,Z7224,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,Z4399,(R Z7442 u52 52),Z141⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5285 u112 112),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z2131 u107 107),Z6112,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3325,Z6893,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z479 76),(R Z4915 u84 84),(R Z7603 u52 52),(R u76 Z479 76)⟩,⟨(R u26 Z1296 26),Z5517,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u62 Z2354 62),Z6386,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3548,Z7002,Z3548,Z3548⟩⟩,⟨⟨Z665,(R Z5027 u107 107),(R Z7774 u52 52),Z665⟩,⟨Z1580,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1580,Z1580⟩,⟨(R Z2635 u52 52),(R Z6695 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3737,(R Z7131 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u102 Z1757 102),(R (R (R Z5849 u63 63) u112 112) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2953 121),(R Z6796 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4063,Z7258,Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4135 u84 84),Z7298,(R u1 Z17 1)⟩,⟨Z897,(R (R (R Z5186 u63 63) u84 84) u127 127),Z897,Z897⟩,⟨Z1833,Z5980,Z1833,Z1833⟩,⟨(R u57 Z3033 57),Z6832,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4563 u112 112),(R Z7491 u28 28),(R u7 Z304 7)⟩,⟨Z1116,(R Z5424 u112 112),Z1116,Z1116⟩,⟨Z2198,(R Z6194 u28 28),Z2198,Z2198⟩,⟨Z3386,Z6925,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z579 76),Z4956,(R Z7693 u28 28),(R u76 Z579 76)⟩,⟨Z1375,(R (R (R Z5571 u63 63) u112 112) u127 127),Z1375,Z1375⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6502,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3610,Z7046,Z3610,Z3610⟩⟩,⟨⟨Z703,(R Z5059 u84 84),(R Z7830 u52 52),Z703⟩,⟨Z1634,(R Z5768 u112 112),Z1634,Z1634⟩,⟨(R (R Z2716 u84 84) u100 100),Z6732,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3789,(R Z7168 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4199,(R Z7355 u28 28),(R u1 Z38 1)⟩,⟨Z940,Z5233,Z940,Z940⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6020,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z3119 u128 128),Z6852,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4635,(R Z7530 u28 28),(R u7 Z340 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5466 u112 112),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2256,(R Z6256 u28 28),Z2256,Z2256⟩,⟨Z3446,Z6950,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4978 u63 63) u127 127),(R Z7728 u52 52),(R u76 Z595 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5612,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z6556 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7073,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z740 71),(R Z5098 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1668 1),(R (R Z5798 u107 107) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2848 u56 56),Z6753,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,Z7202,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4334 u107 107),(R Z7409 u52 52),(R u65 Z70 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5269,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),(R Z6064 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R Z6879 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4707 u63 63) u127 127),Z7584,(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5492 u112 112),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2325,Z6328,Z2325,Z2325⟩,⟨Z3503,Z6984,Z3503,Z3503⟩⟩,⟨⟨Z641,Z5013,(R (R Z7752 u28 28) u52 52),Z641⟩,⟨(R u126 Z1542 126),(R (R Z5649 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2602,Z6632,Z2602,Z2602⟩,⟨Z3708,Z7103,Z3708,Z3708⟩⟩,⟨⟨(R Z783 u12 12),(R Z5125 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,(R (R Z5827 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2941 57),Z6780,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3881,Z7241,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4434 u107 107),(R Z7449 u28 28),(R Z163 u12 12)⟩,⟨Z1088,(R Z5293 u112 112),Z1088,Z1088⟩,⟨Z2151,Z6128,Z2151,Z2151⟩,⟨Z3333,Z6898,Z3333,Z3333⟩⟩,⟨⟨Z493,Z4922,Z7608,Z493⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5524 u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2367 62),Z6400,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3566,Z7012,Z3566,Z3566⟩⟩,⟨⟨(R Z677 u30 30),Z5034,Z7791,(R Z677 u30 30)⟩,⟨Z1585,(R (R Z5691 u100 100) u112 112),Z1585,Z1585⟩,⟨Z2645,(R Z6710 u52 52),Z2645,Z2645⟩,⟨Z3754,Z7141,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5160 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,(R (R Z5859 u63 63) u127 127),Z1767,Z1767⟩,⟨(R u121 Z2957 121),Z6802,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4083,Z7265,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4154 u84 84) u107 107),(R Z7305 u52 52),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),Z5208,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5992 u28 28),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u121 Z3059 121),Z6838,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4582,(R Z7512 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z5431 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,Z6206,Z2210,Z2210⟩,⟨Z3413,Z6933,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z583 76),Z4960,Z7701,(R u76 Z583 76)⟩,⟨Z1379,(R (R Z5576 u63 63) u127 127),Z1379,Z1379⟩,⟨(R (R Z2479 u40 40) u64 64),Z6512,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3614,Z7052,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5066 u84 84) u112 112),(R Z7851 u52 52),(R u7 Z710 7)⟩,⟨Z1640,(R (R (R Z5773 u63 63) u112 112) u127 127),Z1640,Z1640⟩,⟨(R Z2741 u21 21),Z6737,(R Z2741 u21 21),(R Z2741 u21 21)⟩,⟨Z3806,Z7180,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,Z7367,(R u1 Z42 1)⟩,⟨Z958,(R Z5238 u107 107),Z958,Z958⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6028,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6856,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4647 u63 63) u127 127),(R Z7544 u52 52),(R u1 Z392 1)⟩,⟨Z1182,Z5471,Z1182,Z1182⟩,⟨(R u76 Z2284 76),Z6272,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3454,Z6958,Z3454,Z3454⟩⟩,⟨⟨Z599,(R Z4984 u112 112),(R Z7735 u28 28),Z599⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5621 u107 107),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2556,Z6572,Z2556,Z2556⟩,⟨Z3652,Z7078,Z3652,Z3652⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5106 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1677 1),(R Z5803 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 Z2852 120),Z6758,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3862,Z7208,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4362,Z7415,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1054 85),Z5273,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u57 Z2097 57),Z6076,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z450 26),(R Z4904 u84 84),(R Z7590 u28 28),(R u26 Z450 26)⟩,⟨(R u57 Z1248 57),(R (R Z5502 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2339,Z6348,Z2339,Z2339⟩,⟨Z3515,(R Z6990 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R Z649 u69 69),Z5017,(R Z7763 u28 28),(R Z649 u69 69)⟩,⟨Z1554,(R Z5670 u100 100),Z1554,Z1554⟩,⟨(R Z2612 u118 118),Z6652,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3715,Z7120,Z3715,Z3715⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1732,(R (R Z5837 u63 63) u127 127),Z1732,Z1732⟩,⟨(R u57 Z2945 57),Z6785,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3947 u112 112),(R Z7249 u28 28),(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4474 u100 100),(R Z7459 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1097 u21 21) u30 30),Z5298,(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R Z2162 u58 58),Z6136,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3352,Z6903,Z3352,Z3352⟩⟩,⟨⟨(R Z517 u12 12),Z4927,Z7615,(R Z517 u12 12)⟩,⟨Z1355,Z5547,Z1355,Z1355⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6412 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3572,Z7019,Z3572,Z3572⟩⟩,⟨⟨Z681,(R Z5038 u112 112),(R Z7796 u52 52),Z681⟩,⟨(R Z1601 u127 127),(R (R (R Z5701 u63 63) u100 100) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2649,Z6716,Z2649,Z2649⟩,⟨Z3760,Z7148,Z3760,Z3760⟩⟩,⟨⟨Z864,(R Z5168 u84 84),Z864,Z864⟩,⟨Z1773,(R (R Z5871 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4091,Z7271,Z4091,Z4091⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37280 ok37280)
