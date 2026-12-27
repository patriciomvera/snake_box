import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s29734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 131948912001064) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 1026943867054456890) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040878283) (lf 999873890375745544) (lf 16040878283) (lf 16040878283))) (node (node (lf 13490004101) (lf 100059450884107) (lf 13490004101) (lf 13490004101)) (node (lf 95119165653132) (lf 9150449846254446313516) (lf 95119165653132) (lf 95119165653132)) (node (lf 8043744303020015894674) (lf 9150611991234194735176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 828753601907441700) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 1035953267681312868) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 1080976068271767604) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 1103478675124649996) (lf 16711885001) (lf 16711885001)) (node (lf 3293455) (lf 118759604551750) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 8265042150715703230492) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 8043699250522946633782) (lf 13624713411) (lf 13624713411)) (node (lf 9371950412022486253726) (lf 1103503966308384816) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3342667))) (node (node (node (lf 1335429) (lf 900805696441352220) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 1008922871206674472) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793800333) (lf 9150485886046581620800) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332299202606) (lf 8781316788803793485836) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95118293082253) (lf 116553870163979) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 900819985864507444) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 9371954912317672259668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 999900283352629284) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182836931262867980292) (lf 774704901707366428) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622839) (lf 1117010363385823284) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 1103492969312894996) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195173)) (node (node (lf 10537361549) (lf 8265123215508996046876) (lf 10537361549) (lf 10537361549)) (node (lf 112713432342723) (lf 8855464076158700388406) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 1103512764146368586) (lf 15369789635) (lf 15369789635)) (lf 3227993))) (node (node (node (lf 4630585349) (lf 94561490010123) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 900814488306352172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 8265105220901695832128) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762097385646) (lf 8191327223218675843084) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 81605370723245044590002182) (lf 1008911878976176192) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 123151745237044) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061571222) (lf 9372062999808240975958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310257855) (lf 972878685722574886) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671546515) (lf 1008892084880834588) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244535) (lf 1144039658134208564) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 1103500666297057306) (lf 53332690034775) (lf 53332690034775)) (lf 3178801)) (node (node (lf 1826975) (lf 819749693805658152) (lf 1826975) (lf 1826975)) (node (lf 7822338331541218279556) (lf 954873077803057210) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099004218327990436) (lf 828747002958528520) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359079))) (node (node (node (lf 13221798021) (lf 116557292929076) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 9150404810258172526636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396716473472743178256) (lf 7896161336625625464904) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 2023635) (lf 8191102048734865047574) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 963886877818667092) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1144019866924613684) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495457864) (lf 1103473177297993736) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3547567) (lf 101166881488944) (lf 3547567) (lf 3547567))) (node (node (lf 12416376969) (lf 981870486714007580) (lf 12416376969) (lf 12416376969)) (node (lf 1144019871287591070) (lf 1116992771199549494) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862871) (lf 134701315047462) (lf 140202833862871) (lf 140202833862871)) (lf 3522881)) (node (node (lf 12953297041) (lf 117653515960360) (lf 12953297041) (lf 12953297041)) (node (lf 4899528713) (lf 963886874261880890) (lf 4899528713) (lf 4899528713)) (node (lf 16175128805) (lf 792708305905909768) (lf 16175128805) (lf 16175128805)) (lf 3424627)))) (node (node (node (node (lf 548869) (lf 9060024331) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 954868679756480552) (lf 12013887651) (lf 12013887651)) (node (lf 14698537163) (lf 1080989262411497530) (lf 14698537163) (lf 14698537163)) (node (lf 15973761226) (lf 5682263784414951669772) (lf 15973761226) (lf 15973761226))) (node (node (lf 221195) (lf 963870384875814966) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 9150566957436944203852) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114800375) (lf 7010528450110397169700) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161191059) (lf 1117024658043895920) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 981901273039798324) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 1103492968776024076) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 1071975470918910040) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820755) (lf 8412634117704157593628) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 9371864823832450269238) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 134703731900490) (lf 15101321437) (lf 15101321437)) (lf 3244369))) (node (node (node (lf 1597575) (lf 9328558120) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 1144030862041055272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 8265060184905422045248) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 828753600296828940) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552835717) (lf 123151745237003) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 1008906378532012084) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 9150666041026793046100) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130777) (lf 972867685371658276) (lf 16712130777) (lf 16712130777))) (node (node (lf 14295408787) (lf 8264916049926136627228) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 1035947767908483124) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 1103472078725873686) (lf 15101305051) (lf 15101305051)) (lf 3260711)) (node (node (lf 14832345229) (lf 8412724189696705167388) (lf 14832345229) (lf 14832345229)) (node (lf 125907840311491) (lf 900825483422728250) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 100064618266676) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 981879282806980652) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510190665) (lf 8486484164185122619456) (lf 6510190665) (lf 6510190665)) (node (lf 16175194289) (lf 747678906701889556) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433745) (lf 954873081225707592) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 136347495383092) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777753) (lf 9150612004428334268512) (lf 1777753) (lf 1777753)) (node (lf 140204243140798) (lf 8191210143922015158310) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14429708439) (lf 1116978477548339228) (lf 14429708439) (lf 14429708439)) (node (lf 69823216672815) (lf 1117024657037197364) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 134702523777060) (lf 69825498701903) (lf 69825498701903)) (lf 3326257)) (node (node (lf 12819095703) (lf 954857684640038952) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167501956) (lf 1080973869248479290) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65428391780423) (lf 828752500516749320) (lf 65428391780423) (lf 65428391780423)) (lf 3539303))) (node (node (node (lf 319495) (lf 119852807651339) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 954857684640153644) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 9371900862525073948744) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 999900282413105174) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 1008923973335646294) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 981894675969933364) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 1103486371437723656) (lf 14564384981) (lf 14564384981)) (node (lf 3227913) (lf 882802288686039088) (lf 3227913) (lf 3227913))) (node (node (lf 1515669) (lf 1080949679992553500) (lf 1515669) (lf 1515669)) (node (lf 175926223028272) (lf 7896071254737473241142) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245099727) (lf 1103512761730449446) (lf 122610245099727) (lf 122610245099727)) (lf 3227973)) (node (node (lf 1843345) (lf 126450682724392) (lf 1843345) (lf 1843345)) (node (lf 48933166948361) (lf 1144030862041055290) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175128777) (lf 101164197134344) (lf 16175128777) (lf 16175128777)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 85770966990876) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 1116998268757737512) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167996997) (lf 1144040757645852730) (lf 5167996997) (lf 5167996997)) (node (lf 130857051963562) (lf 6493920523659648335884) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1269899) (lf 1035927978913873974) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 8486484153190006341676) (lf 4228243499) (lf 4228243499)) (node (lf 121510330785989) (lf 8265105231896812109908) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114783975) (lf 7010555471708161441828) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 85765799608348) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1080980466318344244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 1103472078591655956) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 999903577189695550) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 8265096193911231774748) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734412161093) (lf 9150539923744552026166) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 134702925660222) (lf 1859683) (lf 1859683)) (lf 3391829))) (node (node (node (lf 1335443) (lf 112159246352424) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1026943867054456872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 647239) (lf 9371864829330008408128) (lf 647239) (lf 647239)) (node (lf 140203907735727) (lf 828759097855049740) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046280383705464964) (lf 131948912001035) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688745) (lf 1116992771199516724) (lf 62125695688745) (lf 62125695688745)) (node (lf 47834326425623) (lf 8486511197877514797142) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007261) (lf 828755801064947750) (lf 2007261) (lf 2007261))) (node (node (lf 954848892909928580) (lf 819740897712701468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483357) (lf 1026943867054456884) (lf 483357) (lf 483357)) (node (lf 15101305045) (lf 134700241305622) (lf 15101305045) (lf 15101305045)) (lf 3457321)) (node (node (lf 4228112411) (lf 9371954881531346681884) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 981890277923356730) (lf 112713432342661) (lf 112713432342661)) (node (lf 195719848542276) (lf 828743704423596040) (lf 195719848542276) (lf 195719848542276)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 3892740107) (lf 10000343173) (lf 10000343173)) (node (lf 1333088032240467976) (lf 1080958476085526572) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6510190609) (lf 8855446067257749012544) (lf 6510190609) (lf 6510190609)) (node (lf 811091) (lf 972858889278636052) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 1035937874518523976) (lf 1695883) (lf 1695883)) (node (lf 132504104607889) (lf 954868679756480564) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348809) (lf 9150666047623862812768) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 8191327237512327004198) (lf 3195139) (lf 3195139))) (node (node (lf 118209782210711) (lf 8412535038512355262492) (lf 118209782210711) (lf 118209782210711)) (node (lf 140200686117047) (lf 900819985864540214) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364451359) (lf 1103492970386636836) (lf 69825364451359) (lf 69825364451359)) (lf 3359031)) (node (node (lf 12953313437) (lf 1116987273641295912) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821732469624815622) (lf 963882476215304250) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400238163494748198) (lf 6494001586253917896712) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3309935))) (node (node (node (lf 1368199) (lf 126452897726516) (lf 1368199) (lf 1368199)) (node (lf 3020201997) (lf 1080958476085575724) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 9150548940839411433544) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 972859988790263830) (lf 2007253) (lf 2007253))) (node (node (lf 1187981) (lf 1117010364392734806) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 1117002666804314164) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 1103500665089097736) (lf 16711885015) (lf 16711885015)) (node (lf 3178765) (lf 104465953243198) (lf 3178765) (lf 3178765))) (node (node (lf 14564139157) (lf 7527136358968959959068) (lf 14564139157) (lf 14564139157)) (node (lf 12953526449) (lf 8486367065097252634678) (lf 12953526449) (lf 12953526449)) (node (lf 140202699612319) (lf 134701583482922) (lf 140202699612319) (lf 140202699612319)) (lf 3227975)) (node (node (lf 1335331) (lf 100059450884136) (lf 1335331) (lf 1335331)) (node (lf 13490495625) (lf 1080981565829988410) (lf 13490495625) (lf 13490495625)) (node (lf 16711983305) (lf 1071957875511640072) (lf 16711983305) (lf 16711983305)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235524636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1008918473160097832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495237412451287052) (lf 7527172407557188288576) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856897071) (lf 666609715362562060) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 42334217805837) (lf 105557411708939) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 9150611975841031946284) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 9150548947436481200212) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 882806693040783396) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509587) (lf 1026906483658653724) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 1008923970718318644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 134702523645972) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 8191327254005001420868) (lf 3162395) (lf 3162395))) (node (node (lf 1946378261) (lf 8265105201110486532124) (lf 1946378261) (lf 1946378261)) (node (lf 55530505150469) (lf 8855419040162426601526) (lf 55530505150469) (lf 55530505150469)) (node (lf 6913024067) (lf 1103512763743715396) (lf 6913024067) (lf 6913024067)) (lf 3359063))) (node (node (node (lf 1089541) (lf 123154362794024) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 1144050653250650152) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989323) (lf 8412670166292385923136) (lf 6375989323) (lf 6375989323)) (node (lf 17114718415) (lf 101164465569804) (lf 17114718415) (lf 17114718415))) (node (node (lf 253969) (lf 954868683179196480) (lf 253969) (lf 253969)) (node (lf 62126769446953) (lf 112155286782004) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804653084887) (lf 8486529212276024311894) (lf 135804653084887) (lf 135804653084887)) (node (lf 1720444884563640414) (lf 855785095410728998) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256777031044682629126) (lf 918820090991247388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 434221) (lf 1144037459110920244) (lf 434221) (lf 434221)) (node (lf 14832803997) (lf 1103512760656707606) (lf 14832803997) (lf 14832803997)) (lf 3244331)) (node (node (lf 6375858207) (lf 8855473069064303984668) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 1080969471201902650) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789637) (lf 6124994647185017716744) (lf 15369789637) (lf 15369789637)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 105562444922932) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 7896026213243641315372) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396644405983100600336) (lf 9371972915721065496640) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2007267) (lf 7453223278585886048278) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 1117004866834595916) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 1026926274868150324) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769429) (lf 1103463281693196296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 101166478835754) (lf 3318163) (lf 3318163))) (node (node (lf 12416376981) (lf 900805692213379100) (lf 12416376981) (lf 12416376981)) (node (lf 140200551833759) (lf 1008906378532044854) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195727) (lf 1103478676869480486) (lf 123710025195727) (lf 123710025195727)) (lf 3522871)) (node (node (lf 15101075615) (lf 105557411659816) (lf 15101075615) (lf 15101075615)) (node (lf 4899528773) (lf 1035940071326974010) (lf 4899528773) (lf 4899528773)) (node (lf 16577847527) (lf 747672309632122888) (lf 16577847527) (lf 16577847527)) (lf 3457393))) (node (node (node (lf 9740205138888510980100) (lf 131950724382772) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 8486511190180933402696) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 101165405093914) (lf 8121147479) (lf 8121147479))) (node (node (lf 1450129) (lf 1080987064931844192) (lf 1450129) (lf 1450129)) (node (lf 11437512784544503578646) (lf 981896874993221684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368585) (lf 1103464381473275916) (lf 14564368585) (lf 14564368585)) (node (lf 3162383) (lf 107764488126532) (lf 3162383) (lf 3162383))) (node (node (lf 14564139145) (lf 9150449837458353291292) (lf 14564139145) (lf 14564139145)) (node (lf 5033730115) (lf 8265042165009354391606) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 1103489672657010736) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490121)) (node (node (lf 87650737709102135901454371) (lf 105557411708968) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 99739700883462732043010058) (lf 1026940568519524410) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131956832239816) (lf 882780298453483528) (lf 131956832239816) (lf 131956832239816)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 136347495383080) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 1035951066443415610) (lf 13758980291) (lf 13758980291)) (node (lf 16040878251) (lf 8191327221019652587528) (lf 16040878251) (lf 16040878251))) (node (node (lf 900799099506311300) (lf 864791193073483830) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96768634421388) (lf 9371810775139363586092) (lf 96768634421388) (lf 96768634421388)) (node (lf 1744981) (lf 9372026963314640552008) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 747687702794911780) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 1080989263955099748) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1117004865827602484) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187843240136) (lf 134702523580428) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326223) (lf 122058139484230) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 8855337961075482624028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 8265060179407863906358) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 134702926594110) (lf 1843297) (lf 1843297)) (lf 3391821))) (node (node (node (lf 1597573) (lf 963856091224653852) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 1026937269984591912) (lf 125355869642914) (lf 125355869642914)) (node (lf 120960038027460) (lf 9371846814931498893376) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194343) (lf 828752500785184780) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552868493) (lf 117653516009483) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 918834384642424884) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 9150611997831264501844) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25233924214) (lf 1071957877390688292) (lf 25233924214) (lf 25233924214))) (node (node (lf 10182981046450943836164) (lf 7379472334386467536924) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 1144031961552699444) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253801626) (lf 1103500665894404116) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309861)) (node (node (lf 14832345243) (lf 8412697168098940895260) (lf 14832345243) (lf 14832345243)) (node (lf 117111478853827) (lf 9371972910223507357750) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 1103503968992739416) (lf 15369789603) (lf 15369789603)) (lf 3277145))) (node (node (node (lf 1409392645) (lf 94567328546860) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 918828887084269612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 9150548936441364922432) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 8781623033578455236620) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1026926277217255488) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491159056) (lf 125351036928052) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1108004270019068054) (lf 9150593986731289870426) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140203773386943) (lf 999900283486847014) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12282159251) (lf 1026906483658752028) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956091) (lf 1080990361923141684) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 1103473179177041956) (lf 69825498701915) (lf 69825498701915)) (lf 3211569)) (node (node (lf 10671579287) (lf 94561892663336) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 963880277192015930) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 693629114103578632) (lf 1892455) (lf 1892455)) (lf 3408231))) (node (node (node (lf 1105927) (lf 116553870114827) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 864785690750566444) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 8265096218100487585864) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 828759098526138390) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1008922873824018516) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 918844280247222324) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987498056) (lf 1103475376321282056) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3383707) (lf 972878686393663536) (lf 3383707) (lf 3383707))) (node (node (lf 14563860617) (lf 1008892084880883740) (lf 14563860617) (lf 14563860617)) (node (lf 9371810785588483047582) (lf 7379562420672666271798) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025162911) (lf 1103492970520854566) (lf 123710025162911) (lf 123710025162911)) (lf 3547567)) (node (node (lf 15100780689) (lf 119852807651368) (lf 15100780689) (lf 15100780689)) (node (lf 48933166964745) (lf 1008922871206674490) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711999717) (lf 7969786148149640167432) (lf 16711999717) (lf 16711999717)) (lf 3506547)))) (node (node (node (node (lf 155655) (lf 100064618266635) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 981890277923356712) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 1144039658134208570) (lf 14698504387) (lf 14698504387)) (node (lf 15973761194) (lf 6051198665889813790732) (lf 15973761194) (lf 15973761194))) (node (node (lf 352267) (lf 1008906381149601846) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 9371900847131911159852) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 8486511192379956658252) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 765702101304426532) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 774704900767809564) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 1008922871206674484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 1103500665357533196) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326229) (lf 882809985267433534) (lf 3326229) (lf 3326229))) (node (node (lf 711654513434574986) (lf 8855355975473992138780) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1017928978064244931) (lf 7896161326730020814902) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101321433) (lf 134704671424600) (lf 15101321433) (lf 15101321433)) (lf 3293521))) (node (node (node (lf 1204363) (lf 100059182333963) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 1008923970718318632) (lf 125355869642884) (lf 125355869642884)) (node (lf 120960037978252) (lf 8486421113790339317824) (lf 120960037978252) (lf 120960037978252)) (node (lf 140203907735783) (lf 7969741114352389636108) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552966797) (lf 125351036928011) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 1026920777309929524) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 9372062998708729348180) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130745) (lf 999889283538534436) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537312389) (lf 8412490002516081475612) (lf 10537312389) (lf 10537312389)) (node (lf 532539) (lf 1080983764853276724) (lf 532539) (lf 532539)) (node (lf 14832853205) (lf 1103473178237517846) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 990878240020267148) (lf 8486511165991677591580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 918839882200645690) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859779) (lf 828739306377019400) (lf 1859779) (lf 1859779)) (lf 3440987))) (node (node (node (lf 4630683653) (lf 100059182432267) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1008900880973856812) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583932489) (lf 9371927879724791709760) (lf 7583932489) (lf 7583932489)) (node (lf 16175186096) (lf 882806691967041556) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695889) (lf 963880280480464968) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 139646432919604) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 8855473106447699329120) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203706269886) (lf 882796791127900198) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14429905047) (lf 1144000075715215388) (lf 14429905047) (lf 14429905047)) (node (lf 69823216672799) (lf 1144046255204073524) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701855) (lf 1103486373316771876) (lf 69825498701855) (lf 69825498701855)) (lf 3375413)) (node (node (lf 14966579351) (lf 963864884028997672) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 1117002666804314170) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 738665110377365512) (lf 61029808136231) (lf 61029808136231)) (lf 3162479))) (node (node (node (lf 581639) (lf 123154362794036) (lf 581639) (lf 581639)) (node (lf 3288703013) (lf 981879282807029804) (lf 3288703013) (lf 3288703013)) (node (lf 5704933395) (lf 8043744296414825070664) (lf 5704933395) (lf 5704933395)) (node (lf 1108019663920054450) (lf 855766397270605846) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 139273) (lf 1026938371845161046) (lf 139273) (lf 139273)) (node (lf 100067571941522) (lf 1008916274136809524) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709622509769) (lf 1103489669972656136) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260681) (lf 972874282441424944) (lf 3260681) (lf 3260681))) (node (node (lf 1777813) (lf 1116978477548388380) (lf 1777813) (lf 1777813)) (node (lf 106115691389105) (lf 8043645207327418089526) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612375) (lf 1103478677137915946) (lf 140202699612375) (lf 140202699612375)) (lf 3342661)) (node (node (lf 1843393) (lf 131948911951912) (lf 1843393) (lf 1843393)) (node (lf 5973286921) (lf 1008923970718318650) (lf 5973286921) (lf 5973286921)) (node (lf 16711999689) (lf 909828288926007304) (lf 16711999689) (lf 16711999689)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 85765396856839) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1144019866924613672) (lf 55528357437477) (lf 55528357437477)) (node (lf 5167996941) (lf 1117024657037197370) (lf 5167996941) (lf 5167996941)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 1080963975187660854) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 8412724198492798189612) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 8412679184486756958292) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 792723699068698660) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161240211) (lf 864776894657396764) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1117009263874179124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 1103473178103300116) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 8191327250706466537534) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 8412670146501176623132) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505183301) (lf 9371900852629469298742) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 1103500668712976446) (lf 6913040483) (lf 6913040483)) (lf 3424597))) (node (node (node (lf 1597587) (lf 116557292929064) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1117015860944044072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 778319) (lf 7896161332227578953792) (lf 778319) (lf 778319)) (node (lf 17114718439) (lf 7010555458514021908492) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046286980976582794) (lf 136347495383051) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605737) (lf 1144014369366392884) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 8855446079352376918102) (lf 52232641372183) (lf 52232641372183)) (node (lf 1999068) (lf 828759099599880230) (lf 1999068) (lf 1999068))) (node (node (lf 1237015) (lf 85765799706652) (lf 1237015) (lf 1237015)) (node (lf 532533) (lf 1035951066443415604) (lf 532533) (lf 532533)) (node (lf 15101305037) (lf 1103492969447112726) (lf 15101305037) (lf 15101305037)) (lf 3522857)) (node (node (lf 6375596059) (lf 8486529180390187106332) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 1008911876090232890) (lf 125908377215173) (lf 125908377215173)) (node (lf 195719848542244) (lf 7231790284410349322248) (lf 195719848542244) (lf 195719848542244)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 9328607284) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732491784) (lf 1116987273641361452) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7583932433) (lf 9150593972437638709312) (lf 7583932433) (lf 7583932433)) (node (lf 811059) (lf 6125057705276382412822) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 1080973870792310856) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 963875879145439284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 9372063005305799114848) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 7010555475006696325162) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 8486322014807327686684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140200686117039) (lf 918834384642457654) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424664186958) (lf 1103500666968145956) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3408183)) (node (node (lf 15100797085) (lf 1144008871808172072) (lf 15100797085) (lf 15100797085)) (node (lf 98531217821735768226848774) (lf 981896874993221690) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012120989734) (lf 828753600028393480) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342703))) (node (node (node (lf 1122313) (lf 126450682724363) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 7379562415175108132908) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 9371909869724328706120) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 8191327228716233981974) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 1117010364661170262) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1144024264971190324) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 1103503963624030216) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 972881985465417790) (lf 3195149) (lf 3195149))) (node (node (lf 1515657) (lf 7822284264148849655836) (lf 1515657) (lf 1515657)) (node (lf 106115624272048) (lf 8855301946572114755638) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202699579599) (lf 1103500667370799146) (lf 140202699579599) (lf 140202699579599)) (lf 3260743)) (node (node (lf 2617548835) (lf 864791188308672552) (lf 2617548835) (lf 2617548835)) (node (lf 14564270217) (lf 1117010363385823290) (lf 14564270217) (lf 14564270217)) (node (lf 16712081609) (lf 7231979435594699227144) (lf 16712081609) (lf 16712081609)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 85770967138332) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1117004865827602472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793849541) (lf 7822320312737077985344) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438291535) (lf 7453151215494289850380) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 80999653353768227677749252) (lf 105562444922938) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 9371972904725949218860) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 8412724220483030745172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 101166076182564) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122323) (lf 1116978477548240924) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 1026938369496236084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 1103486372243030036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 999910174259494982) (lf 3244315) (lf 3244315))) (node (node (lf 1946378253) (lf 8412679153700431380508) (lf 1946378253) (lf 1946378253)) (node (lf 55531042021381) (lf 8855446061760190873654) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024035) (lf 134704670638150) (lf 6913024035) (lf 6913024035)) (lf 3424599))) (node (node (node (lf 872488965) (lf 125353386082344) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 819749693805723692) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 9150539929242110165056) (lf 6375989319) (lf 6375989319)) (node (lf 17114718383) (lf 972878683977744396) (lf 17114718383) (lf 17114718383))) (node (node (lf 385041) (lf 954868683447631936) (lf 385041) (lf 385041)) (node (lf 62125695639569) (lf 116553870164020) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610110881943) (lf 9150611998930776129622) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563640382) (lf 882806693175001126) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777044238822162438) (lf 954848888547082268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 434205) (lf 1035953265466703924) (lf 434205) (lf 434205)) (node (lf 14832738461) (lf 1103472078994309146) (lf 14832738461) (lf 14832738461)) (lf 3260715)) (node (node (lf 1302683) (lf 9371981903129110954012) (lf 1302683) (lf 1302683)) (node (lf 125907840311429) (lf 1116998268757737530) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789605) (lf 828744803935240200) (lf 15369789605) (lf 15369789605)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 109960223064116) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 8264961094718503436332) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396716463577138528272) (lf 9371981922920320254016) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2007251) (lf 6494001593950499291158) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 1117004867103031372) (lf 1695903) (lf 1695903)) (node (lf 1080969475564863632) (lf 1035933474257109044) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426865737) (lf 1103464381204840456) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 972878685991010346) (lf 3350935) (lf 3350935))) (node (node (lf 1237129) (lf 918820090991296540) (lf 1237129) (lf 1237129)) (node (lf 864796144030826654) (lf 1026920777309962294) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862875) (lf 134702523793446) (lf 140202833862875) (lf 140202833862875)) (lf 3309887)) (node (node (lf 1286289) (lf 109955995041832) (lf 1286289) (lf 1286289)) (node (lf 48933166964805) (lf 1080976068271767610) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 7969741112153366380552) (lf 16040911015) (lf 16040911015)) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 136347495333899) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792728653582860428) (lf 8265006130714777223212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 8855446071655795523656) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 972878684917268506) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 1008918473160097844) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885013) (lf 1103466580496564236) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 972885284000301124) (lf 3211535) (lf 3211535))) (node (node (lf 972878684649324680) (lf 7527172387765978988572) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033746499) (lf 9150485880549023481910) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161194654) (lf 134701986136112) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3162443)) (node (node (lf 11208532131) (lf 112155286781992) (lf 11208532131) (lf 11208532131)) (node (lf 12175202411205714526218) (lf 1080983764853276730) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136354878750920) (lf 7969876220142187741192) (lf 136354878750920) (lf 136354878750920)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 139646432919592) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 1117015860944044090) (lf 14698520779) (lf 14698520779)) (node (lf 16040681643) (lf 8781623031379431981064) (lf 16040681643) (lf 16040681643))) (node (node (lf 1138699) (lf 900819990092513334) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9372062992111659581512) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7969741127546529169444) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1080990363466727526) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1144026463994478644) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1103489670241091596) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 972888582535184458) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 9150485866255372320796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 8855355989767643299894) (lf 15235326147) (lf 15235326147)) (node (lf 6510338137) (lf 134703329247300) (lf 6510338137) (lf 6510338137)) (lf 3178833))) (node (node (node (lf 1204359) (lf 1026906483658555403) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 1035944469373550632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713499443340) (lf 7822338327135587500096) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114734831) (lf 7010501415318493364236) (lf 17114734831) (lf 17114734831))) (node (node (lf 95118293049477) (lf 119852807700491) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 954863182198259764) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 9371972926716181774420) (lf 1761367) (lf 1761367)) (node (lf 206716307161176) (lf 855774093852000292) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981059645553156100) (lf 7527046286976412385308) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 136352328261814) (lf 1008926169741606964) (lf 136352328261814) (lf 136352328261814)) (node (lf 990912328639266970) (lf 1103512760522489876) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162407)) (node (node (lf 86322065875085) (lf 8486484144393913319452) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571876035) (lf 9371981917422762115126) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892579) (lf 1103512765085892696) (lf 1892579) (lf 1892579)) (lf 3342681))) (node (node (node (lf 2483134469) (lf 94561892663307) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 954857684640104492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 9371909865326282195008) (lf 16040845519) (lf 16040845519)) (node (lf 7584210993) (lf 7969732111551181389844) (lf 7584210993) (lf 7584210993))) (node (node (lf 1187975) (lf 1035933476472012864) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 126450682773556) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568621101206) (lf 9150666044325327929434) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204243271902) (lf 1071957877524906022) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14429642899) (lf 1035913683047710748) (lf 14429642899) (lf 14429642899)) (node (lf 69823350956087) (lf 1117019159478976564) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 1103475378200330276) (lf 69825498701911) (lf 69825498701911)) (lf 3244337)) (node (node (lf 12819095707) (lf 864785690750451752) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 981894675969933370) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365639) (lf 7969687068957837836296) (lf 61029808365639) (lf 61029808365639)) (lf 3424615))) (node (node (node (lf 73735) (lf 117656804573236) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 900814488306401324) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 8855392028460266979400) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 101165136658454) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1080980467862077524) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 954873077803057204) (lf 3959873587) (lf 3959873587)) (node (lf 119311441764553) (lf 1103478674856214536) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178761) (lf 1071957878195994672) (lf 3178761) (lf 3178761))) (node (node (lf 14564139159) (lf 1026906483658801180) (lf 14564139159) (lf 14564139159)) (node (lf 1144019320927797406) (lf 7527136373262611120182) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862863) (lf 1103500667102363686) (lf 140202833862863) (lf 140202833862863)) (lf 3178821)) (node (node (lf 15101075613) (lf 123151745187880) (lf 15101075613) (lf 15101075613)) (node (lf 5973286981) (lf 1035944469373550650) (lf 5973286981) (lf 5973286981)) (node (lf 15504023753) (lf 855785093397463048) (lf 15504023753) (lf 15504023753)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 112159246352395) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 1008911876090232872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 1080990361923141690) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973564586) (lf 6124985642184786214924) (lf 15973564586) (lf 15973564586))) (node (node (lf 614411) (lf 1008906381418037302) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8412679162496524402732) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 8855473095452583051340) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 7969759141945038684196) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 85765396955164) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1026937269984591924) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 1103464382010146836) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 7969876249829001691198) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 7896161312436369653788) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 8265096208204882935862) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 134705074077790) (lf 15101305049) (lf 15101305049)) (lf 3342673))) (node (node (node (lf 1335435) (lf 105562176487464) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 1026938369496236072) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 8855355995265201438784) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 7010528436916257636364) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6346382602072256233604) (lf 126450682773515) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 1035927976698888244) (lf 16040583343) (lf 16040583343)) (node (lf 65426915254343) (lf 9150566962934502342742) (lf 65426915254343) (lf 65426915254343)) (node (lf 16711884985) (lf 8191264186018032074788) (lf 16711884985) (lf 16711884985))) (node (node (lf 14295474325) (lf 9150359765465805717532) (lf 14295474325) (lf 14295474325)) (node (lf 483381) (lf 1117012562409111604) (lf 483381) (lf 483381)) (node (lf 14832853197) (lf 134702523662358) (lf 14832853197) (lf 14832853197)) (lf 3326247)) (node (node (lf 1302559) (lf 8855446047466539712540) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 954868679756480570) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859747) (lf 630578719320277000) (lf 1859747) (lf 1859747)) (lf 3162463))) (node (node (node (lf 4630814725) (lf 100064886702132) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 1026915279751774252) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167980561) (lf 8412724209487914467392) (lf 5167980561) (lf 5167980561)) (node (lf 974947) (lf 101165002440724) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 1008916276754251848) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 900825483422728244) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603593) (lf 9150621011627589025888) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 972868784883286054) (lf 3162371) (lf 3162371))) (node (node (lf 100615985488019) (lf 819740897981153308) (lf 100615985488019) (lf 100615985488019)) (node (lf 96114251527134608588390430) (lf 1144050653250650164) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451415) (lf 1103489671851704356) (lf 69825364451415) (lf 69825364451415)) (lf 3391797)) (node (node (lf 14966841503) (lf 1008900880973791272) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 1144024264971190330) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219142) (lf 7969732104954111623176) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244399))) (node (node (node (lf 1122439) (lf 125351036878859) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 1008900880973905964) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 8265105225299742343240) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 7969849206241004863510) (lf 2040053) (lf 2040053))) (node (node (lf 401425) (lf 1035945571099918422) (lf 401425) (lf 401425)) (node (lf 3557072917) (lf 1026930672914726964) (lf 3557072917) (lf 3557072917)) (node (lf 15101272279) (lf 134699301781512) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 1071953475719970864) (lf 3293449) (lf 3293449))) (node (node (lf 12416360585) (lf 1144000075715264540) (lf 12416360585) (lf 12416360585)) (node (lf 12953575609) (lf 8265006136212335362102) (lf 12953575609) (lf 12953575609)) (node (lf 122610245099679) (lf 134702523826218) (lf 122610245099679) (lf 122610245099679)) (lf 3162439)) (node (node (lf 15101075601) (lf 136347495333928) (lf 15101075601) (lf 15101075601)) (node (lf 12101460469257547055112) (lf 1026938369496236090) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16712081637) (lf 972878683709308936) (lf 16712081637) (lf 16712081637)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 85770967089180) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 1117002666804314152) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 1144046255204073530) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 7010429357724455305228) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1663115) (lf 1080963975456096310) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 8486511174787770613804) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237829) (lf 8486466160781729382484) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783927) (lf 7969786163542802956324) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 954848888546983964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1144030862041055284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 1103475377126588436) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293463) (lf 972885277557702724) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 9150539909450900865052) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 8265105215404137693238) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806339) (lf 134703328313412) (lf 6778806339) (lf 6778806339)) (lf 3473749))) (node (node (node (lf 1597603) (lf 116553870016523) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 1117018059967332392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 909391) (lf 8043735284817523802176) (lf 909391) (lf 909391)) (node (lf 16040911055) (lf 7969786150348663422988) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046286980775231620) (lf 139646432919563) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695672361) (lf 105557411708980) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151174) (lf 9150593984532266614870) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 792724798580326438) (lf 2089087) (lf 2089087))) (node (node (lf 47832446984211) (lf 864776894657495068) (lf 47832446984211) (lf 47832446984211)) (node (lf 532525) (lf 1080987063388209204) (lf 532525) (lf 532525)) (node (lf 15101304989) (lf 1103500666028621846) (lf 15101304989) (lf 15101304989)) (lf 3162411)) (node (node (lf 4228112407) (lf 8855464061865049227292) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 1026926274868150330) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603336999258325028) (lf 666607516339306504) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 105562176487476) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1144008871808237612) (lf 1400875) (lf 1400875)) (node (lf 7584096329) (lf 9371954901322555981888) (lf 7584096329) (lf 7584096329)) (node (lf 1666396739890462770) (lf 828752501456273430) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 1117002668079775816) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880044) (lf 981890277923356724) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426882121) (lf 9372063008604333998182) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 7969786166841337839658) (lf 3260675) (lf 3260675))) (node (node (lf 1237141) (lf 8855256896282189807644) (lf 1237141) (lf 1237141)) (node (lf 140200686117023) (lf 954863182198292534) (lf 140200686117023) (lf 140200686117023)) (node (lf 105784551419033653416149022) (lf 1103503965503078436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424567)) (node (node (lf 1581215) (lf 100059182432296) (lf 1581215) (lf 1581215)) (node (lf 98531217821735768159698950) (lf 1008918473160097850) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911075) (lf 7010510420318724866056) (lf 16040911075) (lf 16040911075)) (lf 3375473))) (node (node (node (lf 40134926016521) (lf 126453166161972) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292621) (lf 7527136367765052981292) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 8265123239698251857992) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 828753601236353050) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187977) (lf 1026943869403299936) (lf 1187977) (lf 1187977)) (node (lf 65424633159703) (lf 954875276826345524) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272277) (lf 1103512759717183496) (lf 15101272277) (lf 15101272277)) (node (lf 3244301) (lf 999903583229689918) (lf 3244301) (lf 3244301))) (node (node (lf 1777801) (lf 8412580074508629049372) (lf 1777801) (lf 1777801)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 140202699579551) (lf 134702523875376) (lf 140202699579551) (lf 140202699579551)) (lf 3293511)) (node (node (lf 2885984291) (lf 1026920777309929512) (lf 2885984291) (lf 2885984291)) (node (lf 118760746287240) (lf 1144031961552699450) (lf 118760746287240) (lf 118760746287240)) (node (lf 1117024664420122824) (lf 855758700689211400) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 85765799510027) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 1144026463994478632) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 8265042170506912530496) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143398363182) (lf 7969660049559096819724) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 81000833945388945089052676) (lf 109955995090955) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 100059450884148) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 8855446078252865290324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372063017957162926262) (lf 909828290805055524) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 46731190509573) (lf 774704901304713244) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526455) (lf 1035945568885194804) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 1103489670777962516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 999917870841004102) (lf 3277083) (lf 3277083))) (node (node (lf 1946329101) (lf 9150548916650155622428) (lf 1946329101) (lf 1946329101)) (node (lf 97926090784102505085681668) (lf 9150593966940080570422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 134705073340486) (lf 15504023779) (lf 15504023779)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 126452897726504) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 94561892728876) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 9371900858127027437632) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 999900281742016524) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253963) (lf 963875882433953856) (lf 253963) (lf 253963)) (node (lf 91880723694654925561987088) (lf 117653516009524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568621101266) (lf 9371981935014948159574) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1720444884563509310) (lf 101166210400294) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256777044239291965446) (lf 963856087936040988) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 368669) (lf 1080989262411497524) (lf 368669) (lf 368669)) (node (lf 8265136760400524181660) (lf 134702523695130) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309867)) (node (node (lf 1302679) (lf 9372026939125384740892) (lf 1302679) (lf 1302679)) (node (lf 125908377182341) (lf 1144019866924613690) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 675614715594063880) (lf 125909316706469) (lf 125909316706469)) (lf 3506533))) (node (node (node (lf 11074183301) (lf 109955995041803) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 8412535047308448284716) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473472877428752) (lf 9372026958916594040896) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 2007219) (lf 828753600967917590) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 963886877550231636) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1080969471201902644) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 1103466580228128776) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 855785096081817648) (lf 3482023) (lf 3482023))) (node (node (lf 1515671) (lf 954848888547131420) (lf 1515671) (lf 1515671)) (node (lf 1144019871287656622) (lf 1035927976698921014) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025195679) (lf 1103486373450989606) (lf 123710025195679) (lf 123710025195679)) (lf 3350935)) (node (node (lf 1581213) (lf 112155286732840) (lf 1581213) (lf 1581213)) (node (lf 40136939708425) (lf 1117004865827602490) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 828759097586614280) (lf 16577781927) (lf 16577781927)) (lf 3359091))) (node (node (node (lf 9740205152082650513412) (lf 139646432870407) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96768634470564) (lf 8412580083304722071596) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569923) (lf 9150593976835685220424) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 972862187813519386) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 1117015862219309152) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 1026932871938015284) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272265) (lf 1103472078054785036) (lf 15101272265) (lf 15101272265)) (node (lf 3244303) (lf 999906881764573252) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 7822320292945868685340) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 9371846809433940754486) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918371161129118) (lf 1103492971191943216) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195211)) (node (node (lf 11476967587) (lf 123151745237032) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 1117012562409111610) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355549855944) (lf 8191237149027105013768) (lf 136355549855944) (lf 136355549855944)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 918839882200645672) (lf 15235080355) (lf 15235080355)) (node (lf 13893198019) (lf 1144037459110920250) (lf 13893198019) (lf 13893198019)) (node (lf 15235375275) (lf 5534689831825006821388) (lf 15235375275) (lf 15235375275))) (node (node (lf 106507) (lf 954863185889493046) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 8412670155297269645356) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 8855392030659290234956) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 6494019616045590200356) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1117019160485757030) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 963886874261880884) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 134699570216972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 999917876880851032) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 8265060165114212745244) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 9150503894947532996662) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818520) (lf 16443179078) (lf 193520556818520) (lf 193520556818520)) (lf 3211601))) (node (node (node (lf 1335431) (lf 9060122664) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 1117009263874179112) (lf 125355399856260) (lf 125355399856260)) (node (lf 120960038027404) (lf 8043699256020504772672) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194319) (lf 7969732107153134878732) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093893) (lf 119856096297018) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 963870381587218484) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587207) (lf 9371981933915436531796) (lf 48934106587207) (lf 48934106587207)) (node (lf 25233924184) (lf 7969876235535350530084) (lf 25233924184) (lf 25233924184))) (node (node (lf 10537312403) (lf 7822194192156302082076) (lf 10537312403) (lf 10537312403)) (node (lf 3959775259) (lf 1026940568519524404) (lf 3959775259) (lf 3959775259)) (node (lf 999919527894007962) (lf 1103466581167652886) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943)) (node (node (lf 10537312397) (lf 9371927859933582409756) (lf 10537312397) (lf 10537312397)) (node (lf 117111747289283) (lf 9372062982216054931510) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1103512765488545886) (lf 15504007363) (lf 15504007363)) (lf 3359067))) (node (node (node (lf 4630618117) (lf 94567328596012) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 963864884029063212) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510207049) (lf 8412697187890150195264) (lf 6510207049) (lf 6510207049)) (node (lf 202317723713584) (lf 828753600833699860) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302673) (lf 1116998270033264704) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 131948912001076) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 9372063002007264231514) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204243271870) (lf 7969849215037097885734) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12282224791) (lf 1080949679992504348) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 1144040757645852724) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001951) (lf 1103478676735262756) (lf 53332690001951) (lf 53332690001951)) (lf 3309873)) (node (node (lf 14966579355) (lf 918828887084204072) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 1008916274136809530) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 6125057697579801018376) (lf 56631493189671) (lf 56631493189671)) (lf 3457383))) (node (node (node (lf 188423) (lf 117653515960331) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 918828887084318764) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 9150539933640156676168) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 972878684648833046) (lf 1859763) (lf 1859763))) (node (node (lf 139277) (lf 1117009264881107028) (lf 139277) (lf 139277)) (node (lf 12282388643) (lf 963880277192015924) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 134702523547656) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211529) (lf 7231979457584931782704) (lf 3211529) (lf 3211529))) (node (node (lf 1220745) (lf 1035913683047759900) (lf 1220745) (lf 1220745)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 140202833862815) (lf 1103503965637296166) (lf 140202833862815) (lf 140202833862815)) (lf 3195205)) (node (node (lf 1581201) (lf 125351036878888) (lf 1581201) (lf 1581201)) (node (lf 4899512329) (lf 1080980466318344250) (lf 4899512329) (lf 4899512329)) (node (lf 16712081639) (lf 882806691161735176) (lf 16712081639) (lf 16712081639)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 117656804573195) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1026926274868150312) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1117019159478976570) (lf 1679437) (lf 1679437)) (node (lf 15168258218) (lf 6272559594774731063308) (lf 15168258218) (lf 15168258218))) (node (node (lf 1155211) (lf 1026920779659116598) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 8486466138791496826924) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 9372026965513663807564) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130743) (lf 828759099465662500) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 819740897712603164) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 1035944469373550644) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 1103466581033435156) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 972881979022819390) (lf 3211543) (lf 3211543))) (node (node (lf 981871590655615114) (lf 8043735265026314502172) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55530505150531) (lf 8855392018564662329398) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709958095064) (lf 134706147819630) (lf 123709958095064) (lf 123709958095064)) (lf 3375445))) (node (node (node (lf 1597579) (lf 109960223064104) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 1117010363385823272) (lf 56628540137507) (lf 56628540137507)) (node (lf 647243) (lf 9150503900445091135552) (lf 647243) (lf 647243)) (node (lf 140203907735759) (lf 7969759128750899150860) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7526974222789667537028) (lf 131948912001031) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 1080963973643681844) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8412724221582542372950) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521802424) (lf 8191327236412815376420) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295408773) (lf 9371720694350722990108) (lf 14295408773) (lf 14295408773)) (node (lf 483373) (lf 1144034160575987764) (lf 483373) (lf 483373)) (node (lf 14832853149) (lf 1103489670912180246) (lf 14832853149) (lf 14832853149)) (lf 3408169)) (node (node (lf 2080595991) (lf 9150593952646429409308) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 963875879145439290) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 7969624018563054534664) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 9060171828) (lf 9463472261) (lf 9463472261)) (node (lf 1333091880732508196) (lf 1035922479140732972) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7584096333) (lf 8486511185782886891584) (lf 7584096333) (lf 7584096333)) (node (lf 974931) (lf 882786895523250196) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 1026930675263766600) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 918839882200645684) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 9371981940512506298464) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 999890383050162214) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145171) (lf 7379517370382741323804) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691372703) (lf 864791188308705334) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451407) (lf 134701180829732) (lf 69825364451407) (lf 69825364451407)) (lf 3473717)) (node (node (lf 1302685) (lf 1080958476085461032) (lf 1302685) (lf 1302685)) (node (lf 98531217785703672605851654) (lf 954875276826345530) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219110) (lf 8191093033839028895752) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3285391))) (node (node (node (lf 1237127) (lf 125353654517812) (lf 1237127) (lf 1237127)) (node (lf 3288702989) (lf 1026915279751823404) (lf 3288702989) (lf 3288702989)) (node (lf 14430150867) (lf 8486466154184659615816) (lf 14430150867) (lf 14430150867)) (node (lf 2007269) (lf 8191210135125922136086) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 1080981567373705302) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 1080973869248479284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564384969) (lf 1103492968507588616) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 882809992917844030) (lf 3326217) (lf 3326217))) (node (node (lf 14563844233) (lf 7379562406379015110684) (lf 14563844233) (lf 14563844233)) (node (lf 12953575601) (lf 8412580088802280210486) (lf 12953575601) (lf 12953575601)) (node (lf 140202699612367) (lf 1103489672254357546) (lf 140202699612367) (lf 140202699612367)) (lf 3211591)) (node (node (lf 1008911880251736208) (lf 139646432870440) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14564270277) (lf 1035945568885194810) (lf 14564270277) (lf 14564270277)) (node (lf 16175112393) (lf 999900281473581064) (lf 16175112393) (lf 16175112393)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 85765396856843) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 963882476215304232) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167947789) (lf 1144050653250650170) (lf 5167947789) (lf 5167947789)) (node (lf 62129856897103) (lf 7231790286609372577804) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155085) (lf 105562176487482) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8855464070661142249516) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 8855401042256591503444) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 855785095276511268) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 963856087935942684) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 981902372551442484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 1103478675661520916) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 999906875724578884) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 8043744272225569259548) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 9371909859828724056118) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806307) (lf 1103500669115629636) (lf 6778806307) (lf 6778806307)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 117656804573224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1144039658134208552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 8265096213702441074752) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 855785093665898508) (lf 16040911023) (lf 16040911023))) (node (node (lf 139275) (lf 900825487650652224) (lf 139275) (lf 139275)) (node (lf 62126769446957) (lf 109955995090996) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151126) (lf 9371954913417183887446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 7969786164642314584102) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856606773254) (lf 900805692213329948) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532509) (lf 1117015860944044084) (lf 532509) (lf 532509)) (node (lf 14832804045) (lf 1103503964563554326) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 6375596055) (lf 9371972895929856196636) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 1035933474257109050) (lf 125907571875973) (lf 125907571875973)) (node (lf 195719848296484) (lf 7969660047360073564168) (lf 195719848296484) (lf 195719848296484)) (lf 3375461))) (node (node (node (lf 10000375941) (lf 105557411659787) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 819749694074175532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510157841) (lf 8855464081656258527296) (lf 6510157841) (lf 6510157841)) (node (lf 2023669) (lf 738672806958759958) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 1008918475777507404) (lf 1695879) (lf 1695879)) (node (lf 1080961229026328720) (lf 1008911876090232884) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332425) (lf 1103458883646619656) (lf 53332287332425) (lf 53332287332425)) (node (lf 3285391) (lf 855785095679164458) (lf 3285391) (lf 3285391))) (node (node (lf 10134659209) (lf 864776894657544220) (lf 10134659209) (lf 10134659209)) (node (lf 140200551833775) (lf 963870381587251254) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195735) (lf 1103512761596231716) (lf 123710025195735) (lf 123710025195735)) (lf 3473719)) (node (node (lf 1843359) (lf 3892740136) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 1026932871938015290) (lf 1646665) (lf 1646665)) (node (lf 15504007335) (lf 7231871349203642138632) (lf 15504007335) (lf 15504007335)) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 131950455947316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 7822284272944942678060) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 9371927884122838220872) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 855785094605422618) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 1035951068658057312) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 963882476215304244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762026697) (lf 1103463281961631756) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326221) (lf 1071961177267748926) (lf 3326221) (lf 3326221))) (node (node (lf 1777849) (lf 8855301932278463594524) (lf 1777849) (lf 1777849)) (node (lf 4765294659) (lf 7822320307239519846454) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161194702) (lf 1103486374122078256) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3342663)) (node (node (lf 2886000675) (lf 1144014369366392872) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1008926169741606970) (lf 1663051) (lf 1663051)) (node (lf 136355549855972) (lf 7969849198544423469064) (lf 136355549855972) (lf 136355549855972)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 85771235573788) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 963886874261880872) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793849485) (lf 8855337980866691924032) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503584177088541343790) (lf 8191020978444014092300) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 81000834017446539126980612) (lf 112155286781963) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 864791188308672564) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 9150593983432754987092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 972878685588357156) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 6715389547731715719196) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184567) (lf 1080981565829988404) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 134700107087892) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359011)) (node (node (lf 10537361557) (lf 9371909845535072895004) (lf 10537361557) (lf 10537361557)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 134706147213382) (lf 1876195) (lf 1876195)) (lf 3178841))) (node (node (node (lf 2483101701) (lf 131950455947304) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 864785690750517292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 8043744292016778559552) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 972854491232124940) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385055) (lf 1008911878707740736) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 119852807700532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999917878962176150) (lf 9150666042126304673878) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204310388959) (lf 909828290939273254) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84023517546408279781031942) (lf 981870486713958428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1117018059967332404) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 134700509741082) (lf 1826911) (lf 1826911)) (lf 3326251)) (node (node (lf 1564831) (lf 94561490010152) (lf 1564831) (lf 1564831)) (node (lf 8412670172896167502018) (lf 918844280247222330) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 7969669054559328321544) (lf 15369543845) (lf 15369543845)) (lf 3539301))) (node (node (node (lf 13221666949) (lf 112155286732811) (lf 13221666949) (lf 13221666949)) (node (lf 11611234467) (lf 8855256905078282829868) (lf 11611234467) (lf 11611234467)) (node (lf 12396716473472877395984) (lf 9372062987713613070400) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 2023651) (lf 747680006213517334) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 963886874261880843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 1116998268757737524) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438565960) (lf 1103472077786349576) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3514795) (lf 882806693846089776) (lf 3514795) (lf 3514795))) (node (node (lf 1777815) (lf 963856087936090140) (lf 1777815) (lf 1777815)) (node (lf 1144019871287656606) (lf 1080963973643714614) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025162959) (lf 1103489671985922086) (lf 123710025162959) (lf 123710025162959)) (lf 3440961)) (node (node (lf 1843357) (lf 116553870114856) (lf 1843357) (lf 1843357)) (node (lf 5973286983) (lf 1144026463994478650) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365720846502) (lf 7231916385199915925512) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859))) (node (node (node (lf 9740205152083120300038) (lf 139646432870411) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 96768634470540) (lf 8486367059599694495788) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 9371954905720602493000) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 6494001601647080685604) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 1144037459715145824) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 1035940071326974004) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 1103473177566429196) (lf 16711950553) (lf 16711950553)) (node (lf 3260687) (lf 111063023042630) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 8043681221830785957916) (lf 50031738724379) (lf 50031738724379)) (node (lf 6644359235) (lf 7822338321638029361206) (lf 6644359235) (lf 6644359235)) (node (lf 9371954918370892693662) (lf 1103500667773452336) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244363)) (node (node (lf 12013838499) (lf 125351036928040) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 1144034160575987770) (lf 13893214411) (lf 13893214411)) (node (lf 136355549839560) (lf 972852292208869384) (lf 136355549839560) (lf 136355549839560)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p29734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90e038824284c3024c1304f3181263cc224ec6710939054e0378152815f023c05740ad811e02b2059c08f0165170633785c0894719c4251449f8ce2127a24dc6710935128633884a0810701b404146af8cda1aba0c6c0910319062e048818a832302440c84f3b80a63cea791c0711e4541162d580369f9f03a47e74ff1836201a41798ff0a08707042c050418afa15fc23b85248e771894365471d8e761c723adc7af0eb51e063ae87808e331fd438c501180660f1a37cc64905ad030606090110df140fe0fd903d855640ce0389032a07706f406f5039806a0f1a804c1fb044d3ffe036805301051bfe37f80c08e4b1c9404f471185423ffa37ec0650182019437e87e50e22402409b503787c240d6322845a8db310dc36c50338bb608fa818c08b1fa140be3b686e48db3019404686d9202540b62e687df0f8540ae1bd83fc9f370a3c7cd477d8fee1df2814c0930536037a813c2cf01bd409603290249f7b03047de81388ee3030437c86fd0fea1f943728771204b01e400483cc8af715ec22f502380e20a7406f502187ce1162805c0652015407e179872aa03b032c16c501b8c86116a80cc03b013d405e18d815d0625404e217806506f6404a80ac06520270f841e7500da01a0302808c7f50f0a116a7cfcf9f0181403e07880dea01b1bf4374807aa017002403c47038e060302804c2f10479401e3748788a00b1be4060422b845608ca3efc7f90fbe19524f8c34313e13f060328249007e01da3a2c6e90e893ed67da807e9f530cac5ff434d835a031c06c86b70c420d34321836705b11cae0328fc10f5e1cac1188013000e3ea27e0c0650dda1c547e0500384c60b4a38dcfbf0e351bee00c80c10df61b4239ec7af0e791da63f28768a00307f413f4f378c923cda3bbc75d0eed3ffe32482d89ffb0cb44ac47258e4a03027fdc05904ee3fe60fe82208e2707ec3894ff7865a30227fac06501c6026c03c8ff38dd21bd27f8c101026d095e19482569fdf2c8c1968bf49fdb2ffc1968b2e9fd711b42a0850a9f2301c47c84fe9853e0d827f3c46709113f967ef87ee8e631fbc3ed8731049d1cee3e7873a9fc71e343ae86f69f97023c07982791f951d7e3f5875e9fc30a7411e4fdf8fb61cc27ccc0c11f3201e236fc6df0f2d3e4614e8f909eb73d6c2c34fdd8ffe1ea63fc87a89fb7161c7ad86a48fd71fb43f547018e0203023c8c7f90f213f6633f85450d793f5e0e283648ff71ff43fd8f7e8e0f1c1c3fb86e69fab0cb4490473781821bec39b47358fea1cd27e9c1f70b9608da393c7e50e4d1ba63f286e89f9f01a41258fce9fa3019c0608fbd027d3f3e01e80768de71fdc37947418e820afa7e6c5b31f4319547d087b69f9701640564fc38fee1cda7dcc0691f851c9637c87f50de11b6e072826d057d1b663bb80c10db61c0a367c7250e561b3c36c86e50eea3ee27e4c6fd01813ee67dc807a9f8f1f943b84fc58e561ebc3ba4fc383ee08ca7e0c077000a04da7ddcfbb01811d0e37987f70e851b5e36b80c09f7f1f943884fbd8e221f9437e46d78dae1bfa7ddc70105821d1e36c87469f7300241e7470d8fea1c327dbc0771f6b03047cccf990dc91c4e1548071060208f236bc6d70e2604da7d2cfa50e493ece0d781369f6317941134faf8fea1c923b6c7f50ed91bee3fb86fa9f5b0dbc1b04f9f9f3e1c020c7c091031d3eae06382d28e531c4c3e787289f5304dc03b8fa78e1a3e963fa86e49f471fdc3834fa18ffa1f727cfc2311f3b1b64395422b8e56030436c87008447088c010822a832702440c94f9b83ee08c20c9c10b03251d0606087411f331fd437c4f97837e0d927cac0c701920d927c9c07105523e460fd823c8fb301c415481fb047d1b7636e87d89f1f0a7c07c82d69f1b19d437186ba9f17008c01a82209f1302440c94f278cea3c9a1afc6750d450d761af80d906b93e1e31586c68eb319c41d6853709351b8637087589f0b19c427386ae840b0814103866a8dbf1b7c3f846e38dc61fea7c1c14b062d3e0633b86a09eff19d435e474d8ff21d32371c6e30fce1a927bec683079612d27bdc68f0cda0c7c3574f798cea1a927bbcf4b006d3dd62c384650f621e4c2454f738d021af23a8c7fd0ea13dc6338846f09d214e4096849c9edf119c2454f6d8a5a1aca7b5c2df045a0bda3f0c7e10ca91e4e3f687929ed31a2436347a78ffa1e9a7b3c7a70ffa1f9a7b2c0f905a53d8e25a8f618f1e1e663fe879885930b4416480de9ebf0a941304f5d8a5a10142114f5b8fd61fb43d84f59899a3d5e23284889eab007c01983c09e9f3d147a784c280030024002800108620f7c25783cd02723d4e3b98f518f9e1c4a7a7c1c11e8a1a4c2be4f4d81a2035c01b4f4b83fe08043354f498d121a342bb4f47888a037a7a2c1c10af11eb63fa87ac9e87031406981ee9e8319b434486ae9e7f0b6479ec0d903dd3cee03680f701053ce603683f101053cde07c837105b115ee3b687f50f0913161508640897f131433084be8aef15ec06d85769e6b196c799c53b0d653cc610182609e5f1a8c2d98f2d8fd21ee63fc87b89e5714cc3594f298cea177c3098f278d461aec3f38cb38ffa1fea64bcc97193a133c6594c9789a6136464b497792ee0cac19b896892ef25dc1988bb89e4b11cc23a80369e47080c15182449e43150478fc46d0a11) (ReplayFast.packedGroup 6 0xcec0ef8956a1f714d43594f498d12443c7a4910b022e1a3c346865721f62af454e8ab5068a0cdc499812d0d662aec29a90ff158143ee344910f1e92442c87d81170d1e1a34339865706760ccc4ab8b4f175e04b416f8bad0d661194297853517622ecc2a0910709961e3c65987990daa1ae42e2c5c50969442e5de833315953d260ee8323221e045c34686890cae444419d895f12da07ac4b185452216257427d911512b21344359852b1e923c1a88ac6610eb217cc4ad844f12d1444688781170d1a1a245658abd22222aec88581eb15814446887865709f607ac88886b2a227113c55c51118d1a2af43448acb15821514295853709323d2455c91111586113c56385f3156e13441c98f18a2232ae456085ed089e2b1a887d0fb0d1e1a34344867306620cb48879111025a252c49e8931068e0b940f589411fb21ffc889852b0a6e24fc49c846d0fbe164c4a185ed089e251a889c6570d654446887832d0662045c347868d0d1244444a5893d126224ec1a390ff03d62502888c1dd221f0cb4198832b022e1a3c3468689153e24d45708ad3068e04b456890ff221b077c56b510b899615147ba51098b2616ca883c4650996122a880c7af0f6d43fe23290fe9f9b164c7e650fb8d16440487d51058996440e2a28fd90b0e1ecc4025101865a0cc41958adb03ba251287fc4cb1fb2122c87ec793100143ee34590f9958a0cec199896703ba2eda87bc5310d6543d623b8520a1e704140c543c988e2126a1dfc3bf00460f22878c05b083a0e041e050ef8a86161a876c52b08e21272875c7910f7216c4328848888330e5c20c50e98cde1aca873c4710941437629686750b3e101428f90dd0c1143960a590e38d36131a870c69b0629437e237849ea1bb184c86dc53f0d714366237849ca1af0ee42e050d58d36052c18a50d38b3e1822868c52d080a147a286c5430a19433e1d7842aa19b0a941b050cb8fd21a92864c5a30b4200da863c4d909120e342155027858e409a0f1c63101bd074e0f181d301bd4316096849c915b1964305487390e60cb445650c3859a192a860c4670a1d3f5e1528fd6a01f023c80750bf8a5a149285ec05b015d42ee02e8226a1731bcc3b750b7879e42d6817807aa16719bc11350b18b4a182220ac0e5082a011c39250af80820f741e790ada05e01e2855c04f015d42a62b484770a3d429e0e1810b0315429634986c6a14703dc79cc0551e7142860da82f3026d427e2df83c3078e0fbc295849ca13b04140dd819f0315426e0738047082e027a84cc18b031e044c28f509780a60fcc04150958dca01ea849c03f00f541162d690449e3710cc2188f1aa12314dc847c6710d653e6e1248f9aa11b14e4359508b8d2a1b12844c5610b1d3fc61798ff10e5208c2843c62f0d8941fe14f80f920fd42162338508a10707cc7e08fa50461420619c81209cb3057472c507f86de0b4a83ec06f0392037a83dc6930ac21b2283cc03b07ce105c03c90779fe6027283ac6390d8941ce1b5835aa0e3189430646f985421be281dc06f207541be1498fc8a0db07341ad506b865206c40c14f47839a3d1a834c6410b4a183a833c4e508de1d62832c3770799418e31380dea0c301841e04f47855a3d1a82fc59f0c1d417638c8184a0b7105c04e5059807601da82bc035044d415609c8729046d00667a88018a0a700d41e150518cda1aca827c1390e1a1c1209fc4b3027d41362438122a0971e8c30f50498d860d72823c027044140de178835aa05714dc35950218dd201ea3fbc0e907d61fda80cc6c306c140561bb83cea00b1a4c3624ff58b7e0f127e9c36706b51fb604d87ed0de93f16374807e9e7f14cc0f74385870a0e0c33547fd83661ed23fcc1a90d651fde322843508b51fd634985610d891fb637480768633119c1c8848886230c4433183188fcb3f141e746fd80e21bf21a6c43f06991c960438724845701a411547e381da40da367c06b0d9d095e04582568fc303ac81047dd811a40aa3edc06b1fa51f4e0438ff48fa303e479f47cf886240523e5c087203101ee032807a80ef019403b407d80ca01f203cc06500f101fe032807e830702240c1423180d208c204fc087013d09660458258830b02240c243d180d60f421e7c06b079d026e043809a87f702341fd43cd80d60f321eac06b07a90f4e03583d2846b01a411a423780d208da119c069046504fe033813e8273019c09c413b80ce04ea09ec067027904de033813687f302341fc409d810e027212dc08b04b50ff604683fc8f8f1fb43f047c58fda1f123cdc7ed0f351d563f687548f071fe43c146d38fca1b4a3d0c7e50f411c263f287088f6b1fd480246cd8fea1b323bdc7f50f951d8e3fa877a8ec31d8c3b047338ec61cca3d9c7b50f651e763da879c8f2f1ed43cb47798f6a1de23e0c7db0f8d1eee3ed87ba8dab1ff436a41f98ffa07e23d7c7fd0f811d763ae87d28f4b1d743d2478d8eba1e323b5c75d0ed51e8e3d787d08e471ebc39147678f9e1e8a368c7f70da11c863fb87668e3f1fdc39046558fc6195236ac7dd0ca907e638f81f880331b5400c46d38da60062368c6d100311b3636680189f3701a47cd4fb38202019c7d94fe180e23f827c2c68d1f093d7e0498f5e881b025420640b5811e02d2058c08f016108f6038823c848b01c4122424180e2090211fc071047d)) (q (ReplayFast.packedGroup 6 0x220c19988c4910708b41998882911f178c2f8888490e3212410a888f045a2402424c849045a21c28e5c2470492378a8e4c06d1c0a172c6ff51c78e8a0afa8e2c59322121a147d051c380de470623784c2a37f222c11688f6a37b1c841ce51bb8be2089a476c8ed111208b441b51b981ae034c35791450d1215fa8dbc8bf066621aa410c821023e216a416c82d0666209a8dac27305a546ce29786b2912f0cb444b51b19b92091c6ee51af80e201b46e98eb3049a3a02747c24b04923a3a8d6c82f110b221411688d0a35722dc199885aa35301b46f4824b1dc1469e00d8027044d4696038806f06a20c42812c6eb0ee60f84812422b851208aa367c6cf0465468e1bb83db079946860f9919f852e08ca810c45920421e228cec41d23370e04206519981f20dbc0f7858b02f5465e07f81970309465634a86c6a3270a340728fc8a323081411e518f81e20684056518d871219aa8c5c28f046d46260778082a30f0ef402e85c0a30b0ccc563518389d6163a8c0c071047e00b406f517f8fd21ee42d8517d8c5645ee34886c4a2f311bc8bbc69b0cd545d632982eea2e7052c34d916ea2e31a541a886c8a2df11dc263516d872616c28b5c1bf21fd45a61ca90eaa2cf101421451658b3e097430551638d3612f28b0c5430a114046055827e90eb0e941db803690a7007c808484d80b602d2423c84d10a6211a426c875109945461578646909b21344234875908e45441968874a2a31e641168685012a023c049860f04fe0a043068591055e083c30985cf0f921ccc1274853865a20a2423c8530676077440f4843822e0bba3ccc84322a2211a25bc799096d3e1e3488f86a2bf084c2db4843865e210a32ac65522bb1e5c244515b8a76109a8a4c5292291210e1968842a2b3023c00e8093005a089c1405157811e024c13f44f389e6126a8aac08f01260b3413f5153811e024429c812d0355454619c8852a29f1a5c261514d868e3c9a719c26904ca38ca712ce2504ce3a428a5c095011e109a8a4c0950122156c2915147812a024429584710a4944fe00e802d044117562ea866a9db7023c00e8093005a1acc76bd0b3050139de1919144918f1eec2d848c1803a00b411342f985f222ee40c86a2911b0254049907090331b843f94327864e44fc198832d1031221e01d80791fe61f2a193d13f005603340a9815f02ba231c19380cd019e07741ad484d865a2132193c1dd1db63dc4049809103be221c76b83271ced221e44684d911760d04443488d91820d044464edb8126024473d8edb06523bca463c02b019a057c0a9913f03ba05748a2832b118d44fe89f881f03ba226e44d833310a5451634686aea287189432551418d1a13c4357513f8676214a89ec2a3040608fa89dcfa7026d44e614e9132a26f0824105866aa26b022c1438700a26707ec11f51318b1615fa897c06903e61b32896c0f906e20b4a895c5cb07a544a6080871aa24f023421c87b4a24b0a540dc8fc8843309240f98218a24707140c551218cfa1aea88fc0f9223b06fc06f511b81f244660e080dea22f0a6c139911583fa0982888c1bf053e0dbc1ad47fb8ff61f9a796c5b71e5a1a8a887c06f097d443620984111c2d42b632386dd0fdd3f7685683cc8a173f74285510b88620f8485a83d2a20b104c04e473f8eba1cfa826c04b209943fe04982a501bd1c1e1f484870e0e01e287cc0fd02023822383c70702453ef62c481a903dd3d2636886e68e37019c7de4183835e060c38d8138924301842df8226900b018401b47d58d3219aa3acc28703ea099412c45c58386042c0a942db838a0a941ad42d585b6032416a44c5898a0cc419685c50eb207ac3e3c1dd12811d6619683310656443449a45c58d121a3c7a484c506560cc419685c50d1a1a2c32b86610eb22b4c49a8a9f068e3f643ff87910f521acc29c853b0a5e2b44567911115a91d66197832d06621d640ee891c8eb30c8c1958331065a17140ee8945127a24c42a283471fb2200c40286dd0f661d641b981d503ce44142c383651276132426882a5093e127449b853722151d6615782cd0f8e251a2e2cae103ba252a262c6890b8a1f5419d8759098a07744b647d58d1217140f58acb098a2b023acc5c5067607740f58962898b17143ac833b067213140ee8920898b1d6419d85c506461a2c87c868f0d1a1a240ee895f0a8a13141b9833f1fb24414402895d0f6613ec2c384d1222a2562262c94d059a0b144b48911048618541168ec31d8a111426247598b8a0c8c3458f4921f21a3c34686890ce6198455e854503ba24cc19e8a3d0eb20dcc16690ff158e1f5430a910e8eb324cc19e8a3d0a8a0cfc7ec8803100a1b743d990ff03aa079c2c3910506ca13242688abb054a2adc24f8759221709fc1da80aea1ff0abc1668ac70f8f185432345c58d1e1a3434486572216171419b833312662af454e83450f8e2b047ec87ff0f221ea435985390a7614bc55d8ab922222afa3e3c5c506660cdc0ef89328b8b1a248858ab50b8a43fc5d945c58676255c3478b4f05be1a345d7868b21f219cc32b85450b8a1ae43ff87910f52445c35945c58d1a2ebc2a286730cbe195c30986090d660fdc29c852f175a2ec423284cb1e421eac3cd85c50f8d445e29c853b0a5e2eb45d58bb122231194265848908223c8287fd0ff1569443e65986b8a1ff) (ReplayFast.packedGroup 6 0x3af47e08e9b118b16fc8d344e1918a1124410888f02ee1382418c5bf04f20892270c3e707d60f5c06b80d31b36138478a85791eda01c4766802900360f0c2df8ea9049220c2462c88f07ce0fac410844908ae0f5c014801b02d2233c46283c51195233e06b806f09d211bc27090ed1e9d231646288cd87ce0fac465c1771e2923161f585af094a16fc0bb88c4919320243da48c580e201bc00d8e711d9a3944754803d01fa07cc1248fc10dca1b9c38686f30e3e04e4850821b035e3c3c1318e7d06da463c7a18e3f032a0272461c6750d7122462028608911f1124258888f0992137426b84d111b223c4473853702d24362447c82100da220e0bb8dfe905f02ac215482188aa12c41ef8821110a2422410c3d907c201b44108de700da0f641f083df02ee37ea416c37b07f120861f084470892115c1eb84b100e201bc0368029003620bc1e083c50cde20b428184a5110622446e98def1b762034410856b111e3704449c1af225122460bb882c911f034c0128f330319220e036888302ee37ba441c02900360f1433783c101ae034c441482d8052006c1eb882f078a16fc2f0866f07820f841ef844708ae12c406b80d300da13846e6882d11073db42be482d80da01c46ed882d11061b0c8e48907110b3d6c353488380e201b46ed81f300de36fc0318df70d8e06d417982950c92378c12388091f3d20be1ef80d701a619c441784e1110622144308578905b01c40368ddb00de36fc34a86bf0d221b048e4882d1bed221634991c2910719c406b80d30afa218629586b2905f1254847480d80da021c046880d1b5610746f5480f8e3613a44074821852e0a246f886491bb912c625888210d5a218444184fb07ae0354062807100da00a400d88851bd23af441e83c50bda20bc16c91a8910b0f5c06a80c500e201b4014801b07c20f646e98de7078a17b441785bf05b246c2441c3d70d5a01b4014801b09f613c447488850bce17b44414885907222fc06a80c500da23e416c82b91bba0f84770488391ee0f141e58871907a37a2435c017000e42da430c821096214048d54821864612c427d882102d612c2424c5930b6120fe2328f7c904312c4280882109621324014801b109220fc1e285e30bda13c4435845510c22392435c8e911ee0f2c726486191f2241447784651efa3d848834849904212c426488cd119213c47ba88ca904321240ee84b10a0200a400d88610bc60f1441e882090c312c4424886b03ba13c4280887110c23c0a438c0d701a600a400d857f234a20ec1e2883d235921ae0ee84b10a0201c475e886187c2208641088c8909312c428088491192077441048498962035c069807100da00a400d84f11092374c6f78de70afe0f148d2883a909301b41ec8de8907f20fc1f083e71c9d20fe0368db507b236ca41ec3e107ce3be241dc861105e20e241bd0b9013920b6179889089c301b470183e11e3912c627084b1105a443a258c4e1096220b68dc8323064220dc416482f8be217b44178455107d20de038801b004e20dc41d83e11d9a218412482271d5120ee06a80c500e201b400d80271bb621841138dcd048e378c16c85e710e120de06a80c500e201b400d80271076089c41b8ddb1b9a091c6f182d90bce17cc32491c911a120ee06a80c500e221842f885ed11a622dc16c82b91d6d20de06a80c500e2006c0138227106e3a141268eb705b217cc42d8215119d20de06a80c50492092c74a888305b112c6270807100de01b400d80271c0639cc7688f1d07c212c41248f071d5e0c844308226896301b441c8837105e12c41fa85f30be217ac1c6883f107620f42278593106216c41d687bd22ba20ca270c06f00da138441c8849097e20dc26584d1106620bc1fa85f3075a20fc2278830909346e4191882c89c301c403784e11ef639dc19191b91d861abc7818e690d1612bc47644e189c21a3c19086ae89c3138443585eb109121ae270866d00da00a400d886123560f7c1f583e51bf20f1481583c290c3178c2f6888f237e1154449822d1209138606a80c500e200a400d84e1090621844358ebd118605a472484871d960f142df85ed1109230e06a80c50036009c2f885f3044e221616c8e6090d7120c06a80c500de01b4014801b004e230c1fa85f10be60f1c11382d9235e1aac442886b0996231443248858036009c11388eb110922f616f91c4910b031406a82d900e201bc45e8e5b1cfe12bc44248bd80e201bc12688bd095e394a475c06f118b130c79a8f42918722e48d5487786ee42ba430c8b900e201b400d802710c217cc2f6885b044e233c10a8dc690c30354062807100da0b646e888610be222dc15c88c490c301b403880c501aa0b646e8801b004e089c6e38861057221dc10a890290c3215410a88c289c31a7c06a80c500e201bc036801b004e23ac2f885f3044e0b648d786ab1cc213846dc8dd1095e218445ec8bd057223ba270ce61086222e4038806f01d63a0c72984af09c21d9c8124e8380e201bc126803f1cb601e425786eb0ece1382730c07100da3764480ce83049a3ad2475c8b901ae034c03888c91cc2240475e88eb1d9d398634691c29203035c069807100de232c2578e5d1cc223ae2bc816921d922e6038806d07be0fac6ec4861a38622e41998860918b234c26b88f8910b085447548838bce17cc44248499092))) (q (q (ReplayFast.packedGroup 6 0x632258c2210b81115e17882da889b1a9c17ac4670dbd03564198811023e209a031c4810cd5009e06b83e101ae0f7c1eb806d01ae0f646fd8027120e36d2013c01b01ae232c07e806d0862009c06a80d308ae37dc81b801b01ae01b446580fd0862009c22680d3018a07bc17a84b100c61b5c0db888f236d12c6038806d1bb6035414482971bc63cdc702444d80da33c4226445780da034c062802703de0bd467880711bb6018c14a82f3036a1b5c226c457089a39fc46b42f5810e02246d781a11b89009e038806d1bb6018c1b8836d1bc637dc14480ed05e606d436b831d1015006e06b88cb07ae01bc036801b004e1d7c6dd80fd120a0f642188de705ea06dc25984b11bba138402180491b5620c46e444e1901e2034036875f07ae232c0378dbb01fa241406b843107b2379c17a81b7096612c46ee88390e1e3e8c0388dd319ce018c41084e11b9207cc368837b1bd620ee20d86b2904301b40378dbb01fa01c46e980d3018a120c091819509ea07bc1b784e9062237941798888901f01b43af83d7120a035c1ec8de719ce00a400d84950781203641c870f1f461d7c03680d707b2379c465806f1b7603f41eb8087000620346d5840f11d912c6036806f1b7601c46e9802900360a24076871b101e203420783c085eb1d7c03680d707b2379c48284c900e2374c0378def0b16208425888fb05ea222c188833f121223fc36186c11be20c5c2e586670bbe23da17ac4b111f601b46f7806f1b7601c46e982f305ea379448486a111fe1fa436186c10f7237c42e588f711d2177a41cc75f00da035c1ec8de7120a1324465806f1b7603f40388dd3214237942238def0b16208425888fb121223fc36186c11be2172c47b85df0cce23a418b87bb11161fbc17a86a08ebf0f8406b4447836e12cc09c40d79106035c41e80d71172111c2c68d870d65111e44180d7119601bc73280eb00e23af403184471e0606dc219875f1dc239dc1448fcf11921b923afc0d71106232c0378e6501fa0f5c45c80eb088e3c0c0db84330ebe01c475e8d8701a603141b781ef032a20e409c8137094a0bc441d8495892a1aca41dc02900360f1441d85029073220c06b83d7119600f40378e6501d603f40388ebd0e1e3d447d186eb02463f0424184e11d351d7e0378e6500e23af403183111de20a54179880b0dad111e06b806f1cca22e426480711d7a14fc258844711f620e43af833f05e60c44445475f9dc23bc41b788bf06d21d7c35348399106035c29f844700e220e475e48b9919601bc06b806d022e05ea06bc8831196035c0bb88b907d63baa45cc17707ae233448188cb110600f472b80fd118a22e47e786e71f4623ac476c0c50052006c05783c1032a39f2462c0e9007a0f5c45c824b1f9e1b94373870d0de61c7c46288ed11de0fac71f48ef83e600a400d88ef04da103c10d85af078523be013809f1cc2098c13388ef1ebe3a2a72bc06f07d639c2477c06f1cae3a9407e90a0919b233444140d787ae035c4818dd081af045c74980d51e6e05dc1eb80d70052006c47783c1078643b42dc840d0c1123be1f588ee9d270dc473fc6b301a6031429d8f3e9cfb120c0914e7780e246a475e4e6984923a4a6e1c01b208d220e03688cb1bd239a44414dad84ee02b2471c08b03ee1b42441c06d11c6220a473c69b0635238e03683d701a60314014801b11c6120c26b848709b637e41e088e71cfa14cc0f7832311f5239e1eb88e3090600a400d806d090e37e41e0853b1cf9238e036811711c6239c6d68ced018a006c6e180af0d6601b421083e51bf1370e03688e71b5a01b467687f891cf01b40378dbd01fa239c6e181af209e3a0a473c0d3004a3e22471c4c900de43b446e84bf0a7e155c25888e309ba239a734c06d07ae39a473b8dff07ca39fc6fc4e838086065c0914e7f920e39f60368ced0d65241e014801b0a62241a73bc06d02ee37a2739c665094139a60368de900de36f444184ab09a2135425888fa9cc309b404f48eb88421aca465c8cb02ee23aa72dc1f30461394e30a85cc919723ac72983e11195394e036816b1b6139463348663098d393e33c86a48dbf1b7c24448eb920a05a44754e4981d2092c14487b50e361b9400280769b6b01b467886b291d723ac1f083eb1ca123ae03688eb1b69241648283e107d63c0271cc3e11ba30f9c6ca4db98b9646826dbc28f1f7136ce124908292131fec1af49078a660f02482c06d1bd20f7c6f6422b848e08aa481c029003619c433783c491f3035406282d891eb0f646f348f19bfe23be1f38f14917301c445c8ecc91db0fac7544839849620e2475c3df1b6d23a61c685910b7216c447a48e58ee63f1c7a88fc9001a04e23a7c74f1fbe094246cc6650cbe130a469c5ff0bfa16742e048d1852a407a467c03b1f6d1386014801b1fe9111e036882109c237a41f58f01088e232e0b58e4c888f1384410806d1bd20fac780883d1e0601bc73280711d7a111c224845708aa0f5c25880d3022e00f407e88cb0dca1b9c376870d0de63e8c3a390a11de2233c71c88d1233206840ca8e79024606bc2418139094a140a468c06f1cca01c475e80c500c6006c77091a905120afc13180b1015a107477f808d0f6a06bc0d08e78919f01b46f4803d022e034c0378027013a1f2c0ca82631ebe466476c82671dc1232e0368de900e2) (ReplayFast.packedGroup 6 0x1342631cc6318fa319a631cc91193e13546314c7d899e136c636401b8666006a633cc7d099a32d2268cc9909a2319a938c6750cf619dc5d2526f889e1154571526d8882110c908526ba4d62cbc2a08b22a4d715142a18b16a4d3276419a89bea4cf11147a25265888a1b1a931c0dd0af1395e29c812d09f2128a61fc545187d36fe2a68dbe8faf395c3eb52618a9a230a92fd0ad06bd49762a284d30dc5143e0be850e95230ce4548525b86722a5292cc217042a2732919d23315bd495e34c85a90cd5495610b821513a1494e2a68543196939a629c8e6894ff0ce453f5251842627ba927c6970cd549361088a30a49713e424e52498a5611c4923c06100ba1282922c2171445490e8ae87bca483085c10a89c489630cec258523f866629d2527cadb066a293a91ec23d0bbd48ee26b8395091148d61999234a47301841e25237872e43aa91ac339150148ce19a8a52a4632b5419a8a48950748c41998339150548c652a833515c148be1998c52a45b14cc2c74a238422288a915ca45067a24ea914c21513a5489e0108fe0a44b0cf449852238a8a1ae24a1c33d128548863d787e6a43f164c33b8f2ea43b0b7c34286d4955b19dc556517989b22cca3cec79d0f2e19fc8bc521b89b613644c0517988ca15148bc5219a046192a90bc47722c548561998942a4271a5c25e52118d121b12907c6770d454836309864aa31b0e1c8c64caf899e13646574389806a008c1c4520b8672249a495c333067229da258c33912550e261c48381096148262e092078bde0f02902c059015d1fae3f58800a40724e419b8acea4030c741b949938676264a489c215122547fe1cb8f56a3fb133c4cc51fb855a192a8fcc863065a22828fbd1f323eb0cec196881ca3e7205c1988850a3e3055425f51ab8d2619aa8d4c6970bbd3ff679b833b1ff93d9e8d591a89e7f3d9c28748b79e7e0ccc1968ba88037006c45b51ef865a2ee28f6c3331779436619690d8a3d70cac55f51e986562b128f3cac123cb0cac56b51e3866647861968bb2a3bf0cb45dd51dd865a2ef28edc33323b30cb45d851d7957e0cac56a51d585be0bba8e9c14b120d47461998c5ea39f1a041a286baa39b073c06f50c78a761fa43c890c6a393409c32551c5866224fa8e1c7970f7946fe34885dea373466481bd037100131ee26c84db18f51fae3f58f78a36f18547c651b1838646be085818ca35b04cc25f51ab86760ccc4bc51a992920cdc56f51a78fd21a9a4dac33b136946960298282a33f0cec4d851998cfa185435c5193867626da8c7c33715a9462e1ec87d298c3134c26e8c60a313119c8b0517f95aa2b4456b8adf15c2443e23391610cea443a8bcc48907b212d28b3c47b0cd544c623d814f21c544ae1ca9129a1d61fa2892c0ed018144862a18908a23f008c113510f9ece1a8a885c4430c95441e34885f6a1b30ccc5dd50b785960a0a857d0a121570cb41998baca1432aec84fc32b15a11fee1958aca8d4b1fec352508b8a8a161a841c679164541e61d785c0a0b70184215504f8776411e10f85c0a06f1fac1af502b8c2a4482812c1bb01bd216e00d885aa0430a6c16c4f4392ae3d0a4b9d02106760ccc4b9502192760cdc5684947958e0cc44a3501f8d121b227fac105026131c626b84d9099631c27f8c1bb03dd3f767e08fcf86760cb44b14fc195820cc44a04fbd9f3e3ee6196833b12b93e7e49d83311575255e199833b065a255a7becac30662250a7a1cf751e853dee26c84cb16413dd619b832b12653d861928d8a9e9f135c26c8af09e8724d41988ab49e7f2b341958ab69e6f24dc1988ab69e6b03ac8104f3180c2427a729c67d1ca538ce07590249c4b38cc7124f15810e464a77cc06922493bae075910a9d070a547f847e3886a1f8a36cc0eb0db123ee07c88fa9cc303fc7414045808a3982471c06911c53b6629691669da319c48bc4219807e0862765c43d22553ad6073905a9d5f07047de4ea5853e447a749c1c12261060e08081829d17039c83c42578522095a3eec4370fb91f6e14987da8fa700ec3e944f38a6213ca45fc061117d2226217888889c3071c270481181e62042417c53b105d1f2e07187ca904f175c4134e7f809e462273ec323228139de1518f308d9f172c3674e71888a0a9c06f4e69825a1282732c333065a226272bc7eb0d45378e0fd823c9b8b08542d94dbf8cfe1ae26dac4e5093536ae1a8919499ab21cc2f1886c920f13bc25f490584264422481c29d04852406109825122121ee439748ff8062007c11347718ee2000c0088fdc91f70dc40f748f783f60902477c0e90d9d21ae33483168d9f21ac36748ed83ee462a475c69308ee15ac25e48e98ad643d246bc05d02612336298849c91971a0c33c867f19a91fb601d87ec919303bc85548c584be0a0245fc2730b7e22e60fe8224911f11c4290488b838e43ca371c6750dc522261bc841107f11fb607187ec8a3b044c28e8f88910724041258e6890730d84845835a906716ac20186089063185435d88010eaa1f1417b86530b9d209e32f86590cca0814410c29d047d204613a880f80b602b206bc6770b2645fc35140278b96467a00dc0d7004e006c1f0806f00da0f7c6df480d8cb6195c263480b834202ba3afc66f1e551b8e37186b8845707cc1154027804e006e0bb801a8dbf14142bc44e18a36)) (q (ReplayFast.packedGroup 6 0x32ae34d847b05d219aa647cc8f06560ccc4eb4c8fa5662762634c1ab039e3e22617c53f1989304e6178c1318d1322660e833318cd006e01489e304ba189c049801b03b532166118c31072230f2631c69b1f052d3660b832d1699314e1a18ac09897052c18847ed9bda1fb471d43138cd20c4a61fd0e50a052d5e1a1834516ad2e4665a8b90983b30746108c3b09ae314a60ecc6309b6136460e4c2f990a32ac26b8cd29827136c26c8c7e980b1e447d48fe7253d0bd662f8c5b187a312c17a8f8097bb136c5e14bcb9d663a3c6ee477180d61dc25decbbd06660cac5644bbda3be2b7a5b3c0ab22b5241e5d6834716cd1aae1a2834316c100a633789e300521fe435547d597ba30142248bca8d73477457046ab84ba4044141450b985e314a20ac107021219aa014c029082a278c28582770b3e1aac09387d502261ae23eac1270cde19ac08886b98356077c29d91e0882b142c01489e304be09742cf866f0d720ba4347866b082a043c11f83168d73142c2f189e304ba0d74285802904ee18142cf866f0c8211142df85f103a61f5495489070d1a1ae435947d586ba11fc089847b02121f52483c35d0cd64aa4083810d0222131c3eac1ab0d7314d48f68c3f191d142e01489e304ee181412f825d0126184c3ea832505d2050c093890701b618d422290cd047e44c418d86610ce64aa408a817d0bfa3bcc2df850b256a27b47208bbc8a1705cc1fa84fd0d72304c1968ee7206e142c6444ee7a58242b495e4c13a54e2ef684192b88d73390419686b918260ae48ef46b9a5824af43f382b919662ef495686b89c83474495d92b8920f00940ed47d58052278c13b91170c0a097c12e86130b3e1f5406d8635088a433411f85fd0cde390448381430621241e34e8145120d39067738e409de714ec8674ee785d20c4a720cee708fe044c23d81091c813b9e33592a9020e043408884c71c8306ac29a8ee698fb07042bf47d593c6097401480250126076e0ed91cc882b0ba43ea810f259a0c52014c9e304ee445c302825f04ba024c2cf90d90c6a087c2df85e30bb617942ec8029003600da0e9c53b085100a61c5847d08f2410c239866900520654131882f082a074c28184d1202e0cfc1b080c7010631f47948c8924a63c6478e8e412316380a63ecc8f18f910561ae832503a6140c2688f011d823bec7828ef31e0e3b8c71d806b086e0a540dc84148a17142c5f950d993c6445c10f860504be0974309859f0c8208fc06d8f4d219a4362954c52f0a3d43662df838b105e1984334847d08f2077c86c91e18be247b41998ef5a3c20cb49544c3f8666478461f92a9256e0d1c77a52b796c611245b252a9975211245d551eda55249bc96350d9a02e3b9e77390d9065a47b46628333255b30fc5d94ee7864a3b9c81b8ac923a22b7c1a18edc9dcf4ab495d908293c7278c13e8649256d278e4f185e10c6e3b9a966c1bf06c13b9e33786b31dce404607c82d893c7167c30784430cde278c32086490d663b9e0d4827e985f30842248c2e93c74a94309866f0c520a8415691b313c5307e08684c293c7167c30790110b7e0fdc33789e30be23b9c8f18c1f089e0ccc22a8c18983f307c1968bda983f0ccc60f52cb865a2f52964c3432055323e6478333184611246184c8f865a301a641cc830892323a773c6b30a7231f496292c724de2b044f28b0b15f62bac1a182b907223b9a963d2ab16694b1656b8acd08922b3a63ecb3924de2d2a4f1c6b30a724b1c95392b918fa4b1485687e905721ea44f289e313de46244ef52c7a58e4362666ca33045a3332963c32d06662ecc5d88bad221e2ef2962cad715c22b548878ad0a58711fc2905083a15a1a8c1af908282a3158c0a884c6a5774b0c15c89e113c64aec4f752c395c2331456a854d15a54b06351835f0cf24afe33b8cbca57b0cb45fd8bf12576305263ec6a306be31f295dc54d19894ae65638b4b15ba0d0c79352b7850209f405082a105b1304e1968c12a56b0ccc959c32d13f14ac654f834715694abe1168a9ca55b2b1c5a5914d155d4aae580844915dd4aa65758afb08962cd2953cb031692113c59b52a58cde43ea8e8cadf16920ae44f65037a3a22d32662d037118532266618c89089e3312951c29b05ad4a8613687ec86c70a7c1b1529f86662c52285c67f0a9a11b428586b8a53b032c2c0529b8a72127294cc4d319253f6619c89cc938b0ccc19c89c48d4b19d435247eb8fd63f6225bc4b70fcd169e23c85a7249d4a5e31e85f8a4a32a6c19c8b40a45348a419c9250a45348a452a4c3f8a8630fa94ac2a71ed14a4e11685cea5233da4222901ea51f0eb472b528d8ae612fa945c3971fce4a268e185b6a50f037415390a50af21b2a942c6910d8d4a0e23c838aa5030ad4323527f88f219aa93ecfa30edd49ee3d587931fcd49e62a29198983f112460f527780b606aa93ac3911eb149ce0b383f4a46b1b343b2839ea4670c7486a4f4f835603c405848e78296239a650c021006a0f023eac66f0b3a1f52638d235246524ae4958c7098d3328426e8c6890631a044184cb5973a135c5bd4c9f85be19ec17b4c6398c630da63ec677168d31c6522833515a1319e6338af1166e135c5894c6798ce3d3c26e8ae498cf2bac26d8b0a98c7137460d4c61971a136c5bc485b888215fa00dc01b10b513466318c7118c2) (ReplayFast.packedGroup 6 0xaf63a282bca6031a7c2ff52ff849a01da97ec4af09bd4bee1bd8437079d4be601d8078a5ef043c0a94a71865a29c297ac1c703151dae3b586f6a5e7080c151823ca5e3209c89c85c080330bec971806700314bbe20290bea5db14a42ad8520a5d70aac12152e98ab2163a8e3c0e9238e01ea973c5410b0d08a6030903904514b96217845a8fd7134c3f552e385ee0bec0da8138a5c314bc82852df8d261b142b592dd888210328a6c6152299442e88586270c11200e3e08802a5b7102c28f52d988f6130a96bc0611c5d23be14488eea5ab1ee43c885b705da1232969c1bb03154b4607690349f5b06fc7d652cf834a0632806c06520191d2607682bf08b61e343a451a38876468a963c431095e468a962c43706f60f32105c26104161822961c10b09c11c1e01e8706827f06dc09f52c186ee0f6c243839ca57f167c30552b58c4a182a447c52b111d4256074807a912f092484a4855a56a225c42a52b586660cac42747e5887a07cc3f2529d87ee1822862c5392189206e196833b103505fe0bf8feaa49714e4096924aa4ff0b9417b44b7896e393a93dc4d91fb5494e23b856b098d1f5e3eb8646a25f199c32f8316a20344042e85095807e44bc84a50b78c4a434a841c5110c113ca634f8ef58b5e17da719c4311c6510e629f843883a702ac0e94ed586663dd2022c0e500893abe0788eae9d1b14bc95a43c98a560f221a6c29906991b5e03386d691cb019c47247e58b961f940134e4187ce010403c48938112224a661c2cb058a037a656c7b90b6d18fe348863f0d8d322602f83c0919b13d446641e38c5e078a62fc2a1223530161aa835301bd2e9e0a584ef02f52e462a18f7296f3028485b4b778c1639dc2ef4b2fa5520b5a53cc08f012a10a2535cefb1e511fce3308663022903be07780b08fdb07341b047d596ee2e423b0c47108ea3e2200dcc610bc23e0400d450ba4a632b4661401ba1d2006c29a81dd0faa142a2d0cba718bd0bd675c82491bc9006e7c090e914d6077453c81950a6a168417a850309a2006c3f6910e85eb0bd40ee8a6b0037167c00d42f594d6077417a8ed486d3168c8ef42f594d629e4140913d221e168429a852f03ba0e0420680db219a312c64492710d461fa41c68283055e0da460282f486d349c435187f30ec23bd41b4833313c70cac1a28a9c8fdb098c1408283227a428c6f68e9f0fda092476045a18a6a3a340ee852f0a6a29ac720910f165e420c2d08ef48037278c00d91888b43168429a852f16f2184c4f19189a22e192a841c1dd14d6390488785bb21053a367468c66a107443c29789e31daa445c841510f8b3e170278cc69b24fd390629a852f1c822cbe6098b2f234d39060ee8a6b1c820e0476a4e419e32077429a852f14d63b54206844106be1fc40bb815d0f660cac88784bf06662b0472085869197232c95f517f96163f9c5924f1983ba14d477a4ed58036434a769d27b23113a361968bc69c5b18a4954864a98e30cac51e4a6ba54a29aa539c6230c1529ae5358f1914f229cc1dc842a94d729ac0ee8c709c4b38947698e2d04da3a22717c09525392a0e5418ed51c6a09a474a4a83950609941368e2e9507389c1338e8c94db3bec8bb4a6b9e3229e4539842714e60774541840507ee29ac536917ea57b0cb45d74a7383ba4af4962833914e629ea536c33914d94af6199832b066a28f295dc34115654ad60c392c2a2ef11dc8bb5041a082148a959c0dd25694ab661f9162a5530a6c150860a9e370a6c1304f198a7614e429781dd25524acc9568f1b1e314ade15982529f5703647d552a9a5524ada95cc64921a54ade2cf85c10c92434c30583810536103495ac0cb05a53ad60238eb4a567436478d92ad8c4e442c86952a9a22e4a9e2cf929f8c92182a94ec381006d47861c09083a21610325e3d083178e136c5f1508389b2420a78ccf1921a53c1619c8f049e33167c78c91df804200d490451dd965a0cb45fe51d181fa04e278dc38908192ffe1668282887310e478d4b2f8f222ffc1968b2f162a2bcc1c88b0497ff2fa45ff8bcd06322f7a8e6c38708191ae635c83330ff5462e2cf89e298c314e48744b7798c213745bb4c2198420ccc5785167818e4a728adc14b18c64384154823e90b7216c29251318cde46ca60bc4b311252e9e60b8341174d443e26484bf09a129e60d490e894db29dc53d910f14f129ae195833514da29ac8878a68a1b3167c869860f03fa3c62642c40b21a50bd664282f4a19f172c43b4c5395ee11245734b7996f2314a77acef52589314e793833318a52de679386e306660d0c2a18abe96ef2ddc5bc84d916f53bce50a8a330892286a5bac6991df619aa355c6ab16e92d461a18b50940b00f403c49f793ee28141a08a12965f2c547f38b2e93e33bcc4f889f2a15b3c648694029805237247478e8095a32b441968baca10713745e0503796160cb45f14fa9824e05ea7c1c0c9018e0d827c0c53b21d13ca634d91669e33183c314826094e73c64539844914e93c661958a6514da11245334efb85ce3bea782c32d14d92f2e23b92a8805300a45e549e393c6182a77dc2e9006d3bce1a2834713f13926155823e977701a47244b7597760d1c5ba4cad8a8a32b2773cec11d3e09246f647d586561f52720c33324d532d6603832d167100a612682471ba5006e01485ef0035)))) (q (q (q (ReplayFast.packedGroup 6 0x336c01980310cde195c32e8671058e04ec1e285e907de33b411f8cf1062e12bc0b4812519b104ee9b682cd059e0b1c1318ceb26d6050c01886570cba192467a8435027617a411f831726df05dc1fa413ba6d6050c66d82f101f619bc33685fb0b8633b41bb83cf0ede1dcc3798f5121363ecc09d844719ae33742578cf303423fc42c58cf0a6db007c019866f0ce20f5c1e28ceb07b233b29b5c66d064a339a9b4c4cf166d4d9e7f1845aa6cb44f489c8280a6c703ac9878e411a994d86149861ea6bf1c6c4728c45802a0f325fac343068a2d625a8c34516a12e4e5c98be9068230f25cbcbf5172e0d04622535d93b2490450744b588da12d287ed0fd1fcd4d6607b935780aa020a9aac41b0a224c1a9a8c021006a0f1242cc32b065a2162927c46f249d4d1604a80930c1d122e23284cf091529e629b83b914f14d06047809305014cf629f9170a083034406680950122410297ac2910dad08868ab8220a0d341a4306474f88ee149a177c74f05dd4b0e01a803305d539ce29b83b91ce6435a93bc03308fa42fc97a851ea4b3024c04a905ea08f0ef48235245850203cc05752198b46087486b51b18ad640128d7d13d104e182a8c1c66f24893fce7f987caa03719bc33685fe9daf024c047827f0f3139868aa879899332c7c22a8ae698870f846cd48f39a6234bc432c0eb10ed208e97991a888c300b4049801d011e3b5c3cc4125904619b4338812508c249645834125824a132432b865b0986208c7308c4303ba219426c88f2988739843368c431046136464c4e618ce24d6246ec51b1e8911860929182864f03f409d423583e6092411a412582ba056c961815d02b6339c01e80eb00f21bbc3c686e50eda04940f381bd00de208c264927708c2052c19386590cae196c6c384bd258a362422091ae824b19c4411866d024a052c26883d702ba056c673803d037a01bc07580790dca1bbc3b6878d08c319c433684d107ae196493b8d870c8610c4962845f1b1223742c28d8d088215fc71686252236192a092c15d02b6339c01e81bd104619bc3368671024a054c26888ff07ae35249ab84871b0a214c6c3840f086203ac03c86e50dde1db43c6901b24ed04960ae815b19ce00f408b8e6124324b0c07581251b0a46c42304125832a05740ad8ce7007a1c1c03c80ff0dce34f47d181a1024a340c19c87d2a5870fac673521982ba056c673803d022e121c90c83eb08c3361407580790dca1bbc3b6878d24ee190c22f842d08c149de337866d0bee170c6c3843107a5118622f8461086610bc20793411b1948660ae8d8509ae46c60a2815d02b6339c075858500f23634372876d1b0e4b146c49277268939860ae815b19ce00f40de8823099219bc32b866d0cb607bc06480e101f203c46ba8d0307d601e437286e70dd61bbc3b68fa30ece1e347308d87097a4b142188d8907a64b0c2e18d3d0bee090c0cb86431ab6117c12584d9123539860ae815b19ce0fac73084df1a7a16148d88d8d0a3636249628d86a35f38b406f4ca39946085451348239046077c844c1eb12ad208e41190892307195c264865b098542260ef81eb2111208e0ef81eb1046052c844482383be07ac411908995a60cdc49e482382b605740f58ce70992077c41181e903ae0c9c844921907ae460c9a88d87050a155c21891af01d61dc469e81b106ba360a90cc66f0cb2195c33685fb0bfe4cf406f862d2432177a92ccf7b163149364f28b310426292a82bc06120ae0f12549d259249a2a4a621c3331885491613c822293934914337867126aa2722922c66f0ce249129adc66f0cda17da9acc32d17c14d5e3378671143e324c10a8b06a6ab085454353538cde19c464d8a21042a2c2a9a8c6b10b1d4d3e81792c4a69b0bb490f50898d6242227d0cfa10b61460e358918301bd4d2e0f99349851208ca3b2c76d0ec94d1e20e83c6a4ef110420e9276906f039c9628413106d4d1635881ab0a3631a29a1c43107994d066c492778d6219bc338838123360f1c28d9276a67f06d48e84c9996320ccc6204c9181d63902479c66d1931208e6488822805f00bc479533d8d62157c2c74c99964219b43388c99023e2672960c573210d460e2af91829923195c32d806f098523ce358866f0ce2007404a8427078d23861df8cea91bb19b433888f309b22382025c04b2581219633889991632047c64848238ce22374411811f10c94cee2d2860aa5271a1494953398b4a18cc305508d8ce2423299bd0eb21954cd633585df040a4cd2829c02120a54cd6154830704794cce01a823ca66318cc6d5532f8a6e0ee424d4a6b94d600da62fc44518bd4cb634985750d914cae1a3867b24fe20641af5329888a1104858532788ee473293fc22d24fd3bb621884351dd90af697f824d05794c960ea8351232a079c0f1532388de4c8634d814b09854c7e33888609187150c46140ef809e03ba7b1cf5708ca3d8a98ec14b02f529ce2d28a72a63714e42504db588de36d262dc62321610c4e330831296e3316c5db834716e11b3e21e86cea633038c03d5317980a1b2298ac53709454c4e51a89ed042e2742988c21104262cfa52ed3111556084452e5311842a084c51d52ff807e4bfa987c03f00f14c3601783c2813700ec04d530b820204e2847c531211d4c2689b8260a60f11048cd5305840640ca981c5050319) (ReplayFast.packedGroup 6 0x59c68c812502b634b42578d86828333ac3108cee81ab19bc8044027859a19b40a0832505e2221c13a808f11c6009c32b865d059e0b1c131864302d205dc0ae81830b06075c0ef825701aa0c6c811842d26da34d49b88d9301fa03ac6b9808b25e903562c186570ce20c047d6871d01aa3a9439bc565210d1c7601f8643049235943248d69086a4da212bcd151a1a095c9698d0e84af07d41788fb30e1e1c547e18f9d04ae1f920c1c1410cda0b340ae817702d20c94178888704ea238c16782630e3a348c68a8d0d194607d439b81950342343c7d981830e2a0ca47ce87e59a360c047cd8d128e6f23ec7f881ad037e343c09e8d1b0e1e3f0c12b471d828219b4166815d02ee0c94178888704ea238c01f8065059e098c3f28d731a6a022c0fa80fd26e204dc3878fc30da21c7447d8ff1037e350412b8d928e3b0dd43378671014a02ac1e38d9706ee366a0a0c671004e221c68e8275011e238c16782c7059a098c6b681f51a3205040ca81a103be073c69e87e501fe362c0af87371b06095c38e906a8e6f34b469e8d6d0cae1974321835b06c20bc418b86b51f6601c4811871503c610b43d193611b1d0506443808f11c600fc16782c7059a190c39b815f207606f46c5842d028207ba39bc671004e221c68e82751ada238c16782cd0c863464696807302f607d4045806504c603ac67d81ef1fe206b40e081bf1a7a36346c1843305221cdc12b4cfb8b06162c6c684331a3e1b943c28cfb081e117268fcd8d01fa1c342238d869a3b069c4794cfb8cde19c49878e4107ae0efc6c2488791c600fc1078027059e0b341408d3b01d601e4372870d110e340c0bb816919ee342c0928ca303be19b419282f102ba369c67c8fb319f5221e0758d3b11c600fc03c86e70de6009c13188870fa6426c20784131b120b341678d3b04c61f4c471820f0502009c69381691a76098c07588870826103c471803f00f21b9c379909b0dca3ebc10782810cde19c468e8d21077e181469285e91a3e4d9468982491b71349e0ca819702ee05746d38d411a4e04942578d3e9b4f024c89181bb1fe2369c0c64d89832a19bc3388d851b120e041e3805f1a32065c9698d3c9b4f1ac432b865d0cda0c940bb815d06364ba48114d3b87d60f846cd81771b0d34e680587ce9a5701841e348e391c609cc32c929e9903038c44348e391c633f401d8c8101c60b3403c86ef0f1a098c3e98195110e103c3378671059e190c20984171aa235341c083c71a9e017c2188d1108be065c2c18ff11a7532061f08d4e91c7192447148f380ae04c2471c2791a9e0f8421880eb04ea351416782c70c8623cc3108d5106f6238c2078a15942a116a471c66f0ce20efc05f90bd0bd206840d3823f1a7634446a1803d01fe01e447186e68c43016c33786710c4123ce13c82751a8a355c1498d4f07c210c4075808b011e0b1c3218d4d00820ddc6408d5111e601c48678d4291e723cc220911a990310441c78a158f0e1df63be83fa91e7195c3628d5511e63eb46a548f380ca06e47cc483580be04c2310c381268d0e3e20892e482771b9c379909a817f19bc33880212071009e0138169004e04ec16682cf0cde23fc6a4803f017e00940159027085a190c093816b03de362c0a0c58326d102fe06d80270206041469e866f11fe352409d8025005600c41638ea51a5a195c32e83151b0608f46ad824903e63a0a013c0270cba196c0a081bb0229009e7b0815f01f619bc47f813b1ec20094015902701d610b4019801f0ce2190c0138d111a5200f405f83d700f2353c37286ef0e1a1e34223845b1aaa103c22083c71aa210446a640bf885a19bc32b866d0ce2196c1e28d4d07ce3904377878d08b6117c20885831aa2140c22084c6804f03ec337813b058e0094015902701d64d4c019801f006219c401383c5085a19bc33686490bf60e3c05f86e5261e39041f08d94817f19b433785fb085a1c343bd88350b86196432b8643247a0bc409b80bf036e06d431086a51c7219bc3368c81142a085457848358b86366443b8d9e871f170c4794027827600fc21680fb0066007c018866f0ce20b1c131864307ae01e437286e70dde1c347d7878d08b6103c1e386490bd208fc0138d391a6234ac2e588f2804f009c6b08d5f088e10446b384411ac5009e38f803f00ca19c412481f30436009c6ca8397071e20d43684027888e009c6cc8da7082211046d04f61a6a604ec039866f11fe03ec1668d53007e3d84178814302f634d49b881371ea21bac9b9937581d601e29b9c13b0066007c337867107ae0f141f38d96a6e30bc405f80b9036a36cc6c983011ac93d863368f60a6a7195c32d84c926a60514261535382760b3c16382cd0c86132433788ff004a00ac358826326a6160c2c7911b085a4db4688803f26d14db601e936981d60fac22f900700f14d4e336867109a20f5c33788ff0cba196c9a9811502ba35243f28d18a6a73fc40ca81a10fa633dc67e87e59946049209dc66f11fe007c01882cf058e04ec04183d70c9217a41f990a3047e05cc0ad87e4994719b43388ca326a6132c2698b12a6a7328c336936926a5328e337866d19464d4c2678cc9042a28ca651c66f0cda19c426584d319451f9632b865b098619bc6a48d851b1e362c6968d871ab60ddc25785cb0fca2c7410a8cb882770b3400f936b0286)) (q (ReplayFast.packedGroup 6 0x34947d64e89879e175c2ed8e891c3238847d9c43d1f5b187c7038089035e03ec06986d69d130bc4979860a9ad301ec00382308e531ca44764d399fa23496178824081a734941428031047a349469c8e210532034a69ccd25050a00c48194d259c1a0a24708802b1a4a0a5470a80251d49349670682891c220a5470a82851f5a0a5c31c8e2098231b1432f860891cb06d403383cf11ca346c37286e90eda1c3409b80151c3210c43e782910b86304268dc3cf13f301e41f08e1891cb06d40048005007e04dc705871722721ddc2e187cf1c311d6e21a82991f911bfe70a81b502ba381a2bdc24b21290a4e1f0843d052606e40db8e151c0e0a7c69286ff0b8615ea37fc29f07c210f437f857b81f20f3c16c815f0c86387425485850af60f4a37fc5cb1c1a0c34481429387c20f3c21e806b0526022c37f87b50e063d4437287770eb623942e58e0d2272240c70582f1007e01ec7448e070966311409f48e581160a4c21e806b079e1c0c3bb87b50dca0f8469c475b80d60f3c38187770f6a1b941f085c31a711c5614982588a3b23941e6407580ea10cc28e413d8f1a116203ac3cf00ea38340d681bd037606fc09e8e06879f03ac68d434d80f200241e7432987b2419209ece151c1243e414a82f31fa504060748d1a80eb06f468a807481a70e1c70a40759c0e36a40df8e150382387c0dd8e0901b201d411f823d2072170c1788e211f6610fc14c871502021d6c3d180e9069901d60df8e150376382403a80db01b2034c06682031c1e0ca40ed81d512220cdc4fc40759a2a06b406c8da900ea44cc89e82431c163fc470782f11ad2388404582931c0e365c07581bb21f21b5a03ac075037a381a03ac5db1c42386421e8da9027a01d428ec1c11c3d04f66d480c701b208f40fd8e0b049a3844709813d05b2179c192413d9b52384c12683711c2101d670c84b31c42170c0d682f1027a1c5c3bb900b07aa01d400880150dae0a64149851d1c2940e606c90329fe3382c1268ff11c210d361a68e10a01712cc1e94ff1818e176c37c913d05013f4e04486d69f4b004470783d50b8644f237ed2f30116383a080c101011206b406c86fc9f370bc411e4f9981d640327b0c0f91c21147628e8e0e9d2312bc0bb8e1c9d130a7489c82431ad2382a3aec0f920750de6217837907f508de2e182a31c1e022c14e8e1105563884033828501da10d432287030eba1872009c1b500ce0bcc7438fc91fa21c9c00982369d0f003400790549d070aa471ccd1f1c1937ee07688929b7319148924da79f4a01ea6cbc4311c310af61b5904884cb0a1c1328fd30579364e25284b31a45363e0db8e0702b634ee69d8da89b1341cc7094d6d9c261c4c7054d4189523502148c08b05223f226b4c2491c260c0c7064805870a20126b2c1b51c260c0c7034c59850a0a1c144828d1c1e38349828e2098770a2407684450886387c70d808d086201ac3e68c3b1f8e3f240db8c589a771f340358e1101da093401f807b0dca1db47d78d3b1c1a0a240f98cfb0462388417884450886387c70d9127258a06dc0d984a51c0e17147044d3b8f9a3844076824d007e01ec377878d0dda1d1c372876d1a76170c69f8e21088a110c70f8e1b258a12cc2548e071a83057c70e4d3f9c220934076828d0c8a44f415f82651c1d34ee21680ed2026386c2218e210c8a17662ec845e9a4f03d46d487cd049a00fc03e4d2586d6384a691c1531c0d343e1b88e1298774b1462c84af1a1d1f361f083df1a1e36a23bdcd1f1c1a07ec076877b0f0a1f347e387a3087a01ac1f0845f0bb2170c89e91331c1e0aa489a8e15036a381c12083031c2517661f0843d0f9e404c1e985d91c36151c61d8e1e9a43489c041473f8526096439f861c817718147108e1f087e0a6c16c82d304e602ec7058e0d052e190c30e87cd0e4e46841248d1a8a3b4bcc1c3c3011c2502ee14d82d9227a188c71084350b86190c1c38cf71c321acc28a851d01b61034207841b1c2e0ddc1ec83cf0eea3f1c3d187890c3a02ec22d451d85360b6489e86611c3201ac3118e21086a170c03886431a42147470a8e09053202240d8861d0eba384c38180eb02e636a2690d029219a4ca48434d1f99f6346e6d48d1582e6384a687ce1d02f2384a67dc0ed052e092c367c3e10d9d31660ad8e06989b33dc3594c3b886231343e6877b1f8e1e141e792d106ee103c61d8e16989b0a3432284310c3930ee983851b1c1206bc61cce070c3f057470945d986f6386c1bb8e17001200441ba828d0c8a03b4218806b0e061c04060878d0eba1cf4207861d0c3e170c2e58e0d0bb2387c98385191e62382c3ac8c11a27a383a2ecc0ed0c8a117c14685850d6e387470a8175055236a4899900d049a382a2eac5d90ba92e9624e90c521e52e8e0f1864a96e30f641f08dfa96bb313426c8c3895bf1f94197833515692a065b88c1106822e9253dcba318b20d046054a7794ce2dbc1a38bb494cf0d141a18b5a8d572dc41a2834316b9168635585a094c72db41a38bb292f3164c2e848fb865a299a471cc3b12f2047c56f488794ee29ec26c8a808fcb0ccc19c832d14c51c7629d842284eb09d4743828b1d1109d614382911d21095e01a820723be0f1a013c02704ae09d40b4817702ba33646788cdb024a12bc6764275804e339c12bc1730307060c0ba8d8a8307) (ReplayFast.packedGroup 6 0x385c1d2822680131914069800882cb009470c82251c2e34546d480251c26040405d82ab1c420a8c70782a907ae0954705843501ba01941bb83f502ca23dc18183051c0e1c0c7e383cd094a12cc70f86c71d25059668a8da900ca170c3e781651f8e1c0c7034255807e093403d86e50e6a1d62112cd151b52093470581fb1241086e6b2900c8177009468a8da91c3210c405d85c30bb63884146864501a600241268e0b0ef61872004c1011a2a36a438080390012010401f87cf1c2e382c3ba85bf03f61d1c1128263057d034e32284311a2a36a41f081010dca1bbc3b6878d0bb102ee70c8025055e34546d480752266382c01f824d0e021bb43a38d3f047e1c5c8c040259c22009470c821b1a2a36a403a83cf07c210c405d8e1b20263f1c3c480d31c1e024c81490231c1a09541b586430c92116c710910d052e1b3c45f82491c1509560378e071a2a36a412a86d9052a181a12ac1b50c0d034e70c821b051e034c70682931871034e12a80bb004a01d4069428f84aa02ec70d8e19004a01d41478e0d01a7209c0698610851f086c68a8da920261dbc7e181f7051e1b643888e131c421bfc38a829f200502ee70c84311a2a36a41f083cf004a086c032801300ea02548118e0d0176343c1b58e0f05b21c44709829f1c42385437f82911f8e1c9c1e987db094a0bc41798d2286d701d447c9028852710c468a8da9079e0194709836b1c2a1bfc17982910e4e23b205dc02500ea02548118e0d1c3234546d486491c420a5c36782491c1602ec1668dc3059102ee3248e2119ee1acc68a8da9052e1b3c1248e0b0176383c1498e1f08620f3c10d935510ee385a05dc29b2369009670c821b1a2a36a467b80dd085a31343918d0f0e220b6471086430e7a383441393650e5217742f485e10e7e386c2208e1f0526383c05d80250cd51cfe68a8da907c20f3c03a90131f8e1e2422f838f08b6160c70b840f077e14e40f7473d84c610b468a8da9052e1b3c1248e0b04e6383c0fb873e8d9f34546d483cf0d9d1ca69798f9105011c8e68792b28e030f8403e460786de385210dcd0f0e2238843038e0d0b9638620f9c24903e600fc03e821b0e461bb2303c5c31a2a181c6d44235846a00fc6d34205840a08fa11bc43107b2405205bce191c1a02dc7058729046d02de144806b079e10b4065801300ea347c7108443088a386c70f808d06f61f3405b87010f6a3f247ce86e51f8e0f346c984a905e238746b490971b5102de0db8e071a2a35046d480b725891ca61578c3b1a751c5e1578e210886386c2228e1f011a01ac1e7842d03f6080c7058e0f050e363c380873d0eb11c0e1e782a905460aac70a8e0f1c4206d4045875a8c0f240c1eace1305e20c0c1808e0711ca385215ec24d1ec1091612581011f89044e70e83e30e2623dc70a83031c0e12bc0da935e81a70aac2ed9180804b0bfc70940139c3210c401283cf1c3234543e68da9002602de3bb86ef00fd004e70c87cd0026388405b8e1f048a111415e8e0900664b141e68e1b06ee146c2068e1708363132012c0131c42044c70680b71c3e00940158d1518be36a41258e1080270f543038e11048a187c70381131c1a0f3c0698e190b96004c70a836f01f21f3416c8ecb0c861dd43d1861c8c0f38640898e3887ab09140898e0d1c32187c70380d3079e0f5471085cb0026385414f8e831c210f5612281131c1a187c70380d301f60ab41538e151c1e06d41799030848b386430f8e071d22384a11bcd1f1c41044e122861f1c0e044c1548e15036a08da122c1130546383c04580d3053a3844080861f1c0e019c1548e15036a1c0c3c080dd016e387c15e8e091c32091425284af1c3a162c09f8f451c3614143ee424582260a7470881010c3e381c1548e15036a0a8c707808b01a603ec0188d3882270af470481130066007c012802b006233dc11e823f0bae2dd209fc44111b902de01880b71c1a1ca41548f9b016e383439482a90c3e381c0db8e1909660af470481130222034c07d803119ee04fc38b8777079e3f44045808d0022383c70d83d50b860914303830f0cd520862e1823e8e53385470c80fb0c3e381c394813f0e2e1ddc7df80b71c1a06dc259806701a60f3c7e882911f491ca605b8e0d05e2187c70381b70062090411b823c816f34947088e19182e38842e587290c3e381c0db84b301a601d441080b71d0e004c1788d888e53386430f8e0701f60a6c14f8e0f1c2a0bcc394813e90430f3c4104c178c3e381c0db8e190966034c07d83cf182d349630f8e07036e386425980d301f604046928e21182f305c38d4d259a3e386260bc08b011a383c3028e1a9043187c70380d3036e386425980fb0e350af67448d251c422084706861f1c0e06bc0448e1901a603ec1e784311c26305c36b8e1f05e20bcc15e8e149d13384430f8e07104238347d68e1305e638541788e8900ea0db41ad4fad9c2204046cb8fac9d1304046928e211042383430f8e071c320ab470a82f308623eb2692c8211c1a38647d98d251042383430f8e07053e385417983cf1d1134961e78d249b13362470a4d259c3220847068d251f67347c7084d258c3e381c4108e0d1d12384c1798e151a4a01d48394e899f663862692ce19087a187c70381af0112034c07d82f1079e1b5a410c0311d12349408088211c2134967448d970062))) (q (q (ReplayFast.packedGroup 6 0x30ce28483f70e39308e89486a68eab1d5417b4c178b26166c91a4bbb868e46da5b4c68524fd18ae3158daa95db3d6c7274a698ade421a52dc5391b69280633c927a93ff11c492549f9825e0ed424f48f984760832476c65305ed23962c9929291bb13b425f48d1872e47fc8e185b0919f021c03280e3119d22fe2b88c109057037c2b786391821209e84c85229043208406f8571262d20862b79074901318cc858410d821a0baa401c5ef00351f763078609054e19023edc53709351f3630a902b1006173a3d1c315062e0aa410247818b260952367c6cf0d911dee17287de8ed715ac3adc47721a11cfe3e292928e7b0cb4534472b8862116a391c047073a1dac04e47178642450238ac4d31c9d1c1e1119001044d1c0e1968a008dff0cb44ff46fd97920cb457741e3980a4cb40f146ed8bb64baa36bc6910aca18f631e86c48d9f0dcc62f86c68323062c0c881c70a3d187e154906c8c3b2bb4303cae3072e2b922eec0611ff117663128daa8a2f03d48b545138d221b2222bc341068e308a1eac0ff0e0d0f3e02e805903550e1e85a92c486d7030c06681ee861f04140c8430581e2015e02b80ae85e713bc26142bf96ae2da215ecc9916310aae307828108864672151c50b19a50a5e2029070852b16b400942938aee07347c342918f721d348ba85b2851f189436342658d463f94128425b8c52418a12ac3970b61091602e805302f508f61a8907a8467025422091188463071c7c442258cc219a418a421b9c92182a0fbc2cd06e504067018e050d6e37da038c0710201068e1d69314826f04dc5f5418d8e12048a0b2c4c9218904de1968b1882270ce403a40d3899e47fa062c38d105d02f699d827d0c26454205dcb59065a2aa205bca5b06722aa203ac32f158101be0e6857e80271014307400f855a4472006c105259d002602d8e2e800f1904221860e800b0ffc85840038006002407c8c591c21000e6cb8003000e38340028387001234546d48f93057a382a002c0bb0dca1db439a8003000e38340378e11000a0c1c1878e19001a382c3ac8e0f04060a0c7af400d8012032406280c3002633dc0fd81011c2e208411b40058012001430f8e07035e382400180071c1a01bc70880e1019234546d4801300ea003470782651ad9003689181e105b500160038e0d001a187c703800901c234546d480651f6e001401f86d71c160bc4007400d802601d467b808d0112386c7048f890a2e1aca003c003000e0db4709400780de384400680030c3e381c00480c91a2a36a403a80b7000e06dc70f8e1919f6406471040bb8012038468a8da900fe1f3470c400780de3844006861f1c0e00240708d151b5201943da8fc91f6e2eec3728727000e01fc11983cb1c3102de30f8e070012038468a8da90116022405e8e0f1c12115c395400d801234546d4824b1ec1000e30f8e070012038468a8da900ca38540da80031c22003470682f31b6602dc705400d800638440068e151a2a36a47c88e0b007e002430f8e07036a038403292f31c1e0a443748d1a8007003468a8da90006093412581131c1607ec70640038012038468a8da90c3e381c70a81b5000623447064003801a34546d48003007e382c007c1fb0012032411e40038c3e381c70a81b51a2a36a4032800901c23edc0068e150c3e381c00480c90116000c0078e0f0176382c0fe811301a61b947d781371bc6383209bc2f30461044e00480c91a2a36a4125823d1c19034e00480e11a2a01dc6d440bb801a187c7038e151a2a36a412680bb1c1a0bcc41540bb8dfa003670a80bb1c1a044c0b28e170026022c7078203011a386c00480c525ae382c00682f10c3e381c0da80e11a2a36a406981371c2106062c5813e826f04dc7d392fe82cb044c006800305e2187c70381b50012038468a8da907ce44ec03c41138c3e381c0da800901c2032468a8da900ca1ed47e486e51f8e034c0898e111c2e00941268e0b226638642e182368227187c70381b51a2a36a4032800901c21ed437280c50186004c67b80d31c22384c17f83050202382c6938e18820307ec40240d39a2a0f546d440bb85e2187c7038e15036a00240708d151b5201944688db30496382c70880b7816e1ed436b86e5000a27e205bc0090c3e381c0708d151b52022c0068e0f026e22fc7a88e170dd6390203ec4d309b230ca037c0f90013002470c402580820f9c03e4009804a002470682891a2a36a4125810100ea33ec05b83e10862388405d8e0f01260a9c06f806f1c0e059440480d2817700247068d151b520094125828908620f8467d8e21016e07dc05d8e15055a044c0b28e0720fa024404a8e091c360dec12287390efe096c0c083fc82cb004c03a8cf7035e06dc7048e1f0d66068c289818c82270024706808b086234546d483e1004a0a24125810101a701947da40bb8012383404584311a2a36a41f080250512092c08080651f6a06d461c4009804a040468a8da901760a1415582a31c42383c21a86451c320f8412a8e0b0ef600242e1861c801334546d48025020202ec14282ab1c420a8c7078e1907c2095470582af001210d40458e1302261ab432585fc801302ec1558e21004a0a8c707808b0552385414280cf020234546d483d704aa382c0b28e1907ae10d40808d151b5200242e188f7043607ec0388d151b52004c01c8041006e) (ReplayFast.packedGroup 6 0x2e8a5bac81516e93fc640a90c89fcb20549924fe3902a4c5a661c8151985301640a8c0498bf205462f41db902a076a717c8151c5d29b640a8a6c9df7205477d4875902a21d27e8c81522d53d1e40a911a9e4b205487f4ea5902a3a92578c815204d2bb640a900e92df20547a342c9902a0b2206fc81501bd00de40a8036917f2054792482b930a0cec57842a58a822bb214bc29712de0cec566429786660cdc49b420b902a189444684051056082c45f91c88417189420282971122082c32f82a5051d0b46168864a9057205406e80cb01b620aa69fc6931a7e23a262dc6250ab63f0c7e8873b0cc21a5495a82db25d930e632882548c9f0cec4ac464d872e30e4326864f248616c245ed2372195143e10a88bc83a70b348a141ab8156074c0d583f70a1d2dde62d85fa956f16945bb4a6594ca0cbc1968a4094cb299419c8ab69fb702ac1404fd5a46e469a426c3bd230e128205ac0b5109a01648874fd3902a11f496d80369fa314a42ad86650cbe147c3008fc29e9307c47a44fc5902a41127e1c55b0d8920ae204882a9f6f15ac2604fb58c6645ea7d9c30125e53ec61d387da858f20540558f9b058e0b3c29d81ab19a20ffc5b34df981f240826ebcdd70b9637e21cec377073935063348d408a1310442844ec983ba14f242ac43110ed213e1238ce0902b2154427881490ab077442a481b845a3b2240ac81b1029213e198833b109d3eb629e86b29f4f14a43594fa58a56439a77bc55722dd39be77b8e6e9f3b134c5764f9b81560a0a463c7950b26231a7c9c67b0fad39b6298858e982f224433290d08b33166460b4ddb849a376a5edcef71cd9250e258894314992f26304860f054e4c225dfcbdb177e113c5e44bdb889211545ed41e383c630148524819868249fc40c920e9f0f3d1c11986089527104c3e5405180a2020a4d0ca93249926664d089990a9a26c2668c0912049187630e8b0d07222bf2306d26b0c1a2c9264eccd118f6327204fc09f08b93b2e7658e068a3b105c02383d906ee08dc3b2839e80234d7c008851c9eef19ac7b0c519088247327adc43d07a53d4e34d84c311b219a45354f45885e104c22c809f9fc6027a789cf2509413c461a38bb894d73c645354ef79dee12cc2558f0e9def3c442578f129daf348c24f4ecb83f6014c76582270bde46ec0fd8e49227a4afc2fb4ecb80a63b2a23ec47f08fa00da765c1fb1f613a4625f84770af93a2626784d914553a1e021819722093a0e21a864508bd39c602982269b27167c6c987dc9cd7235c41a85c09c83108485e4e3980b2089a4b8d203066625c24a4c331065a252265fc8390d9532a664b8cd1197e132c6544e218b5a097c3054e1f865242e484d4e1d812639c23fec0890ff923be1f088ee915b0dcc0f3800e8c23164c10a85b48c1b2ce42a68b188ab3150c2a08c728a2f0cec19c8fd486c301541e3411588ee1302036c17d0a2e0d8415282ad022a01b2293c55b22f504562d5840b0c2101b60be851706c2059c0b982a5055a4afc067817502b601b4456860b0c1a1454333865f0b5a169408a86af006e02042fd436182b6059c0b980f5037e01b41b081ef06de149c76b80de8a4f01b4068840910560d9470e8527088a183430486670cbe16ac08a8559062d3876204866508fe11f4435860f0ab3080c73b8f4d009e46921b0c0f5037e01b40f5855901be45241b0455988121562456c2ad054a22b435945178a2e19648d94db9886a36e228bc17d00da03d428b8e1f0a5e387404a800f0c15387e2978e1d037e148c29286650c220ab400786c3208207941b04e1d81a2102429185251e8e199430845178a5e03d403680930a2e102429185251e8e199430445598a5215642914e1b8d8e317c3644e199ea62dc270bc08b050e3f2270ac4a9095639aa709d3290af13846221919a9c1f164c8b6420d84be0832706d32f0cca435a0d1c4f90345382e12f85ad04191d0e1d785fc8db7071c0c74045808a1d0c36d4bcd96a22f32704c4d91edd381e07a8ffe9c0b465472488e69bc73bec01b85ad1da1370e00e930c9b6b3a7c77182471d8136ce1d7910e9b53110c2064da786c20a7c8fd4d978066008c0984d938c6e42c25f4cacb12da047c5f44d8f9eaa20d26c4c0e320b135b695d8aca9ad30b6413d47a38cce1e8a6b2cedd0c8a3bda5eacbcf09b22f524b8c33b12e123a623b856b11d21a4c85384c09a83198c2614d3fa2de29ee25d90a721e929de53b8a7a9a7718948d84947928e0cb419d8968832306442924d39868e3dca5f6cb1b065a2fb25f9cbf31a4f2af4198893c97e70cec196895e96432fcc1968b209a4b19d42a18fda998f142c6634d23825204bc01b479d899a1e72179c69705e5348633f92229a3f19c49274401880249da63bc0d918ed20b621b882c86f310441bc49f989f227e228bc06d0a2d0ca621883289a3703dc6904adf84c62b7a68ac0e325f1343e166827c99ef00ec98c4cd389d24c8a465c4a923450c1634f88ca834f069c182430f833e0c3a0e1c693258100be047802e8327070c0c94c7786a64a1a465c6751195054634d815098eb0b9c92b4c6b98d631dc2a28c74993303c485e480b81e2202a62cc05d1eed2dc60d7930a8137099c04d486b8cc221aa478c8f107be2dc2478c8f107ca0fac6fc4c4d87e220ba61dc2a9048530e61cb84d9266d)) (q (ReplayFast.packedGroup 6 0x2d925abcf4f18d202c40638f888eab198432f838a8683301c62a8341173d1aee41e8456857f0afc5cb46818d021aec3aa8800857f0afc1a38b57175d102e205838a96ab491413e49079726241c1a1834516a900ce019852b08160642663c5db0c153306201860e90b7216c290450b881242a2151c50b0546331c2a08cc0a34749c435151878b7e17ea8c2d19b0fb93ba61f383e11dd146062d28d1ea2fb00cc1e2517ba1220f0a8b6c5a30b8123d647a916ca2a34bcc37692bea07345446e947d98fb240e28bcc83d201545d603083c28fb71f6c53c88bea2df443c717905e93a727444e689cb24ba274a8b6cf0107c237b28b5cea11bde0924761515187c23af275bc0070c1537f66fe83d91c012cbe07c8b2e9bb70a9c1304dcd9bb6472c6e6824b1d29376e75b8ddb1d0945066e683e11d51377e02f83c498f70efc4784b6385122d8a635ce811c5209a47584b6381d2092c161874500ed15665b18c6b0ab231fa001c03d0076000a438cddf07b2378241ec83d10e123d61f583df1bd120f641e88f498cb31ec6324c9589da052c5be4c65992a319289dd2210d4530de6148397186d44e61968b4ea26b0cac54e4fb788ee1a4c7db51298b82199424f4c3998724b52789c4cf117939ce73983b92432087c78941ab9ede3f9c08b81aa91d314b447451278bca2bca892c4ef0bf54476567832d17552f868ec8ad495cb2b9426d84d5160d2b9657384cf15c92f065e084d517c1446e26e84d519612c2e5858af5089e2c4288cce7f21460a0a85ad0b5160e134c5854c1b8892306a886c33313a937e67cd8df91fb5441619b9214a1ff240c975864aa1f308b456d5045905e38bc5b349138676244a811d24126ba084c51f4e63995e2b6a2bac5751cc53a1e32f9022898f198c263464d89b21932741c0e71d0d36e60768e82903319dc40c409b81c6026a12bc1fb04ad1006296840085570aac3054ba5851a36e212bc02104ad08d612482348ec31d845d241bb83762bb24c6d04509b2134c4c650f5870a017c1e350a58cd60e142498c88993b0e541c98bce992b1a7c64e4a7f96220cb45f349c5938a49a2522d0a50ae6301239ec73d148a0cbc55d473d86721cf2527cc9514fe293a0d5c38d0355431681991ef15b940ce1959184975340cc5da832d15b124ce862893312392e5623b8ba8971b279426c89de97172e2c5ca8b8c971713642698b8aa1e72e6c26c8b8ea1cf2aa426c8aa492670cbc49950df8676482a85ac4d9099e2c6248fc33b216a247a5d4c4ef2425254619d895092ab0cdc4aa4975975248544ba504189ca437a0e5c3b500ba128a0e4c1cb03921b22667d1e915b532be1968333176d2e562678b949503410468746ab8d562a0264dccaf19352ab633d8aac994f329c26c8ccea19f45e4587490ba19e242c19c890ca19f0cec19e89be94af295c197832d1475295e52b83391539432e618834117bd05260a482f2a19307340e484be98e329bc526cac3065e29323f2c7e515be31c451f50c5867a28f61988a3ca17313e41e450b58672489284cd04104f9421e078827ea0fb2abc1968b5ea0f73f9c5955075823e000a0c4c47d031242fa537c32d067229ba164c37303aa0b22839c0d924c541ae33c86771639288689e8a20a0ab028c2134c33986615942c74e058cce168c70248dd82962372744c3570c624652691c3ab1a4501c64738cab00e11c0e38189ea9443415411f430b9d12288217fc2ff061605ea691c59d077a40a264ec4dd1939233645f8d2311994196337859f195515f60e6857c843744f410d50638c4e466a82cc32d12892b4e569832b1579415614e827c828f0c741a78147062141265f084d317c5310695e8ad280fb01f462084cf186d41168fe8990a083481413f5039a2720dca0f7c0cb01b607ba2b3c69506b2159a819c32b06662b0a64ac333149d2f2e26c8c94938740cc196833913851d3e5e590a70e9d40ce4eb832f137d40c606380cb0af940ae33884710cd540a633888bf16e9326e94c8c9a9443287c2698a20898f19a418584c6942727bc1998a12a04f0c04186817aa04b09f471c827e9f57009c7d550238cca131a600c32d180140868b884451b553d4e2a28a009c2707a4007414f829e3d4a636c557242d30ce0eb901898172d041968c0a979b0d448104ba9866e0cec56c4b5188ce2d425bec55702292d8e63585430a9a31b25a8c543186506ae29d81aa8c6f18d431b80de88af2d445b18b5108ae2ea25a8cbcd06822d445be4293a2fa0a4c70942a589a60a92805d00b1ff9408634a831d0d9d40660f480dea02b22fc24e4d3f8ad634fa79ec0c91e79398e2b980de9cab14e4876849d08ea31a26ddce631caa09346dd500f8f3230122b3c5670d9118f634985730c79403636492670d8d402e0ee88b69f0f10144044c7984fa0a0407982d898df31e42698c6e929f0cec4a74981867626024bec97d06762b920f1c1c303c525ee19d897a9247248c19d833d1481248e49b83391245205640a8f869e2720547894e1d902a3872668c81519a13d4e40a8f5288fb205423e4a6b902a29aa76bc8151dad22b640a88ac9bc720546f14c59902a316270dc8151c35348e40a8d229043205441046cf902a1b3a119c8150465096e40a825a83c720540f14009902a0022402c8151009400e40a92d6801f20540074ba3902a) (ReplayFast.packedGroup 6 0x1c6a4a7c67b0d4223ec0d38819254a443c1c682bf129e262e19689838fd21e444c1844f17a63f9c5e7498397ee3f9c5f1494f8cf61a843f48791071a0cb4499cbfb1fce2f9a47dd131034d23ae0d38819254a0afc19c88fb06723c142278a709033069c63081a70d3e20642f083690482443c2cf85ef121e44644018325005244c495488389033069c34f899d10051a5e22782f5a0f62c42175ca43065e2ae215fc1a7211a24cc34f88eb0cf625ec58586a30fd21e4415f84d918ce2b5c2f28b3310322b0215fc69f064a443c1c6859f22a219bc2448f5708c6253c8d585fd1eaa328488c82eb1c7e19ac1ae8697057e0bd24a7c69f129d25ee0ef81a6929f0c948a882d51b6a05d401449338d3e23ac19281a7211a1a7c2cf81a710061894887860907024b7c2f785e124122b9402a906d1247077c28148eb834e19bc34f90fb11d6243c8468b0a923f0d1c5c8490fa11a243a475c1a70cde43ec887859f24b21a7c241890f123e132426c84cf18ce2cd458c85e51666248c59c88eb08f621d465c807580ea292a491c66f21f64534560491f8d3e069c241890f0cde43ec887838d0cf61a843f487911fce46cc59589ad089e2c92487c66f100617bc8d98625218636ba0d3c97b034e243c7a1910f2252437a487c97b124624cc48784db0bde253a487c933034e248c4bd85e106d209047a1891f059a2ffc464833b2392243a48fc9331246247a499c92312f624cc26d85ef154124ce491897b13aa069c1b48f4313062ffc46492029247477c7a181a712f60da45548923131624cc5ff88c913b6480e16685e1048247228efc5ef12f5262e34f85ef18cd248e0d38aa90cf625ec7a1866f221e17bc1c6912912461a843f487911fce3e9c4c5512999322ffa554c97b23de17bc196833b1f9e2564224895a930f261c5544c1f889e26aa571c32d12cd25ee571897b1f852b8e76b897b928e47bc57181a723de19ec35187e90f22443c4bd83ef0bca0edc1c6859f24b219bc4998b5504be21d47cf8fdd09b23d5c2448d2708c6307c22791de9f870cec4a6c32d12993b5e498833115392bee36b86330d2220247e1919a95df251c571c33b065a3f74227895a949311547ee4a3d921a28ee19889d6935b2bd47f38af89247248c26d90de9317292419e893e930f113c5514983a44a28ea0d3c1a713030ecc887491d89f23b5a0d3c91d1e8625ec5ff8981099232640d3912893033d0c48e897b1a1e4bcc5ff8e7f147a0b348e4497b93022b8c4c1898708aa25ea4c3c33b1315260e571898123de0cec4c3498195c62604224833b089e260a4c0cae323de26048f78ae308960cec4d64ae3a3de3d0c48e8aef15c62bae5ff8c99221d2b8e5718aeb15f52bbe51e8f43123a2bbc5ff8d0f059a39fc97991c99b9a05dc01444958cde12548874fc1889e24e2577cfc115de49bc5804aefa3de3f042248aeb15dd3f068f78fc0947b28f48e491fd865a24428e4c33b147b47bc4edc9e513b611244ee49258c4a4afa48ed203124624748e48924923b480c48e844923f9247651e891ca4070ce44994aeb889649bc57551fda3de0cec49451fb83da096a8f7c1eb1e8547a614185178a2e24ca8efcb0515462ae45dd8afea1bf437c9154afb966a13745774ae395f6137457151d9924613748e58929067225028e5c33d0676292a8e4c33d0676290a8ddc44521a53fce0ea81e70635027e073809e904f1014448852d0fba111406d88269b133fcc6c451b784be388482f8635081911ee23d8c1ea357098c88785af07ae0fbc1f8832522a23a7c76081f31bd920e631288390702434a5e8cbcf1eae2f4260fc693183e46aa30fc59f0c3d20e6312883921a546d62b58fb4a35f075c0f4825aa153189485451a787de140a6d7d10f0b3e32847aa8f770c7636bc130916e98f344f411c8c78a34b14fc2888cc52203184c86950a9a1a6192c959919aa0e344f4014506d9bda3a7c124824d1d823b8c32491ae9f133c6c95342f585ea3a5a7bbd2bf21a6098406e919a829b1a540a64cb984be0aaa541c59f197112de33c84b6938f0c2c54189cf139a113c4e34ee98b4a20247bb85129ad3024c04780c3019e35a218dd25916b105361ac814d0635390e3128f8920e137866e6890a8133246c50d809913a137664418dd9048e378271fc5a50c6646fa469c3a911a52d6631d863901bd283e2278bd8941315d47f14a07940e283a30fc6910c66187c2ef4a07940e28343268a088c7f1a14116910112090be61a9863e85cb19ec17282f896a72d642278b5293fb1a4431989fd101128ce348863310123ed4363844106aa15e24fecf890d6527ee4fe89af889e27ea3a1c743221d0c2e1858a33145e132c513499d8c4a167c95f8e2d222a0da41304995935e2654265899c9c6b31dc88a48719dd221c2715c477235532e603185c08cff19fc33e8cb899f7189467d828e986713f46194daf8046008431d863904c210343074407880e18e43044cfba0da1b12380ce431c6a36bc71f8cfb1c550e1601f870080c70e14031504984b6182a205c47d08153e2628886c490734b7420686cb01b620e27a7d1471e9d2fd622287dc8c3f18cc3488fb50c3e1b1a5f5d049099e13645f54a63886a1524371434186822fd45314f4f9f8a40aa5cbc53f0c26305a2c0c4450b012e4e5c98347068a2eaa5c9cb530686))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b2a3f6c0a10fda07740f5883111f320e44a388eb889e3f7245bcac510c30cc44a2483197fe232443088b71062243245bc3311062275a430c861263e07ac1af87e719663f7445b83311262247c49f48b7859a2afc454d20d118521860f588391f3e19347ee483992720cc455c4831863a2ffc68782cd03ee00a40788fd1227a175c88547ed83ba01f47be47d586720cbc56547a38892402a3b0c21514a11d761cb8c388ac3194496a4523872e3cb228ac3970b6d1356103860a85ff1a7c2fd42ab936e0cec5a0420d84860aa41b940bba586463205ac091012a148a050c1dd0a2d01f603e908d09a901f603e87d5016a02ec34f80a10bca16742e08ca11eaa17843378afb0c6620248b2838121e238bc6448055041a46d4141901d2335083631986990a06177c34c82ff204e3ba2050c07d0faa17942ce85c1016a02ec05084c90ac20834155825d02964c8425f86691ec214543f6420d8bca158434c820c8ac32b941968bc1099e2f72106c4c90d3e052c64a81151826469487440a1816a1a7c03e85e10d4e1fa43c8859d0b820e342f280bb0ac2083433480a125520b643ae869782964c8487184ed2061028634f80bb016a01f43ea85e10d4e158410686690b3a1fa43c885c1071a35a42f284d5050643c405090d30c6e1a5c3aec8b7218a112c3ae46978d4e1a7c0a88696841b17942ce85c11eaa0e3434c85e10cde2a0c106869790621a5a2b0d13109a90d3e2b088dc841b052c92c869915f613b45be88dd2652158c9838d93203101f626a8c61221e1e8c1db83a5069e02d43b088610faa02ec33792590b3e3bec41c820d14d601f21a7d10f09aa21843b0838d069d1fb60a584bf0fda239a1a7d131069e1a9a418c32d106101f603e832b17d521862f787a381761e8c34f910f10c217f2418c7e90f2220c2430c59f0d2a189430486c526aa43a241ccc79144120660738f448fab02d43f247a389aa1a7c40185fc8ec3077c26a475d97a21b3e196832b159d18f6309929c8c3f167c3079063257d156634d85291dee29ec63644d5816a3d0a24ac8831bb2372a248c6650f4511ee18e81f685030a0426984dd18e50a061408c7e84730b9c47c41a788aa29920a6c56b22e102d605d866f24b2443c2cf80b507560ef40a68861034e178481491b7165d069e88780b507661a7c23d80b5221e0ecc34f85fd016a443c0f583b3034e053416691d8829b02ec88780b5076607ac2cf83ab24b20ef477d81a7099219bc0ea8239029a1a648148b75214a00c48db849116ae476223dc90f0bf90a0626a8cb684733b44238902b0a561a543b0885a834f443c05a83ab24b202ec1de859f0cde069c5ba84910d65069e05a849503d602ec34f910f016a0ecc2fe85d90b3e0eac92c83bd1df63b440d3814d21460c742bb8f071e0237b41f08558829b443c34f80b5076605342fe41a7816a051e29590e8816b07740f5866f1f5a051c887869f017607ac05a90a3047217942f781a6847313242688d8f063a4c720a3c14703d608e20a3d10f08f602ec0f580b5029a443c0a381a78b3e4964337869f0bfa0edc1d28a6d131a0cc45f5414da4b2075436740b58b3e443c92c80bb016a17941db83a51df6069c1408b79226232e443a821b0c3e36ac0a68b588c3f069c887859f016a17bc2f2828122620edc92c80bb074a3bec3378cb914d607ac1c683050d420d3e3f4863d0f220cb44184281a21e02d41db80bb034e2d542f2913d03d60fc41f785ef0c3e0c7477341a783ba02d42f7859f165e443c05a83f10bca0fbc2cf81a70062086c6f041a78176443c05a925907e217941f785ef10ea2f340d342398a7a43a20d3c59f0176242c6e68e7704723ada05ac1dd01761a7c05a8819221e44640d381eb0b3e496433787d5059642f41408fad0596363c34f85fd069e1d748d384771896176c359908321c91d7634f875d0bf90d3e1a788391e491d76954817b03aa1d7441cc637081218223eac47b221d14562ed90d2816b077433780b50d65051e34c925903aa079c31b8ab6816b051c2f080b5034e07ac2cf80bb0d3e14f4597859f0bc2443c7aa8ca106e63d7c30792bf22de4d5428a85db00aa30fc95687d4828f443c650859f24b202ec34f85fd04363e240a386cf83ce1b3a40cc90f15d51f566e689c68d9f096c325447b99320a0a229cdab0ace07b45ac444d86a21a5436741a7863a02ee0d38c6101750afe4c3832d16a502ee15f81a70cde1a7c92c910f0b3e0e344bd88fb10720aac65c825d103202ec226847b09921f542298b8a88f71a9c4c5863c889b2e3c879844d173102ee83e847b06be1fa43c888a9089e02ea454cb7f17022e0c26c8fe690730afc52b447b973e113c5c442bfa21e069c23d859f12f60afc34f88fb0556097440c861e9063260c4994819a21e243c41c88028c3f187c381832d13f51a5e633863d8fd21e448bf86971359187e4f589dd089e279223dc9c3057f069c84682be885b18f450442bf91f623ac0d38819057e19bc34f9259221e167c65c92a5129e13240ee8325115210b430f88310bfa0cac43a847b00f922a62648c65192e21d41f881451f5120c6264866f178e2fac229c47b10e910b6196867b0d461f9c3a88cb3221e167c92c82df17aa2f1c5f5844f0bca21d42528bf71152301c8c28c0301f610b4116919910620bec2a8834908a6) (ReplayFast.packedGroup 6 0xeac24d4257a5e2095c11f496788ee259a0c8c52d080a06424d2d1152091259e337859f12cd180e30186052159265e33c86771961086e0fd821a931f169473b8cc68ec326dc3b08b40925b0ea41dd8efa8ec3047c65245d79512047c49645798af21d844e745798426085c4f544038bae44ba1d3d0210af245c2053c3b1014e3b621c5c5a508060e9c1c5496b872a2bd24a4c94915920cec4b5465588ca1a0c32a4967880a2f224b1d22f166d257e59b8f7b162525768688405121d254e0a58351044a4c824a6c5af2045250673f808300aa10aa49bce7f08551bee23c803688eb446c63743b58a7204b472b89ff24960ed43328475117e1bec65c423983ce1fb2101c23905ce080c7054931872a0e4c61248298a6e20a41d3840304ee10a248fc66914d51f7e2d587df026a16bc49880ab1f36247c3834931804e3cca48fc53b014e416a3efc13503be1f7a0c3c6651f8a061c977490f97ea1822475c403006d22466578cce8fbf04d434f85af11d6224409a85ab0d3e1a9419285af0156098c20785ff0fbe0f5c6268e3b190237b2475d28f0bfd22463528823904618ce26c91e323ca18ca411d0ab213e18ca2d5c6a50fc902d62978e8d01690e8620183a10b564a0a38ec477096d0ffe1ff871c90273dc409a47eb87ea17fa3efc3ef105d1bee63482770c1e182c22191cc8d7b00d488f46a583ba04d231bc223017918ce56084d9157516567c68b970d4904d609a8f4289a714fc60b41898b4a14b42698405080242c4009825f006e062482a86368693256441841358d7a145c37d81350cf6165209ac1eb069204d435187e90f221fac19d8fdd1f860cb47dc84d905be25847b78467269a1f7c4b385910c651fae3f487b910260e342db821512f50d261a489588a3f14b42028f6d0cb6196428f90bf1122071c82a825a8df7145c3f586fb104521be1988abe90473ca4410c5a50c6718cc99c92f3237d204e29684051eda3b6476d86570cb2028c307825d10411fae1a488308df70d240e988308d7b424409a44d381520ec476c43998c2642c21a4c13506be1f9c65987e90f5207ac26986fb0fd60d2419d8331157e3f7446189470c2a2b142d2863d08da119c55e90671f3d0d263f586fb09a607ac09a835f0fce32cc3f487a90cea204c41188c30a861af44a385950c2a0d1c1a485a50c7a11b4233895f20ce0e62411c93f065a2582409c1eb1fb91fae2cb86fb8a2e455486181d503ce096a31ec8c30c7a4582269c4d30269165e2d793008b2b3f0c76b452396562c4459a84d921dd134e7b6865b0cb212de44890d10c2630ba09ac5af026911462a28996873326444c7891f12b90d264d58953134a247c4b34135869204d44a74355865a256a1a4c839026b04d41998f75026b3d0c09a833b069204d4482820f06620e642288671159612dc17c8fb50c6627f41aa8a32896f487c5624451920a083c22890e70cf63cb41cb8f9e88a33f547cf4399920a083c1cc86a30fd21ee42db839710450e6633d8a9c869304d4482820f06760d7c198921f0fd21ee42db83970726208c1a488eb158d0d2656285e91e6d04d67a18905041e0d2409a8399211e3f0c90f867b0d461fa41488cad022e0e341c98fa52016410422884b71466307c4dc44b783a6088a228c9b1137617a44374399929a19ec48786a2869304d44a58935126219ec482820f069219c490f86a3128a1fa43dc85b7071a0e4c4e3900b13f627f45194349920a083c291893a826b2414107921f06be1fa43dc85b7072e0e4c09a832d1f72423c80589670bd227944b14135841e0d7c3f487b90b6e0e4c1cb8399071a19d479785970b2a194490f8931102e204c4a2893b126e271c4a089fb127a134c3f58545096e298c1a5834908a204d437d49fba30241040ff90ba938f0e5c847893a937b08b459d47f58c4a1fd24d6c6791e2512361cb848c930716945ba4905817a3d0a47dc9e1148e241458e48f98ade102460848ef93520cec598486f889e26f23edc8c9217a0fd203acf0500e918fe2c9863e806711c401945a987721f6a0c4c01f0311159e1258566847316a411c44078b56101a414c5ab198111ce2398fb082cb059426847ed859a2a020c4c0cd031102d605a8fd28acf10c4477456181ba364a1aac5a5101246a499992dc847b0d545d140bd83ba1fb405e823d12f620a45e6423d930608f457787ed130602f411e856113f63f722b0c879179908f62b087ed017a40842b3823d10de0854196921f0676259c40f82f9138d21be43786791a4d21be69388391e26208e8478f9e8ac31fb405e807d11f621bc5e640bd931623e47e187ed0a2e260c0f589ad11f2085433d86a3243e3cbc3f487ef0b221d342b08cad0dba0cb48ea838d0676251c08b89671f4a18cc05e8823146527ee227883891f3260c0f588f893cb113c4a349db866224c24e3c1ed01bd26b603e899d91f63df24c5c97b1479261e198890c93071fb431290c30a2d25ee19d91fc92b30cec196896c92233004488832d17ad24462278ff6921733c46bf824d1aa51fb60ee87ed03d62bbc0f587ed12160cec1968fdd1222256c224821512b2487c2f489668ac315844a7490b92161fb23aec7b90eb9253e19689338676256a487c7e90ac31ee419d832d1f7224446e283970ac1242e03e88fb865a0cec4b247ed83ba1fb4418c94b0662)) (q (ReplayFast.packedGroup 6 0x16147608ab107f23afc22d840f089e105c00b8ebb1d8a0e04146854b238e00a42d8c5bf07de45d22a5c4171d763acc23fc26304da099c74085dd1d61116e1fc8ebf018e03240658aed1c52021c07a8dd300ca03e475984331562116c1338eb10c0a3b141468645174a1f8c2a5904b0f15116e06380c901962bb471480f51ba600ec03280f91d6616147608433156203843e586f50dee3f1c374878d19ee0e1422d864305621c942a3832907a63aec2e185bf07de17e21fcc0f91d66031c06480cb15da38a407a8dd308662ac41bd841308fe2a4c37a86f11f8e1d8c962854107f111fe2098ab101c20fec3bf87630dd21e1467b82b508b5042e7618ebd01e238a407a80f901ca206475f40e581ea374c07c8eb30b6210cc55880e1002e11643c386f312fe1f2a00bc0f91d6603d46e984331562032c20784170c0a3aec758919b002e2a2439c401784ce0a1c1c0806b04b21d640f880171d02400c23f8afb01ca06cc0db8e750216397257dcfc7079a12cc7988aeb82aa39722d8cec50b622baa544c6e91a2916c65588db90f121ba407a85b0870b374c01483851d0120666e9803b1d6610cc55880c90826206479a826304ce2a240144aeb81f23aca573c0f11c512b5e0ba8dd2956303d481c4aa982c6397245cc8b91d612a2688a8eb089c3138473a49f7990225fe13386051d6116c668a8dd2869b10c407584590f123f1c374834c83c3078466843bb880a2d9a062c0c50b61004e7ae859f0026097c86e83bb08f9246e4f6833b123520fe266883e91c70c6c320456581b6159465f482b9056303a460c62505a1214e87e8b9090570cb45a247db867625fa21ccc7b20150a5e14b858f000614d49168439120a39b43ed922d0b1e14d421c8003120a381c47842978b1e000c29a81eb052d10e615984390bda23048d747db8b7e0efa21cc58f0a6a1f6a159c2b308711f6e0f58f668873000c21c900a8baf27dc5ed4439800648b473683bf11e203d404181d7003a096a159c5ed245a39b41b485e11c92000c2c785350c9220ac8878c991b1e0a8c141831308720acc4f644398872289c48d809920e910e618982b39b9a0f7c6ec4003856610e4916858f0a521f6c708853519322b5c4828e6d0c86160c32485ef0506214c2f983f1106a294c6e78ead1d56000c21b93688567163c29a922d0fb632640f58ad70a5239b432489050bde0a0c42985f3106a294c5448e271c8a3a5404c88e30566175a21cd22d0b1e14a43ed8e110a6a326456b89051cda2aa457389050c86160c2f788530be60fc441a8a5308722ac46e54ae78b1e14d491687db19322b5c5734aa987ae160c25484e30f3e1db40e092c515522b9e3248282955317bc2f98a531cb23a723edc1e90b1e14d49168ad7120a160c2f785f307ea1f6c0b986490506294c74d8ea11d323a7c2548aa895af19242c785351cda48b42f786bd044634ac46681fd044e2b2602983f49563000c9b44aa987b6232c3b9876709c52a8628d92dc8117022c8374a998a0a15da529ca5326252a265818b13165a4a2c59f4a5395124c4492a8a52951328d49888a9891a71a7c469807c950f0fdc880431f863e1132541ca8703ed2a061a38b6894fb2b9c1968bc2934b13ec72a8f428c9f0f844c64313a2820fac1ef8dca854703d479c42618bde1cec2f6801b04c2193c19682618e7617b42f7801b1e6d037606e869d0e7617b42f7801b1e862a0c46640dd88ae0e2496e840d04c2110c06580dd0c960c7416942618196167c04a80db2092037439d85ed0bde19bc189911504c24c2403e910f06d21a6c79c82a309ea39b2151cef3054645aa22bc09514fa16ec22b8f8b0fdb103406e80cb01b6269222bc5ed08ae0c9454387ec88af098c53e85bf0e7617bc32181f708ae3ffc34e86bb8d762a2234ec64904e64afa22bc1f70bda098c53e85bf0e7617bc00d85e10c8619bc06582cf081a4b0c8c6869d094a115c7778ef11512387c4648e3688af0b3c22b883d11922a0413f4a899dde3ae47788de51dba010414483dd0496471a543c1e706491fb639d85ed0bde006c3f68a83859a2a06302864a94fb1cec2f685ef003601f44a44a7b8fca265610f821d006d2636001807883ff26344ca410d83fe0432538cdff095636f251ccecd0956397a508ca1114060d0c51c473b924a1cec88b91428e77167c39d866f0b8229ae9aa86b2848f0a241238e5a94c7105c3b4c3d9073f1bdc3c686f50ed23f1c1bb823708760e7c2e186431de925364a6935d15b2084453e4a61898612fc23b903094472a1c5118b0c8c07180c7bb4a579bd637bc2838dc08fbb11947e64561a0be158488a43ff875e443c2cf85ef0bca1f7482f80cb07fe109402c8dac94972d841968ab09413298419c8ab086b70324063835a8c7b1fa43f387a9196618f2072c0e51c2d1cae21784110fc110ee1ec872a83831c343b684b30876311422341bf837e070480f42d981b20b624fbce151cdd0b6606382d893e327c44fb49ff81ba40724fdc01f22f9127e45f849e93cb30ec9758f68887f10fc21e8f0290b714bc42d49cf888a177a4e3d0cd1fd209fa4ddc455190d0ea633783a9077616e477d8a6a93730dbc46644518a8611424dbcdfd07c20f9c78b4203843a080a4d8c5a3043a17024d5c665208e22fa466d08721311f3633e87cc875714c427a88cd117e) (ReplayFast.packedGroup 6 0x12fc46c844104660a1400881b51d723f44007860a818f3af41ef9039013705d4760405f8002391c0cb80ff0dca1b9c38c86f3030a00047238197000e06cc0d88ec31d7211047e88ea50135015e3738fa321010146465927d2099003664890070e55000675e80511d7604f4760819f0002160c1ed800d090614c424d810902aa397425792fd0f3e1db438681c1258a2dc476184e11d7d00360cf80571c5200340818e5c801b04f476080511d760f6c257800d24e629f2006c13d1d8212bc09980571c52014475d8001097e155c2b1800d061e39d202bc13d1d82014475d83db033e00042c18431020a039c1ba84591ba61e240ab8fc7258e3972028cebd027a3b040cf800707be01443c486e901c63afc02b8e291a2a15a202bc41d00ad014675e80c700a204f476083df0862017c0cf80010b06059c6e980eb02de1164714840f1a2a0f1c37587670b7e241423f84e280a304f476083df08620e0475f80e30f1215a4000858301d605bc028845881c704f476083df1f8e11fc96240c79d7a04f476083df0862067c0008583000e038c1c084731d7e42f471480e70826031c22c8dd30f1209bc7e383f881c7120c75e813d1d820f7c0cf8001000e356c071826f1ba6066c3c486e91a2a38a47958056833703ac09e8ec107be10c4000858302de1164714840f033509be75e813d1d820f7c22d83f114f9038e2418ebd027a3b041ef84310002160c25284df0f3e1e843b68789258a3afc8f8855708824b748ce840f1c52039c22c40c7827a3b041f58d150dde1e3407180010b06116421a842f1d8a3afc04a89f7018e3aca0b7c19f000e015c09e8ec10002160c07583eb04dd04f6000816f1ba6160c75e839d207210c407583751d76125c09e840f069a11642e187890dd24c3c74085330b7e41442fd413d86ea3aec075819f0002160c00390bd191238a41c08d151d7e1bbc209813c873b13f40004375833e00042c181051922401c3f0426f881e1074137845881373ac404d8eb2833f077c00041399a2a038c83b412da16a257a081c10311e500060aa8e5d000210c475e400182d63b0400084af1d7900061ba8ebb00be04b475e8001035e39d40cf8ff480a3104c714400182d63b0402883d7000204e4372816726ea374a09cc76d0e1a0f3400a8138870b1ba4648437582ce01440b5838d07e90c3e70c8328820b001c207841700ae38a2028c16b00a1020e1f4900a80a3020c75d8ec1061e374c1f4812d00a2319c199833b183a07744be921b130901460418ebb000e3d04082914500a215dc2828dd319221b943b188891d7e110463e41059d86451476080831d76059c0aa8dd31cba0fa42558a7c810705ac0418ec11d7a0f7c2d8408382d612940828ebd025a3b040418dd307c638cc7a8843106ea1ddc3778d151a3a38a21bac1051d7a017c09692c5079a3afc1ba8e2f1bbe168c2a5839c8107017c0038082820b3af408181051cba39d41c284a516e23d447198568870b04b44fd81031cba3af402f8d5b070a3b0428186a90b7210521c2c007095e29f41f183848a9704140cf8e6a825b04b475e430f800e0142096c155025a152c2528e5d061e15a60b38dd2861f38cc7a88b71061e39d2096c54b094a04b42188007228e055472e84bf0ada15a406f828502ce374c07588931cea067c445454b825a3b041ef854b0b6311fc53e454b8a9604b4939454b87ae04b47608483000e0eb424983a307e2374c75e819b1c52492c02b419b833611fe2578aea833738cc0cd8f510ece3afc26f85851d862a841cece7502aa2dc472e412d873a103c096439d892e3aec23f848302de374c0208c910dce1c841ce8ebc88ff0f9c0b78dd2825b3af424b8ebb0906001c1ec8377025a05bc02b8dd31c5201046488417237a1b9a1c2c0831ba5066e1f1934f1a29042e15084432075041e0739367013903960af8e5c818f10d42198ec518be3b0a00bc4170e45001e0638007002d031e07c80f501e238a40038ec310323af40728ebe800f066c75d80c3019603247a38eb3018e2bb471480f51ba6001c33186691562356c68a86e50e6a11fc20784131d7e0e045508e7502161f4c0cb8e47020e017c01b8c5904123a043ac8eb08337031c06480cb15da38a420b80c31e8e3acc07a83851ba5042e00386630cd203246ad826304ce4c24758400795ce152c75d819b0186032c08580c91e8e3acc07a8dd3000e3b045588d1519021b9437782670ec61e3475887f71d8a18141bc8ebe8a97066c06180cb021603247a38eb301ea374c23fcab108fe3202137c42f1d7d066e06180cb021603247a38eb301ea374c558840f0826105c75f8ebb07022a8473a826f03361f4a25ccd5b0d65116e25781571cb9001e07a80f11c52042c6e980070186032c0648f471d660e165588d150dce1bcc13787ca800f030c065810b01923af40788f471c52103c20984171d7e3aec1c080070dd216c41c24007881e042c0788e2908263afc20b8ebb07022a8473a8f610186032c0648ebd1e8e3acc218806b15621e24003844f08b63a4c8a183ef0df9116e6ad84b9097619ac72e8601035e3c547624007881e03c4714810b08263afc7b08ebd08622ac407080c91ab6117c6dc86431d8a180430285d50cd61afc00343f9894a4b12085c10b002f3af406380c901963b0c5768e2901ea374c01d80f91d66))) (q (q (ReplayFast.packedGroup 6 0x6540078ebf1d7a0dec035808d001638a404781a11cea03fc075801700f23aec37283830d9a07c401b404b9d8206540b28f410aee002c42d81a11c5101260ee84a500863af40ef8195002a06f4007804925ee054c2e280fb009614bc292404b9d8212a47618dd307c60004723803d094a15dc7a080eb00f21b9c7d181230996133c4b14049802a010c75e8ec103be374c1f180011c8e00f40ca800f1d7e0dec035808d028601240058e29011e068473a80ff07ea03ac1c180791e9200da024c1950092002c714404980024a6c00a81431d7a3b042548ec3094e12b40218dd307c6391c01e8195094a003c75f837b086e01ac046808f03423abc73a852501fe15dc7a083f5025a03ac03c86e50dce1bbc3b686cd1f461e3497d81f10b360b8c09188750daa132c26787b708b20954664404382b6005675e8e5d00860054257809a802b00540078ebf1d7a0dec21b80490efa1c3a024c00f1d7e3af472e801500964b141eb837b086e010c0008e4701fa01ac04680071ab64744193844716e24cfc0d682f11d8639d475c8fff1d0201241fd877f0da607c40fa8eb105b63f447eb8f5f06de15bc0c787f90505012e0078ebf06f610dc3be876e8087374c00a90390002391c01e800f1d7e3af41bd843701d601e4372876307f5005e0078ebf19221b943b18378802b103c0078ebf082610447148ebb02063262007cebd001e0394218800f002e012c00a8ebb0086374c64886e50e1a1ba40758065000e111c761858b027e08cc73a8285011206bc7e4404b8002391c07e80e4808705d40074017802a3aec00780170dca324456b4017894a005475d876d06523af200ac00f0002391c0828e2901c63af400580e7032e39d40ba8dd320722634372815f1cba07040c08ec2801f0054714800f009e005c7618ec10002391c0038ebd0952010c057840f083a3aec19487650095010e00b8ec31d823af40008e47008639d407f80151c52065402881051d75003e00b8ec307ee003a00bc057002a005c71440578882000472380431cea03fc00a8e291d82001c02b8ebb00b202cc05880ef032a008c6e9904d07aa103438280b90a0a417202cc0571d760054714800704c601b402780591ba63a04119828504ba3ac40fa8259070a1ce2036c0151c52001c08180ae80bf056c6e940579ab629aa021c0151c52010c761851b03421b6a021c0151c52068402180151c520fdc0078ec10b0a14fc0008e471192107420f8ebb262a121c2c7899080870054714819507ee003c4648017883e12e2007cdd301d6003a00ac0011c8e0674005400f9d823afc0008e471ba600f403283eb0b0a10cc03c93690dca1bac3b68767002a003c75d88cb1d7900563d6876d0866161475f84431d7a3b142548f5b0b9218549a184e30c321a8c2a9837d0ffa3cfa007cec10b0a374c1f584330002391c01e80790dde1e3422c840f233614146e98ec107d60004723803d00f21b943d6876d0b0a10cc9b48ebd09524d0c1e985550aa60dfc0dc87cc8017002c759806d1ba6005402b80610b7e40e43e9826304ce22e2005c06d207201b400b82631ba6005402b80610002391c00780ff1cea024407e8e5d001603ec02f80e70086001c09c8d15081e104c3748ebf070238bc55081fd1d863ac4219810b1f1e3b1475c81b90115015e02b806d802a001c79c405780be015c00bcdd30002391c00780fd1cba1f4c1f5815f1d81003e00a805f0002391c02180171d82041c0078dd3027234543e9840f0dce098c7d181230906015c2df822880af098c04b800702124a8c635400f802a005c7608057020e000472380431d7a003c207809d02461c1438587190f4a01b476184a90b0a137a036c3810002391c55093071cea14148cb81b100da3ae204ec00f081e005402a80570702120c1f883c0801f3af42188015002e3b0402b810701ce00047238043013a1bd437b87090f1a048c22c848309960fc40078a7c820f0f7c75e4057802e3b0400a80e70002391c02180071d7e104c04e86f50e12048c02b8dd3020e0f5c9ab41078002391c0218ec11d7e104c073809d0dee1e342178459099620dc75e405787d604e200bc1751ba6039c0008e470086025c75e90390c9e015c3e940158002391c02180071d763a2c75a8dd30dea1c2400a83e51d82005c84b812105da3a0200acebb1d16374c0008e47002a026a00bc0011c8e03f455440159d6a1bd438480e7090e413400a801680bf039c0008e47008604f4760805f1d760f942438eb5002e1bd400a818c80bf04f4760864301ce00047238043012e3af41ef8431020e103c2098ebf012a0e040b7935515423d849838e75093a14140c28dd300be193a0c2c38100aa481c1b0416f9d7a10c476083df0c863b0c2c2936908be374c3c281c102b6397209ec1750c86039c0008e470086374c7458ebb2072345409c86e50dde103c209878d1d7e02540718ebd0862117c2c1813d1d8604fc9838e750a0a017a09ec1c101c904266e98e811d6600a49504105800e107485e8103835212e2071c3ef01c6374c274800e81c712941c08ebd018e039c0008e47008601e4377878d08621b943b683cd002a03947198f51086202540008e47000e2dc499f84471cea3ae47618233154225bc14f840f1d8a40d4759400fa1e238a407380c71d7a10c40ba815b094a3af404a80071cba) (ReplayFast.packedGroup 6 0x3464359429994c6426a14bc1fb1c7106ce25289990a8a06ca137c33b12c1099e979890304f907d60fa8914841b0c8c106425584aa19442464261878a016c1414259a55e2b1204ec09d168502b613e80ac83830cb45f7402b838200ac58d41c1842a070212bc2df0d0a1d4490e82fb08c608c609984c2845308b416f86850b2608546e287b70f7e1d443d7873305ee0bec2e78979049e06d414c861705760042110c231097d085e19d8ae2841b131435741f58676277a0f6cea51c3507660ef8f428383084454641bd865a0ccc5d741b38a82269a0d7c24d1d3504be1168b8282530cc482c40338196034431c800e803f04bc09480331df63d3a006c01f001906ae237838a8353455428f41998cbe06620d0d3452091048e53c8122833f012c5a440058c6a00120cec3f12231066e01a840a8333196424841918666244a0c6c2cd17fe343c73f9070830f0ccc6274185999a2e720c0c5bf1c822ffa0b7c14f02cb0cb4090414f829e479a0a9c32b02410546312892521d2434c20d9143222e443a0a7c12106621f1a0a1c1dd1fb904fe2cf90d907121fb209ec233101104e63538a6522561cf2091c5371ce50486560812103ba3f3a090c33317650446481820c821f185492f41098ab6042428986d70a4e4524709410b89ea365a084c10903d6316a084c0e50ab6042480f85f6821303948a4855b0a52042c156858f18660422085c5290ab64844072858f09fa17d2084c4ff0be9041e86b807c820b470c70741038446241207fc5ed100503ee016801d044103be2c0864a81bb23c40bb883c80ab3b94751824d1be100263378f2b001216348744009801243a42c482970c9500262f78009059a192402a92bf00423c6a02ad2b9059a0e242cf866f00aa43dc9044009a572167c00480550b820e0484783c080ab192495f869d1ff1002601092b90b3e4aa433780550c9200247d3856501dd01562cf85c10d3a3e22004c5e10bda007c01092b90b3e4aa406e866f2006002402a83bd00fa095c7c4882b1f4e1acc077930701b6271c1308b210796163447a831302ba175c50880fb1c02092476740fb9472092453840ef8b3e10348cd83890d3a1702071d2b3221503762cf80e30b8203748c492be81bb167c07186290c4e17bc3fa85ed00361784077855920ca170410d925901f64c9c302840d02a20e2406f80dd13723e0a07dc59f0b82496486c9283132903be2cf80e30b82178410d87f50bda17bc337864301de0c941ae8fa708ae183c86c911704c6381c1ae86ba81df03942cf8e2d03ae167c07185c10bc2086c3fa925906ca115c8fd90d281c7423c2cf85bf01ca38b430f807d0bde1fd42f6801b24b20da4301911901de158c2af930715e2037c869828300b648241c1869706ca2a0c2d0832501c63792077c0e50c3e16fc1b486030bde1fd42f6801b0bc244f4077864910220b34869919b01b6271c46e845681df16fc03e864b09da0aca072c66f1f4d038e376864900023a3c48d40c794ba27544e0821713e902e69148a37153608445a040b194a63522057cd11024a354a053c1ed03b20be436b80de813b2abc11689ea8097012c86240598d3e1d0c03e404b809619bc04e804b00b23e044a3405980b2012c874806d1d91027687d8946813736cc03e406d80da14bc4a3406da1d2012a035c53f0169012e8628b3d00962c7c02c8b11099e393c3f4879103d62cd48ff8b010fbe1fc43d9831d00d6422c5a5406b80b22cf40258b1f1622133c72787e90f2247fc58087df10f21132025c04b166a07ac862404b80d6012c59e80591622193458087df1686483c3f887b30fd21e44563832f14a201b402b8b4a80db016458884d900da0e3417a847725de16541dd819102220cfc919404b967a2d0c90787f10f661fa43c880591622193458084d900962d2c036838d05ea11dc4ae86591ed901b602c85831eba148a025cadd00b22c443268b011686483c3f487a90f2213643b582f5071a0cd40258a5080d701b402c8b1109b22cf432686a716021fa43c885a501360e3417a84771f0e01aa04dc0591622136459e86a70fd21ea43c8864d16021f94025c977009602ac76c8b2a80db016458884d9167a1a9432686a7160201b41c6805916224cc42d28b4b00f23d74595407988ce18f2036c059162213646118b3c80d712dc5a5405f843a0eaa02cd08d128d015e8ac8bcc80a3047c4d4404f814e061c38e404b88ce06aa024c6772276173a021c2b7056a2762015c9e10426291a00bc5330a6a241200ac9d1067227b2007ca45200900360158031029d002e1aa8938800f0f9c8054001818e005400080eb00bd00060078ebf000e3af496287770dde00540008e47140a017a003cebd00863b0400a800b02b6374c1f180011c8e00f40de84a5001e3afc21b80eb001a01e426586e71f46001c0a985c501f639d40cc8122800f3af40218ec1002a002c0ad8dd307c60004723803d01d601e437286e70de61d8c00b8ebb000e356c0a180491c5239043594049802a06f475e800f1d7e00047238e83082639d4981882c801b003c75f80011c8e00f4075800d00f23aec377878d08b2103c2098c991c51010e0af8014801700540af80431ba60654024800b1c52016c00b8eba80933af476084a91d86010c6e984a50092077c75e8ec107c600540de804b002a043c0008e47007a)) (q (ReplayFast.packedGroup 6 0x4441728a8f06722c72172c00105ca272c19c89e085cb08b452c8339154d011e0ee81f70d121a4404685fd21d20b1413180f9044208747e585bf07ae1a4434a88470d121984023823301cf1d54212891d0a79011e77e8e3d1e06426c023841701ce0e7a110c6890d22197c87485c10bfa0ecc83c853c811b1a2488340898a020832043d13d09aa0902042c5490c363312009c01306660de4009400d83260034110401385ca004c043867b10960cb4440401385ca004c1af8085011221fa042c2e500260214175408985ca004c1af837c810b4cc4042408780261a8c1724085a41e21ca009c2eb0fd2004c1c2838b010a4c7c1ba91f905ca1a942ec878323ee46cc32d8659010e022419688b5096e227a044c2e510fe12dc42f4087811a021c20c40858fd2021433887e90f520224046908d065e17648478357114a22d42868120865f0b94352832e810b1ea4044808d010a0e741968354873b1ea4450832d01090e2e172869f11620cb40cf4385870a1fa21abc7e9065a053c3d48089011a21fc286835710d10e168fb87a9011202348469131010a0cb44508355a1822292042c089011a0212009c7e90f520bac1728089011a004c352837523ee0e148469131065a0212197c825067621b2042c863218221a2009c01306720cbc428401385d602148fb87e900260e2c846832d05ca1ea4044808d11424304452852f073a048422784d906aa227a1cec32d011a02243d490c1114a0b9487d81090cb6196445a84b70eba227a1c5c7e9002642340f5808d01121ea443190c110d214bc172814f089e136442f8355a1d602ac202838d08510216422832d1081004e1ba838b10a2004c1978840802702140098bcd10fd004e3f487e719661ea41728085011202341aa814f089e143442f801310d10d56428866f21f60d521c5c375065a0e1419d881c870b19bc7c090fb113e0e06227812086fb0cb445a42e585ca399442b8379865621421bac8ab065a21b2175c899065a215a172c2e505d60d8627f820c85cb0b940b782eb06c221a419688a486c3083427d85011cfa0d84196837486c30d843d5879b0f26219c42e886308da150491d883f19a90dd61b087ab0f361e4c45088a3113a119c2a0923b107e22ac2f1887286c3022404690c11e42237a1abd1b306ab0cc440b42e585ca0bae43d832d11650b9633682e5236647ca172c66d236647d2135d1550039044e09a908d0226061c3ef86a50d3e307413582e518363092172c7df0d4a193460c8931184509ae0c386a50d3e30743ef8c37184640da0c3c18705ca09ac3ef86a5223a1a944d68ad085cb423409a426b8d4a035c6208187826a044c3ef85ab22a60ed2089c32b06661f7c0a783551571035e352811301ae204c19990af0c9a053a06bc1351ee2044c06b86a5030e31543268c3c830f1a9485781130d4a035c3268b6d02420d047ea890905ca132429f91ac82271a9406b87df009e16bc0898c31185229d45b28145184a13647bc87e719662eac5c98d39172214fc6138b9518564cac50341138fbe0ccc17540d78fbe1a944108113028a09ac0a780d7066630da06bc0d7030d09ae089814504d60d561aa832d06ae19343528bac86af0ccc1aac6a50c9a4282135c6a50fbe09ac19ecacf05d70cac55c426b8d4a1f7c09cc32d06662eaa089c6a50fbe013c08986a5104204e43ef8135009e2a1454a80d7071a0e5c52d90368273293c09a86a501ae19341c68a5b1255044e91f8a42809f2b7c02780bd04c616bc111404fa122013c1318113067201d4197873d1ea62af2027c2630a2e013c131833900ea1cf432682ea809f098c089833906be01d43f4832f0e7a1e6426c87a921d604e41c6804f16a22afa089c7d515be044c19e86a5067209ac38a86a70992077418e8953127909ae34f86a5067208040cf8dab0c261fbc36e9281266209ac90f89e884d71a946d5861306721a7c100819f0fde1b741358646840317643524093863a254a00ec093012a033c0689068801f42347a1801d03ce003a00ec01d04010d36665822d17350c9e800828285eb04d44ba414589ca05149399040831f00d40c74201805a496417a41459ee205147a1418f8b5a063a0a2c6710d6607547b8906719320e8c1d9846f13f21394295849904024d040a24201844e08040c7c25f01990516462818f006e05143f984c28627491c113430f859a17fa17bc0ff1e850bd61139340856f0c747a14165812a23aa09fc20d1e8503363058da90c1d01c60b291e680bb0544038805c818715ac3a7925280e3070c69d919b216d01760a8805d00e234ec2cf92b5228609cc09f407182a217b4038807d06a22ef2038c5c10cce3a242f088e7047e44cc8b6405d818601741a88dab22aa1be4900405d85c6017406685ed22aa44fc03e88fd11b6112446a405d80e20174066c859113501c602e80d1019e03340618dab0bca17bc471405d80e2443c02e835106ae052c277928d03b63d0a02ec05d0b3a381202ec2b700a6017417a831d174d0bd610f87e485c73e047a142b7856e11e416dc4ef26410ade3378cab1df600dc0fd88e680e31a5433783a5076e3bec16d82b70b7a01c215bc5f1075e0adc1db83a51df648cc16dc66f0b7232ac1d283510be229ec1d782b780fa2ef2019c0611591003e01986931fc6003c31d8574856b4b6437d84c28567) (ReplayFast.packedGroup 6 0x167c49280e501c603ec2e08ff9222a492463b40fb81c6039484690b7124a0ef41dc873b1ebe00c4104912306de478444786c11e9d038e07280e30772051c85440e381ca42dc1c489250b3e17040718ff92492054420640e5a16e24942cf80e50b8207f47af873a81cb17b485b85ef0bc219bc8c391431f1220ec1b4404381ca3e0402140a783ca0482021c0e500860cb4053833303ba2eaa053c043003e1fa419680e5014e17943c881070bc203ea083c32d0cde113c87d812081f72f9c5f892750df9039605385e50086007c3f4879101f60cb44998fbd1ffa0e4407240fb814e1794021801f0fd21e443f8832d0676255c7de8ffd17e6207c3af848b02421e745e68be881cb3ef47fe8f5917e5029e630851700860cb492c85e5014e14dc29881210bc22efa053c59d020e08741078043003e1fa43a689ab0b3a19bc34c8d230cd619a416e88430941017e18e87e4808717942ce80a7020e06f42f081a700be039416a8531077224dc0258043147e29044df82b910e1039653c859d208e08747c081230b52042c81440438096098c021833505aa21c4566405f8bc2012c0de805f066a03ec566405f80be1784072804a80bf496405381a70b3a041c823805e834f17840d3804a837b0c640f581a7829e49bc2ce80a7020e29e40d39047243220a481441a7834e053a072ca4308962902053c1bd014e03942f2814f0d3e134400f87f10f66161c29f917105c506f605385e50d3e134400f87f10f661784025814f057a11548458af281cb178402580a7029e03941148af715ea2ae41958a01267a2b3a072c0a7029e42d400f87e90f2206f407283198bc2012a072c7f10f66422c2278af6814f1d7c053801f0fce32cc3f487a90f2203940de831915ee0d3c57c4319803e1fa43c880a70ebe03940de87e719661ea41a88b07162e1794572831914f90d461a78b0924ea1794574434f8a9a49845438f1e837b2c8c58a8b0524ea449a07dc44b159d029e3af80090096007c3f786dd037a4a143098647055e01f49528f4301f6029a0dec351254a3d0a00fc1bd0d4619e400f81290cee2c749988ad2837b04a400f86a30cf20d3c99881bc869f007c35186770cf20702094c6a306be19e47f7801f99a61a9c094801f10450a4e26c90ae82530d3c094428189ba40da112c21f209e01f2094c281003f052c18e81eb003e1a9c26486a30cee19cc1af869f0126304c653914f0bca474c96c847708f20894435857d04763d3404081dd02f620d43f5401f825207ac00f412982520a061af86b882530e7c00fc01f0bb20e8c00f86a30cee19e4353835f0bb20a0200fc6a30cee19e4353869f0252007c26885e91796265a00fc6a702520e9444684c90d4619dc33983ab08ea0a4c846801f21d90eae35186770bd232bc83543a58d4e04a435186770cf20d7c140c2810bd232f2094c1290747334c35386a30cee0d7c34f8c130bd2329a094c12919a6054c35386a30cee137480585e90666433a094ccd30386017474486a70d4619dc34f8c1d16ba013c44391590bd2076c0948bb6873f1a5439b8625111a0a3c752864a8027004c2cc439d80263e621c5c013174900660098018870b004c44b422b802608aa1bec0131df10de6009871a8183004c060437580261b421abc0130f690d560098740865f004c7dd40b7816e362a037c4450d8601ba175cbbf02410b9693792aa82e305c441e426791ee099a16bc5f7011217e2164cf1118b90a862778cc3139e484a13cc60704df0e4c4b5422189f608320e2c1c5038e407a100caf1228507fe864932c818b03140ff81119fda0314088900b0be64772088c11104022ba40ee87da840307fc08885ef040207741108b2683ff2cac1968bfa8223476c8eb40c59fda044413780c503fe0ccc5d8426f818a09bc19688a717f22f34352426f84de03140ff8121067625847c0844f17a509be062826f065a229c5fc84530d4909be952832d04dd088619d89a282233fb40888bfd03ff0cb4062c11115d207fc56a80c515f2113c0a781df044103160ff8b2d231e24fc13c80c50d4e1c5426c8b1720ce2c22062cb2d251e2c2491887e90f7202ac7c090c7164e1944062427983fe463c49f81df23cd08a6227814e83ff0774437893e822307fc08891eb01122b52110c337127d044619981ff011204440ff8a0b186a14042f88f410bd6311c1908c49042a2dac16f86850fba08a20ffcae9065a2f12088d00b09ee08348eb84f7041a476a05dc0bb0819039e3028424816f049468c40b3864e39c204cc74500fd023619d81fe80eb1b2c023d0d30a221aca00ac0150d221a54088800106e603e43448657008e0774359852d00ea07dc04640758166088c05e882b14a608b404c8e22808f1a543448a4b0d4a2aac1968b5a802b07ac02381f70d221a2400a83730cae1acc2fb853f0d961a4434a884703aa330c22181dd03ee1a24110821d04f219842fe85bf01cd011e34a8691002a0dcc29f86cb054203e442382d70c5e0b2200ac3730d12011c05b80150d221a543448111000202dc1b9804705ca01d41168a08816f0dcc3488695008e0b947ce83730d221a54088804705ca01d41758001045a02da175c6950d220dcc02382e51f3a053c1b986910d2a011c1728f9d1fb101d6344869110560bac03a82a516510bae34886891056496c1528a9085cb)))) (q (q (q (ReplayFast.packedGroup 6 0x9a46a9817519bd05866b9817519c5056e6a782691ae105366a682691add02de05b814d053e0a740c281598cae197480b40b786e202dc0ac8ce6816f056c1f981671a5a361c6c584af016d05660ee837107ae1ac4337867102b235248c1822311fe235c681826325a60acc3e981971a7905660f5836f06e20f5c05f86b10cae1974336867102ae362c8d3816b02be36146c382b31a5a0c541bb843101d603f41c288770002170c48141578cde19b4338812d0616328c10a8c9b197505367b28027202102fe05f814b0cba058405f814986e20dbc87040b18cde19b411180b0817f19bc05f822302b206740b0814d0cda19c432d8149015e294c35286751446484c0f5853f24f62682057c0af1a910526337866d09de17fa05fc14d037e02fc252865b05e613bc0ab40bf837e0524230819d0cde19b427781bd1fc21ca43f580bf015625220dfc1610cde19b418741b38d6225020a4c1610cde19b4187814d0cb605240b081b3017a11846618005029906ce0b086a502b206740a682af0cde19647c891a90c263c9c0d98aab068e2b0a0d9c6a50cde0cb492f8c0882b3058423081b3029a0b1416581bf02b21a943378c0a837f195c21641bd82c2053432c86570cb6052415041598cda2d32057c4a50cde19b432d85ff05e613bc0ac80ae83670584337866d044606cc52983711a9106ce3378671008e1a94928419d82c20dc40a685e92016192432c86570bbe361c68d83e119cd05860b08185830a009c32c92a9202106160c2866d064a19bc33882231a92294c4a680c7008e0d8c05c83451b0506167d582d882c319740b0829f053a239a0b0c161004e3d920b0c65b05b6406a0a6c66f0cda17dc0a684a50cde195c336865b0bf60fcc261815782ae058405b414d8cde009c0ce8223030a05343368649036620ac5298d431aae172c6a741b3804e1a943378c70833b06140a680270339069e80583e11b0d0676337866d04460c949b580011a9209244e241858cde19b432d82db0bf50546337866d0bf5053614e80270486017c32e907f21a9038e1eb901a80eb0974954827e80e30bac19691ec808f005403880e30012011a038c0e31f02002c03a8071218a113c05d40e3808e01d400580e2827b136c14040e3a15e18cc071413982de2ea4857864d0175038e8578ba91faa308c1c6882f017704e419e407583be0052023c00b0fc900560058f42801f003c0f38fb505f204f2007c075008e003c2fb888d1182078c00a888d0bb2444411e4015802a0a3a03ac047001e0dc48a185f6808f003c023862505ad011e0078dab1ed244448a182d6801f19bc00786891fe636ac869921124da011c05d400f801e17f406e80e2801f079c005800f063606fc0e88948801f07ac00790d324b243a48b28e2104661b143658661180a102420381dd0a7a0ecc48e400f83d619bc00788f9201e01d2007d2bf0cde1acc71a89811d91002e0f5800b06de003a062cbcf065a2bd2050cfdd128e024e22a8ffc801f031400580a122ae024c2cf835303ce3fcc40a86c480170314050800b0d920774806800f0a7e05347ee84d91f7905364428fdc818b024c05080dd0d221a7c2fe800b0d6a0f5c062869303ba3f741528bf2828f3fe4066410da4ca1b22061c911029e012c2278afc81270774061809b0126026c0f5800b03aa0e9a049c4ef0125042691c82608187026c17f869f0c5617fa02bc6c705a23012005c00b0142015c00586a503ba267204dc6a51339002e0a381090d3e026c06185030bde042489881851fba251c227819d0015030e0a691b1018604342968f811a7d0436086807c81871a4c061410d8d2619bc3008e2b021a494a04dc66f013605348d88fb70ad61d3c0a8807d0c02043471541519f0223a204dc69f02a2069c03e809b1f0e17f20d3c1510d3e069c0d991511c7e17f20a8c15101c506ce92c869f1fca010c2fe41a7821219bc8d985bf1eba17bc0d381b3029e3f0402541b3865a25a44ad8109089e3f3a0d3c5ef021216fc7ae833b029e012c227819d86620cec55c41858cde3db20c0c1b3133211444cf4179836e0de20b6c33b0c190026004816d124a09cc8a1416d81ba0bda031c01f2345017607d89d8801300247c0816c801317bc2f685e101ba002403e818500ba05e4630801b22620da477984d10a061a54744823f030237341678711232a308433788f111ea16e47aa82fd00c506060ce910e80bb0614004805d030106162f680dd064a178487f807d0bde17b42f08009000206147798001105608b45bd8449170d060607f8179920a17b406e8f6682db3d0c06ec16d059a192c06e9155063a22b20b6c2cd0c4e192a06ed0c30cde1acc06e81d301fe17b40c08f95150503762f781c303a6069c30280ff02a24554004866f136203740bc816d1cfe2ffc212821f0d66127c29e40dd81ba06f20e1c1d3034e0a9c7cb81f6838339fc5ff41bd8bde074c07f8ffc834f074c16680ff119a0b34337827f0d66107c82f4151a186054416691550c4e22b20a8c36d03ee0c743378f6d226208e40fb82cd22aa0c8c54181d50b3e442c12e80de82530cec4b6412382463e0445b41239686043e2278afe8217070458e40498c2a1ad42c982f1025201248dc810f243e3c9c3f782470f821c9c729843101da0df2083c1c3040103ee87c8a9e81cb423428b40e38012) (ReplayFast.packedGroup 6 0x188c325402b804a009c32586230cda0044013866f0ce200ac5168a2f13c2287c0238305067622f448b8a1706723e6c4e5402b804e19b433785fb00ce0044058913d04fa00cc1f7802b19be35546a38d451a9e353407581b70866385c7e38328805719bc0154033804e242a008c025004e1ac432b866d0ce2196c264858f007204cc26084d107ae17a41858157006635246aa8d47016206dc25590ff227a0c0413a843301da00446a740338992195c32d80390266130433886b10b1e19b401384d1025a19bc11186bd07ea00cc695870701560232020c027008100e60138039008303ac0768ce4807301041f5804d00721e243748a0500fe05a40ae8d0c80ff1ac469681550565013669b815d1b19010666d815d19cd00e62c28433004a190c337867108be11741eb83eb07ca103c47040258082009c337866d26b6170c0128039009a33946b58d5901d601fc6db404d807200949ad8041012e013404f407f9f5e1b94057807e809b03ac071900b004e19bc111902503e2008413f86bd11fe170c03f86e51f5e4d24026409f804a009c3378097044640940f8827f0cda00e49ad85c3008233849a4872d0bfe1ddc1eb80d4807300949ad85c30082009c337866d0162088c13f8039016e339c2ff809f071a4dba04fc3d719d60fbc3108ced19e233bc1bd809f02ba336a05bc0270cde088c812802104fe1af447f866d01d6092c2ff804d87ae170c0268d5f19221b943b682371ac1013633786710c4234ac6b08d630156404c0988777009a344a01cc025004e19bc02080b104464094010827f0d7a23fc9ad85c30cda19c467280eb0bfe0f5c01c8d791af618846958d7d0156404c09887771a2e01363778a048073170c01388551af50096013866f009a088c0fe8ffb04c642cc030802519ca340405b8d78804b009402681fd21660184337822304c63fec0208039049633fc6af80b7882e0f9c6404039809a3fec07681fd2166018401c866f0446098c33680f2804b01347fd81fd2166018401c866f0446098c9ad80410cda02dc076802501e7335c675909b082e1da467640258b8600946af85671b2900962e180250dca1b9c3b686f3046e426c68340b7804e33946808d7902760092026c027012e351c0208d5919ca00fc075866d01621c0c9ad85c30cde19c42ff804d07ae098c849823503e61b94373876d1f5e1c7c8d082191f260b7c5138d7b1dd608dc3e7868708ca0dfc7d040978cda0104058935b0b86009c3378097016e33849a5872d0bfe01343bb83d70506035667692fb046e050205bd35b0cda010405880970b86009c33780eb016e17fc02683d70506358484986e50eda404c11b8d630c42357a05bd35b008202c404b803f0b864d2c7d786e501c615ea04bc5c30082025a058c0b1016e337c1258d42816f093442740b1804e33946a382491ab101369ad85c30cde19b42ff83d70082009c381804d19ca351c6ac80eb046a424c529867b0dca1f5c7d791a0809b170c322804d012f337c6a185671a9d0136076866f0cda19c4529804701723c9c662828b086606e41158ce1007e0e72020c66f0cda17dc04b866f0cda02c4111804119be176c67a8645033e1c0c2bc8211152d010607180b1012e013402040af87ae17fa026c5db201619b433787e50446170c1f7804d0c8a355c6d2824d007e294c0578d9f099e3baa057c6711392277a026c703049a354c057866d0ce207ac65440418cde02c43f283670446025c2ed804101d6170c337866d0bfe0f5c05b8d9f1b32355c11b902f009902de336828d0c8a067c381824d1a9e353411b87750e8e0ce416040b184c6025c2e180270cb219b405885db19ea19140cf80f3016e035414140f38c8a0a3467680ed19d608dc3ba874706660b02058c0970cde19b403280f30bb617fc6cf83d70c8a1c0c1268d871a9e02dc14b8713016236546838d911a62105c0da838a81e7176c04b85c30cde19b42ff83d701e60fd421880eb0b8605dc43b8d8481e7009c05b828304fa18840798d571b4200fc026902f202503ce979828d0c8a1c0c1268d511a921b647d983031a9606d46944097804e170c6728d7b0bb6025c6808eed0cb221946bc80d58c42182204bc02701d603546a383e10cde19b404b82830fca294c05e840f04e2320206ac0270cde19b405b80d5052e088c6bc80391a02098c14c40b780c20352026c24d212901060208ceb009a337a058c0270cde07ec18192f3204a088a04fc66f11fe088c0138671095e04941e88cd90ee642ec46b8f51064e2dc40d28cdc804f009c05b866f0cda19242ff4027816e19bc33685fb0cb2195c2ef80b70cde19b42ff8027053a027c07b81b31a360b4c31b831d0161027e04f80b7017f402c67683df19e205dc673409f829a02dc80580bf0cde19b433881611ba20fac1df8d9b081e17fc2818643004e19242c182231b3e353c0798435007e027a0b0c0b702b70f84805414d8cde098c111814c8083010401f8d4c829b053405b900b02b6428c73f8d0507ca05d4685415b84c6053407980b70cde19b42ff86490bf6196432b8ce70bbe0a7489640f3816e402c07983e11a0d03ce07980b7201602fc336867107c20fac6e88d9b1246203a0a6c263029a056c1388d4882b70a6c896414d816e05340ad900b26b20f84671826919bd05360ad814d016e402c1ed83dd02c2)) (q (ReplayFast.packedGroup 6 0x19aa06ac4f9075a49cc0d140c18006199448f40af815e381c04c80af0b7e45e205fc1dd128d02c60578e07015e02642df80b08173000c35940b1a11e02c480580b909d223c205cc00b211a02e480583c902e23e9205cd00b0aee26dc05bc16d030102c634f900b064a20f2057c09900fa3e0404c900b015e01f43af8a48815f026c4a340ab813617f2049c0931fb9027e296802a8137026400480990d3e026c023809e8137026c072409f8036145a04dc009013301fc04ac003022643ec09a408d8c4a1b1203fcba9011a01fc3528a6e811b01fc805808d03ba0254352833b135211244c4409583ba002c352807f2326402c04c807f011a077404a809b263e00aa04dc4dd1ef21f9c65986a508aa230c30990c31369026604681dd012f1a9447740958d4a23bc09e800b0d4a464c7bc87f10f660244877802a8123000c7b6407f8d4a402c980807f011b079404d407f8006002c5a0835f0fce32cc0a7807f059a22a401586b30a5a112457e407f80162d041af87e71966250c0a7800b1682293403dc003059a22a48d9802a80cf10248dd4061829e135c244402b80c200ac5f0406186560ccc55f402b83ba00aa026c1e5029d0116225900a8083000c795403f872a402a01dd25920ca167c2378537109a378a01ccefd1bde0f74781403384264ada017c5d30ba21adc476402b80560cb48e2402b92c20cec55f402785e20bd2012c1352209000e0128173000500960c1800280230f948054003804a009c32580030022073436182ad06ca196c01982db00550046017803300821974336801111ce00e2008c027005e35dc0208d5d051233a4074801100560f5c012864306ce0264161402f807600940158033004e19bc338803f09d6075c32583f5005e011411186bd1a56018438380a304b5011601f8041016207ac32e80330082239c4f8403f8066010432e88e7005600cc01386570cb601141b9817702ba130a019c6b10cb600cc0268525007d01360018025004e192c2228095007e013431886c30ae2037c576802700660104336815903ce4dac1928d751b0634f40008d871a060a2c0d8824b0862233a026c04d00060094013864b088a31f2026c1e9000600fc2ae8025004e192c04a825a807f000c01280270c961114821803b804a009c8a140338076000c019851b038e0094013914301dd00ee00180330a36195c32d804d0326130a019c0330056000c01280270c960fd4222914309de3a4a019c0670d6219bc338807f004a009c015864b0c26023402080b107ae000c29f8643007635ec6b08d4f051200fc8e38263006500ee01380252286000c0e380670c9638741538445011a03ac5768041016200ac1eb8003012200ec1bd807a807700ec01f8cfc80f710dc03d83870dca12943b191670a0a0ff2048c041016200ac1eb80250c86009c6be8d631aa23424144803f04da471a046c003038e024401583d7004a190c32c8ced19de10dc1bd860904b6038450a840f0826104466b8ceb00b6202a03fc6bd1ff6109c69540678cb2183a026c4ef00550116337866d0b42061c53b404180560f5c001853f004a190c013866f0ce2192c2f4903f0c26392487f913d04fa008401a803319be351c6a780eb1a8a35240328431050e0c0c1808d291a9606d470b80c10dd2103c1e39362806719bc336867114a6011c0194039864a360a019ccc5017100ae015900b07d602fa015c02b19da402c01983d919d500ce0a8866f0ce200ac01c803320ae009c01280b10bb6192a01cc5c30cde19c40138ce50006009402d86210c960f1467784450c5a176c020842f0d7a338466f822b035a2bb2019c6710cde0efc207802b20ae335c0138ce5004a190c66f8045051a188c67a402b82b6366c0bb81a68023009c6ae824b1aed000e0018011004a009c32586430d62196c01583d70066019407580391a6e34d421983ef1a6234bc64886e50dde1db43c6832908be0e3c21d85410a8a151c699841702220d5c2218cf90a420a140dd403982be00440ae8d8a8067000c00880328057000c008802b0067336c0af8cf08057402c621815f07c234c2001c133101a0094013864b0006083c01580330cda2c82019c66f17da487c311810a8057009c012864b0cde000c1118263207e004430986430cda19c40158cf31b0236746b3828907c210c412585670e9200cc2e3803911a2289a019c66f0ce2011c33c86a10fd21ee46628a290f0228da015c067036e12cc0128643004e35ec6768d61008210cc144824b06a9000e0088025004e192c309866f0cda19c401580030162176c89e827d0066294c02380b90dc612cc6bd824d19d900ce6aa84b31a9d000e013864b0c2619b433880330072000c513882b0b26234450d866d006620ac013866f0bf6192c358804d1b4635541f78a530846181413e404d8d0619c43368a2708ca27b4013864b0c2612cc81682e11405000e013864b0c2600cc01c8671008e0c1435087ef0f82000c5128a290b261b8c25985cc8007009c3378671008e00cc182864b0c2619b42fd80391e2601344828003004e19c402383050d421fa43c8864b0c261ac4336804f13a63d5c13e838d0c0a108a026c671008e009c32586130cda013402789d31f36286492e8a1c809b009c325800389fa000a01cc66f0cda19c451a89e7008e28dc19d925d1232077c5184033804e) (ReplayFast.packedGroup 6 0x5e00e801718c228f200ec00313cd005e00189e70016005c4ee801d089e1c0a00ec04713de002c2c18b8d1ef21f9c6598a3b121a323c03d89c2802f28ec7c0890c801b1d6c015400b991e002c0a789d703ca261a005cc8f065a029c4bd4003803a3d0c0058095003e1fa400e87a9001a000c238802b08de1994231908f1fba18f44ac80988007025400b8003120a0076846800c802f005c00f87e90f72003410785b7071a39a47a140178102000c00680bd002e007c3f487b9041e16dc1c6839320161f9c659800b221213cc00e80490b6619443d48cd30b5e0094295802b016e1422024d0b9031d00761078cd30b5e14e498d8313022e3884079816f0522184c0858d21168d005e00e81dd002d009618980bc802f000c4a780031071003604a85af003e1fa43dc87910122003400b825501a6145417680251579005e00b801d800602ea00bc0910006003400f87e9002e2ae40ee894e802f1ee432685150242083c00b400d8122007c3f487b90006025c006864d0a2a083c48281e502dd00360408097001a011c00e8091003e000c2d7869f01460cb41988939033e0794024816f15fe3d4c2d28af700f200ac05e86bd0a5e044428580a5079e01d40f040a3808e000c1968b04812f02442d78097135a0cac0128c40812f000c36740918122000c06240919f7a00348578a7f03ca113c81b400d801a42bc048801f0fd21ee404b820f001a000c28a80f712e1025e001890503be0246001800d0b5e04e2006c003017a00340ee8fbc801b083c001801f0fd200348058cad072e1ee42f49109011f2f641968afe801b007c3f48003017a083c656826f065a3272001c0030d3e16bc2ff80810fbe023c00f87e9041e32b41c6800d04ee09cc073864a801b02043ef800d011e007c3f4820f195a0e3441787b914e6442410b408f8122023c0408df9011e3d0a048c08f01023d0c7ed82c704be049c0959044811f000c04085af0d3e023c5ff80b9083e2dda047c597000704b406a80470fbe0204001808f015202440518405012e11f420090bf21a20584853890f1e860c740cc40a381ae04b47a140918102000c051808f025a03440488f4281a30b347a1409181a2192a001c0910005035e0f580d6812307ac04880d780560354096800d0fbe007c02387e90f7225ec4ac8fb91f9e37142c8807881a3075412d400381a204b406a8047001a1f7c00f87e90f5216bc299852d0056035c656838d084a0fdc4b9833b210a000c0c040d7825a064400640d18fbe007c3f4800d08560e34656812d03210036096800d1e85025e12f8294801b07743ef80810082053c005826b003e025c0258831009222dc2d2800d031202b622a900a801b00ac03c8455001a3ef204bc7df010201040a781a9005602b404b833f08f502b60a7800b003e1fa43d485af000602664a58acb02fe2c8a04bc01f0fce32cc7938f7f2242184c08a4017802e02e2040c7e50b5e18dc0968516809f02440154039911e00aa013c2f11726432a012c0d723de000e09a802502961a6c08180270072000c43584c280070dbc0ea80ad012e00940a584a5060e013c7338ee311b2176c0898f0100063c2473d828d087a37ea027c23b060e052c34d813d032e402c06882b501020fd40bd83b102a900e60a58d412465009e27781750992040c09a80ad012e009c012814b01ae051419f80390a7e2214484919f029d00e61b7900b099239440a68e87009e00e40848098809f044c015836f2016013c084883c809f007c3f887b302de013c87782aa828b13bc80584c9012e009406b92331896051429f84c6828b007c3f48885206e45a44774135804a035c15b40ad815a040e06b8f42815b040c012814b01ae0c740f3813500420b9c6318149227a40240568282826b009418e81030296035c34f8135028a44941224145863a24140548a2105060dbc6254135804a0c7409a82e922b504d6012813502961a6c34f803708f244942614135a2b2040e04b8027004a035c081853f22e600ac4a1804f803e1fa43c8804f026a150c4978a551516047c7044135809e472c4944103812e009400f87f10f66035c4a1804f026a472c08190de826b249c494810389b2161a04cc13d110a053c19d88ef009e24a204bccd30049009e0128cd3008d009606b802503d60bd2012c0d7004a02640a280d50205009604c84ef01ae04d40238025004e025c0c98b0d15562d0433d927b0a7e150c015847724262cec0238b4113ce06769958ac28327035c09a895101ae04d40128027012e02642778993008e464c33a927b067614fc2a18919005611dc90989b326562592013c135004e2dba08ac4d30055035e0ee81150132077c06b8ba8822b07747b88193052604520cbc04709923a448a7419383be05ba08acf7103ba42bc5d481dd1ee2011c00f87e9110a14fc0a5869b22d2402c27781150056150c35c4107a2b2041a0c3c4cd201506162498dde830723c41fa900a81bf037c792929482e313fc0ef813e82db0d2c074832e801b03548054003800600320b3c00304090586001898282b3000c7d34157800627f20aac00321e9054600191b2829b000c2d341418006316209dc003100904c60019334825b000c799412580063c62089c00322ed04460018a6c81ef000c87d40f3800631d2077c00323210396001913681c7000c7a540e18006))) (q (q (ReplayFast.packedGroup 6 0x8e2f68ba8803f002c3f28e61063d007600585d91e85002e005800309e207fc00e85ed020e1f92007c15d2381002e00e800f00061a24024800a803b000c730801d0196036c94891111745007600186891cc2083435680570c9222b200dc4fb0005005e2f98002801f000c344808d0ae20a3c4468a69002e037c1ad820b001d005e00186891c8602e2005ccfb20e60232001c00b0005005600a85e7001500562f380028027037400a81c080170774004400380062ef2004c00312910016238802a8007007400d800900360014001800b00263e0457a8b11089e01348574005800a002e8468012800b006c009832d000a000c009801b1f020cb45e7800b089e2f9a005c01b003a000c06e90ae800b4a9409040038036004c7c08017004600940b78003065a002c2278bde8007006c001801f00263e04012816f00461f9c6598017000a00bc01d8043089e2c12021c01d0036000c00f80131f0201f4012816f004608742cf822500f246e4035802a805f113c017402581ee004a011c01b00264a9400d8013002e1a7c0118803033d008e00d8013002e0cb400580ff1829002e001801f003a006c0098f8100fa05bc10e859f044a496400b80790056073c05a853f00ce33142bf8613190a0442001c01b002600740018367254a0374012801d0036012c002801724e2004c7c0807d041e098c005806311761fbc7ef832d181a3054457812116be02141168c9f00460944145816c804b006c0018013254a005c7c08043004a053c26c844f15462c145dd8ab8804b000c002801724e2002c351801b00263e0403e820f004a099402187ef1fbe093c15880e90fce1d4465987e90e9a4a94196812116a6327c16f91d505f6113c08d81b517be021493c83788087007400d80dd00264a947c0800500760cb403d8120804b0014005801b0006004c9528f81004a023c01d832d070100ee00e801b01ba004c95280050246053a012c22d057d000e002869f0156005c00d801307ae000c07f90c48007000c0058017000a007400d80131f0201f434f832500c61fbc7ef918b04ee09cc1078263032a0ae412987d31c61000e00d859f000a004c7c0807d04361a7c19280010016000c116913901f5000e00e801b000a004c7c0807d0d3e0c9400b918b04ee0d7400186ab1c6e16fc777851d1de1007600981dd0fc9005e009908d008d004e00e85170012005c8448012802f005c5778012802f00742cf8013000a005c2f780d5075e011c7ae802b004a018c1968121025201e42a18be523722f9a012c75f0039005e00e8517000a1a7c00485fc802b39fc79d80b28027000c4ce80130a2e001434f92590b3e08947a180dd033e016410e801520ca03044ca8025002e20e400f87e7196622dc8cc844b0a7e113c805916309d6053a00ac015069200ec7a185170026005406e804302b2053c002869f033e007c3f38cb317e649e40874043803e1f9c65987e90f5200ac1a4834f17e500ee34f85171e8603740cf80130b3e005400f87e90f5200140408827008200ac306814f013201e48dc8b0e805f2bfc5828ab925922b3a012c3a10bf9004e0098017802a0d22009c0050026241447b820f155a145c005869f002e0094015803b04b22ae45628a9d0002483c01183250fd21fbc3f380dd0f523f7c3e08cb30ea2067c1a7825123720aec158844b005d00ee002803b00150096002800b004a00ee430932b13b5009628b8017000a004c48288f700161a7c12c8ab900020c9406e806d02b208a200bc0050016000c59d819d1555004e002800b000600940238013002e2cec555819d1681005e2028025008e00142cf83ff0136209a009c02b00761d7c015803b0b3e00940238005029e004c4a2894b127601e49074013829e001428b802b007645440128047081e2ab4005869f002e2acc5a3887d162a08b4907846709b200043f483250f22037470484890bfa046408e8be907ae004c3bd40178056005c002800b154a2aec9958b0e8077000c03f80d5008e2c340208b41002e053a01bc99b023e324a017c54f005e15443b84023845a1cc490740058006001401b8023000a04b400e4023800a000c63880050006008c0028003018500de5d481e51339008e31190c3175100162d292590122010c83285e5000a008c03e80371a3e04940899061132a03347fc805309da060a01bc0910086001433484ed2641008e3af80058bc2024402185e5000a01f401b821f00464924023856108ee1a7c05192ac8047001403e8037043e008c01080910d3216940668ddb156d00de002807d0b7e02442f285e10b4a00dc04a8075028d00de03e925900861794805801f0fd21ea483285a50d3e334c10e899502de0304941819b255a0fdc015853f210a11244dd40058122010c2d28005044a080c8329259006e0ea40b29282800b0244021803b008e001434c805f12ce263c6318c4b029615f4728405f80be024204acf8b11a500ee0d5803a81231a7c2f28091012a17942f081dd0141028e28880b8812f05dc0c1409583d6179434f8091864a02ba040c0d50bf901ee5078c0c80eb16ec34f85fd227e3e2c0888042809307ac0ec402581aa02c200dc01b003b000c4ce401b83ba000c5d4401789b23492005c003002e1bfc00b897b1f023184023869f003a006c0058702803b002c2f787028017002c00b832d135d) (ReplayFast.packedGroup 6 0x76c4c5403781ea060c00293510ebe3282002c0f5030601042df8e0d03d2000c00480f50256032c63e807d01c600dc002909d0071038e0718e0100da380a071c06102b63c7201bc0370a8604da020c0f5030600d4010917a806f15042a68cb4804703d40c1812b01e203e40648035006200b40108117002a020c9a883c30132008c24e80f301ca038c07780371f2a004c3818155015a389402089cc825703c407a812b02ee020c0c193510132008c0b4849c8047008c0ac4013802637320bbc0f50196060c00585f90b7e03c407c80c9005a076c8f440959b9a02520b8c135007e04e2062c32d0189001e0038e62804f001c013405d800e0172001c5ed000505be0e2800282db001c1644165800e0b8a0b0c0071121056600180071349055e00389fe82ab001c4f8415393ca000a0a8c007068105360038b928293001c5d44147800e43120a2c0070fc9050e00381ee8283001c79e413f800e4b3200fc007003d04f6003836a8273001c53b4135800e241a095cf41000504a69488002824f48440014125a03e000a091c4c5000504867b48002823f001c3e8411d89fe000a08dc68f000504663468002822f1a2c0014115800e27ca089c007188104460038c28821f001c567410d800e30b2085c00712690426003835c820f001c62b4105800e2b6a081c00715b903fe00389d881f7001c56c40e7800e2b8206fc007153d03760038b6e81b7001c5b940d7800e283206ac6ad0005034e357800281a3001c51f40cd800e3142062c007169d030e0038ab48183001c5da40bf800e2ee205ec007176d02ee4de8aaa816f140400140b58be2000a059c321000502c60038c8e815701240a7409b800e278c958409380063b2c2f1905722f102262598178810313c4001407d996a02b4641405182b63aa201bc0e5028209ea017c007142500760038f42802701b424a400fa15e001e001832303ba00744bd8003000e17b403e40078006001c044805103ba0b5c007809b09620072007c00300a20b5c05580890102077411188ff20ae004c46b800f006e00bc0598760800f000c044805103ba00740558367042a0b5c00386430126088c47f905700260b3446b8e4b1bce1f6476f803d16c60002049c003003a0854044820d1d36056c0ba8dc8800f000c044820d071a024c0ba80071b91026e028818c8127000c02882d70112088c009917880a3024c04d402f805e00740558051206d024e001802f0bd60774049409da5123d5a01bc003003a02ac73e80368137000c2f380be8103002c03ec1dd128e000c04480ad000605c40a1401d800602240018361029e007403e85ed05c901f60018361029e007404d82e5000602ac00e8361029e01f43d18af480fb000c2f3800b01020d840a780b1041a132403e800306c2053c00e80b118a6000c0058361029e0c8c00e820d09923d5c3ca87bb22be1e8c58280b31485026e001808101560074058820d099227744f089df13ce3d5c3ca87bb0136179c3c089e88137000c1b0814f012b02b43814081803a02ac13c861c803b07740018089010200740418f7c8103000c04080ad016d020600180810a2e0074058809516362cf45a083610006053c19180b2812b000c04080b1041a13242f6875f163e2d0c5a59051029e1a0c2a2809f012a1e6c3d892e68103000c0058323011e21e418f8080811f000c0b880ad029d0206001800b13ca0274000407d96362cec5a0867f01010076001905100060d840a78323011e02d401f801d001602c404f8a9900fa026c77e407d800602d410684c9011e00fc04f8fe70f1e1e9c3ca87bb003a002c05883611532053c19185e70b5e02ac82b841b08422ffc47d8feb02fa05d403e40b58006007405a80b786c2053a05ac0030156002c58a80b1160e0c8c86f80b38006083426481f7067e440a047c08900050076001808900060d840a780ad00060d840a780ab016208342648b1f1622119401f84890f1e32cc0599051003a027c5a58dbf011e0e62059c5af05ad02062a28080816339f400140af9b62056c72640ab8442000a054c00b0bf1029e05680451431020e2f180028057027c0154063814e018c6fa80831e1d018e031806b1bed029e7868df300ce3c2a052cde51d2e093476e40a3830e28aa050c5eb0005026629c8098813715042a18b22813304fc001409580be12d2026c04d084d024602c8852811f0fdc769804c801b14fc2a1800c811b01647f340858dbe043454c407d94ae056c7818e790a0e3bfa007c07d1c9500267b880091f0a1a34273800e8103017c7b1407f807602e203ecdb100d63932017c1e506c20022002c005005e127203dc88300ce373203cc3ed201501d61ec900a80db0f7c805406b87ba402a033c3e32015018e1ed900a80c30fac805405f8796402a02cc4d72015015e282848080571494015404d880a00aa025c5190055011e2b7802a8087155c015403b8a5e00aa017c52b005500963428f6a80470e0c0c2401f8016369a00ec1571465002e00f800b06ce007484690ae803f000c2f9900b0bda002c1b3801d002a4b840158467003e2ea44488395118e48ea00fc04902a6002e00185ed003e4564011831f0015008e00e908d025a17cc80580231262054401590af08ce0054024800b004a2b6c567810500c100960128f590e2e3102012c7950f760cb45db87811755)) (q (ReplayFast.packedGroup 6 0x2430a8043006200e4004802b0002443408a4001800201cc0069057003d003630985c30056002400085f9010e01cc01886b500f6007c00883bf018e0034167813902120102008c06100a1003630988330056000403980310d6a042400f8023071a0f1404d813500b6184401087bd08ce01848ae400580560032000c6150002011c30986b50c2a002401580050052000400881090b86184c06381551c4237d4120803a802300c4381864b214604240aa80108003000401580090c2a1ad4013800301b645440848b5f068600f2013c005005600242e186b50c26009c06e80c71c4209040848a670079009e002802b00121ad410a80c70b86184c71082410212009c01e4029800a00ac0048615002e02d402a8ba1042a2aba002c001001218540028029016a00ac00b8ba10b26036c02a8613006e0e342da87bf0e6600cc52f8e21124100de0048615000a00a405a802b002e2e8444a85c311ee00c43098dd7006e026424d81cb117e3884111403781b62e3c1cb8b85025a2552014c615001200ac01b86b520fa000c11185c311ee00c43098e212176248408480631bae00a40b84037806200dc021c00320f9001601580090c2a0014006c01720f9001601885c3000a17e48a8910f05460032002c0010b86003479182410486081c00280d9034100f66fa803b8b963752006cdc70b96372a004c03b001a185408180170076003430a81030c26000c07d82f10cfa170c35a80ff00ba00240688e210482042404d80c316d200c43ab8ec70f8201b44bc400980060bc42e18263120218fc109822300be01ac0338113006200247428ea726a2090201dc00d0c2a0cac1a282f10b861ad476a814501ee053c81980b9007a00ec13389d71532150c084881a807b002407b814f000604b405c80170076052413c809115750036199804d001a143c058400d8062003401c800e801b118c0918031009a164c16f86150cfa1ad42328467022600f42e584bd0986095c02181330f6e0bec37088071092014c0b6800c807b11940898463024600c42c982df0cfa00f42e887c90dc208c417d403d88d211ac034822d045e015401f88490f7a1de43cb805700f2123c075803d00ee0dd4373405780aa01644bd80f701ad015600b8702801b0024007839700a60434066800d1ee5014e0048017007e003a027c03f0b26061c32a404d8c2a0ccc0a4800300970cb405f404780061c0a01cc099017100060b9800080630354000402d800205a400080a10106025401c90531b8603540188099005a405201cc00101aa00c404c8169094500c60008095014205cc04180d5087100b602d8158805702cc00040298132128a009c013021d007e04b8001807202dc0004013889e040a000c01f00920004005807080030594029801f0002046c01881ed0026013c9a8802d009600ac02380288097007c000903d061a0482015c01f0002046c01681c900aa004c02789fb26a20efc0298049007204ec8018669061200ac09284bb0109011e026802d8026013c9a8801f000200b4090903d062100b601c8081003e02a47da8031003e01240008359005a02a408d806f0dbe04c402590b08063004c02789fb003e000408d812900ea15cc2228047015200c401681310706015a018c013009e007c0658f390016055c82b8001006204a203ac01f00164a5c09340558026013c4fd83bf003e05bc096818a80a7014c024914b0a7604f2029c01324b2370a018c30d005300a4058402d800200b40cc401f8072047400f402d8806000200fc0531316007c01c80b700fa020400d8053002a057c0b581430282047c749802d0bb6024c05780551b7603f421f80311bba37bc6f480ed051a0222018c15b0061014e00f8039016e020c00d812d077e00e405b8012803f00e40af8039016e01f400f9179007202dc00d83bf000601c200fc039016e01f48bc8039016e0004029809d005a0c4406780d9003e01d204ec2e70cd2046c0b38e49019e0a743258075925a17e2029c00102360c5c18a82a9027d00b6000803902be00b2026c163007100d605687a30219000600080a100a6000400a801d009a053c0968035008a4b2a029c07500a6000400e804d025a005419991ec80eb028400040538072014c00d800e80a7000402980b1014200e40408113002a132404180ad020e00fc10a809c80a7000400a8103007202dc0564001807202dc026807d012a000400180390026006c1df401380fa45e2000c0530002054c61d890325d623dc03a8703014a004c0a84095825a007203ec175007101d605681511ac9014e0298075014e02b40978c8a80eb1c0c646822d1709014e3d18045069a1c0a027c01b0071013608e80388083008c9ab80108073048c06940379ffe014c0028226806b0ccc0664031835e3b82016c13f0621004e3d180128047008c030806d1be9009e04d8d6d01cd008e6fb815b1e1d008604f804c8023004478780751e190046008806d1e15004e013814d1711001607a8183025603c407c80cb019200b4011800526a2328400185bf081e190401b803918fa00847ca8243002600bc0ed81f500620164051403180260254380810101ae0cd46c4402183064d44010802d00623fc4650803502363bec0708057009d00e601b8023025603d40c1800526a216fc08c8a61029603d407c80cb019200b4121815d0052) (q (ReplayFast.packedGroup 4 0x2f2002c6430041000600280030002002419680c08007001400e80031f0202d4952801a800b0ccc00440018022003c004800100560012000c009000202dc05885930a1e08b4232800b0c221edc19981130232095a005c50f08ca11a4235822d042a1a1416f8593073612148ea82ef05221d2c032872f0ea61f0c127802525c60bec00c88e512f203a47df81b503f210f404540018012004c01f85c30b5e17e4005800d00021a1416f85930ffe473c0898fa1024600c423190db0979002e005802f0a1e119c03f89588027002416f804e80130024058400d8f722122004c009001a020c0b04009815600240018147003e02b2004c01f0026170c00485f900162d04000802b155602ec1a28016803f02d40064017a39e1a0440086530e7d00360a480098012051c0098ed501ee053c009832b025a444a004c00b00121fec0094009805600440068013002e005400491cf0ffe20043c887c511ca2c3c01f801f029e03dc76a401f80222c3c009808d066e01fc4a24013803e01240a7800b002604b408583310185008601685f8803f039c00f8021005a0412010c0fb01fe000401580df11ca1f243708a810185007e0018103016a023a00dc035022201140664011803600e2006c01500020582004d13501bd001619980c48003002430a80050056) (ReplayFast.packedGroup 1 0x600241998009000a000400a804a8003000400340058012000419680050142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29734 : (runProg 6 (evenMask 217) (s29734,get4 s29734 0) p29734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h80 h84 h90 h93 h99 h104 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R (R Z5112 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,(R Z5566 u93 93),Z1902,Z1902⟩,⟨(R u117 Z2757 117),(R Z6866 u99 99),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4315 u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5245,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2131,Z5696,Z2131,Z2131⟩,⟨(R u57 Z3031 57),(R Z7491 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4674,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R Z5370 u90 90),Z1372,Z1372⟩,⟨(R u76 Z2288 76),Z6058,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3388,(R (R Z7750 u28 28) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z615,Z4995,Z615,Z615⟩,⟨(R u65 Z1692 65),Z5456,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2453,Z6522,Z2453,Z2453⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5150 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1968,Z5596,Z1968,Z1968⟩,⟨Z2850,Z6900,Z2850,Z2850⟩⟩,⟨⟨Z287,(R Z4383 u93 93),Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z5315 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z5773,Z2187,Z2187⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7528 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4923 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5388 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2344 u125 125),Z6146,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3489⟩,⟨⟨(R u80 Z680 80),Z5029,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1739,Z5496,Z1739,Z1739⟩,⟨(R u121 Z2541 121),Z6670,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4191 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5196 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),Z5618,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2876,Z7031,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z317 7),Z4444,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,(R (R Z5333 u90 90) u93 93),Z1206,Z1206⟩,⟨Z2238,Z5816,Z2238,Z2238⟩,⟨Z3256,(R Z7593 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u76 Z520 76),(R Z4945 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1554,(R Z5407 u90 90),Z1554,Z1554⟩,⟨Z2402,Z6278,Z2402,Z2402⟩,Z3545⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5058 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1760,(R Z5522 u93 93),Z1760,Z1760⟩,⟨(R Z2611 u118 118),(R Z6769 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4274 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u93 93),Z5220,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 Z2056 40),Z5663,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u121 Z2956 121),Z7224,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4556,Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5351 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u12 12),Z5978,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3339,(R (R Z7690 u28 28) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z580 76),(R Z4971 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1603 u93 93),(R Z5429 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2433,(R Z6422 u99 99),Z2433,Z2433⟩,Z3619⟩,⟨⟨(R u80 Z798 80),(R (R Z5079 u84 84) u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u40 Z1825 40),(R Z5542 u93 93),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z2693 116),(R Z6832 u99 99),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3903 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z5117 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1911 117),(R Z5574 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6885,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4334,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5730,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z7503,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4722,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R Z5374 u90 90),Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),Z6078,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,(R Z7765 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z638,Z5006,Z638,Z638⟩,⟨(R u65 Z1704 65),Z5463,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2484 80),(R Z6546 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4128 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R Z5156 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1975 u118 118),Z5601,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2855 117),(R Z6961 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z292,(R Z4395 u93 93),Z292,Z292⟩,⟨(R u71 Z1172 71),(R Z5320 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z5786,Z2194,Z2194⟩,⟨(R u116 Z3105 116),(R Z7548 u99 99),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z470 76),Z4930,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1461,(R Z5392 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z6178,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3503⟩,⟨⟨(R u80 Z693 80),Z5036,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1744,(R Z5509 u93 93),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4254 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R Z5200 u90 90),Z973,Z973⟩,⟨(R u40 Z2041 40),Z5627,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u116 Z2911 116),(R Z7100 u99 99),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4474,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,(R (R Z5338 u90 90) u93 93),Z1217,Z1217⟩,⟨Z2242,Z5841,Z2242,Z2242⟩,⟨(R (R Z3260 u125 125) u128 128),Z7602,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4950 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1571,(R Z5415 u90 90),Z1571,Z1571⟩,⟨Z2409,(R Z6362 u28 28),Z2409,Z2409⟩,Z3551⟩,⟨⟨(R u71 Z748 71),(R Z5063 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1764,(R Z5529 u93 93),Z1764,Z1764⟩,⟨Z2630,(R Z6796 u28 28),Z2630,Z2630⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5225 u93 93),Z1082,Z1082⟩,⟨(R u57 Z2091 57),Z5671,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),(R Z7254 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4594,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5355 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2272 76),Z5994,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3353,(R Z7705 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4976 u93 93),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5434,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2438,Z6446,Z2438,Z2438⟩,Z3635⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5083 u84 84) u90 90),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1833,(R Z5550 u93 93),Z1833,Z1833⟩,⟨(R u116 Z2698 116),(R (R Z6841 u28 28) u99 99),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4050 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z875,(R Z5125 u84 84),Z875,Z875⟩,⟨(R u40 Z1925 40),(R Z5580 u93 93),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6890,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4350,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5287,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2167,Z5754,Z2167,Z2167⟩,⟨(R u121 Z3055 121),Z7513,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4907 u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5379 u90 90),Z1388,Z1388⟩,⟨Z2323,Z6114,Z2323,Z2323⟩,⟨Z3425,(R Z7779 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z650 u93 93),Z5014,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1723,Z5471,Z1723,Z1723⟩,⟨Z2507,(R Z6574 u99 99),Z2507,Z2507⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4146 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R Z5172 u84 84),Z938,Z938⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5607,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2860,(R Z6982 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z296,(R Z4411 u93 93),Z296,Z296⟩,⟨Z1189,(R Z5325 u90 90),Z1189,Z1189⟩,⟨Z2204,Z5797,Z2204,Z2204⟩,⟨(R u126 Z3205 126),(R Z7568 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4937 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5397 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2386 126),(R Z6206 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3512⟩,⟨⟨(R u7 Z719 7),Z5041,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,(R Z5513 u93 93),Z1751,Z1751⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6738 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4259 u90 90) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5205 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u40 Z2045 40),Z5635,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u57 Z2945 57),(R Z7154 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4494,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1228,(R Z5342 u90 90),Z1228,Z1228⟩,⟨Z2247,Z5850,Z2247,Z2247⟩,⟨Z3319,Z7627,Z3319,Z3319⟩⟩,⟨⟨Z538,Z4960,Z538,Z538⟩,⟨Z1586,(R Z5419 u93 93),Z1586,Z1586⟩,⟨Z2417,Z6378,Z2417,Z2417⟩,Z3572⟩,⟨⟨(R u80 Z787 80),(R Z5071 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1789,(R Z5533 u93 93),Z1789,Z1789⟩,⟨(R Z2637 u52 52),Z6807,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1093 30),(R Z5232 u93 93),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2115 121),Z5678,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7274 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4614,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1341,(R Z5361 u90 90),Z1341,Z1341⟩,⟨(R u76 Z2278 76),Z6014,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3372,(R (R Z7734 u28 28) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z588 76),Z4980,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u80 Z1649 80),Z5438,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2443,(R Z6466 u99 99),Z2443,Z2443⟩,Z3645⟩,⟨⟨Z811,(R (R Z5088 u84 84) u93 93),Z811,Z811⟩,⟨(R u116 Z1860 116),(R Z5556 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2706 116),(R Z6847 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4060 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,(R Z5141 u84 84),Z885,Z885⟩,⟨(R (R Z1949 u46 46) u54 54),Z5587,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2832,(R Z6894 u99 99),Z2832,Z2832⟩⟩,⟨⟨Z267,(R Z4371 u93 93),Z267,Z267⟩,⟨(R u7 Z1149 7),Z5301,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,Z5759,Z2180,Z2180⟩,⟨(R u121 Z3059 121),(R Z7523 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z447,(R Z4915 u84 84),Z447,Z447⟩,⟨Z1392,(R Z5383 u90 90),Z1392,Z1392⟩,⟨Z2332,(R Z6130 u28 28),Z2332,Z2332⟩,⟨Z3441,Z7812,Z3441,Z3441⟩⟩,⟨⟨(R u30 Z658 30),Z5022,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1731,Z5485,Z1731,Z1731⟩,⟨(R u57 Z2521 57),Z6626,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R Z4162 u84 84),Z35,Z35⟩,⟨Z954,(R Z5192 u84 84),Z954,Z954⟩,⟨(R u7 Z1992 7),Z5611,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2865 117),(R (R Z6994 u28 28) u99 99),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4430,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1200,(R (R Z5329 u90 90) u93 93),Z1200,Z1200⟩,⟨Z2221,Z5802,Z2221,Z2221⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7588 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4941 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5402 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2393 126),Z6230,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3521⟩,⟨⟨(R u7 Z725 7),Z5048,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R Z5518 u93 93),Z1755,Z1755⟩,⟨(R u116 Z2589 116),Z6751,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4264 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),Z5213,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u40 Z2052 40),Z5642,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u121 Z2951 121),Z7209,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4546,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),(R Z5346 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2254,Z5958,Z2254,Z2254⟩,⟨Z3326,(R (R Z7645 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z575 76),(R Z4967 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1598,(R Z5424 u93 93),Z1598,Z1598⟩,⟨Z2429,Z6406,Z2429,Z2429⟩,Z3579⟩,⟨⟨(R u80 Z794 80),(R (R Z5075 u84 84) u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u40 Z1819 40),(R Z5537 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 Z2644 116),(R Z6811 u99 99),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3829⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4304 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z5688,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R (R Z7355 u28 28) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4662,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1364 u28 28),(R Z5365 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2283 76),Z6034,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3382,(R (R Z7741 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z592 76),Z4989,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1666 1),Z5447,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,Z6502,Z2449,Z2449⟩,Z3658⟩,⟨⟨Z833,(R (R Z5102 u84 84) u93 93),Z833,Z833⟩,⟨Z1893,(R Z5560 u93 93),Z1893,Z1893⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z6856 u99 99),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5113 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),(R Z5567 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2758 117),Z6878,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z190 u84 84),Z4318,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5246,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2136,Z5706,Z2136,Z2136⟩,⟨(R u57 Z3032 57),(R Z7494 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4682,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5371 u90 90),Z1375,Z1375⟩,⟨Z2289,(R Z6062 u28 28),Z2289,Z2289⟩,⟨Z3390,(R (R Z7751 u28 28) u99 99),Z3390,Z3390⟩⟩,⟨⟨Z620,Z4999,Z620,Z620⟩,⟨(R u65 Z1694 65),Z5457,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R Z6534 u28 28),Z2454,Z2454⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5151 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5597,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u117 Z2852 117),(R Z6949 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z289,(R Z4387 u93 93),Z289,Z289⟩,⟨(R u71 Z1167 71),(R Z5316 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,Z5777,Z2188,Z2188⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7530 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4925,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5389 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2345 u125 125),Z6154,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3495⟩,⟨⟨(R u80 Z682 80),Z5030,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1740,Z5498,Z1740,Z1740⟩,⟨(R u121 Z2542 121),Z6690,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4192 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z5197 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),Z5623,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,Z7033,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),Z4446,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1207,(R (R Z5334 u90 90) u93 93),Z1207,Z1207⟩,⟨(R Z2239 u99 99),Z5821,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3257,(R Z7594 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u76 Z522 76),(R Z4946 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1557,(R Z5409 u90 90),Z1557,Z1557⟩,⟨Z2404,Z6350,Z2404,Z2404⟩,Z3546⟩,⟨⟨(R u71 Z742 71),(R (R Z5059 u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,(R Z5523 u93 93),Z1761,Z1761⟩,⟨Z2613,(R Z6772 u99 99),Z2613,Z2613⟩,Z3786⟩⟩,⟨⟨⟨Z88,(R Z4275 u90 90),Z88,Z88⟩,⟨Z1076,(R Z5222 u93 93),Z1076,Z1076⟩,⟨Z2083,Z5665,Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R Z7238 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4562,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z5352 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2267 u12 12),Z5982,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3341,(R Z7693 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z581 76),(R Z4972 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1604,Z5431,Z1604,Z1604⟩,⟨Z2434,Z6426,Z2434,Z2434⟩,Z3620⟩,⟨⟨(R u80 Z799 80),(R (R Z5080 u84 84) u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1827,(R Z5544 u93 93),Z1827,Z1827⟩,⟨(R u116 Z2694 116),Z6835,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3915,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R Z5119 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1914 117),(R Z5576 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6887,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4342,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5276,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5733,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7505 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4904 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5375 u90 90),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),Z6086,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3420,(R Z7769 u99 99),Z3420,Z3420⟩⟩,⟨⟨(R Z646 u93 93),Z5009,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1706 u99 99),Z5464,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u80 Z2487 80),(R Z6554 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4131 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5158 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5603,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2856,Z6967,Z2856,Z2856⟩⟩,⟨⟨Z293,(R Z4399 u93 93),Z293,Z293⟩,⟨(R u71 Z1174 71),(R Z5321 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z5788,Z2196,Z2196⟩,⟨(R u116 Z3106 116),(R Z7549 u99 99),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z477 76),Z4931,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5394 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2380 126),Z6182,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩,⟨⟨(R Z703 u94 94),Z5037,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R Z5510 u93 93),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6721 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4255 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5201 u90 90),Z976,Z976⟩,⟨(R u40 Z2042 40),Z5631,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7129 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4478,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5339 u90 90) u93 93),Z1222,Z1222⟩,⟨Z2243,Z5844,Z2243,Z2243⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7605 u99 99),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4951 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1572,(R Z5416 u90 90),Z1572,Z1572⟩,⟨Z2411,Z6366,Z2411,Z2411⟩,Z3563⟩,⟨⟨(R u71 Z749 71),(R Z5064 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z5530 u93 93),Z1773,Z1773⟩,⟨Z2632,(R Z6799 u99 99),Z2632,Z2632⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5227 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2093 57),Z5672,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7258 u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4598,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5356 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2273,Z5998,Z2273,Z2273⟩,⟨Z3355,(R Z7714 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4977 u93 93),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1637,Z5435,Z1637,Z1637⟩,⟨Z2439,Z6450,Z2439,Z2439⟩,Z3641⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5085 u84 84) u90 90),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u40 Z1836 40),(R Z5552 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 Z2700 116),(R Z6842 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4057 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R Z5126 u84 84),Z877,Z877⟩,⟨(R u40 Z1928 40),(R Z5584 u93 93),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4358,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5292,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z5755,Z2171,Z2171⟩,⟨(R u121 Z3056 121),(R Z7515 u99 99),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4908 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5380 u90 90),Z1389,Z1389⟩,⟨Z2325,Z6118,Z2325,Z2325⟩,⟨Z3427,Z7791,Z3427,Z3427⟩⟩,⟨⟨(R Z651 u93 93),Z5015,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1724,Z5472,Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6586,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R Z5176 u84 84),Z940,Z940⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5608,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u117 Z2862 117),Z6983,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z297,(R Z4415 u93 93),Z297,Z297⟩,⟨Z1193,(R Z5326 u90 90),Z1193,Z1193⟩,⟨Z2207,Z5799,Z2207,Z2207⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z7578 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4938 u90 90) u93 93),Z493,Z493⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5398 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2388 126),Z6210,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3515⟩,⟨⟨(R u7 Z720 7),Z5042,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z5514 u93 93),Z1752,Z1752⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6740,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4260 u90 90) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5206 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u40 Z2046 40),Z5636,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u57 Z2946 57),Z7202,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4502,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5343 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2248,Z5852,Z2248,Z2248⟩,⟨Z3321,Z7634,Z3321,Z3321⟩⟩,⟨⟨Z545,Z4961,Z545,Z545⟩,⟨Z1588,(R Z5420 u93 93),Z1588,Z1588⟩,⟨Z2422,Z6386,Z2422,Z2422⟩,Z3574⟩,⟨⟨(R u80 Z788 80),(R Z5072 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1790,(R Z5534 u93 93),Z1790,Z1790⟩,⟨(R Z2638 u52 52),(R Z6808 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R Z4295 u90 90),Z141,Z141⟩,⟨Z1103,Z5235,Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z5679,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z7287,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4616,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R Z5362 u90 90),Z1358,Z1358⟩,⟨Z2279,Z6018,Z2279,Z2279⟩,⟨Z3373,(R Z7737 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4981,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5440,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2444,Z6478,Z2444,Z2444⟩,Z3647⟩,⟨⟨(R u1 Z814 1),(R Z5089 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1864 116),(R Z5557 u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2709 116),Z6848,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4066 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,(R Z5146 u84 84),Z887,Z887⟩,⟨Z1955,Z5588,Z1955,Z1955⟩,⟨Z2842,Z6895,Z2842,Z2842⟩⟩,⟨⟨Z268,(R Z4372 u93 93),Z268,Z268⟩,⟨(R u71 Z1158 71),Z5302,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,Z5768,Z2183,Z2183⟩,⟨(R u121 Z3060 121),(R (R Z7524 u28 28) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z450,(R Z4919 u84 84),Z450,Z450⟩,⟨Z1393,(R Z5384 u90 90),Z1393,Z1393⟩,⟨Z2336,Z6134,Z2336,Z2336⟩,⟨Z3445,(R Z7820 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u30 Z660 30),Z5023,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1732,Z5491,Z1732,Z1732⟩,⟨(R u57 Z2522 57),(R Z6638 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4166 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5193 u90 90),Z958,Z958⟩,⟨(R u7 Z1995 7),Z5615,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2866 117),(R Z6997 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4432,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1201,(R (R Z5330 u90 90) u93 93),Z1201,Z1201⟩,⟨Z2222,Z5805,Z2222,Z2222⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7589 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4942 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5403 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2394 126),Z6238,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3522⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5050,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1757,(R Z5519 u93 93),Z1757,Z1757⟩,⟨(R u116 Z2590 116),(R Z6754 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4266 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),Z5215,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u40 Z2053 40),Z5646,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z2952 121),Z7216,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4548,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),(R Z5347 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2256,Z5962,Z2256,Z2256⟩,⟨Z3328,(R Z7648 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4968 u93 93),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1600 u93 93),(R Z5425 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2430,(R Z6410 u28 28),Z2430,Z2430⟩,Z3611⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5076 u84 84) u90 90),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1820,(R Z5539 u93 93),Z1820,Z1820⟩,⟨(R u116 Z2646 116),Z6814,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3830⟩⟩,⟨⟨⟨Z164,(R Z4307 u90 90),Z164,Z164⟩,⟨(R Z1123 u94 94),Z5240,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z5690,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),(R Z7358 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4666,Z387,Z387⟩,⟨(R Z1365 u28 28),(R Z5366 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2284 76),Z6038,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3384,(R Z7744 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z596 76),Z4991,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1672 1),Z5452,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2450,(R Z6506 u99 99),Z2450,Z2450⟩,Z3661⟩,⟨⟨(R u65 Z840 65),(R (R Z5104 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1894 u53 53),(R Z5563 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6859,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z5114 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),(R Z5570 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2761 117),Z6880,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z194,Z4322,Z194,Z194⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨Z2145,Z5707,Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z7497,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4698,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5372 u90 90),Z1376,Z1376⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨Z3412,(R Z7755 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z621,Z5000,Z621,Z621⟩,⟨(R u65 Z1695 65),Z5461,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u40 Z2459 40),(R Z6538 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5152 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5598,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u117 Z2853 117),Z6950,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z290,(R Z4391 u93 93),Z290,Z290⟩,⟨(R u71 Z1169 71),(R Z5317 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,Z5778,Z2189,Z2189⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7532 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z466 u12 12),Z4926,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5390 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2346 u125 125),Z6166,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3498⟩,⟨⟨Z683,Z5031,Z683,Z683⟩,⟨Z1741,Z5502,Z1741,Z1741⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6698,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4199 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z5198 u90 90),Z969,Z969⟩,⟨(R u71 Z2023 71),Z5624,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u40 Z2888 40),Z7091,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z319 71),Z4450,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R (R Z5335 u90 90) u93 93),Z1210,Z1210⟩,⟨(R Z2240 u99 99),Z5835,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7596 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4947 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1560,(R Z5410 u90 90),Z1560,Z1560⟩,⟨Z2407,Z6354,Z2407,Z2407⟩,Z3547⟩,⟨⟨(R u71 Z745 71),(R Z5060 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,(R Z5524 u93 93),Z1762,Z1762⟩,⟨Z2625,Z6775,Z2625,Z2625⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4278 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5223 u93 93),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5669,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R (R Z7250 u28 28) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4578,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5353 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2270,Z5986,Z2270,Z2270⟩,⟨Z3351,(R Z7696 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z582 76),(R Z4973 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1605 u93 93),Z5432,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2435,Z6434,Z2435,Z2435⟩,Z3632⟩,⟨⟨(R u80 Z800 80),(R (R Z5081 u84 84) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u40 Z1829 40),(R Z5546 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u116 Z2695 116),(R Z6839 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3931,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R Z5120 u84 84),Z859,Z859⟩,⟨Z1919,(R Z5578 u93 93),Z1919,Z1919⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6888,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4344,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5279,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5744,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z7508,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4905 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5376 u90 90),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z6102,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z7772,Z3422,Z3422⟩⟩,⟨⟨Z647,Z5012,Z647,Z647⟩,⟨Z1712,Z5466,Z1712,Z1712⟩,⟨(R u80 Z2493 80),(R Z6558 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4138 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z5159 u84 84),Z926,Z926⟩,⟨Z1977,Z5605,Z1977,Z1977⟩,⟨Z2858,Z6973,Z2858,Z2858⟩⟩,⟨⟨Z294,(R Z4403 u93 93),Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z5322 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2197,Z5794,Z2197,Z2197⟩,⟨(R u116 Z3117 116),Z7554,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z479 76),Z4935,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5395 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2382 126),(R Z6194 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3506⟩,⟨⟨Z705,Z5039,Z705,Z705⟩,⟨Z1749,(R Z5511 u93 93),Z1749,Z1749⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6724 u99 99),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4256 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R Z5202 u90 90),Z982,Z982⟩,⟨(R u40 Z2043 40),Z5632,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u57 Z2939 57),(R (R Z7130 u28 28) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4486,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,(R Z5340 u90 90),Z1223,Z1223⟩,⟨Z2244,Z5845,Z2244,Z2244⟩,⟨Z3317,(R Z7614 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z531,(R Z4952 u93 93),Z531,Z531⟩,⟨Z1578,(R Z5417 u90 90),Z1578,Z1578⟩,⟨Z2413,Z6370,Z2413,Z2413⟩,Z3564⟩,⟨⟨(R u71 Z751 71),(R Z5066 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R Z5531 u93 93),Z1787,Z1787⟩,⟨(R Z2634 u52 52),Z6802,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5228 u93 93),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z5673,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7261,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4602,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u30 Z1305 30),(R Z5357 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2275 76),(R Z6002 u99 99),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3357,(R Z7717 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z586 76),(R Z4978 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u80 Z1638 80),Z5436,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2440,(R Z6454 u28 28),Z2440,Z2440⟩,Z3642⟩,⟨⟨(R u80 Z804 80),(R (R Z5086 u84 84) u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1842 u52 52),(R Z5553 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2703 116),(R Z6844 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4058 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,(R Z5136 u84 84),Z879,Z879⟩,⟨Z1931,(R Z5585 u93 93),Z1931,Z1931⟩,⟨Z2830,Z6892,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4360,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5293,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2173,Z5756,Z2173,Z2173⟩,⟨(R u121 Z3057 121),Z7518,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z436,(R Z4911 u84 84),Z436,Z436⟩,⟨Z1390,(R Z5381 u90 90),Z1390,Z1390⟩,⟨Z2326,Z6122,Z2326,Z2326⟩,⟨Z3428,(R Z7799 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z652,Z5019,Z652,Z652⟩,⟨Z1726,Z5474,Z1726,Z1726⟩,⟨(R u57 Z2515 57),(R Z6602 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4151 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R Z5181 u84 84),Z941,Z941⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5609,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u117 Z2863 117),Z6988,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z298,(R Z4419 u93 93),Z298,Z298⟩,⟨Z1195,(R (R Z5327 u90 90) u93 93),Z1195,Z1195⟩,⟨Z2210,Z5800,Z2210,Z2210⟩,⟨Z3211,(R Z7581 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z509,(R Z4939 u90 90),Z509,Z509⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5400 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2390 126),Z6218,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3517⟩,⟨⟨(R u7 Z722 7),Z5044,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,(R Z5515 u93 93),Z1753,Z1753⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6741 u99 99),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4262 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5207 u90 90),Z1023,Z1023⟩,⟨(R u40 Z2047 40),Z5637,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7205 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4508,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1230 u84 84),(R Z5344 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2250,Z5868,Z2250,Z2250⟩,⟨Z3323,Z7639,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4963,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1589,(R Z5421 u93 93),Z1589,Z1589⟩,⟨Z2423,Z6390,Z2423,Z2423⟩,Z3575⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5073 u84 84) u90 90),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1791,(R Z5535 u93 93),Z1791,Z1791⟩,⟨(R u116 Z2640 116),Z6809,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3826⟩⟩,⟨⟨⟨Z160,(R Z4296 u90 90),Z160,Z160⟩,⟨Z1105,Z5236,Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z5680,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),(R Z7322 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4650,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1361,(R Z5363 u90 90),Z1361,Z1361⟩,⟨(R u76 Z2281 76),Z6026,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3375,(R Z7738 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4985,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨Z2446,(R Z6494 u28 28),Z2446,Z2446⟩,Z3649⟩,⟨⟨(R u1 Z817 1),(R Z5096 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5558 u93 93),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u116 Z2713 116),(R Z6849 u99 99),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4067 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z5147 u84 84),Z897,Z897⟩,⟨Z1957,Z5591,Z1957,Z1957⟩,⟨(R Z2848 u53 53),Z6897,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z269,(R Z4375 u93 93),Z269,Z269⟩,⟨(R u71 Z1161 71),(R (R Z5313 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z5771,Z2185,Z2185⟩,⟨Z3069,(R Z7525 u28 28),Z3069,Z3069⟩⟩,⟨⟨Z458,(R Z4921 u90 90),Z458,Z458⟩,⟨(R u76 Z1426 76),(R Z5385 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2339,Z6138,Z2339,Z2339⟩,⟨Z3446,(R Z7827 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u30 Z669 30),Z5027,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1734,Z5492,Z1734,Z1734⟩,⟨(R u121 Z2535 121),(R Z6642 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4170 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R (R Z5194 u90 90) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z5616,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2868,(R Z6998 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z308 7),Z4434,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1203,(R (R Z5331 u90 90) u93 93),Z1203,Z1203⟩,⟨(R Z2236 u99 99),Z5810,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7590 u28 28) u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4943 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5405 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2396,(R Z6254 u28 28),Z2396,Z2396⟩,Z3524⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5055,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1758,(R Z5520 u93 93),Z1758,Z1758⟩,⟨Z2596,(R Z6757 u99 99),Z2596,Z2596⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4267 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1053 117),Z5216,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u40 Z2054 40),Z5651,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z2953 121),(R Z7217 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4554,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5349 u90 90),Z1235,Z1235⟩,⟨Z2259,Z5966,Z2259,Z2259⟩,⟨Z3335,(R Z7688 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4969 u93 93),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1601 u93 93),(R Z5426 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2431,Z6414,Z2431,Z2431⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5077 u84 84) u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1822,(R Z5540 u93 93),Z1822,Z1822⟩,⟨(R u116 Z2648 116),(R Z6829 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3833⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4309 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5241,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z5691,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R Z7379 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4668,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,(R Z5367 u90 90),Z1368,Z1368⟩,⟨(R u76 Z2286 76),Z6046,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3385,(R Z7745 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z599,Z4992,Z599,Z599⟩,⟨(R u1 Z1674 1),Z5453,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2451,Z6510,Z2451,Z2451⟩,Z3663⟩,⟨⟨(R u65 Z843 65),(R (R Z5108 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1897 u53 53),(R Z5564 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6860,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5116 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1909 117),(R Z5571 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2764 117),Z6884,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4332,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z5714,Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z7501,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4702,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R Z5373 u90 90),Z1378,Z1378⟩,⟨Z2310,(R Z6074 u99 99),Z2310,Z2310⟩,⟨Z3413,(R Z7763 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z632,Z5005,Z632,Z632⟩,⟨(R u65 Z1703 65),Z5462,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6542 u28 28) u99 99),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4126 u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5155 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5600,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u117 Z2854 117),Z6955,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z291,(R Z4392 u93 93),Z291,Z291⟩,⟨(R u71 Z1171 71),(R Z5318 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2191,Z5782,Z2191,Z2191⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7542,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4927,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u30 Z1455 30),(R Z5391 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2347 u125 125),Z6170,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3501⟩,⟨⟨(R u80 Z689 80),Z5035,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1743,Z5508,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6706,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4200 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R Z5199 u90 90),Z971,Z971⟩,⟨(R u40 Z2035 40),Z5626,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7097 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4464,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,(R (R Z5337 u90 90) u93 93),Z1212,Z1212⟩,⟨(R Z2241 u99 99),Z5837,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7601,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4949 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1566,(R Z5411 u90 90),Z1566,Z1566⟩,⟨Z2408,Z6358,Z2408,Z2408⟩,Z3550⟩,⟨⟨(R u71 Z746 71),(R Z5062 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R Z5525 u93 93),Z1763,Z1763⟩,⟨Z2629,Z6793,Z2629,Z2629⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4279 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5224 u93 93),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z5670,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z7253 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4582,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 Z1276 121),(R Z5354 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,(R Z5990 u28 28),Z2271,Z2271⟩,⟨Z3352,Z7697,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4974 u93 93),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨Z2437,Z6438,Z2437,Z2437⟩,Z3633⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5082 u84 84) u90 90),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u40 Z1831 40),(R Z5548 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 Z2697 116),(R Z6840 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3939,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z5121 u84 84),Z864,Z864⟩,⟨Z1924,(R Z5579 u93 93),Z1924,Z1924⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6889,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4346,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5280,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5751,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z7512 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4906 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,(R Z5377 u90 90),Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),Z6106,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,(R Z7778 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z649 u93 93),Z5013,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1718,Z5470,Z1718,Z1718⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6566 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R Z5163 u84 84),Z932,Z932⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5606,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2859,Z6978,Z2859,Z2859⟩⟩,⟨⟨Z295,(R Z4409 u93 93),Z295,Z295⟩,⟨Z1182,(R Z5324 u90 90),Z1182,Z1182⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨(R Z3120 u128 128),Z7561,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4936,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5396 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2384 126),Z6202,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3509⟩,⟨⟨(R u7 Z716 7),Z5040,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z5512 u93 93),Z1750,Z1750⟩,⟨Z2560,Z6727,Z2560,Z2560⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4258 u90 90) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5203 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u40 Z2044 40),Z5633,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2940 57),(R Z7145 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4490,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R Z5341 u90 90),Z1224,Z1224⟩,⟨Z2245,Z5846,Z2245,Z2245⟩,⟨Z3318,(R Z7615 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z535,Z4954,Z535,Z535⟩,⟨Z1585,(R Z5418 u93 93),Z1585,Z1585⟩,⟨Z2415,(R Z6374 u99 99),Z2415,Z2415⟩,Z3568⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5070 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1788,(R Z5532 u93 93),Z1788,Z1788⟩,⟨(R Z2635 u52 52),Z6803,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4292 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1090 30),(R Z5229 u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2112 121),Z5675,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7262,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4610,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5360 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2277 76),Z6006,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3359,(R Z7733 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z587 76),Z4979,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u80 Z1640 80),Z5437,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2441,Z6462,Z2441,Z2441⟩,Z3644⟩,⟨⟨(R u80 Z808 80),(R (R Z5087 u84 84) u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u116 Z1858 116),(R Z5554 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2704 116),(R Z6845 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4059 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R Z5139 u84 84),Z882,Z882⟩,⟨(R u40 Z1937 40),(R Z5586 u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2831,Z6893,Z2831,Z2831⟩⟩,⟨⟨Z247,(R Z4370 u93 93),Z247,Z247⟩,⟨(R u7 Z1148 7),Z5300,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z5758,Z2177,Z2177⟩,⟨(R u121 Z3058 121),(R Z7522 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,(R Z4912 u84 84),Z440,Z440⟩,⟨Z1391,(R Z5382 u90 90),Z1391,Z1391⟩,⟨Z2330,Z6126,Z2330,Z2330⟩,⟨Z3430,(R Z7800 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z657,Z5021,Z657,Z657⟩,⟨Z1729,Z5480,Z1729,Z1729⟩,⟨(R u57 Z2516 57),Z6614,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4154 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z5182 u84 84),Z943,Z943⟩,⟨(R u7 Z1990 7),Z5610,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2864 117),(R Z6992 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4422,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1197,(R (R Z5328 u90 90) u93 93),Z1197,Z1197⟩,⟨Z2212,Z5801,Z2212,Z2212⟩,⟨Z3231,Z7584,Z3231,Z3231⟩⟩,⟨⟨(R Z514 u12 12),(R Z4940 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5401 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2391 126),Z6222,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩,⟨⟨(R u7 Z723 7),Z5046,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,(R Z5516 u93 93),Z1754,Z1754⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6744,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4263 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5208 u93 93),Z1044,Z1044⟩,⟨(R u40 Z2048 40),Z5640,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u121 Z2949 121),(R Z7208 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4526,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1231 u84 84),(R Z5345 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2253,Z5954,Z2253,Z2253⟩,⟨Z3324,(R Z7643 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z574 76),(R Z4966 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1597,(R Z5422 u93 93),Z1597,Z1597⟩,⟨Z2428,Z6398,Z2428,Z2428⟩,Z3577⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1818,(R Z5536 u93 93),Z1818,Z1818⟩,⟨(R u116 Z2643 116),Z6810,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3828⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4302 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1108,Z5237,Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z5686,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),(R Z7353 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4654,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R Z5364 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2282,Z6030,Z2282,Z2282⟩,⟨Z3380,(R Z7740 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4988,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u1 Z1663 1),Z5444,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2448,Z6498,Z2448,Z2448⟩,Z3651⟩,⟨⟨(R u1 Z823 1),(R Z5101 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5559 u93 93),Z1871,Z1871⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6852,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4068 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z5148 u84 84),Z909,Z909⟩,⟨Z1959,Z5595,Z1959,Z1959⟩,⟨(R Z2849 u53 53),Z6898,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z270,(R Z4379 u93 93),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5314 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,Z5772,Z2186,Z2186⟩,⟨Z3071,(R Z7527 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z459,Z4922,Z459,Z459⟩,⟨Z1427,(R Z5387 u90 90),Z1427,Z1427⟩,⟨(R Z2342 u125 125),(R Z6142 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3477⟩,⟨⟨(R u80 Z679 80),Z5028,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1735,Z5493,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6650 u99 99),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4178 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5195 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z5617,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,(R Z7018 u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z314 7),Z4442,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,(R (R Z5332 u90 90) u93 93),Z1205,Z1205⟩,⟨(R Z2237 u99 99),Z5814,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3254,(R Z7591 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z519,(R Z4944 u90 90),Z519,Z519⟩,⟨Z1553,(R Z5406 u90 90),Z1553,Z1553⟩,⟨Z2401,(R Z6266 u99 99),Z2401,Z2401⟩,Z3525⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5057 u84 84) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1759,(R Z5521 u93 93),Z1759,Z1759⟩,⟨(R u116 Z2602 116),Z6760,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4271 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1056 117),Z5219,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u40 Z2055 40),Z5652,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u121 Z2955 121),(R Z7220 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4555,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R Z5350 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u12 12),Z5974,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3337,(R Z7689 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4970 u93 93),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1602 u93 93),(R Z5428 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2432,Z6418,Z2432,Z2432⟩,Z3616⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5078 u84 84) u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u40 Z1823 40),(R Z5541 u93 93),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2665 u99 99),Z6831,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3835⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4311 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5242,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z5692,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),Z7490,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4670,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R Z5368 u90 90),Z1369,Z1369⟩,⟨(R u76 Z2287 76),Z6050,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3386,(R (R Z7748 u28 28) u99 99),Z3386,Z3386⟩⟩,⟨⟨Z609,Z4994,Z609,Z609⟩,⟨(R u1 Z1675 1),Z5454,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2452,Z6518,Z2452,Z2452⟩,Z3665⟩,⟨⟨(R u65 Z845 65),(R (R Z5109 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),(R Z5565 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6865 u99 99),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29734 ok29734)
