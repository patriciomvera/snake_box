import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s10864 : Store4 := (node (node (node (node (node (lf 155653) (lf 1108016365720846534) (lf 1035927976698970166) (lf 155653)) (node (lf 117110136283283) (lf 3514795) (lf 2056200) (lf 117110136283283)) (node (lf 11476942986) (lf 116558434197588) (lf 138002265882662) (lf 11476942986)) (node (lf 98531217821735768159698950) (lf 819740897981153308) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 1409359877) (lf 24696987758) (lf 126450682822714) (lf 1409359877)) (node (lf 118757524684948) (lf 3162391) (lf 1130514566540247052) (lf 118757524684948)) (node (lf 3557072917) (lf 1144034161180262490) (lf 1130525565012131902) (lf 3557072917)) (node (lf 6375989319) (lf 85769423683612) (lf 6375989319) (lf 6375989319))) (node (node (lf 221195) (lf 2007269) (lf 139646433034304) (lf 221195)) (node (lf 86321998758028) (lf 3277119) (lf 1130514567211335702) (lf 86321998758028)) (node (lf 483357) (lf 1035927980054724662) (lf 999880487445102600) (lf 483357)) (node (lf 103367511405016791359471638) (lf 98960878862388) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 1302663) (lf 206716307161176) (lf 125351842578518) (lf 1302663)) (node (lf 14966841503) (lf 3457393) (lf 16844636192) (lf 14966841503)) (node (lf 5570617411) (lf 1035944472729141332) (lf 118757322850326) (lf 5570617411)) (node (lf 139652943790238) (lf 8412670159695316156468) (lf 139652943790238) (lf 139652943790238)))) (node (node (node (lf 548883) (lf 61030076604459) (lf 100063074910262) (lf 548883)) (node (lf 117110136348821) (lf 3227913) (lf 138001997414408) (lf 117110136348821)) (node (lf 4228243499) (lf 1144014369366392843) (lf 1130511270018580522) (lf 4228243499)) (node (lf 48933166964805) (lf 819740901202378780) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 4630814725) (lf 811091) (lf 5771952186) (lf 4630814725)) (node (lf 85232590831888008332066826) (lf 3162395) (lf 137998641709076) (lf 85232590831888008332066826)) (node (lf 1499191) (lf 85772107989020) (lf 1103503967650562116) (lf 1499191)) (node (lf 14698586323) (lf 819754092523339828) (lf 14698586323) (lf 14698586323))) (node (node (lf 1269899) (lf 8121147495) (lf 116555346772032) (lf 1269899)) (node (lf 2214846487) (lf 3490133) (lf 137999044345882) (lf 2214846487)) (node (lf 35738356244535) (lf 10201137216) (lf 7305577262904345001996) (lf 35738356244535)) (node (lf 66526426882121) (lf 1035926877187342388) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 2214731785) (lf 2056411) (lf 9371981937213971415130) (lf 2214731785)) (node (lf 1335331) (lf 3252619) (lf 138001997414432) (lf 1335331)) (node (lf 13624729795) (lf 1035953268822163556) (lf 13153894438) (lf 13624729795)) (node (lf 7181475939) (lf 1035926877187522612) (lf 7181475939) (lf 7181475939)))) (node (node (node (lf 1204359) (lf 69826572574827) (lf 100063075024950) (lf 1204359)) (node (lf 7822230220957885309060) (lf 3260685) (lf 138003608223752) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 9060286528) (lf 1130534359763107882) (lf 7449600047)) (node (lf 1477229061188665412) (lf 85767678803996) (lf 1477229061188665412) (lf 1477229061188665412))) (node (node (lf 188423) (lf 2023635) (lf 136347495497786) (lf 188423)) (node (lf 1286173) (lf 3277089) (lf 137998775877654) (lf 1286173)) (node (lf 135252682399922) (lf 1035913686403563548) (lf 1130525565549002822) (lf 135252682399922)) (node (lf 1531272257522401300) (lf 8412535051706494795828) (lf 1531272257522401300) (lf 1531272257522401300))) (node (node (lf 9887580933094851559428) (lf 8523800663) (lf 126450683002944) (lf 9887580933094851559428)) (node (lf 4228112407) (lf 3514795) (lf 1130507970409906202) (lf 4228112407)) (node (lf 69823216705591) (lf 126454038577216) (lf 7305604288900155785236) (lf 69823216705591)) (node (lf 136903762026649) (lf 1144013269854847028) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 10134659219) (lf 1720444884563640382) (lf 137998641561608) (lf 10134659219)) (node (lf 1315106070263537668) (lf 3506553) (lf 16844636196) (lf 1315106070263537668)) (node (lf 125908377182403) (lf 810733698726395932) (lf 118760007204926) (lf 125908377182403)) (node (lf 1876069) (lf 1144013269855240244) (lf 1876069) (lf 1876069)))) (node (node (node (lf 1597587) (lf 69826438324327) (lf 4832362554) (lf 1597587)) (node (lf 84023517546408279781031942) (lf 3244303) (lf 137998104789004) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 136348502523990) (lf 1130511271360757822) (lf 3691405331)) (node (lf 1613965) (lf 954848888547180572) (lf 1613965) (lf 1613965))) (node (node (lf 1630343) (lf 1859795) (lf 1144034160575987770) (lf 1630343)) (node (lf 86322065875085) (lf 3227943) (lf 1130507970141470742) (lf 86322065875085)) (node (lf 3959775259) (lf 98966247571508) (lf 1130534363252768862) (lf 3959775259)) (node (lf 1098995421161226388) (lf 98961818337332) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 1286285) (lf 16712130743) (lf 125351842578496) (lf 1286285)) (node (lf 12819095707) (lf 3457383) (lf 1130514567479771162) (lf 12819095707)) (node (lf 139650796011678) (lf 10201251912) (lf 7969885233938512265236) (lf 139650796011678)) (node (lf 122610245066907) (lf 98963563282484) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 14161240211) (lf 3252619) (lf 16844619784) (lf 14161240211)) (node (lf 10847144912193109417990) (lf 3359103) (lf 2056230) (lf 10847144912193109417990)) (node (lf 1026937276495052932) (lf 810733700605444124) (lf 122059079008326) (lf 1026937276495052932)) (node (lf 1892455) (lf 100060390490166) (lf 1892455) (lf 1892455))))) (node (node (node (node (lf 286725) (lf 1892581) (lf 100062672191542) (lf 286725)) (node (lf 99516339658901) (lf 3383707) (lf 138001460477960) (lf 99516339658901)) (node (lf 1400973) (lf 10201653334) (lf 138003608223782) (lf 1400973)) (node (lf 13356253318) (lf 819740898383806492) (lf 13356253318) (lf 13356253318))) (node (node (lf 2483101701) (lf 24696987758) (lf 7114063930) (lf 2483101701)) (node (lf 14496768150) (lf 3227927) (lf 1130534357749841932) (lf 14496768150)) (node (lf 16376045746) (lf 1144034161448697946) (lf 1130534361105285182) (lf 16376045746)) (node (lf 7449731143) (lf 1144000075715313692) (lf 7449731143) (lf 7449731143))) (node (node (lf 352267) (lf 2007253) (lf 116554004594752) (lf 352267)) (node (lf 10537304204) (lf 3227975) (lf 1130525562327777302) (lf 10537304204)) (node (lf 532533) (lf 1144014371111813174) (lf 10066509832) (lf 532533)) (node (lf 1777753) (lf 954862082686713908) (lf 1777753) (lf 1777753))) (node (node (lf 10604331142) (lf 25233924184) (lf 139646433362006) (lf 10604331142)) (node (lf 999903581552459926) (lf 3482023) (lf 138000118136864) (lf 999903581552459926)) (node (lf 6644359235) (lf 116558434009172) (lf 13153894432) (lf 6644359235)) (node (lf 1827033) (lf 8486457135990288580660) (lf 1827033) (lf 1827033)))) (node (node (node (lf 77978150488493595035746308) (lf 1630363545429098570) (lf 1144014369366540342) (lf 77978150488493595035746308)) (node (lf 117110136283269) (lf 3293449) (lf 138002265882632) (lf 117110136283269)) (node (lf 7449468971) (lf 9060286522) (lf 1130512369530224682) (lf 7449468971)) (node (lf 40136939708425) (lf 85766202408988) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 13221666949) (lf 1666396739890462770) (lf 125351037042746) (lf 13221666949)) (node (lf 8043492070650799079562) (lf 3178785) (lf 1130507970007253012) (lf 8043492070650799079562)) (node (lf 30239992635415) (lf 85772108038172) (lf 1130525565414785092) (lf 30239992635415)) (node (lf 14295916739) (lf 819754093060210740) (lf 14295916739) (lf 14295916739))) (node (node (lf 1400971) (lf 8121147479) (lf 116555749425216) (lf 1400971)) (node (lf 4228128799) (lf 3359063) (lf 137999044362266) (lf 4228128799)) (node (lf 69823350956091) (lf 116558433779776) (lf 9395503116) (lf 69823350956091)) (node (lf 66526426865737) (lf 98963160563764) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1204243) (lf 2048244) (lf 1144034160576118874) (lf 1204243)) (node (lf 2617548835) (lf 3375481) (lf 138002265882656) (lf 2617548835)) (node (lf 1613893) (lf 125354527031396) (lf 14496235558) (lf 1613893)) (node (lf 7181492323) (lf 98963563397172) (lf 7181492323) (lf 7181492323)))) (node (node (node (lf 1335431) (lf 62129856929871) (lf 1144014369366655030) (lf 1335431)) (node (lf 1237015) (lf 3293453) (lf 138004682096648) (lf 1237015)) (node (lf 1466419) (lf 125353654517824) (lf 16845881406) (lf 1466419)) (node (lf 1663051) (lf 1026906483658801180) (lf 1663051) (lf 1663051))) (node (node (lf 319495) (lf 2056419) (lf 139646433034298) (lf 319495)) (node (lf 18143888236565) (lf 3178789) (lf 137998775926806) (lf 18143888236565)) (node (lf 1107989974220161174) (lf 85772108382236) (lf 1130534361642156102) (lf 1107989974220161174)) (node (lf 119311307415701) (lf 98960341942324) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 1206973497100812292) (lf 8523800631) (lf 7114244160) (lf 1206973497100812292)) (node (lf 6375596055) (lf 3391845) (lf 1130511268944838682) (lf 6375596055)) (node (lf 96114251527134608856825886) (lf 10201415744) (lf 891794094777696276) (lf 96114251527134608856825886)) (node (lf 16711884953) (lf 954862082686779444) (lf 16711884953) (lf 16711884953))) (node (node (lf 10403094675) (lf 1720444884563509310) (lf 137998775795720) (lf 10403094675)) (node (lf 10846928735012479320070) (lf 3187075) (lf 138004682096676) (lf 10846928735012479320070)) (node (lf 15369674949) (lf 810733699129049116) (lf 118760409858116) (lf 15369674949)) (node (lf 195719848542276) (lf 100059853570102) (lf 195719848542276) (lf 195719848542276)))) (node (node (node (lf 1597603) (lf 61030076833839) (lf 116553870213178) (lf 1597603)) (node (lf 819742003801809030) (lf 3260687) (lf 137998104838156) (lf 819742003801809030)) (node (lf 12282405043) (lf 1035947770123173978) (lf 1130512370872401982) (lf 12282405043)) (node (lf 13557596300) (lf 85767678853148) (lf 13557596300) (lf 13557596300))) (node (node (lf 1188959098322862084) (lf 1859763) (lf 139646433312826) (lf 1188959098322862084)) (node (lf 86321998758028) (lf 3260711) (lf 1130511268676403222) (lf 86321998758028)) (node (lf 34638576050203) (lf 98966247751732) (lf 675621309442588680) (lf 34638576050203)) (node (lf 1098997070629994644) (lf 1026919677798334516) (lf 1098997070629994644) (lf 1098997070629994644))) (node (node (lf 385035) (lf 2039929) (lf 126451354222656) (lf 385035)) (node (lf 14966579355) (lf 3391851) (lf 1130525562596212762) (lf 14966579355)) (node (lf 4362592289) (lf 136349643374664) (lf 8191246162823429537812) (lf 4362592289)) (node (lf 1126021967331868874) (lf 1116991671688036404) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 1220629) (lf 3260675) (lf 16844636168) (lf 1220629)) (node (lf 1400875) (lf 3383707) (lf 138001460477990) (lf 1400875)) (node (lf 1630279) (lf 8412526031313100505116) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 954863182198341686) (lf 61029808136231) (lf 61029808136231))))) (node (node (node (node (lf 286731) (lf 2040039) (lf 100063074844726) (lf 286731)) (node (lf 117108525703317) (lf 3178761) (lf 134703328296968) (lf 117108525703317)) (node (lf 1392780) (lf 136349643497592) (lf 138004682096678) (lf 1392780)) (node (lf 126457193447558) (lf 7822239228152575868956) (lf 126457193447558) (lf 126457193447558))) (node (node (lf 4630585349) (lf 3014769) (lf 136347495432250) (lf 4630585349)) (node (lf 14496768148) (lf 3277079) (lf 1130485979774369812) (lf 14496768148)) (node (lf 134152566751380) (lf 1144040758250029158) (lf 1103490773510832196) (lf 134152566751380)) (node (lf 7449862223) (lf 9371927859933582409756) (lf 7449862223) (lf 7449862223))) (node (node (lf 614411) (lf 2007221) (lf 1026937269984591936) (lf 614411)) (node (lf 1302559) (lf 3457353) (lf 1130534358420930582) (lf 1302559)) (node (lf 532509) (lf 10201071674) (lf 12751192072) (lf 532509)) (node (lf 48934106603593) (lf 98961818386484) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1140957193) (lf 136905708437720) (lf 1035947768177016922) (lf 1140957193)) (node (lf 10625612834976808796176) (lf 3359091) (lf 138001460477984) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 1117009266021957716) (lf 13288128544) (lf 13356277955)) (node (lf 1818840) (lf 954862084565925940) (lf 1818840) (lf 1818840)))) (node (node (node (lf 1106053) (lf 1630361895557480490) (lf 954863184077553718) (lf 1106053)) (node (lf 7822122132367603810436) (lf 3178765) (lf 134704670638088) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 119855827861562) (lf 1130514568553513002) (lf 4228243495)) (node (lf 48933166964745) (lf 85766739279900) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 1105927) (lf 2007251) (lf 7114129466) (lf 1105927)) (node (lf 981870491076804746) (lf 3211553) (lf 1103489670777962516) (lf 981870491076804746)) (node (lf 34638307581975) (lf 85772108103708) (lf 1130514570432561222) (lf 34638307581975)) (node (lf 1531272257522516036) (lf 7822239241346715402292) (lf 1531272257522516036) (lf 1531272257522516036))) (node (node (lf 1663115) (lf 8121147447) (lf 1144030862041055296) (lf 1663115)) (node (lf 4228112411) (lf 3277151) (lf 1130496975293464602) (lf 4228112411)) (node (lf 35738356211759) (lf 10201251904) (lf 108861046964236) (lf 35738356211759)) (node (lf 16711885013) (lf 98963563216948) (lf 16711885013) (lf 16711885013))) (node (node (lf 1543675923) (lf 69826438225983) (lf 1144034160576168026) (lf 1543675923)) (node (lf 2886000675) (lf 3408249) (lf 138003608223776) (lf 2886000675)) (node (lf 55531042021443) (lf 126454038610022) (lf 107764890763326) (lf 55531042021443)) (node (lf 15369789635) (lf 1035926877858742324) (lf 15369789635) (lf 15369789635)))) (node (node (node (lf 1597575) (lf 62129856929839) (lf 1144014369366818870) (lf 1597575)) (node (lf 10256632915856606773254) (lf 3162383) (lf 1130485979237498892) (lf 10256632915856606773254)) (node (lf 3691421747) (lf 119855827861590) (lf 16443293766) (lf 3691421747)) (node (lf 119860392116362) (lf 85769020981276) (lf 119860392116362) (lf 119860392116362))) (node (node (lf 581639) (lf 2056403) (lf 126450683002938) (lf 581639)) (node (lf 18143888236557) (lf 3309861) (lf 1130496975025029142) (lf 18143888236557)) (node (lf 135252212596886) (lf 85772108431388) (lf 1130525565817438282) (lf 135252212596886)) (node (lf 1098997070630109380) (lf 98960878813236) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 1206980094170578948) (lf 7986798679) (lf 7516897344) (lf 1206980094170578948)) (node (lf 6375858207) (lf 3506533) (lf 1103490770692259866) (lf 6375858207)) (node (lf 17047216310) (lf 10201464896) (lf 118757188632596) (lf 17047216310)) (node (lf 136354006204568) (lf 98961818452020) (lf 136354006204568) (lf 136354006204568))) (node (node (lf 12013707411) (lf 3162371) (lf 137999044263944) (lf 12013707411)) (node (lf 10847144907794593103878) (lf 3219847) (lf 138000118136870) (lf 10847144907794593103878)) (node (lf 14295801989) (lf 810733699665920028) (lf 122058944790596) (lf 14295801989)) (node (lf 195719848542244) (lf 100060390441014) (lf 195719848542244) (lf 195719848542244)))) (node (node (node (lf 7158066364012550996100) (lf 2081007) (lf 5771886650) (lf 7158066364012550996100)) (node (lf 819742003734659206) (lf 3293455) (lf 1130507969470382092) (lf 819742003734659206)) (node (lf 12148170915) (lf 1035947770391609434) (lf 1130514569895690302) (lf 12148170915)) (node (lf 6375989323) (lf 1026906483658850332) (lf 6375989323) (lf 6375989323))) (node (node (lf 9740205138888510980100) (lf 1728691) (lf 116553870278720) (lf 9740205138888510980100)) (node (lf 10537353364) (lf 3309863) (lf 1103490770423824406) (lf 10537353364)) (node (lf 532539) (lf 1035926880543096884) (lf 891794094777597960) (lf 532539)) (node (lf 48934106488855) (lf 98963160514612) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 81605370723245044590002182) (lf 206716307161176) (lf 139646433312832) (lf 81605370723245044590002182)) (node (lf 12819095703) (lf 3285391) (lf 1130534358689366042) (lf 12819095703)) (node (lf 1597507) (lf 116558433796180) (lf 107762206408726) (lf 1597507)) (node (lf 1826911) (lf 1144013269854912564) (lf 1826911) (lf 1826911))) (node (node (lf 46732801187861) (lf 3318163) (lf 138000118136840) (lf 46732801187861)) (node (lf 10994520702000933650442) (lf 9060401163) (lf 138001863180326) (lf 10994520702000933650442)) (node (lf 56630687899719) (lf 810733702350274588) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 100061330014262) (lf 13208400242012121219142) (lf 13208400242012121219142))))) (node (node (node (node (lf 286739) (lf 16644882660) (lf 1035927976699035702) (lf 286739)) (node (lf 117110136316053) (lf 3211529) (lf 134703462531080) (lf 117110136316053)) (node (lf 3154468903) (lf 810733698323546119) (lf 1130507971483648042) (lf 3154468903)) (node (lf 15436669062) (lf 819740899860201500) (lf 15436669062) (lf 15436669062))) (node (node (lf 2483134469) (lf 974931) (lf 116553870278714) (lf 2483134469)) (node (lf 1269787) (lf 3293463) (lf 137998641659924) (lf 1269787)) (node (lf 16376045716) (lf 1144040757645852683) (lf 1103500669115629636) (lf 16376045716)) (node (lf 5839167571) (lf 819754092120686644) (lf 5839167571) (lf 5839167571))) (node (node (lf 1155211) (lf 8523817079) (lf 1035944469373550656) (lf 1155211)) (node (lf 2214846491) (lf 3391829) (lf 137999044313114) (lf 2214846491)) (node (lf 434205) (lf 10201415738) (lf 14496235528) (lf 434205)) (node (lf 66526426882133) (lf 1026919677798383668) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 2214731789) (lf 2089211) (lf 1035947768579670106) (lf 2214731789)) (node (lf 1297054836638056464) (lf 3391859) (lf 138001863180320) (lf 1297054836638056464)) (node (lf 13624713411) (lf 136349643374678) (lf 14496235556) (lf 13624713411)) (node (lf 6913040483) (lf 1026919677798563892) (lf 6913040483) (lf 6913040483)))) (node (node (node (lf 1204357) (lf 62129856929895) (lf 1035927976699150390) (lf 1204357)) (node (lf 7822230220957885309074) (lf 3195149) (lf 134705073340424) (lf 7822230220957885309074)) (node (lf 7449468967) (lf 119856096297018) (lf 1130525563669954602) (lf 7449468967)) (node (lf 48933166948361) (lf 954848888547131420) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 73735) (lf 2056439) (lf 7516782650) (lf 73735)) (node (lf 981871590588432522) (lf 3244321) (lf 1130488178931875862) (lf 981871590588432522)) (node (lf 65424633159703) (lf 85772108218396) (lf 1103500669249847366) (lf 65424633159703)) (node (lf 1531272257522515988) (lf 819754093999734836) (lf 1531272257522515988) (lf 1531272257522515988))) (node (node (lf 9887580933094851559428) (lf 8523800679) (lf 125351037157440) (lf 9887580933094851559428)) (node (lf 6375596059) (lf 3318163) (lf 16845586458) (lf 6375596059)) (node (lf 69823350956087) (lf 125354526933056) (lf 118756651761676) (lf 69823350956087)) (node (lf 14564368537) (lf 1116991671687970868) (lf 14564368537) (lf 14564368537))) (node (node (lf 1812127763) (lf 1720444884563640414) (lf 137998104625160) (lf 1812127763)) (node (lf 1315106069256880132) (lf 3473785) (lf 138004682096672) (lf 1315106069256880132)) (node (lf 55531042054213) (lf 6715425576528734748700) (lf 108864402407486) (lf 55531042054213)) (node (lf 15369789603) (lf 9371981916323250487348) (lf 15369789603) (lf 15369789603)))) (node (node (node (lf 1335443) (lf 69826572574823) (lf 1144014369366868022) (lf 1335443)) (node (lf 10256777031044682629126) (lf 3211535) (lf 1130488178260787212) (lf 10256777031044682629126)) (node (lf 3691405347) (lf 9060614230) (lf 16846143582) (lf 3691405347)) (node (lf 1663117) (lf 85766739329052) (lf 1663117) (lf 1663117))) (node (node (lf 1237127) (lf 2056371) (lf 119853881704506) (lf 1237127)) (node (lf 18143888187405) (lf 3162407) (lf 16845553686) (lf 18143888187405)) (node (lf 1107989974220161174) (lf 98966247522356) (lf 1130534361910591562) (lf 1107989974220161174)) (node (lf 1098997070630109332) (lf 954862082686664756) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 1155205) (lf 17114800375) (lf 1035953265466703936) (lf 1155205)) (node (lf 10671579287) (lf 3359079) (lf 1130512368456482842) (lf 10671579287)) (node (lf 17047216286) (lf 116558433779784) (lf 7305793440084505690132) (lf 17047216286)) (node (lf 52232909840411) (lf 1035926877187407924) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 10403111059) (lf 3187075) (lf 16844587016) (lf 10403111059)) (node (lf 10847144912192639614982) (lf 3416479) (lf 2007078) (lf 10847144912192639614982)) (node (lf 125908377182341) (lf 7822230220953321111580) (lf 118760544075846) (lf 125908377182341)) (node (lf 134155788370116) (lf 100062672142390) (lf 134155788370116) (lf 134155788370116)))) (node (node (node (lf 872488965) (lf 17047609574) (lf 125351036977210) (lf 872488965)) (node (lf 10268885140) (lf 3277077) (lf 1130512367516958732) (lf 10268885140)) (node (lf 12148170899) (lf 119856096428122) (lf 1130522266477199422) (lf 12148170899)) (node (lf 7449731147) (lf 85769021030428) (lf 7449731147) (lf 7449731147))) (node (node (lf 106507) (lf 2040053) (lf 5771952192) (lf 106507)) (node (lf 10537353356) (lf 3195179) (lf 1130512368188047382) (lf 10537353356)) (node (lf 483381) (lf 98966247964724) (lf 972858889278226440) (lf 483381)) (node (lf 52232641372183) (lf 1116991671687921716) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1302667) (lf 25233924214) (lf 125351439925334) (lf 1302667)) (node (lf 14966579351) (lf 3375473) (lf 16844619808) (lf 14966579351)) (node (lf 5033730115) (lf 1026937273474383956) (lf 108861718052886) (lf 5033730115)) (node (lf 12913288357382577569822) (lf 954862082821095476) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 10182836931262867980292) (lf 3482023) (lf 2007048) (lf 10182836931262867980292)) (node (lf 90068884532267569981440010) (lf 85772108619804) (lf 138001997414438) (lf 90068884532267569981440010)) (node (lf 98531217785703672605851654) (lf 9371756723147742019612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 1026920777310011446) (lf 13208400238163494748198) (lf 13208400238163494748198))))))
set_option maxRecDepth 524288 in
private def p10864 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x139201ec2f705ce08aa00fc01f0002099c0aa8129007a043c17c406b803e000400284c7025a043401ec0c5005e10ec15282dd057601aa00fc00109c1001e01780068003099c000812902aa13e4096809501260014268806f008201a402f802f04d2007c01e828505e609d4005815d032a026428e401f803e009424e81990a31026600284d1008201a4062802f007a0a1414482f305d209d4157800b01ce057c04c8518812b017c07480ed0265024e049800501c6025428c818f03c6147a04ac00509a201bc04980e300d203140178095012e0a8417982ab01ce026605a81990939025603081e30a3e06f428d8165030500060348005018a00bc00084cb08760a84179828509e2001e011803a8007007c0274001800a000c2648069000a0314017826701d6001c000810f059e137415e8094800700bc062843b054a0b7415d82a105e60a140348267000e00ec0878003004613cc04ac0f703f2087a027c0b5009d001602f826901b6001404a8099099e140c27080b901c213d40808017003602b40ca80b10a020114158810305ba126c148804e8133001406d80990a05036610485348133001406c80c500be00bc13484cf09f6138404c80b901c213d40808017003602b40ca80b10a02011407282f5051e013c081849a81cb0a5c156805d029a0392070c0050172026406c84fb099e031401780430212038205cc01f0042126c05c84a8813309a404c4095800a117202dc18b02fd001606d80d90b220314017805b000a12c425c84c300d204340ce84ab00ba0a6417482b900be164c079859f096901ae02f859301e6167c2714007805e000416782bd01e6001c0018598800b016c06d80c500be00bc035810d012a001400082cf057a164c079859f0a1d0006017828b054e000204ac06b021a016c062802f00d2019424c80b90206129c271806d0b26166c04a400580d6043402d80c5005e099c10982dd05360aec07980f9000a07e402e821f06130694170421380d6043402d859101b208dc1178137014e04c4062802f04ce0ac424a8309043a105c277820f0426128c07c449584ce09b417cc21d09dd01ae02d80d9018a017c017826905f21394034803b050a0a2417982e905420abc03542b185620a94062805f005e09a4035c09500d602b405880e680b7016c24a44a5843a131224ac591094a125400f80db0986067406c84b9021a12c403480c5005e12ac07044a58b22036c261819d01b212e408684b100d2031401784ab00ba0a541798285017216a425244ab808600fc25a8287820612520cec269033a06842608169097d016e06c805f005e09a409682f909ca01a401d8285050e0bcc17a829505420a3c255805b020e141c0818101093a005c02780b1015912ae06c84e500d2036c29080c5005e09a42d284ab00da025c0df851b02d21474022819d00b9169606c84e500d2036c29080c500be00bc13480b900e61274056803f016201740ce81a100a21472289c5a500b9133e03484e088bb1644259443b80de025207ec13b01f910560a183bd827a0ef2163c13f0286108a140c2810591055e17b82c6826b065428e41338202141a098c131046e08bc1338155026a055a098c43b046e08bc09984d10262099c20a814902a2117220ac267082a052c20141338b2208dc11781330876099c267840308ba054428944cf846e08bc099843b04ce144c0a58149082910ee11b822f0876108c2d784cf0b2204cc2d645af84ce055c06c84ce8b5b0fdc0a78512826b037409a459181ae164205cc04904d202e217cc04904d2007c010849d095602e603980b9015909ce17d82f904e5160e266820909b111d62c18474813306840ce80988b5701cc2ce450b84ce087227fc2690a1a05a428540518b56007c02842a385d20a2204cc50102d213fa018c03100ba0a8c04c45ab84d205a40cb849e8b53008401d452d8a0207ec29645a784d2132c26c81fb02d2135a09cc139086d128e25182b8818f031c05a805d00a2169614a82f30519168e14c805c8b430ba4161459f81d204022cbc0ed01e9165600b81008b2301242c8458f84d2099c0f0451182d214c2000c03b00020252151c2a309470ba414c42b78082010c266427985e60a82070c03b00ba163c14240a98b2e141413382b702ae02a40818511020e010c019826701c214e4170805d053209e415c85930252055215bc4ef00d2124a154c2f3056d02a6054805f04ed02a6054810484ef099c0ab40a9894613bc0338595007e09a4133810109e6005c00d80270b3a137405a804f051a09dc154815701c203740ca8539098a14dc03781d70151167606c858c8b370a9416e82ba8b33025401d82a105e60a1216dc04d03290a7617b82da84fb0af402e827d0539164613485908b2f13bc2cac0c504d2031c06484dd098a01242c8459381da03ca2c8c077015d163e179829485c309a40d0819d0a6605a429b427f84fe0b82141c247050609c22c6c2690b1701240574589848e097a178c2c904c20a0614082f085070a0c17c4273848e09ca141c28305d60982165c2fb059509be137822105f20bec16f4587834e06b20b4c04d02d206522c2c26704d5095e11f825704c910ee133843a8b07122c0eb84908b0300e40b281848aff097c0fa857d85da0b4e17b82d28af70bec17c4215849a0982109c213042a01720c8c17d0321) (ReplayFast.packedGroup 6 0xb8c162409d85f60272054c2fb05ad029e16782b4813b0b94115400b84f6002a04dc04b0201026612181b6812f09a40ed4095806e0272049c24103ed01be12181ba80d7090c0da4067848606e2031c2450249017e122812680bb09140914053847e0992028c0490155013e01c8186809b0004248404180021222012c00108f5007e0008472803300042384013806e026a003c001090100160008483000a029c098800108f6122c23b8033021a0114065850b0926067c104847d020611e42378067004e0092002c007018a001426884d909960114019810d0a16014426e8103033e132424b8027004a019c263400580320014000848a800b142c002801302060104000847b092611dc23c846f0066067c0138067018d004e11b822f003e04dc2858012803f142c00380df0002124c23a849108ee007c23e8103017e013c23740198002120a009c00108fa04ec00c4007800e012c00940258a26014a00cc00108f611cc0548492800f001c2858051000209a4241848b092604ec10484370b1e11d2003c00108f9000e16e829e800301ac0018131000209a4285800709a2025c02480af003200941048134804b0094003c003000209a4003805d009a05a40ca84d7003202ba02ec0070a16000402f80030002135c0378039019d001e000826904ce0784117850b046605ec100800500060004017826904ce001c0318193009a065400c815d02ce163426984dd09b6169c0c581a304da05fc19382c305d20a6402e8065032e125a031c50b0002017c117823302f60804001800104ce137426584db00de09b40fd804b064a018a02fc26900bd01be001805080bf0124057801100c50096001800104d2134428380490b2a02ba003c0d101aa130c2c884da800701ac012806f00060194285826900be127404b8197000d017e134800100de009409d830f061a018a012c00300ca01a404c401f84d2099c09d826d0871001e04a851c800701ac001806f000209a42858097000e146c01c81690a3a018c134804b003e0c7a003c09709f609a4119822f02f607ec100831b063a018a001c06f000209a4133800703c209a428583090a72068c0cf80030171001e049806f000209a4133850b000e140c282826d06420c8c0314007819a0104017850b000a017414d82dd059a01bc1348267000e05a401280d9027610dc02f843881b300e400080d9019e143a06cc0cd00de09b40ef404f816a013a003c06f04d208cc1178267040202e400381fb08ca11a41088466804b0334020802f0049033e0258062817309a4119822f04ce14c4299820104da11a4235820f08d902b613482da815304b410483f68133138c081849880df01bc049c26904ce00040f0406f8a2e024c000804d04d201bc0ca40978152148a009c1010026018a049c50b03ae14dc18480cf008200bc04b850d0216026402e829705320bd417482bf0572024a04cc06909d5025e28581d70a6e0c240678041012e019408184a08127042c00082670a02026428e81590252024a04cc50101da042c02080fc812f00bc02581010a02004c00d80e9021e02b40fc81850a59024e017859280df0054031406b800209da02fc26d01b1016e017809680a304c42c184dc809f09a4133826d03ae0e92001c1690a690006133821d000203740018005800a043c08884fa800b141408685228007024c0378005018a00bc00184dd0a720b84020802580ba001e14a82f3050a001c27940038126000406e806f000a09a400185030a42136c012850f0276013c0cf81a30a2214d2027c0250a1e03b400284db0082031402f802f04d2017414b829905ea0ba415f82c301fe082429a8169032a14c40ae816703f6016c2954025800a136c02080c500c2017c01782690202006c07481950a6a067c05681f903f606142984003834a024c00280c500be00bc13480030262132c01282b7099a160c02e820902d2065414c85a709ae05740b382e909a60b0c02d4025800a0314030805f005e0404081801b01d2125c01f80ad03f207ec0c284d68007069404980c5005e010402e829505e60a14001800709bd000e0d28093018a00bc020805d05320ba41618025009e0a6c16e82cd052a0bcc146800101ba01ac136805103ae14340818003094101ae02085070206000c24e4051818a077a027c05f005e09a40c98195003605740b381010a1213d404c84fe804b069404980c5005e010402e829b05ba0b0414c82e905720b0c14a82f3051a000406e805f04d201ac0b4819502ba059c0cb80b9004a038424f80b500a1009602084fd0936009402740e1805e07ec2cb40b9805e138427484e7013307ec02d406b818a09a403580b90132147205cc26d0276056c0a9406b84d201ac272409380020374037800504d201a403284c709ca13b427784990206065c271806b89d604ec10481d7086d00060378001000a031402f802f095e12cc261804100d6067404984b50202006c28584c5021e02e40568065050d02e603081f903f6061425f40ad84fa03d2049c00104ce129400084b3020e01bc261819d000a12bc1348093098202660eb8095841204e2049c005095e0104062805f005e09a40b48195097e05740b381fb0976062c0bf82c305d20a6402e8069096101be00080df096d01ae02f80e901da040425a401f8412141a000c001000a131c000806b003e)) (q (ReplayFast.packedGroup 6 0x20c098810702aa03e40ea8570820f041c1fc810702221062083c11f0292041c205410d821a04e420c410f826e10c200cc045010a073c0f2801901790006000810e8197000406541038002040a00dc001003504ee09d8397028e0f0209dc143028a0dd209cc13d02820e5a09bc13f07b504d602c8104826709fc111413184ce033c0174129838e10a2032c1eb00c9031e0448129018d04be0318129847a026204ac249041e0252093c28102110496044808f80ce08f40314001811e000409e830a81fb092c07e412382860f6203ec33500fa0cfa07dc23d018d034607d823901a1047e08384328233107c0a28392822f045c1dc814106f1045e0a3813f072103f61268247082502ee12580ba81f303f407c4045839e011204ac09504bd03f608b81c901f9045e1ab81c706b1044e198836100fa0cf2088c14902a21102065c0cb0125043e08180628117022c031402d805a0d140a18336820f053c083410d828a04f41c6410b82860f5a023c089008d04260d381c7035d034e06980ec8203083c11040fb82e601aa06fc1cf00dd030e07981cb01a502fe10b824f04dd029e05382928027037c00940ad810e017a039c1d104ad0126089809c806f01640cd402b828600da00ec389028a100a00dc1770201005e07d81c7039610fa00ac1710356019a002c015017e030c024801700e616ac015800502ce007200bc01b002e16740568004820f052c1fa4103823a047c00e410182e20402051c0df01450406044808100c6047400e40ff8112017a041c08300bd03e607c836481fb072c1ae40fb887a072422140f986b607141b340f781f6064c10640f583d2082a032c20f00c9039e0a183b081cb09742be80e881b7055c0d7807b00c502a610880a480ff02a416f40038232045c001807e8183093412583ae808f012402380c081af093412583fc81a715f412e40c981ae03b205cc16f01e602e416a40bb82fa072413082ef015e07f205bc1a7073502d61638078805f00bc0a1813f0831023e000831080db04fc047406980d204fc03640b38286112a052c253029e09c2006c1eb0492003202dc05b028e050c1d1409f828e0e0a04bc2f10361023e0a184248017002c0514079877a0f2a036c143083501a61db813d078501960be81fc80c30844141405b86fe05141e84039808200e202ac3c7028a0dea028c05106ee05141e14051827e051c1c7404d87da08641f840418286051c01dc13f071500e60188037828a04f41b8403186e605041d9402f878204f41da401f8496007a00ac061007201041348267002a0784026401981b60062005c01300160292016c13f027a0ce2012c08f027a05041cc4021827a05041cd401f838e069c0e0401980f203da008c24903ce03d412f400d8202097a003c2410b09000601b800d0a86001c000807b013e03fc1818547037e02ea006c00d00d20194003818b0a9606642b1400d80020084017800d050a09e4003818b031a000401b85730aba01b40188563037e0152003c0390aca00440648037007212f400340118032000403480210022016c1574011803201a407380390002006400880b70a99004605980b10072010403080110332007c02880250a4a09aa012c197007201040c7826b045a14bc0f18096803f00e402084d504d5006601c8487000f010413540018002001c23f826a802b07740308037002a0044134801f015a16340df803b06290026012826a8003002400080390a2a09aa004c18b0032003405a80e50ad206fc06981a1038600b4181856303a601a418b82fd0632002404a826281cb00dc2ae403381d600ca006c00d01c3001c13540b5803200d60ee81e4803300d407080190316063405a800d0a4d038600c80390aee00d40c780e10072149405a40e1806a000407040cd81ca162201ac019006a03e407e80cd04d503f601c848d090e062424240f9806a0334070c00d04d50336030858e801b00540068243048205e200cc0190177078c01ac04d091e09aa00cc035003102d6000826a806b062c01c81e30af1006600c81e3006a06cc2ba4035800200d4294826a806b000400a800d019a05e2018c1e30ae9006601c80190a7a156c01b81e30ab202840c78557060607240e283050602038405a8199007215442a980bb006a152200cc0310316006205ac061002201440cc80c2803303e400c826a806b02d417f40318a8203f401b853b01fe078c29f400983f6043c2d185a1006a00240b18161006204bc095825d0203027417540ff837a0c0a07ec541006e078c05040f9802a0034121824102f212b2071c0e300b903de0ec858a81eb0bb416981f281e705bc076c1e903e5020608f808100c5012e023804b020902e605c81ac81d307a40fa40e584e60baa06bc57d04bd0256111827f05dd01de06b80770129024612c8052811f0e3c0a2841a801f0244007808e81c3073407040e38476024a070c1a90131037612d820681b3055c16981f3045206b206ac059018503460b98092819f091413540cd848209aa065c1ef03da0072063c08900c5011604280988087011402181e904190236121826a80eb046c02e4071811a024403a805c801701c404a40038006002a02dc2a3005d0156064805a8077000423a402f805e00ea019c03301e500fe01f8054806b00d40c040c5806603da05cc2d1059102be17182d88157) (ReplayFast.packedGroup 6 0x3e000800f075204fc1f94015802a0042013c08901b5003e0a1813d074d0006000800f00e100960e3802185e200a2007c00d0106003c0008414801f0004126800d08a6035403d808504be049c224400384be0bb414e81e900ea0322000c00d0002000c00780210106051409e8025038e0e42010c087038604ba007c0270006003c010824d00550086088824d04be0bac176802500920082015c25f05da055c0128021005300d42c340278082000a007c00d0106000a003c03d038e072c1ea40038002000c01580070406093412f82eb0af6003c04a80a88007000401380310286000c1f381c707c1000e126825f05da0a740f480c90afe010c0b58029006e000a01ec3df03920f4a018c027000200c40158055049a097c176829d03d2034c07280430052000e126825f05da055c175814500a20c1c0018378806300c406c4003834e05b40848003013900c6126825f05da034c0b5829d03d200da015c1430001009e013802b0001009e00c800c8003009c0008031008e093412f82ed002e013201ac10902d601ec0258092800300f42278001088a09340e3825d05da055c084807b00be00d201ec24d04be0bbc0008035048a161408d80c3089603342264001806a00340e78087013201bc126816b0356021c064831302ea000201ac057004e093412f82ed05a6041c0f4803d007e00d41e1403f849a00fc12f403d82ae093401e83c502120f0a02bc00d004e09340e78107019205ac0358235011901360ab80e300be05ac03d81b10049012e11d8062808f003400ac08700960194031801502ee040a020c0ad001900c60138041006100f608a8147007a02dc028403f85da0b4c09080e8806b03cc1e04027801a009c01a80d5049a097c177827f05da055c03d8109044a115201ac033049a097c17780af0886080c0454033810a073c05e80770141009e006801901aa093412f82ed053a055c169807b017204c2011c0830019007e00f83fa803705141c3400d804e006c00681450045009e00681190691008e19781c90659006e12d800d038600b406380f88023019c04f83a8801f013405283f0801b003407e8352801b004402b811f04ba0bbc057800d001e008c1a0824503d602ec02382190b0a105a008c00d002203dc10181f10036008e2088095081d006e007825b03aa159c2a3856b004603ac07782b30552031401981eb043602ea007c035080d003600d800d01ba093402f80e300f605ac04b400d8036004412d81d501ba080c006800f0aaa023c03e400d8022096c0ea800d01ba07c42b380b104b607540a180590a9e009c01f80a701e1006e10a82ef04fe0044040805700350206040809a811f025408940818022003404082030166050c04a83e28103004410a82ed053a0b4c05c835e803f05141c2401b86c204041b1400d81ae004412e82ed05a600341fd83f901e60ffc10183f907fa035c12e82ef015e006c200400d8022035c12e82ed05a60034101811b069603cc1a7400d801a114406b8080801b004406b825d05d60b2c17780af06960d441a481a703d600340be81ff0256007a045c4470896011c21e4089828a04f41c04067828605141b74035812a102200dc0470809004600883490022026c01a80670236006c08580950245019e08d801b0829004601a811f04ba00441a982ef015e019c040804706a9020607d845480cf00d408f825d05de02bc04d801106a6019c094808a80cf0bbc05782ed05a60224047801b02d603b40654011806a047c12e82ed05a60bbc057827f0136004403380ab0286020207dc25d05de09fc08040ab806a047c12e82ed05a60bbc057827f0136004403381430679019e07d808900ce006c0b580ed06d202ac023836a815704042304011813600d408f825d082a0bbc055803501f60224033801b02d60db4008819108bd022e1e283c9008e0f32040c33f008e0cea032c08100ca024c11d808a81bb00d406e40cb88ae1164023844e8037006c09240658096032a023c25500c900d61018047006a03de131809b01b20bb414e82d3017307a4076807582d600de09a80f7006d011e01a807902860d4a01ac0570172096c1018075010602b401281cb00690086010810f008d02e602b825b040601d404180ad00e2009408880350186089c05c404983d2012207ec13d068d036e1f981410705011e010841c8037011c00d4049834e012406d4057848a161402b409b81360d140a0832a8137051409e832880e3026c2118141073d015e02b80ff00ea03f4101825b022201c40998025018600d204dc145027a0e52038c353028a0cca02bc05f00ba047409b807100ae026c0824137813604d2099c05d046e023208cc1c90699044608881188263113c0848444822304f408840a980f20f2405483ee809b013403c410d821a1152094c13f0286108208fc24904960934207411b84b600d2073c0e707fd03d608d808700c5036607a80d8822305041ce410f828a0e42059c0b307c904360a183ea80c301841bd813f0725041e030839c81eb050c09e83ba81b3107c09f83c680c305040a383ba806b043401780ff020e043c083813101b204fc1ee83d90756054401a806100f100d60e1803481b3041c098842b084e10bc1da8433028e16241c682ed02520a7406c816b006e064c216821101e903361088132806b00d40664107821a))) (q (q (ReplayFast.packedGroup 4 0x79c00a81fc802f093c12880168023050c1f6400d8a8a15c4008800d0ade16042b6401d840a000200dc5430ac2157c008c18d003900360c7801c800b05f400e40018006003400080050035000600880030002018200dc01b0003009400082ed053a0b4c013802903d203b40a1816b006e00ea014c2c70049009e0a380258006000417682d3053a01e40f480ed02d600dc01c4023838a0072010c1d30059007e0a28012803b000c017401b8006036200bc00307d204fc21a40018002098a009c41d027e000c1e2400f800601a2003c01303c900060038017000203d40078019022d003e00381c301a2005c003800101ea006c007816b016a092c06480d8803700040e48017000e03d409d40078006001a00bc0030059005603f8220801313dc004401184820382002c24100b209ac11980050125003e04280de801b003403683be801b04f409f83ce800f005c0a180068017028c005400380ba08dc06740018006000400e800d0106003a001c023002200540018001003e008400d824b0049008606b802700420ff2011c023002300040088015000200a412f80d505da01ec0ab802b02860ebc08483ac80570fec08483fc802b000c000800d00660052013c3fb038e0ff2001c003000200340418026800700040738011000600a606b81430181) (ReplayFast.packedGroup 2 0x140118576802b00140864013802e08c40018013005a011400a837c8027050c007c01d0006116c1e6804f002600142bb8023001e0d5400c814707410086011800e80030084000402584ae000200fc0910001005e0298000802b00b4000807300b6007c0008205002e07340688145079a0f241e38217000a)) (q (ReplayFast.packedGroup 1 0x7740058007001a006c004812d068602fc1a04005801e007400180110006005400e804f0026001400780250aee0084231814f02aa15ba002c411081a) (ReplayFast.packedGroup 0 0x140018000800b007c0128155003a013c002802503ca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10864 : (runProg 5 (evenMask 217) (s10864,get4 s10864 0) p10864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h80 h84 h86 h88 h93 h100 h103 h104 h107 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u102 := (R (R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104) u120 120)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u126 (R u112 (R u102 Z2388 102) 112) 126)
  have u118 := (R u126 (R u102 (R u86 Z2818 86) 102) 126)
  have good : Claims4 f s10864 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2665 u83 83),(R Z5438 u96 96),(R u1 Z5 1)⟩,⟨Z476,Z3337,(R (R (R Z5992 u28 28) u68 68) u92 92),Z476⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z4010 u12 12),(R Z6428 u83 83),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1791,(R Z4952 u93 93),Z1791,Z1791⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z5516 u93 93) u96 96),(R u1 Z37 1)⟩,⟨(R (R Z594 u68 68) u80 80),Z3422,Z6080,(R (R Z594 u68 68) u80 80)⟩,⟨(R u30 Z1305 30),Z4646,Z6592,(R u30 Z1305 30)⟩,⟨(R u7 Z1995 7),(R (R Z4988 u96 96) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u126 (R u121 Z2996 121) 126),(R (R Z5597 u96 96) u100 100),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z703 u94 94) u110 110),Z3610,Z6212,(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z4808 u12 12),(R Z6745 u68 68),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2213,(R (R Z5340 u96 96) u100 100),Z2213,Z2213⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5804 u107 107) u120 120),(R u71 Z327 71)⟩,⟨(R u71 Z751 71),Z3829,(R (R Z6300 u80 80) u83 83),(R u71 Z751 71)⟩,⟨(R u1 Z1674 1),(R Z4863 u12 12),(R (R Z7253 u28 28) u92 92),(R u1 Z1674 1)⟩,⟨(R (R Z2453 u103 103) u107 107),Z5376,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z2735,(R (R Z5451 u100 100) u120 120),(R u1 Z16 1)⟩,⟨Z485,Z3353,(R Z6004 u68 68),Z485⟩,⟨(R u7 Z1143 7),Z4367,Z6464,(R u7 Z1143 7)⟩,⟨Z1820,(R Z4962 u117 117),Z1820,Z1820⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z2945 57),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u1 Z45 1)⟩,⟨Z621,Z3441,(R Z6120 u83 83),Z621⟩,⟨Z1341,(R (R Z4737 u12 12) u93 93),Z6618,Z1341⟩,⟨(R u121 Z2115 121),(R Z5314 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u57 Z3020 57),(R (R Z5613 u96 96) u117 117),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z710 7),Z3713,(R Z6240 u82 82),(R u7 Z710 7)⟩,⟨Z1554,(R (R (R Z4826 u12 12) u96 96) u100 100),Z6894,Z1554⟩,⟨Z2250,(R Z5347 u96 96),Z2250,Z2250⟩⟩,⟨⟨(R u7 Z339 7),(R u126 (R u121 Z3156 121) 126),Z5831,(R u7 Z339 7)⟩,⟨Z811,Z3854,(R Z6324 u80 80),Z811⟩,⟨(R u65 Z1698 65),(R Z4889 u12 12),(R (R (R Z7589 u28 28) u83 83) u92 92),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z5385 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2827,(R (R Z5478 u107 107) u120 120),(R u65 Z25 65)⟩,⟨Z492,Z3376,(R Z6020 u68 68),Z492⟩,⟨(R u7 Z1149 7),(R (R Z4422 u96 96) u100 100),Z6492,(R u7 Z1149 7)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z4970 u93 93) u107 107),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2956 121),(R (R Z5530 u93 93) u100 100),(R u7 (R u1 Z99 1) 7)⟩,⟨Z652,Z3472,(R Z6176 u80 80),Z652⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z4746 u12 12),Z6644,(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5321,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩⟩,⟨⟨(R Z269 u38 38),(R u57 Z3030 57),(R (R Z5620 u96 96) u107 107),(R Z269 u38 38)⟩,⟨(R u7 Z722 7),Z3763,Z6260,(R u7 Z722 7)⟩,⟨Z1566,(R (R Z4833 u12 12) u96 96),Z7061,Z1566⟩,⟨Z2284,(R Z5351 u96 96),Z2284,Z2284⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3233 u61 61) u64 64),(R Z5960 u68 68),(R u65 Z415 65)⟩,⟨(R (R Z890 u20 20) u22 22),Z3863,(R (R Z6352 u82 82) u83 83),(R (R Z890 u20 20) u22 22)⟩,⟨Z1746,(R Z4938 u93 93),(R (R Z7737 u28 28) u92 92),Z1746⟩,⟨Z2560,(R Z5416 u120 120),Z2560,Z2560⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2836,(R (R (R Z5509 u93 93) u96 96) u100 100),(R u65 Z32 65)⟩,⟨Z519,Z3385,(R Z6044 u80 80),Z519⟩,⟨(R u57 Z1251 57),(R Z4614 u107 107),Z6572,(R u57 Z1251 57)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z4981 u96 96),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2961 121),(R Z5565 u93 93),(R u71 (R u65 Z127 65) 71)⟩,⟨Z683,Z3501,Z6200,Z683⟩,⟨(R u30 Z1455 30),(R (R Z4786 u12 12) u96 96),Z6708,(R u30 Z1455 30)⟩,⟨(R Z2187 u110 110),(R (R Z5331 u93 93) u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R u121 Z3048 121),(R (R Z5640 u96 96) u120 120),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u71 Z745 71),Z3789,Z6272,(R u71 Z745 71)⟩,⟨(R (R Z1605 u87 87) u93 93),(R (R (R Z4840 u12 12) u100 100) u107 107),Z7154,(R (R Z1605 u87 87) u93 93)⟩,⟨Z2334,(R (R Z5360 u100 100) u120 120),Z2334,Z2334⟩⟩,⟨⟨(R u65 Z431 65),Z3322,(R (R Z5976 u68 68) u82 82),(R u65 Z431 65)⟩,⟨(R Z942 u20 20),Z3880,(R (R (R Z6412 u28 28) u83 83) u92 92),(R Z942 u20 20)⟩,⟨(R Z1762 u100 100),(R Z4943 u107 107),(R (R Z7751 u28 28) u92 92),(R Z1762 u100 100)⟩,⟨Z2613,(R (R Z5431 u96 96) u100 100),Z2613,Z2613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u116 (R u84 Z2696 84) 116),(R (R Z5439 u96 96) u117 117),(R u1 Z6 1)⟩,⟨Z478,Z3341,(R Z5996 u68 68),Z478⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4014 u12 12) u107 107),(R Z6440 u83 83),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z4953 u96 96),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u1 Z38 1)⟩,⟨(R (R (R Z597 u68 68) u80 80) u92 92),Z3425,Z6100,(R (R (R Z597 u68 68) u80 80) u92 92)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z4648,Z6600,(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R u7 Z1996 7),(R Z4990 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u126 (R u121 Z2997 121) 126),(R (R Z5608 u96 96) u107 107),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z3645,Z6224,(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z4812 u12 12),(R (R (R Z6754 u28 28) u68 68) u92 92),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2242,(R Z5342 u96 96),Z2242,Z2242⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5815 u107 107) u120 120),(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103)⟩,⟨(R Z754 u80 80),Z3830,(R Z6304 u80 80),(R Z754 u80 80)⟩,⟨(R u1 Z1675 1),(R (R Z4865 u12 12) u120 120),(R (R (R Z7445 u28 28) u80 80) u92 92),(R u1 Z1675 1)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z5377,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R (R Z2740 u54 54) u61 61),(R Z5453 u100 100),(R u1 Z18 1)⟩,⟨Z486,Z3357,(R Z6008 u68 68),Z486⟩,⟨(R u7 Z1145 7),(R (R Z4374 u93 93) u100 100),Z6468,(R u7 Z1145 7)⟩,⟨Z1822,(R (R Z4966 u93 93) u96 96),Z1822,Z1822⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5526 u93 93) u100 100),(R u65 Z70 65)⟩,⟨Z647,Z3469,Z6136,Z647⟩,⟨Z1355,(R (R Z4738 u12 12) u96 96),Z6620,Z1355⟩,⟨(R u121 Z2117 121),(R Z5315 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u57 Z3021 57),(R (R Z5614 u96 96) u120 120),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z713 7),Z3716,(R Z6244 u83 83),(R u7 Z713 7)⟩,⟨Z1557,(R (R Z4828 u12 12) u96 96),(R (R (R Z6936 u28 28) u80 80) u92 92),Z1557⟩,⟨Z2256,(R (R Z5348 u96 96) u117 117),Z2256,Z2256⟩⟩,⟨⟨Z387,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126) u128 128),(R Z5834 u117 117),Z387⟩,⟨(R u1 Z814 1),Z3858,(R Z6328 u80 80),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z4891 u12 12) u120 120),(R (R (R Z7593 u28 28) u83 83) u92 92),Z1712⟩,⟨(R u57 Z2518 57),(R (R Z5387 u107 107) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2828,(R Z5480 u107 107),(R u65 Z26 65)⟩,⟨Z493,Z3378,(R Z6028 u68 68),Z493⟩,⟨Z1235,(R Z4448 u96 96),(R (R Z6536 u28 28) u92 92),Z1235⟩,⟨Z1871,(R Z4973 u93 93),Z1871,Z1871⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2958 121),(R (R Z5531 u93 93) u100 100),(R u7 (R u1 Z100 1) 7)⟩,⟨Z653,Z3488,(R Z6184 u83 83),Z653⟩,⟨(R Z1390 u92 92),(R (R Z4747 u12 12) u117 117),Z6652,(R Z1390 u92 92)⟩,⟨Z2177,(R (R Z5327 u93 93) u96 96),Z2177,Z2177⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R u57 Z3031 57),(R (R (R Z5621 u96 96) u107 107) u117 117),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z723 7),Z3776,Z6264,(R u7 Z723 7)⟩,⟨Z1577,(R (R (R Z4834 u12 12) u96 96) u117 117),(R Z7075 u80 80),Z1577⟩,⟨(R u112 Z2287 112),(R Z5353 u100 100),(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3234 u61 61) u64 64),(R Z5964 u68 68),(R u65 Z418 65)⟩,⟨(R Z938 u20 20),Z3866,(R Z6400 u82 82),(R Z938 u20 20)⟩,⟨(R u102 Z1755 102),(R Z4939 u96 96),(R (R Z7744 u28 28) u92 92),(R u102 Z1755 102)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5418 u93 93) u96 96),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2838,(R (R Z5511 u93 93) u96 96),(R u65 Z33 65)⟩,⟨(R Z544 u107 107),Z3386,(R Z6052 u83 83),(R Z544 u107 107)⟩,⟨(R u121 Z1265 121),Z4630,Z6576,(R u121 Z1265 121)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z4982 u96 96) u107 107),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u121 Z2962 121),(R (R Z5583 u93 93) u117 117),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z699 u80 80) u94 94),Z3503,Z6204,(R (R Z699 u80 80) u94 94)⟩,⟨Z1461,(R (R Z4790 u12 12) u107 107),(R Z6731 u68 68),Z1461⟩,⟨(R Z2188 u110 110),(R Z5334 u93 93),(R Z2188 u110 110),(R Z2188 u110 110)⟩⟩,⟨⟨(R u7 Z309 7),Z3071,(R (R Z5644 u96 96) u120 120),(R u7 Z309 7)⟩,⟨(R u71 Z746 71),Z3803,Z6284,(R u71 Z746 71)⟩,⟨(R u30 Z1609 30),(R (R Z4847 u12 12) u100 100),Z7155,(R u30 Z1609 30)⟩,⟨(R Z2342 u110 110),(R Z5361 u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨Z440,Z3323,(R (R Z5980 u68 68) u83 83),Z440⟩,⟨Z1023,Z3881,(R Z6416 u83 83),Z1023⟩,⟨Z1765,Z4946,Z1765,Z1765⟩,⟨Z2632,(R Z5433 u96 96),Z2632,Z2632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u116 (R u84 Z2701 84) 116),(R (R Z5440 u96 96) u120 120),(R u1 Z13 1)⟩,⟨Z479,Z3351,(R Z5998 u68 68),Z479⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R Z4042 u12 12),(R Z6448 u83 83),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨(R (R Z1814 u100 100) u103 103),Z4956,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R (R (R Z2904 u24 24) u40 40) u52 52) u54 54) u64 64),(R (R Z5519 u93 93) u96 96),(R u1 Z39 1)⟩,⟨(R (R (R Z598 u68 68) u80 80) u92 92),Z3427,Z6104,(R (R (R Z598 u68 68) u80 80) u92 92)⟩,⟨(R (R Z1337 u92 92) u94 94),Z4706,Z6602,(R (R Z1337 u92 92) u94 94)⟩,⟨(R u7 Z1997 7),Z5035,(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u126 (R u121 Z2998 121) 126),(R Z5611 u96 96),(R u7 (R u1 Z207 1) 7)⟩,⟨Z705,Z3656,Z6232,Z705⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z4813 u12 12) u93 93) u96 96),(R (R (R Z6839 u28 28) u68 68) u92 92),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2244,(R (R Z5343 u96 96) u107 107),Z2244,Z2244⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3120 u92 92) u128 128),(R Z5828 u117 117),(R u7 Z335 7)⟩,⟨(R Z779 u12 12),Z3833,(R Z6316 u80 80),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),(R Z4866 u12 12),(R (R (R Z7446 u28 28) u80 80) u92 92),(R u65 Z1689 65)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R Z5379 u120 120),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z2744 u54 54) u61 61),(R Z5470 u120 120),(R u65 Z19 65)⟩,⟨Z488,Z3372,(R Z6014 u68 68),Z488⟩,⟨(R u7 Z1146 7),(R Z4390 u93 93),Z6472,(R u7 Z1146 7)⟩,⟨Z1827,(R (R Z4967 u93 93) u100 100),Z1827,Z1827⟩⟩,⟨⟨Z88,(R u121 Z2952 121),(R (R (R Z5528 u93 93) u100 100) u117 117),Z88⟩,⟨(R Z650 u93 93),Z3470,Z6138,(R Z650 u93 93)⟩,⟨Z1358,(R (R Z4739 u12 12) u100 100),Z6632,Z1358⟩,⟨(R (R Z2157 u46 46) u58 58),Z5317,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u57 Z3022 57),(R Z5616 u96 96),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z719 7),Z3754,Z6248,(R u7 Z719 7)⟩,⟨Z1558,(R (R (R Z4829 u12 12) u96 96) u107 107),(R (R Z6994 u28 28) u92 92),Z1558⟩,⟨(R u112 Z2280 112),(R (R Z5349 u96 96) u120 120),(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨(R u1 Z389 1),Z3231,(R Z5836 u120 120),(R u1 Z389 1)⟩,⟨(R u1 Z823 1),Z3859,(R Z6340 u80 80),(R u1 Z823 1)⟩,⟨Z1720,(R (R Z4894 u12 12) u117 117),(R (R Z7733 u28 28) u92 92),Z1720⟩,⟨(R u121 Z2541 121),(R Z5409 u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2829,(R Z5505 u117 117),(R u65 Z27 65)⟩,⟨(R Z514 u12 12),Z3382,Z6036,(R Z514 u12 12)⟩,⟨(R u57 Z1239 57),(R Z4590 u107 107),(R (R Z6542 u28 28) u92 92),(R u57 Z1239 57)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z4975 u93 93) u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2959 121),(R (R Z5554 u93 93) u107 107),(R u7 (R u1 Z101 1) 7)⟩,⟨Z654,Z3495,Z6188,Z654⟩,⟨(R (R Z1391 u83 83) u92 92),(R (R Z4748 u12 12) u120 120),Z6664,(R (R Z1391 u83 83) u92 92)⟩,⟨(R Z2183 u110 110),(R (R Z5328 u93 93) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R u57 Z3032 57),(R (R (R Z5622 u96 96) u107 107) u120 120),(R (R Z272 u22 22) u38 38)⟩,⟨(R u7 Z725 7),Z3782,Z6266,(R u7 Z725 7)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u96 96),(R (R (R Z4835 u12 12) u96 96) u120 120),(R (R Z7133 u28 28) u92 92),(R (R (R Z1601 u87 87) u93 93) u96 96)⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z5354 u100 100) u107 107),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩⟩,⟨⟨(R u65 Z421 65),Z3317,(R Z5968 u68 68),(R u65 Z421 65)⟩,⟨(R Z940 u20 20),Z3868,(R Z6404 u83 83),(R Z940 u20 20)⟩,⟨(R u102 Z1756 102),(R Z4940 u100 100),(R (R Z7745 u28 28) u92 92),(R u102 Z1756 102)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5419 u93 93) u100 100),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120),(R (R (R Z5512 u93 93) u96 96) u107 107),(R u65 Z34 65)⟩,⟨(R Z545 u107 107),Z3388,Z6068,(R Z545 u107 107)⟩,⟨(R u121 Z1270 121),Z4632,Z6580,(R u121 Z1270 121)⟩,⟨(R u7 Z1992 7),(R Z4985 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩,⟨⟨(R Z163 u12 12),(R u121 Z2963 121),(R (R Z5588 u96 96) u100 100),(R Z163 u12 12)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z3505,Z6206,(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z4794 u12 12),(R Z6741 u68 68),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2198,(R (R Z5336 u93 93) u117 117),Z2198,Z2198⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5649 u96 96) u117 117),(R u7 Z317 7)⟩,⟨(R u71 Z748 71),Z3823,Z6292,(R u71 Z748 71)⟩,⟨Z1659,(R (R Z4859 u12 12) u107 107),(R (R Z7249 u28 28) u92 92),Z1659⟩,⟨Z2401,(R Z5362 u100 100),Z2401,Z2401⟩⟩,⟨⟨Z459,Z3326,(R Z5984 u68 68),Z459⟩,⟨(R Z1044 u22 22),(R Z3939 u107 107),(R Z6420 u83 83),(R Z1044 u22 22)⟩,⟨Z1773,(R Z4949 u120 120),Z1773,Z1773⟩,⟨(R Z2634 u52 52),(R (R Z5434 u96 96) u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z5449 u100 100),(R u1 Z15 1)⟩,⟨Z482,Z3352,(R Z6002 u68 68),Z482⟩,⟨(R u7 Z1141 7),Z4057,Z6460,(R u7 Z1141 7)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z4957 u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩⟩,⟨⟨(R u1 Z41 1),(R u57 Z2940 57),(R (R Z5522 u93 93) u100 100),(R u1 Z41 1)⟩,⟨Z599,Z3428,(R Z6112 u80 80),Z599⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z4707,Z6614,(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨(R u57 Z2086 57),(R Z5313 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u57 Z3019 57),(R Z5612 u96 96),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z707 7),Z3708,(R Z6236 u80 80),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z4822 u12 12) u93 93) u117 117),(R (R (R Z6844 u28 28) u68 68) u92 92),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2245,(R Z5346 u96 96),Z2245,Z2245⟩⟩,⟨⟨(R u7 Z336 7),(R u126 (R u121 Z3151 121) 126),(R Z5829 u120 120),(R u7 Z336 7)⟩,⟨(R (R Z780 u12 12) u48 48),Z3835,(R Z6320 u80 80),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1692 65),(R (R Z4874 u12 12) u107 107),(R (R (R Z7527 u28 28) u82 82) u92 92),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z5384 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2826,(R Z5476 u107 107),(R u65 Z21 65)⟩,⟨Z489,Z3373,(R Z6018 u68 68),Z489⟩,⟨(R u7 Z1148 7),(R Z4392 u93 93),Z6484,(R u7 Z1148 7)⟩,⟨Z1833,(R Z4969 u93 93),Z1833,Z1833⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2954 121),(R (R (R Z5529 u93 93) u100 100) u120 120),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z651 u93 93),Z3471,Z6172,(R Z651 u93 93)⟩,⟨Z1361,(R (R Z4742 u12 12) u107 107),Z6638,Z1361⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5318 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩,⟨⟨(R Z268 u22 22),(R u57 Z3029 57),(R (R Z5619 u96 96) u107 107),(R Z268 u22 22)⟩,⟨(R u7 Z720 7),Z3756,(R (R Z6256 u28 28) u92 92),(R u7 Z720 7)⟩,⟨Z1560,(R (R Z4832 u12 12) u96 96),(R (R Z6997 u28 28) u92 92),Z1560⟩,⟨(R u112 Z2281 112),(R Z5350 u96 96),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3232 u61 61) u64 64),(R Z5956 u68 68),(R u1 Z398 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z3862,(R Z6348 u80 80),(R (R Z887 u20 20) u22 22)⟩,⟨Z1726,Z4937,(R (R Z7734 u28 28) u92 92),Z1726⟩,⟨(R u121 Z2542 121),Z5411,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2830,(R Z5507 u120 120),(R u65 Z31 65)⟩,⟨(R Z515 u12 12),Z3384,Z6040,(R Z515 u12 12)⟩,⟨(R u57 Z1250 57),(R (R Z4610 u107 107) u120 120),(R (R Z6560 u28 28) u92 92),(R u57 Z1250 57)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z4979 u96 96) u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2960 121),(R (R Z5562 u93 93) u117 117),(R u71 (R u65 Z125 65) 71)⟩,⟨Z663,Z3498,(R (R Z6196 u28 28) u92 92),Z663⟩,⟨(R Z1393 u83 83),(R (R Z4785 u12 12) u93 93),Z6672,(R Z1393 u83 83)⟩,⟨(R Z2185 u110 110),(R Z5330 u93 93),(R Z2185 u110 110),(R Z2185 u110 110)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R u121 Z3045 121),(R Z5638 u96 96),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u71 Z742 71),Z3784,Z6268,(R u71 Z742 71)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u96 96),(R (R Z4839 u12 12) u100 100),Z7145,(R (R (R Z1603 u87 87) u93 93) u96 96)⟩,⟨Z2310,(R Z5358 u100 100),Z2310,Z2310⟩⟩,⟨⟨(R u65 Z424 65),Z3318,(R (R Z5972 u68 68) u80 80),(R u65 Z424 65)⟩,⟨(R Z941 u20 20),Z3875,(R (R (R Z6410 u28 28) u83 83) u92 92),(R Z941 u20 20)⟩,⟨Z1758,Z4942,(R (R Z7750 u28 28) u92 92),Z1758⟩,⟨(R (R Z2611 u82 82) u118 118),(R (R Z5427 u93 93) u117 117),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z5515 u93 93) u96 96),(R u1 Z36 1)⟩,⟨(R (R (R Z593 u68 68) u80 80) u92 92),Z3417,Z6076,(R (R (R Z593 u68 68) u80 80) u92 92)⟩,⟨(R u121 Z1271 121),(R Z4636 u117 117),Z6588,(R u121 Z1271 121)⟩,⟨(R u7 Z1993 7),(R (R Z4987 u96 96) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u126 (R u121 Z2992 121) 126),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z3519,Z6208,(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z4796 u12 12) u120 120),(R Z6744 u68 68),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2207,(R Z5338 u93 93),Z2207,Z2207⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5803 u107 107) u117 117),(R u71 Z324 71)⟩,⟨(R u71 Z749 71),Z3826,(R (R Z6296 u80 80) u82 82),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z4862 u12 12),(R (R Z7250 u28 28) u92 92),(R u1 Z1666 1)⟩,⟨(R Z2425 u48 48),(R Z5373 u107 107),(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨(R Z461 u12 12),Z3335,(R (R (R Z5990 u28 28) u68 68) u92 92),(R Z461 u12 12)⟩,⟨Z1049,(R Z3974 u12 12),(R Z6424 u83 83),Z1049⟩,⟨Z1788,Z4951,Z1788,Z1788⟩,⟨(R Z2637 u52 52),(R Z5437 u96 96),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10864 ok10864)
