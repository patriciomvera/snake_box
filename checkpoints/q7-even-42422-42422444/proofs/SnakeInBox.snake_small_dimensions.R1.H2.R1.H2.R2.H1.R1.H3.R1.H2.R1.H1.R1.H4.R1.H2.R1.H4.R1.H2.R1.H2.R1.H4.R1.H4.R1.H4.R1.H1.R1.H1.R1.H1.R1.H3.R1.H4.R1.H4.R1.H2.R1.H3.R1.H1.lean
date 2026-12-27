import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s34266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 9150593961442522431532) (lf 15100813457) (lf 15100813457)) (node (lf 14564335815) (lf 1103472079396962336) (lf 14564335815) (lf 14564335815)) (node (lf 13208400242012121219110) (lf 8781532967083465801750) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1188972292462395396) (lf 3383707) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 10994466657705893576714) (lf 8265096208204882935862) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 5534653800828964536328) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 7674737337554715590692) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715081) (lf 15704342539) (lf 10805715081) (lf 10805715081)) (node (lf 11215841098488869093392) (lf 15435956326) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 8781442887394336833544) (lf 1761367) (lf 1761367)) (lf 2007277)) (node (node (lf 14563844233) (lf 13690830888) (lf 14563844233) (lf 14563844233)) (node (lf 12819292335) (lf 9371999954911015813216) (lf 12819292335) (lf 12819292335)) (node (lf 15101288663) (lf 6272568606372032331796) (lf 15101288663) (lf 15101288663)) (lf 3277089))) (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 14630469684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1103492970386636836) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 7231889373497756303386) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 123151745089547) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1144014369366868022) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 7305577260705321746440) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 972878685722574886) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 963886877550231636) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 8634112166567665778764) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 5903624713299868942348) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 10404368998033136959498) (lf 1144026463994478632) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 9372063010803357253738) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465285902542) (lf 828753600833699860) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3391851) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642914) (lf 1053958868151468084) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 134702523875376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962027) (lf 7674593220167616217120) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 1105972) (lf 647215) (lf 647215)) (node (lf 130303739076749) (lf 126458065109076) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 6272586614173472079880) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 7674755358550294872112) (lf 2040053) (lf 2040053))) (node (node (lf 14295408773) (lf 1053962166686400523) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 1008922872280514644) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272277) (lf 7453160222693544607756) (lf 15101272277) (lf 15101272277)) (lf 3326217)) (node (node (lf 14832279693) (lf 1053968763756265512) (lf 14832279693) (lf 14832279693)) (node (lf 14295802051) (lf 1103496267042521096) (lf 14295802051) (lf 14295802051)) (node (lf 15101206689) (lf 8781587009179482718228) (lf 15101206689) (lf 15101206689)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 1144040757645852724) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323595) (lf 1103490773108179006) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856929895) (lf 7231889378995314442276) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 14362402902) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 128657491050586) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 7231862342004387381256) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 1071971072872398928) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782145171) (lf 1008900880973791272) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 8412724221582542372950) (lf 16711622839) (lf 16711622839)) (node (lf 14832853147) (lf 7674593209172499939340) (lf 14832853147) (lf 14832853147)) (lf 3277077)) (node (node (lf 1319071) (lf 116559775957036) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 1103486372243030036) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 8781397859094644441110) (lf 15504007331) (lf 15504007331)) (lf 3260743)))) (node (node (node (node (lf 548869) (lf 3490133) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 9150638997438796218412) (lf 2885984291) (lf 2885984291)) (node (lf 14564253833) (lf 1103486373048336416) (lf 14564253833) (lf 14564253833)) (node (lf 15504007335) (lf 8781587010278994346006) (lf 15504007335) (lf 15504007335))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 8265105215404137693238) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 6493884492663606050824) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 8781623046772594769956) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14027071633) (lf 16644104312) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409680) (lf 136355146301546) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 1071957875511640072) (lf 47834326425623) (lf 47834326425623)) (lf 2089087)) (node (node (lf 14564139169) (lf 15033172008) (lf 14564139169) (lf 14564139169)) (node (lf 17114325151) (lf 1035953266137808996) (lf 17114325151) (lf 17114325151)) (node (lf 15101255887) (lf 7674521155976508391444) (lf 15101255887) (lf 15101255887)) (lf 3227941))) (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 15704342580) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 1103475378334548006) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040037) (lf 8781415875692177211418) (lf 2040037) (lf 2040037))) (node (node (lf 11610988677) (lf 94561490010119) (lf 11610988677) (lf 11610988677)) (node (lf 3288703013) (lf 119860458373196) (lf 3288703013) (lf 3288703013)) (node (lf 12396644407632502292496) (lf 5682272789415183171592) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1666396739890462770) (lf 7674737338654227218470) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 1008922874092453972) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 1117004865827897420) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 6493920523659648335884) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 14698111123) (lf 116555749425192) (lf 14698111123) (lf 14698111123)) (node (lf 15235342531) (lf 1103464381204840456) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465017401502) (lf 8781415872393642328084) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642884) (lf 1008923970718318644) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478159274122) (lf 1103492971191943216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690218) (lf 891813892027105312) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302673) (lf 9329049652) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 139652204838996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 7674539163777948139528) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 1071961177267748926) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830836371475) (lf 1053965465221333003) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669479) (lf 9150611997831264501844) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777877) (lf 6272586616372495335436) (lf 1777877) (lf 1777877)) (lf 3260685)) (node (node (lf 120956615032972) (lf 1144050653250650152) (lf 120956615032972) (lf 120956615032972)) (node (lf 125908377182403) (lf 1103472078054785036) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 7453178242589612261398) (lf 6913040483) (lf 6913040483)) (lf 3162431))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 116560447045686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 1103496271069052996) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897103) (lf 7010555471708161441828) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473613) (lf 14630469643) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 828753600028393480) (lf 48933972254741) (lf 48933972254741)) (lf 17114783927)) (node (node (lf 12416376981) (lf 1144008871808172072) (lf 12416376981) (lf 12416376981)) (node (lf 12819194011) (lf 9150611998930776129622) (lf 12819194011) (lf 12819194011)) (node (lf 120410684874907) (lf 828759097855049740) (lf 120410684874907) (lf 120410684874907)) (lf 3227927)) (node (node (lf 12819095703) (lf 125355869110316) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504854511622) (lf 1103472078725873686) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 195719848542276) (lf 7674611229068567592982) (lf 195719848542276) (lf 195719848542276)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 963870381587218484) (lf 11476967587) (lf 11476967587)) (node (lf 14027366537) (lf 1103500666699710496) (lf 14027366537) (lf 14027366537)) (node (lf 16577781959) (lf 6494001596149522546714) (lf 16577781959) (lf 16577781959))) (node (node (lf 614411) (lf 94560953106443) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 8486511180285328752694) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712335) (lf 7674476113383164837896) (lf 1712335) (lf 1712335)) (node (lf 62129856716849) (lf 7305703377987562766374) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 17046683659) (lf 1543675923) (lf 1543675923)) (node (lf 11879678096) (lf 139654620758136) (lf 11879678096) (lf 11879678096)) (node (lf 14564384967) (lf 7674737322161552801800) (lf 14564384967) (lf 14564384967)) (lf 210015244632126)) (node (node (lf 972878685320429716) (lf 917544) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4765294659) (lf 9371999957110039068772) (lf 4765294659) (lf 4765294659)) (node (lf 17114603679) (lf 6272586620770541846548) (lf 17114603679) (lf 17114603679)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3506533) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 954875276826345524) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 1103490771497566246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 936849887898239002) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046280383705464964) (lf 11543863340) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 128656551526476) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 6493929528659879837704) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007219) (lf 936849888971980842) (lf 2007219) (lf 2007219))) (node (node (lf 1243022085866012676) (lf 1008923973335646294) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638307581975) (lf 8412679184486756958292) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248486510676) (lf 7305577262904345001996) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3514795)) (node (node (lf 10805797013) (lf 1053959967663112232) (lf 10805797013) (lf 10805797013)) (node (lf 1613893) (lf 1103473177297993736) (lf 1613893) (lf 1613893)) (node (lf 193520556769360) (lf 972878684514615316) (lf 193520556769360) (lf 193520556769360)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137507) (lf 1035947767908483124) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 134702926594110) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 828753601907441700) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433739) (lf 12214255627) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 126458199326806) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 6272613635771236352008) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 972885284000301124) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044238822162438) (lf 125351842578443) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 1053958868554301524) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 8781343810401557757964) (lf 16711950553) (lf 16711950553)) (lf 3211535)) (node (node (lf 2214846487) (lf 981879282806980652) (lf 2214846487) (lf 2214846487)) (node (lf 15369674949) (lf 1103490769752735756) (lf 15369674949) (lf 15369674949)) (node (lf 6913024067) (lf 6272631657866327261206) (lf 6913024067) (lf 6913024067)) (lf 3547567))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 125356540198966) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 1103500669249847366) (lf 130306155323533) (lf 130306155323533)) (node (lf 110621361578709332567638062) (lf 7674638258362913259556) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5435957257) (lf 15033171979) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 136354475212896) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522401300) (lf 6494019600652427411464) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2039929)) (node (node (lf 14563942551) (lf 117653515960360) (lf 14563942551) (lf 14563942551)) (node (lf 12752076954) (lf 8412724223781565628506) (lf 12752076954) (lf 12752076954)) (node (lf 14832853197) (lf 891813890684928012) (lf 14832853197) (lf 14832853197)) (lf 3162395)) (node (node (lf 158331889238032) (lf 136350985551916) (lf 158331889238032) (lf 158331889238032)) (node (lf 15503777987) (lf 1103486372377247766) (lf 15503777987) (lf 15503777987)) (node (lf 195719848296484) (lf 7453277321781414592534) (lf 195719848296484) (lf 195719848296484)) (lf 3391821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1116992771199516724) (lf 12013854883) (lf 12013854883)) (node (lf 1777873) (lf 134702523777060) (lf 1777873) (lf 1777873)) (node (lf 127008828350631) (lf 7674593216869081333786) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 1105960) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 1053942375879884854) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 6124985639985762959368) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 882806693175001126) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10134659219) (lf 1053954470104891403) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 9150593979034708475980) (lf 3691405347) (lf 3691405347)) (node (lf 118211661586583) (lf 8781587002582412951560) (lf 118211661586583) (lf 118211661586583)) (lf 17114718399)) (node (node (lf 1269787) (lf 981896874993221672) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 9371999958209550696550) (lf 6644359235) (lf 6644359235)) (node (lf 17114554575) (lf 6125039689778361270292) (lf 17114554575) (lf 17114554575)) (lf 3408169))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 1144026463994478644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129207314784459) (lf 1103512761730449446) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407546245347) (lf 8781587012478017601562) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647185) (lf 94565516541963) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 117661971955796) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556881) (lf 7969669054559328321544) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 936849889374634032) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 1117010364661170262) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 9150548947436481200212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272279) (lf 8781316788803793485836) (lf 15101272279) (lf 15101272279)) (lf 3211529)) (node (node (lf 14832328853) (lf 1053965465221333032) (lf 14832328853) (lf 14832328853)) (node (lf 11953868503918561476612) (lf 1103486371437723656) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101305049) (lf 7674737328758622568468) (lf 15101305049) (lf 15101305049)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 1035953265466703924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495237412451287052) (lf 134704134553680) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676909) (lf 7674593222366639472676) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 13690830859) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 139652339056726) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 6125057697579801018376) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 1071965575314260038) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 139646433361931) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 1144030862041284692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 190221619183642) (lf 6493992581253686394892) (lf 190221619183642) (lf 190221619183642)) (lf 3326223)) (node (node (lf 4228112407) (lf 1144008871808237612) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 1103472078591655956) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 6494001593950499291158) (lf 15369789635) (lf 15369789635)) (lf 3342661))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 1333088032240467976) (lf 136351656640566) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707854109071898132620) (lf 1103500669920936016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411994831) (lf 1071957877390688292) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 15436144742) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 15301738596) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 7305703361494888349704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 25233924184)) (node (node (lf 10805747849) (lf 7516618792) (lf 10805747849) (lf 10805747849)) (node (lf 1564735) (lf 9150612004428334268512) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 7674755338759085572108) (lf 1843421) (lf 1843421)) (lf 3293467)) (node (node (lf 1319071) (lf 8634031084182186917932) (lf 1319071) (lf 1319071)) (node (lf 8486466157489704943750) (lf 1103500666028621846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 936849887629803542) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 1026915280557473836) (lf 15100813457) (lf 15100813457)) (node (lf 1712327) (lf 1103475377931894816) (lf 1712327) (lf 1712327)) (node (lf 13208400238163494748198) (lf 7674755344256643710998) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1188972292932182022) (lf 3408255) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 90068884478223274941366282) (lf 8486457137089800208438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 5682227753418909384712) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 8781541981979301953572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456905) (lf 15704612970) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 136354877866086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106587207) (lf 909828288926007304) (lf 48934106587207) (lf 48934106587207)) (lf 2007261)) (node (node (lf 14564139157) (lf 14227767336) (lf 14564139157) (lf 14564139157)) (node (lf 12819292319) (lf 1117015860944175200) (lf 12819292319) (lf 12819292319)) (node (lf 15101288655) (lf 6493929535256949604372) (lf 15101288655) (lf 15101288655)) (lf 3326241))) (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 15033172020) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1103496268921569316) (lf 50033081294923) (lf 50033081294923)) (node (lf 16711999717) (lf 7453250302382673575962) (lf 16711999717) (lf 16711999717))) (node (node (lf 9887797121270128132100) (lf 125353386082344) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3020251173) (lf 9372062982216054931510) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192783) (lf 7453151213295266594824) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 1071957877524906022) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 963886874261880843) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 1035940071998275660) (lf 1466531) (lf 1466531)) (node (lf 9076770979996205891734) (lf 6051198665889813790732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227907)) (node (node (lf 10671579283) (lf 963886874261880872) (lf 10671579283) (lf 10671579283)) (node (lf 15235326147) (lf 1144050653250650224) (lf 15235326147) (lf 15235326147)) (node (lf 1008926177661403294) (lf 7674593213570546450452) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3441003) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 116555749425204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 1103486374122078256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411765419) (lf 828759099197227040) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 425995) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 128657088397396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 6493947543058389352456) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 8781587024572645507120) (lf 2007269) (lf 2007269))) (node (node (lf 14295408773) (lf 119854284357643) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 9150593983432754987092) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930389) (lf 7674521151578461880332) (lf 136904298930389) (lf 136904298930389)) (lf 3178765)) (node (node (lf 87971266199692) (lf 126451354222632) (lf 87971266199692) (lf 87971266199692)) (node (lf 15369543875) (lf 1103500665089097736) (lf 15369543875) (lf 15369543875)) (node (lf 123709622460577) (lf 8781623037976501747732) (lf 123709622460577) (lf 123709622460577)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 1144042956669141044) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 1103500668712976446) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574827) (lf 7453250307880231714852) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 14362001419) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 14630649946) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369477) (lf 7674584199774221926408) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130743) (lf 1071975470918910040) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026205551422750854) (lf 1035922479140667432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16644513974) (lf 1008923971792142422) (lf 16644513974) (lf 16644513974)) (node (lf 14698569931) (lf 7453250294686092181516) (lf 14698569931) (lf 14698569931)) (lf 3326229)) (node (node (lf 10671579287) (lf 117659287601196) (lf 10671579287) (lf 10671579287)) (node (lf 12027664488512300269574) (lf 1103489670777962516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772442819) (lf 6494019608349008805910) (lf 15772442819) (lf 15772442819)) (lf 3293511)))) (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 9371999926323713490988) (lf 2886000675) (lf 2886000675)) (node (lf 1630345) (lf 1103489671583268896) (lf 1630345) (lf 1630345)) (node (lf 16577847527) (lf 828750302701420570) (lf 16577847527) (lf 16577847527))) (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 9150548930943806783542) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 7231754255613330292744) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696787118) (lf 828755801064947750) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14027202705) (lf 16643981323) (lf 14027202705) (lf 14027202705)) (node (lf 11879694508) (lf 139653681234026) (lf 11879694508) (lf 11879694508)) (node (lf 65426780905495) (lf 7674701293364533772296) (lf 65426780905495) (lf 65426780905495)) (lf 210015244697710)) (node (node (lf 14564139145) (lf 15301640232) (lf 14564139145) (lf 14564139145)) (node (lf 140200551833775) (lf 9371981942711529554020) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603735) (lf 8781325800401094754324) (lf 17114603735) (lf 17114603735)) (lf 3309861))) (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 917556) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 1103478676869480486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644882660) (lf 7231916395095520575514) (lf 16644882660) (lf 16644882660))) (node (node (lf 13758472325) (lf 94561490010123) (lf 13758472325) (lf 13758472325)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 6051207670890045292552) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023669) (lf 7674755353052736733222) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 116555749425163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 1144026463994773580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 828743704692031500) (lf 66526963769431) (lf 66526963769431)) (lf 3326211)) (node (node (lf 1794203) (lf 1117009263874179112) (lf 1794203) (lf 1794203)) (node (lf 14161633475) (lf 1103466580228128776) (lf 14161633475) (lf 14161633475)) (node (lf 1144034166482518174) (lf 7674638249566820237332) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3326251))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1035945568885194804) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1103496269726875696) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 909828290536620064) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433745) (lf 136348502523956) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 119861129461846) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151123) (lf 7969687068957837836296) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 891820490707484740) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447049751) (lf 123152819290123) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 8634112170965712289876) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885013) (lf 6493947545257412608012) (lf 16711885013) (lf 16711885013)) (lf 3293453)) (node (node (lf 120957017686156) (lf 819749693805723692) (lf 120957017686156) (lf 120957017686156)) (node (lf 14295867589) (lf 1103473177566429196) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 8781343815899115896854) (lf 7181475939) (lf 7181475939)) (lf 3244351))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 117659958689846) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849485) (lf 1103500669115629636) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856897071) (lf 7231916400593078714404) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957261) (lf 14630871130) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522516036) (lf 7305658325498614562824) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16577781975)) (node (node (lf 14563860629) (lf 100059182432296) (lf 14563860629) (lf 14563860629)) (node (lf 12013887643) (lf 9371981935014948159574) (lf 12013887643) (lf 12013887643)) (node (lf 990912328639266970) (lf 7305703363693911605260) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277079)) (node (node (lf 1302679) (lf 126455380754476) (lf 1302679) (lf 1302679)) (node (lf 98531217821735768159698950) (lf 1103473178237517846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848542244) (lf 8781415873493153955862) (lf 195719848542244) (lf 195719848542244)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1026920777309929524) (lf 12013838499) (lf 12013838499)) (node (lf 1777861) (lf 1103473179177041956) (lf 1777861) (lf 1777861)) (node (lf 16577781927) (lf 828753601236353050) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155211) (lf 9060122664) (lf 1155211) (lf 1155211)) (node (lf 15772000427) (lf 9150593966940080570422) (lf 15772000427) (lf 15772000427)) (node (lf 16040730831) (lf 8781280757807751200776) (lf 16040730831) (lf 16040730831)) (node (lf 202317723713616) (lf 7674638259462424887334) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1812111379) (lf 981896874993221643) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 7896161338824648720460) (lf 1466419) (lf 1466419)) (node (lf 14564384919) (lf 8781541966586139164680) (lf 14564384919) (lf 14564384919)) (lf 17114783983)) (node (node (lf 972878684649324680) (lf 16643981352) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033730115) (lf 1117018059967430756) (lf 5033730115) (lf 5033730115)) (node (lf 14698602703) (lf 6493947549655459119124) (lf 14698602703) (lf 14698602703)) (lf 3260711))) (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (node (lf 55528357404677) (lf 981896874993221684) (lf 55528357404677) (lf 55528357404677)) (node (lf 129206509478091) (lf 1103492970520854566) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098538) (lf 7674701303260138422298) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 139275) (lf 918828887084204043) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 13691125836) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206735) (lf 7231799291609604079624) (lf 15101206735) (lf 15101206735)) (node (lf 2023651) (lf 855785096081817648) (lf 2023651) (lf 2023651))) (node (node (lf 1243039678052057092) (lf 1008923973604081750) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 65424633159703) (lf 8486466160781729382484) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509781) (lf 7453151215494289850380) (lf 123709622509781) (lf 123709622509781)) (lf 3547567)) (node (node (lf 10805797005) (lf 1117010363385823272) (lf 10805797005) (lf 10805797005)) (node (lf 55531042021443) (lf 1103475376321282056) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556769312) (lf 7674701299961603538964) (lf 193520556769312) (lf 193520556769312)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 119854284357684) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 134703329247300) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 7231871364596804927524) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695883) (lf 12214951990) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 128657222615126) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 6493974564656153624584) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 1071964475802632260) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777044239291965446) (lf 1117018060974129252) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 9150639019429028773972) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040025) (lf 6125039685380314759180) (lf 2040025) (lf 2040025)) (lf 3244303)) (node (node (lf 4228128799) (lf 1035922479140732972) (lf 4228128799) (lf 4228128799)) (node (lf 14295801989) (lf 1103496267310956556) (lf 14295801989) (lf 14295801989)) (node (lf 6913024035) (lf 6493992586751244533782) (lf 6913024035) (lf 6913024035)) (lf 3195205))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 126456051843126) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 1103512763877933126) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332299202606) (lf 7969786163542802956324) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288604689) (lf 15301927012) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 139653010145376) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 7674611221371986198536) (lf 119311307530389) (lf 119311307530389)) (lf 206716307161176)) (node (node (lf 12416376969) (lf 119852807651368) (lf 12416376969) (lf 12416376969)) (node (lf 11946770586) (lf 1026940569324912730) (lf 11946770586) (lf 11946770586)) (node (lf 1810651) (lf 909828289194442764) (lf 1810651) (lf 1810651)) (lf 3195163)) (node (node (lf 1297089471455674384) (lf 139649520484396) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14430101703) (lf 1103489670912180246) (lf 14430101703) (lf 14430101703)) (node (lf 125909316706469) (lf 7674638250666331865110) (lf 125909316706469) (lf 125909316706469)) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 13690830900) (lf 15235080355) (lf 15235080355)) (node (lf 1712265) (lf 1103486373316771876) (lf 1712265) (lf 1712265)) (node (lf 135805726941383) (lf 7969741122048971030554) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 1138728) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 9150639002936354357302) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 6272559592575707807752) (lf 1695943) (lf 1695943)) (node (lf 202317723467824) (lf 891813892429758502) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403094675) (lf 112157702848523) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 9371954907919625748556) (lf 3691405331) (lf 3691405331)) (node (lf 16577650887) (lf 8781623031379431981064) (lf 16577650887) (lf 16577650887)) (lf 140204243271870)) (node (node (lf 1270031589404983306) (lf 1035940071326973992) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 5570650179) (lf 1117019159479058534) (lf 5570650179) (lf 5570650179)) (node (lf 17114554527) (lf 7674566191972782178324) (lf 17114554527) (lf 17114554527)) (lf 3424553))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 963886874261880884) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 1103478677137915946) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407546245323) (lf 7674584212968361459744) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385035) (lf 1116987274648551468) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 119860995244116) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 8781325793804024987656) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 972878686393663536) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 1144031961552699403) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 9371909876321398472788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885015) (lf 6124994649384040972300) (lf 16711885015) (lf 16711885015)) (lf 3227913)) (node (node (lf 14832328845) (lf 1117015860944044072) (lf 14832328845) (lf 14832328845)) (node (lf 11953940561512599404548) (lf 1103489669972656136) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101305041) (lf 7674755343157132083220) (lf 15101305041) (lf 15101305041)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 1117018059967332404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495239061920055308) (lf 134704671424600) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906480301) (lf 7969741127546529169444) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 13691347020) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 123159932829786) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 6272631650169745866760) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 936859785516154954) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282224791) (lf 11543085096) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 9372062998708729348180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 190221619118106) (lf 7453223273088327909388) (lf 190221619118106) (lf 190221619118106)) (lf 3178773)) (node (node (lf 10805829787) (lf 100067101294636) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 1103473178103300116) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 828753600967917590) (lf 15369789603) (lf 15369789603)) (lf 3162439))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1333091880732508168) (lf 139650191573046) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854107422429315212) (lf 1103512764549021776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411994799) (lf 7674701308757696561188) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 15435874315) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688745) (lf 136354743648356) (lf 62125695688745) (lf 62125695688745)) (node (lf 9002984002601856041108) (lf 7453277314084833198088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130745)) (node (node (lf 12416458901) (lf 136347495333928) (lf 12416458901) (lf 12416458901)) (node (lf 1432179319744348190) (lf 9371972933313251541088) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14832804045) (lf 5682272796012252938260) (lf 14832804045) (lf 14832804045)) (lf 3178785)) (node (node (lf 15100813471) (lf 8634040091381441675308) (lf 15100813471) (lf 15100813471)) (node (lf 14027382981) (lf 1103512760656707606) (lf 14027382981) (lf 14027382981)) (node (lf 1892455) (lf 972878684648833046) (lf 1892455) (lf 1892455)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 14027382921) (lf 1103478676466827296) (lf 14027382921) (lf 14027382921)) (node (lf 16040911075) (lf 7969903249436533407766) (lf 16040911075) (lf 16040911075))) (node (node (lf 1122437) (lf 3441023) (lf 1122437) (lf 1122437)) (node (lf 10994736874783114616842) (lf 9150539923744552026166) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449747535) (lf 5903588682303826657288) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983758) (lf 7969930278730879074340) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14026940553) (lf 1106032) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 139653412798566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426915254343) (lf 936849886690279432) (lf 65426915254343) (lf 65426915254343)) (lf 1941725)) (node (node (lf 12416458889) (lf 14362001448) (lf 12416458889) (lf 12416458889)) (node (lf 17114325175) (lf 1144037459111051360) (lf 17114325175) (lf 17114325175)) (node (lf 17114603739) (lf 7231799298206673846292) (lf 17114603739) (lf 17114603739)) (lf 3359011))) (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 29139809902627) (lf 15301640244) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829979623499) (lf 1103500666968145956) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892581) (lf 7674611231267590848538) (lf 1892581) (lf 1892581))) (node (node (lf 11611021453) (lf 126453166161960) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 116561923440716) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 7674512142180183867400) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 7674701309857208188966) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 963886877818667092) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 9150621000632472748108) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 6124985642184786214924) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 1302683) (lf 981901273039798312) (lf 1302683) (lf 1302683)) (node (lf 13624729795) (lf 1103458883646619656) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465285902494) (lf 6494019607249497178132) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3457387) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 1117009263874179124) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478226456714) (lf 1103489672657010736) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207851638955) (lf 7674638256163890004000) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 1138740) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907620) (lf 14227996756) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933443) (lf 7231817306008113594376) (lf 5704933443) (lf 5704933443)) (node (lf 2007253) (lf 891817192172601406) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 1144034160575987723) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 9371954912317672259668) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272277) (lf 8781325796003048243212) (lf 15101272277) (lf 15101272277)) (lf 3195149)) (node (node (lf 120957017735316) (lf 128650377510952) (lf 120957017735316) (lf 120957017735316)) (node (lf 117111747289283) (lf 1103512759717183496) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013430876934635680) (lf 6272586621870053474326) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 3473779) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 139646433361972) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 1103490773510832196) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929839) (lf 7674611236765148987428) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140957193) (lf 14362435670) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369429) (lf 7969732104954111623176) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783975) (lf 7969930293024530235454) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805764245) (lf 94565516541992) (lf 10805764245) (lf 10805764245)) (node (lf 12819259563) (lf 9150593984532266614870) (lf 12819259563) (lf 12819259563)) (node (lf 14698569883) (lf 7674611223571009454092) (lf 14698569883) (lf 14698569883)) (lf 3162391)) (node (node (lf 12819095707) (lf 119858310889516) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 1103500665894404116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442787) (lf 7231889371298733047830) (lf 15772442787) (lf 15772442787)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3178841) (lf 155659) (lf 155659)) (node (lf 87650737709102135901454371) (lf 1116987273641852972) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564335813) (lf 1103490771094913056) (lf 14564335813) (lf 14564335813)) (node (lf 16040911047) (lf 6493992588950267789338) (lf 16040911047) (lf 16040911047))) (node (node (lf 221195) (lf 9060024331) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 9371909859828724056118) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 7305541231908302716936) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712428351662) (lf 7674611237864660615206) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7674638256168252833928) (lf 16644137080) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318457409680) (lf 16643981424) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104419557713788998) (lf 7453367386077380771848) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1720444884563640382)) (node (node (lf 828750302433935496) (lf 15435874344) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1144019320927797406) (lf 1053967664647323748) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101255839) (lf 6051225691885624573972) (lf 15101255839) (lf 15101255839)) (lf 3162407))) (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 16643981364) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 134702523793446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 7453277323980437848090) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835717) (lf 11543830572) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702989) (lf 125358016593996) (lf 3288702989) (lf 3288702989)) (node (lf 12396716473473078771728) (lf 6124994647185017716744) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007267) (lf 7969930279830390702118) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 1117009265149542484) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9372062994310682837068) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 7010429357724455305228) (lf 66526963769429) (lf 66526963769429)) (lf 3350935)) (node (node (lf 10671579283) (lf 1144030862041055272) (lf 10671579283) (lf 10671579283)) (node (lf 15235375299) (lf 1103469878763061256) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 8781442893991406600212) (lf 1843297) (lf 1843297)) (lf 3522861))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546787) (lf 1117010363385823284) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921925) (lf 1103500667773452336) (lf 44535388921925) (lf 44535388921925)) (node (lf 1062978719843958954) (lf 7674701306558673305632) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695889) (lf 139647037456436) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 123159664394326) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8781343808202534502408) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 909834889216999492) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256632915856606773254) (lf 1117015862219309152) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841239) (lf 1035944470044786772) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 7453178237092054122508) (lf 16711950553) (lf 16711950553)) (lf 3326221)) (node (node (lf 1302559) (lf 11543150636) (lf 1302559) (lf 1302559)) (node (lf 15369609413) (lf 1103478675124649996) (lf 15369609413) (lf 15369609413)) (node (lf 6778806307) (lf 828750302432985110) (lf 6778806307) (lf 6778806307)) (lf 3309887))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 119858981978166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 1103512763743715396) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324327) (lf 7305703376888051138596) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731785) (lf 15033171975) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 128657893703776) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522515988) (lf 7674593206973476683784) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16577781943)) (node (node (lf 10805764233) (lf 426024) (lf 10805764233) (lf 10805764233)) (node (lf 12752142506) (lf 1117010363386036310) (lf 12752142506) (lf 12752142506)) (node (lf 15101305051) (lf 7674638245168773726220) (lf 15101305051) (lf 15101305051)) (lf 3293463)) (node (node (lf 1564831) (lf 128654404042796) (lf 1564831) (lf 1564831)) (node (lf 13893165251) (lf 1103478675795738646) (lf 13893165251) (lf 13893165251)) (node (lf 1603336999258325028) (lf 828759098526138390) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1035927976698888244) (lf 15235063971) (lf 15235063971)) (node (lf 14564237449) (lf 1103475378200330276) (lf 14564237449) (lf 14564237449)) (node (lf 15503777959) (lf 7231871359099246788634) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269899) (lf 9328558120) (lf 1269899) (lf 1269899)) (node (lf 15772016811) (lf 9371954895824997842998) (lf 15772016811) (lf 15772016811)) (node (lf 13893198023) (lf 5534689829625983565832) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713584) (lf 7969786164642314584102) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1812127763) (lf 1008918473160097803) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 9150539935839179931724) (lf 3691421747) (lf 3691421747)) (node (lf 14430134471) (lf 7674755336560062316552) (lf 14430134471) (lf 14430134471)) (lf 140204310388927)) (node (node (lf 972878685320429704) (lf 17046683688) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5570601027) (lf 1144039658134306916) (lf 5570601027) (lf 5570601027)) (node (lf 17114554583) (lf 7453178241490100633620) (lf 17114554583) (lf 17114554583)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1035940071326974004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410282221763) (lf 1103496269055787046) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545428901930) (lf 7674755346455666966554) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253969) (lf 1026915279751708683) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 136353133035596) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 7453160220494521352200) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 891813893100847152) (lf 2023635) (lf 2023635))) (node (node (lf 1243039680132456452) (lf 1026938371845161046) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 11437260579116744491030) (lf 8634040113371674230868) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564384981) (lf 7674512144379207122956) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 14832378011) (lf 1008926169741606952) (lf 14832378011) (lf 14832378011)) (node (lf 55531042086981) (lf 1103478674856214536) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556703776) (lf 7453367392674450538516) (lf 193520556703776) (lf 193520556703776)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 1117012562409111604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104516) (lf 134703463465030) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726061) (lf 7305658340891777351716) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302663) (lf 13690830855) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 14362214486) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 7453205256490795139080) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 909835988728627270) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 1144039658134208523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 9371999948313946046548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 6272613637970259607564) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 2080595991) (lf 1053936877918650412) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 1103512759985618956) (lf 15369543813) (lf 15369543813)) (node (lf 15504023779) (lf 7674584207470803320854) (lf 15504023779) (lf 15504023779)) (lf 3227973))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 128655075131446) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 1103496271471706186) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361574202983892762670) (lf 936849888569327652) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436088337) (lf 15301640203) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 8781415865796572561416) (lf 117112149942421) (lf 117112149942421)) (lf 25233924214)) (node (node (lf 14563860617) (lf 125351036878888) (lf 14563860617) (lf 14563860617)) (node (lf 104465551409306) (lf 9371972930014716657754) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305045) (lf 936849886958714892) (lf 15101305045) (lf 15101305045)) (lf 3244315)) (node (node (lf 1297089471455674384) (lf 8265060173910305767468) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15503909063) (lf 1103490770423824406) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 8781442895090918227990) (lf 15906676901) (lf 15906676901)) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 14227767348) (lf 12013887651) (lf 12013887651)) (node (lf 1777801) (lf 1103489671851704356) (lf 1777801) (lf 1777801)) (node (lf 131407143297191) (lf 8781397861293667696666) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652990688889487364) (lf 112155286634507) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 9371999931821271629878) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 6493920521460625080328) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 909828290939273254) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 1144026463994478603) (lf 12013707411) (lf 12013707411)) (node (lf 1499315) (lf 1026932872743518284) (lf 1499315) (lf 1499315)) (node (lf 14430036119) (lf 5534689831825006821388) (lf 14430036119) (lf 14430036119)) (lf 3162371)) (node (node (lf 1270064574955216906) (lf 1053954470104891432) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 13356277955) (lf 9372063008604333998182) (lf 13356277955) (lf 13356277955)) (node (lf 17114521807) (lf 7674584206371291693076) (lf 17114521807) (lf 17114521807)) (lf 3457321))) (node (node (node (lf 872488965) (lf 3539303) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 981901273039798324) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509461699) (lf 134702523826218) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307900334283) (lf 7969732118148251156512) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 385055) (lf 1144008872412823596) (lf 385055) (lf 385055)) (node (lf 130304007577765) (lf 123159530176596) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322190992) (lf 6051225685288554807304) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 1071957878195994672) (lf 1728691) (lf 1728691))) (node (node (lf 1220741) (lf 1008926169741606923) (lf 1220741) (lf 1220741)) (node (lf 11437512784544503480342) (lf 9150566961834990714964) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777879) (lf 6272568601973985820684) (lf 1777879) (lf 1777879)) (lf 3260681)) (node (node (lf 10805747853) (lf 1117018059967332392) (lf 10805747853) (lf 10805747853)) (node (lf 11953940565910645915652) (lf 1103490769484300296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101272273) (lf 8781559987581718446100) (lf 15101272273) (lf 15101272273)) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3506545) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1144039658134208564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 134706147819630) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 6494019616045590200356) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1695903) (lf 14228185172) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 6493992579054663139336) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 1071967774337515594) (lf 17114800375) (lf 17114800375))) (node (node (lf 14429708439) (lf 954857684640038952) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651826838) (lf 9150566962934502342742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 6494001588452941152268) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195157)) (node (node (lf 10805829783) (lf 9150404810258172526636) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 1103478675661520916) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 7453232285785140805654) (lf 15772475619) (lf 15772475619)) (lf 3211591))) (node (node (node (lf 1188959098322862084) (lf 3416479) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1333091880732491784) (lf 9150503894947532996662) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8707854109071898083468) (lf 1103512765085892696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485263) (lf 7969849213937586257956) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879456909) (lf 15436177510) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 139653278580836) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 7674638242969750470664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16711884985)) (node (node (lf 14563942549) (lf 139646432870440) (lf 14563942549) (lf 14563942549)) (node (lf 1432213954964602910) (lf 1035951067114553440) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1810645) (lf 6051207677487115059220) (lf 1810645) (lf 1810645)) (lf 3211553)) (node (node (lf 1319057) (lf 8634058105779951190060) (lf 1319057) (lf 1319057)) (node (lf 1630405) (lf 134702523695130) (lf 1630405) (lf 1630405)) (node (lf 61029808365607) (lf 1071957876451164182) (lf 61029808365607) (lf 61029808365607)) (lf 3293521))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 9371972904725949218860) (lf 2617548835) (lf 2617548835)) (node (lf 1777863) (lf 134702523744288) (lf 1777863) (lf 1777863)) (node (lf 15504007367) (lf 7969930271034297679894) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187977) (lf 3473791) (lf 1187977) (lf 1187977)) (node (lf 10994736873683535806474) (lf 9371900852629469298742) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302214727) (lf 6124949611188743929864) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712696983726) (lf 8781587017975575740452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11879587985) (lf 917515) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 15704391786) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106488855) (lf 972878683709308936) (lf 48934106488855) (lf 48934106488855)) (lf 16376496348)) (node (node (lf 14563942537) (lf 14630469672) (lf 14563942537) (lf 14563942537)) (node (lf 17114325167) (lf 8634112179761805312100) (lf 17114325167) (lf 17114325167)) (node (lf 15101288607) (lf 7453160227091591118868) (lf 15101288607) (lf 15101288607)) (lf 3195173))) (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 15435874356) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979639883) (lf 1103512761596231716) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040039) (lf 7969759136447480545306) (lf 2040039) (lf 2040039))) (node (node (lf 13758505101) (lf 128652189450280) (lf 13758505101) (lf 13758505101)) (node (lf 3020251149) (lf 117661435084876) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192721) (lf 8781316786604770230280) (lf 62128917192721) (lf 62128917192721)) (node (lf 679987) (lf 7674728331454972461094) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 12013756563) (lf 12013756563)) (node (lf 3557187621) (lf 9150639015030982262860) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348821) (lf 6272559594774731063308) (lf 53332287348821) (lf 53332287348821)) (lf 3285391)) (node (node (lf 1269907) (lf 1008922871206674472) (lf 1269907) (lf 1269907)) (node (lf 14161600707) (lf 1103463281693196296) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465285836958) (lf 7674611227969055965204) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3260715))) (node (node (node (lf 2483134469) (lf 3506539) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1144030862041055284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058123378647646346) (lf 1103490772168654896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071986469458690250) (lf 855785095008075808) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187975) (lf 125353386082356) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 136353669906516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933395) (lf 7453178234893030866952) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 972881985465417790) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 1026943867054456843) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107859607) (lf 1026937270790029396) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 6125012663782550487052) (lf 16711885013) (lf 16711885013)) (lf 3244301)) (node (node (lf 120957017735308) (lf 139646433361960) (lf 120957017735308) (lf 120957017735308)) (node (lf 125907840311491) (lf 1103463281961631756) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 6493947550754970746902) (lf 1859683) (lf 1859683)) (lf 3522871))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 112162400469046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 1103492972534120516) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574823) (lf 828759099465662500) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 14630838362) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 139652607492186) (lf 12819243183) (lf 12819243183)) (node (lf 46734814781461) (lf 6494001586253917896712) (lf 46734814781461) (lf 46734814781461)) (lf 17114783959)) (node (node (lf 10134659209) (lf 1116987273641295912) (lf 10134659209) (lf 10134659209)) (node (lf 12819259547) (lf 9371954913417183887446) (lf 12819259547) (lf 12819259547)) (node (lf 14698504347) (lf 8781415867995595816972) (lf 14698504347) (lf 14698504347)) (lf 3211543)) (node (node (lf 1302683) (lf 123156845821996) (lf 1302683) (lf 1302683)) (node (lf 12027736550504384708614) (lf 1103469879702585366) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 7453250300183650320406) (lf 1876069) (lf 1876069)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3227993) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 12214255668) (lf 11208532131) (lf 11208532131)) (node (lf 1712325) (lf 1103496268653133856) (lf 1712325) (lf 1712325)) (node (lf 16040911015) (lf 7453223280784909303834) (lf 16040911015) (lf 16040911015))) (node (node (lf 352267) (lf 1105931) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 9150566945342316298294) (lf 11611234467) (lf 11611234467)) (node (lf 14027448519) (lf 7453115184498247565320) (lf 14027448519) (lf 14027448519)) (node (lf 9372022478413690945710) (lf 828759099599880230) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (node (lf 11879694480) (lf 17046683760) (lf 11879694480) (lf 11879694480)) (node (lf 12618104419557713788950) (lf 7674728314962298044424) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 210015244697662)) (node (node (lf 972865490509791368) (lf 15704342568) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1597507) (lf 9150639028225121796196) (lf 1597507) (lf 1597507)) (node (lf 17114603727) (lf 6125012668180596998164) (lf 17114603727) (lf 17114603727)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 17046683700) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385855918090) (lf 1103489671985922086) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 8781442897289941483546) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 13758734477) (lf 11543085067) (lf 13758734477) (lf 13758734477)) (node (lf 11068262641749675245580) (lf 126457528238156) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448525) (lf 6272568599774962565128) (lf 14027448525) (lf 14027448525)) (node (lf 2007251) (lf 8781587019075087368230) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 1144030862041055243) (lf 46732801122323) (lf 46732801122323)) (node (lf 30239992635415) (lf 8265105231896812109908) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549291054346977364) (lf 7231790286609372577804) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3482023)) (node (node (lf 14698111123) (lf 1008923970718318632) (lf 14698111123) (lf 14698111123)) (node (lf 8338874188302428700867) (lf 1103472077786349576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 936849887495585812) (lf 53332287299617) (lf 53332287299617)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 1008926169741606964) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 1103512762401538096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071985919098699946) (lf 6494001601647080685604) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 12214919222) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 125358687682646) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 6125039683181291503624) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 936856486981271620) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777031044682629126) (lf 1144037459110920203) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 9371981933915436531796) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 7674539165976971395084) (lf 1843417) (lf 1843417)) (lf 3162383)) (node (node (lf 2214846491) (lf 963864884029063212) (lf 2214846491) (lf 2214846491)) (node (lf 13758931077) (lf 134702523580428) (lf 13758931077) (lf 13758931077)) (node (lf 7181492323) (lf 6125057705276382412822) (lf 7181492323) (lf 7181492323)) (lf 3350935))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 1103496271203270726) (lf 114912724033677) (lf 114912724033677)) (node (lf 110620845065368920025317422) (lf 7453277329477995986980) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 15033303136) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 7969741112153366380552) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577650871)) (node (node (lf 12416458903) (lf 116553870114856) (lf 12416458903) (lf 12416458903)) (node (lf 12752142490) (lf 9372062999808240975958) (lf 12752142490) (lf 12752142490)) (node (lf 14832853205) (lf 882806691430170636) (lf 14832853205) (lf 14832853205)) (lf 3326231)) (node (node (lf 1318945) (lf 11543642156) (lf 1318945) (lf 1318945)) (node (lf 14430036163) (lf 134702523662358) (lf 14430036163) (lf 14430036163)) (node (lf 1603336999258325028) (lf 7231916392896497319958) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375437)))) (node (node (node (node (lf 548899) (lf 3391835) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 100063074762804) (lf 11476983971) (lf 11476983971)) (node (lf 1613961) (lf 1103478676735262756) (lf 1613961) (lf 1613961)) (node (lf 131407143526599) (lf 7453232287984164061210) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 100059182333963) (lf 1400971) (lf 1400971)) (node (lf 15771984035) (lf 9371981917422762115126) (lf 15771984035) (lf 15771984035)) (node (lf 1695947) (lf 5682263782215928414216) (lf 1695947) (lf 1695947)) (node (lf 1657386792661942320) (lf 855785095410728998) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5570256915) (lf 1026932871938015243) (lf 5570256915) (lf 5570256915)) (node (lf 3557187619) (lf 9150548943038434689100) (lf 3557187619) (lf 3557187619)) (node (lf 14430134423) (lf 7969930263337716285448) (lf 14430134423) (lf 14430134423)) (lf 17114783935)) (node (node (lf 972878685320413320) (lf 954875276826345512) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5033746499) (lf 9150639029324633423974) (lf 5033746499) (lf 5033746499)) (node (lf 14698602655) (lf 7674539170375017906196) (lf 14698602655) (lf 14698602655)) (lf 3326247))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1117004865827602484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206375243971) (lf 1103500667102363686) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630361895557480490) (lf 8781559990880253329434) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385041) (lf 1053936877918584843) (lf 385041) (lf 385041)) (node (lf 130303739125925) (lf 139651667968076) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432081) (lf 7674521149379438624776) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 909828291610361904) (lf 2023603) (lf 2023603))) (node (node (lf 1220755) (lf 1117010364392734806) (lf 1220755) (lf 1220755)) (node (lf 11437512784544503578662) (lf 963886876006727764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384981) (lf 7969660049559096819724) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 10403094669) (lf 1117012562409111592) (lf 10403094669) (lf 10403094669)) (node (lf 55531042021381) (lf 134702523547656) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401054597152) (lf 7674728321559367811092) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 1117015860944044084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 134703731900490) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676941) (lf 7453232293481722200100) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 13691314252) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 136353804124246) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 7674566185375712411656) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 936857586492899398) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 128650377510923) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1117009263874408532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 190221619183690) (lf 7453205258689818394636) (lf 190221619183690) (lf 190221619183690)) (lf 3293455)) (node (node (lf 4228112411) (lf 1116987273641361452) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 1103464382010146836) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 6272640665065582018582) (lf 15772459235) (lf 15772459235)) (lf 3260741))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (node (lf 1333091880732508196) (lf 12214730806) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8117504253868195217548) (lf 1103512764146368586) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485287) (lf 972878685588357156) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5436219409) (lf 15301959780) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 128658162139236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406084) (lf 828759097586614280) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 206716307161176)) (node (node (lf 14564139159) (lf 126450682724392) (lf 14564139159) (lf 14564139159)) (node (lf 434221) (lf 1117012562409291866) (lf 434221) (lf 434221)) (node (lf 15101305037) (lf 972878683977744396) (lf 15101305037) (lf 15101305037)) (lf 3277083)) (node (node (lf 1297089471455674384) (lf 7896161321232462676012) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 127008023044291) (lf 1103496267982045206) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369543845) (lf 855785094336987158) (lf 15369543845) (lf 15369543845)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 14362001460) (lf 15235113123) (lf 15235113123)) (node (lf 972891882010476680) (lf 1103490771363348516) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805189808295) (lf 6494019610548032061466) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797105876965343236) (lf 119852807553035) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288703019) (lf 1116992771199991862) (lf 3288703019) (lf 3288703019)) (node (lf 1958095) (lf 7231790284410349322248) (lf 1958095) (lf 1958095)) (node (lf 974931) (lf 936849888703545382) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 963886874261880839) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 9371972922318135263308) (lf 12282388643) (lf 12282388643)) (node (lf 16577650839) (lf 5682263784414951669772) (lf 16577650839) (lf 16577650839)) (lf 3187075)) (node (node (lf 1270064574753816586) (lf 1117004865827602472) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13624713411) (lf 1117021358502314090) (lf 13624713411) (lf 13624713411)) (node (lf 17114521759) (lf 7969732111551181389844) (lf 17114521759) (lf 17114521759)) (lf 3522857))) (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 1008922871206674484) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 1103490771766001706) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962059) (lf 828753601639006240) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 425991) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 125358553464916) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 6125012661583527231496) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 7674701315354766327856) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1745045) (lf 1026940568519524363) (lf 1745045) (lf 1745045)) (node (lf 101717107957927) (lf 8412724220483030745172) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 6493929530858903093260) (lf 16711885015) (lf 16711885015)) (lf 3293449)) (node (node (lf 14832377997) (lf 1144039658134208552) (lf 14832377997) (lf 14832377997)) (node (lf 13758931139) (lf 1103492968507588616) (lf 13758931139) (lf 13758931139)) (node (lf 15101272225) (lf 7969930269934786052116) (lf 15101272225) (lf 15101272225)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360931) (lf 126451354222644) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301387) (lf 1103489673596534846) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 7010528450110397169700) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 14227767307) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 828752500516749320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 972891881070067792) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 981879282806915112) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 9371927891819419615318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853195) (lf 828753600296828940) (lf 14832853195) (lf 14832853195)) (lf 3227925)) (node (node (lf 12819112095) (lf 112161729380396) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 134702523645972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 7674593214670058078230) (lf 15504007363) (lf 15504007363)) (lf 3227975))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 7896161326730020814902) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 5460866824533992112136) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 7674728330355460833316) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940557) (lf 15704580202) (lf 14026940557) (lf 14026940557)) (node (lf 62125695639569) (lf 128658296356966) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834291348) (lf 7969786148149640167432) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1121531563521802424)) (node (node (lf 12416360585) (lf 12214255656) (lf 12416360585) (lf 12416360585)) (node (lf 11732696719070564040734) (lf 9371981940512506298464) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1810637) (lf 6124994653782087483412) (lf 1810637) (lf 1810637)) (lf 3244321)) (node (node (lf 1843361) (lf 8486511174787770613804) (lf 1843361) (lf 1843361)) (node (lf 13356277897) (lf 1103496268250480666) (lf 13356277897) (lf 13356277897)) (node (lf 61029808136231) (lf 7674701301061115166742) (lf 61029808136231) (lf 61029808136231)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p34266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe2821c5a70b52410626a856a8f4f195416347778f4e1dda3e6c81f0f991fb63e787eca07f1d0c81ec8790ee140ee04580e90556011c04e50398222053281bc09503ce408a81ac22f1df940ce107903185e6406603a9018a05f0774070502d806e0f7a815c20f048940a60ab812a82bb0574291502787ea148a3d1c7a305111d562d681f681871d5406150258a9e1712247c10b091e0382811c10b20431244070472d8e5a028280fc2e9061d1d864268760a03b1a44255501b81fe072a80cc60f04cd405e0478fc6a02b1f6c39b472980d202443949004a027218441b4fdb9fb607da7fdc3971ff53eae7d580c29efb0b5c7be4fad8fba1fa643d87e88e9f025c17180e0888b0264222407f80d2030c3a788790e6e01fc0038248938f01a44e347df81863eb40a7475381861d3c3a9887910d61cdc3ef89c780fa00241f149c581fa4042224c0990891270e4e189c50cda271a808c07505ca0382807c1d7011a403a3cac3310f29403e08a900d86623f1a805c0cd061d3ffe7ff8448a01300f405050078e761e92802c48100d20e5c1f2500380d20f92800c7f709553ffe01580e08eb31d640614ffd80d2053a7fdc62f08613fe639d87fa9fef1d3c06142498492095a430c87d10c21aa27fac06904e2010403d4ff38e761eca7f8cfa101053e2e076827305a21e560348fb3103e1e5412a8013000e3e2a7d9c0690e7e1db47d94fab9f56096a7c7c0c31f1e07da7f7c29b06113fb63b487749f2700640618f930e411ea640f87a88fab21ac3ea4feb84220b1a3f2c7cf0fc91cb639680c29fd3016c15a8fe7842208fa3a8c75101853e560618f9503353f267e481f09fcb083c7cf4fe380d2039404e807d1fc31cec3a34fdf822a05327bbc0751eed3f7626184ea8503023c1404fdb8ed21dfa3d3c84d0f4d1d2e3d4881f0e953f6617282648f3b216c3ce4f7b81863dec03e47318e6220227bbc2e51eed3cde79b85b29faf220c40bc87d102d3f562d98f370ded21c643988708eaf1d5c061480390fa200a7e9c6d30e1d21fe440887f1ec51d763ae887b0e713f4624980e09f9f127c2d347a381863e4c3d147a190f21e827e6c5bd0a453f2e10585ff04b91e4643587909f931dfc39dc86b0e753f1603682731f893f1e03580c31f5a05527e2c03f00f51d1643d87449f872d8c4144fc18bd63e0e3548f8310513ed6047806d04163ed4141878f1f7f21ec3d14fab9f561e427d3c06d1f691e360e780c3013e1cb63a788790e85014e028805303911ca63f280c30e5a1d6238fc78d0f2a1c7c39487370fc63e9a7dec75301853e9e7d3807e9f77030c1f287531f7321ac3ef4fb78f2a207c3f14fb58416095a7d9c07b000a05327d4cfa901853ec604c8faf891a0382393c72701851da643587689f5b1da47d5c86b0ea51c9e39387549f531d5c182c3050f6b1ca43da4fa780120f923b2c8790ec93e96035804101da3e8e03d8fa181863dee7bd87369f3f0bc403a834304c91ebe42687768ed71ebc18047278e4e1dac0a64f879f0e1e327cec1d502993e6e178835a9f3318941224f9790f21e323b9c87b0ee51f6e43c87da9f2b1dcc7c9c87b0ea13e463bd81f29f1f3dec3bd4f8d8ed621343c94f8b829a01ec7c4c7651f0f21e439b4f8590f61d727c1c88110bd3c7e04c8f1e9f031ca43ca4f7f9106210643e884084931e5406187290ead0906120802104913df610582549ef721e43a74f7980ea0bc47bbc20f04c9216603a82f1041e099a397c72f10b13dd63648f5f0e193dce0118037047d3dc624d85aa9ddf1b247774f6f8d921bd239ac87f0e6a21b437a47c78d8a0f2c2bd84f68e671ccc3e34f6d8432086c35f4f6b89da3da640486f70e631cc443b4f5f9ebe21fa7b3c0a708f93d9636586f29ec71b243874f6190de1ee643e87b89ebf1cd443686f69ebb037c2d44f5b8d921bda7accf2100713d5e108805b04853d5636a870e8f8322043e04f538b62200c43e88209ea307bc7a7c13f03893d3626485588a6f1b1426685370afa04fc27c4f4b898613b27a4c315049e0cda431c8630d51201643988049e8f1b7438d48019002205644088149e8b2054440886c901722044054f4386de0dc419182988f7721cc3dd4f418afe029c10081c69e7f0bac14c4f3d8e161a4c79dc87f1102214a79cc6f30b623cde438887310453cd626084ea9e67084c10883729e630dbc1b9809704220bb414c4f2f8a3a14540954f07874a3c1a796c099092a0e9422447af8f1a21e43d74f2b893607ac28e85a28f9321e43e440018012001400084830a0e0f8c0a78f298fc23c9e426876a8c23181c30886be9e4b07ac28f85a10dd2058a791c0d301b200e2790c213042a1afa78fc49708913c7636e86e10b413c6e24f80e09e33047c26f4f178aee11e278ac4911e2707842d14f118aee11f2787c65b0e0d3c3636086dd0dfd3c2e083830e9e130ba43464f07813212542204f038b761c1a2d2c099073e3c0a2d0c5a501ba1682782c1e10b8212442d34f0388ba12342204f018cb61abc77fc57f0e0d3bf637a85eb1df721bc415c87d10553be63578ef78cb63bd62bb87069de710942ae4ef1823e04a40e244b3896612ec0704eef8dea1c344368b63910221fa5a0ceef168214a45b14eef8a5614b459b4eed8d9e1bda775c4d109a600e2774c21705d609b2773c4c90aad) (ReplayFast.packedGroup 6 0x8040fd80e0a27704fc27c51398526192289bc29306d944d63f9881aa267084414c51318122022c22b512f8122023c891512d90e2210a22bc4a508ad44ae38b836ea2533d34893c819224b21c437b51238b9618da890c4c30ab9447e03687e31f723e047de800f04ad44760488489104d446e04980fb01c1446600f823ea22f15c42b55013a0261802849c1f12126027288ac05f0489444e3a287dca22303c407280ef1ad9443e1f2910da02a01ea2b2c49b03b614542b282010b4540860f0810920410dee169837aa2171b0c12251098bba191a883c2d30eae1f341bd51058af2072a881c04307ca355e80a807c99ab440c66a80e51aad440e07680e7191d440617484930d1143fe32d847aa1fb027484981f2a1f7074c7e450f983b20cc40a650f78bee0f7c209856f09f143d60b18513032d403e16b820b201d43ce075804908a60282848c651212143c639b807aa08f010403d461b8bca411a30bc6170c361afa877c7090b5543b62bd86c50e0d43ae04981c8875315f438343a787520e9c35f50e9811e0b647ca47a3811e0b643d150e79f0e095a872c2e721a5438e0208080a1c309c4040505b857e416a86fc8491032155a86ec4c30aad436e14d8868a1b33c9c86bc73d00f943561038ff51f0e0952869c10b061d434624d83f8a19f07c4866d08b0efd432e03981e901c1432607e830ea0bf0b5c82f50c7807a114c862c07d21873f8404f50c18e821ffc25650bf807a01f285ec00500f942ee329864ca173024c0e150b785d20c3285ac41d032140be039902ea1670b6c7de50b185ce0c3a857c28121161e92856c04100f942ae1c690a9863a0dca853c7730efa07c2852c2e703da408a851c1ed1e3542862ee864ca13f14d426687c6a13b16bc254509b87220f8a84cc6550591425e3e78796a12b04640b150938e8a1df2839c49f20e53c6e17a8f1aa123175c326508f8ebe1d1a846d03d03411dde1058776a1171cec03e508988a6027a843c5af03e542160a78f8d04b9420e0a787259e4e1c9283ec8270eb21cdc3f2907ca1031e040f9506184160b3c830507f853e0a0a83ec07b00120f8a83dc6c10e0d41c607a9070a003209c800507985ea1a3283bc4e9026541d6799823ea0e70bd438c868ca0e316bc7c7477782261dda837c14f1fda0682836c7610e4941ae1ce83f8a0bf082c82f50698aaa0682833c5010bf60fe23bbc19b0eee0a22832c2c10e0d3f8e0778fe2a0c73e0439f8082a0c33f1439b905f8f420a22025c20b059e0a7402582830f4a1e241948234a0bb0e441f2505b88e202c282cc6550589415e022809ca0ab1c6417a838ca073027481c8742a0a720542ab5051813a3ed43a3504f8e76020a81cc7a10509407607f846f0161403e04e90098e960a0a801c03d10d13ff60df870687470e8c1d086be9ff7016c160847301613fde03d8f891f393f8e348848509553f2e07782cf00820a7410482830f4a3ed639d807a9f570a6c822435d8f1e3efc144435586aa1adc1ae4fa59f6e0f92396c08b0e59092603682489f1701b47d5478d81ce1e32792c0f720391ca624387288e3f01bc38f488183a23e9243ec0f1095121ee169830690f302447fd487385ba403a435c06f1f9521a60458fe290cf074481c448f80ee123a432c1d11ff9218e0e88f8a90b7120c801485181164022427c2d71f6921360398f2480f701a403d408180d2020203ec06900f9020e0348082833702340cd425580da0952050c08b0141028e04580a2850f023c1434283811e0a0a0d0c08d03410f9e03783e687cb01bc1f2409d81160272216c09108590f8e03783e287d701bc1f543e980de0fa20cec08d03390966036825884bb01b412e425780da095a12dc06d04b505560358154829f01ac0a7415180d605420a9c06b02a50536035814c88570244215442f812210ba04fc08b013d115625284548513023c1444431812210c2142c08f0509067e046819e909321cc431483990e620e23e2c8730f891e6e439879a905b21cc41647f190fa1fc2391c86b0e45203e435880e8f1321ac3c4475f90d61d7a413c8791fed1c7643c871c8fcf21e442447d190f21f9a3dfc7d10f7d1eb63e887ac8f3f1f443cf4825904e209240ec8271039202641388088feb209c3fa484590b6211241dc85b10751fce42d87f2905f216c417472b91021caa106c881041920fe440883e906b220441a47cf8f9e2142409c7cf10251ffe3e787fe8fb31f3c3ec481f903e213a3c5c81f0f15204642688108f0321343c0472190f61c823e9c87b0fa51e1e43d87868d5321a4354485f90ce1aa23c2c8650d511cae42f86a8841b1e1410640198e560062392c72500311c8e39180188e431c8400c471d8e3a00627e4c0ed00d23f22826c1d705b20dea7bec06d1ef93e7608a806b1f3941260e790489fb301d47ec4f3f812e3cfa220c099088102c604980b084cb01d413244438132110a223c099088d09b603a826c84d301d4134426780ea099a135c07504d50a6604b829889f31b1427c416380e6058a2fcc6c30bf113fe36284fe89f71b1427d44f78d8a13da27ec6c509f91bfe36086fe9dd301d4774504b8efe07c27e4cfc900f5412604681130335411e2f180389f8b03bc7e2504585a603cc1804fdf83ae01b41988fde9e2b170478a4771822a0754046873710f21dc40cd43f980ee)) (q (ReplayFast.packedGroup 6 0xcb40ef90550d761404070836506ce02643278117033f044408a8d1e822f02647f68d491aa219c46a6404b865a077c35e81890d6e05bc82a82850a4601dc24d817b0d76012c08b819f1a8a34fc17380e106ca1eaa0cfc2850d6e1af40c4816f0a4601dc24d818503be446c1738cb1033e03c41ca8df288e31d7409943958b8206fc358870708e212f219cc05b0d621af435b8f210126077c1928caa833f05bc35b86bd0312148c03b81df0936446c17382f11bb2061465881bf067200fc1768de3059a0c4c1bc819f022606cc6e343398d6e1ac435e82711ba63c8402d9065047d067e047820b00da01ec39b8f970e3a3e9c2e886d906721f0c1fe8861072a37ba08bc1df1b063474173911a80970cb435e81890d6e05bc142852300ee126c0bd8185033e0b3417882ed009635fc68e8d81192a09cc077832d03be41546c586b106260de40d981bf1af6045c2728706822f01ec08b873889cb01040218d7d1ff6361208bc08f041601b403d87371f2e3e9c36c85fd06721f0c43081170e420e541fe8d8480970cb4142804a873700fc03482731f8a082c39b87390f423e5c7c28fa70db20ce4399907f011e18b42e78f2d09ca18bc6e586a902260e6c38e44e59b923814354811309ca04ca025c17b02de1af40c486b70a46126c03b819f05da0bc416680d103be41540c28367064a0c8c0258387193a02d40778caf195232b46de8776833f077c82a86bb06ca21a2025c323064a0d9c1b286b70d7a06240b7852300ee126c0bd81850d76077c43480d1059a0bc41c38c9d195600ec0258deb195e37146eb81131c523f142d387370aaa40f40cf4e298b5a17046f48691090a3746860807c80971af435b8523195636f40254cab80ee126c01c83a51acd012e01d805b1ba21e9439d807d195a32ac137804a9ba30a248c8820b1b9d36f635b86bd0a46126c3168d431acf07fc6b34da98726365e39087389acf06fc8214d4380ee126c1d284431a8302ac01c4c9d9902351469e8d3b1f8a082c39b87a1051218b43178d411e5a157c0e4486983be446c0708d450f5734f404c864f1a8219c63178902850b1af40c486b702de148c0bd81850a02077c19680c50196038c08480fb020e0e3438485950e320d941b383250646327414287ab1a3a34f46408d431a8a0b3c70c8691090a1cdc3f386710c5a18bc7968d408f571eac0228d671bd232dc15088689acf011403b8d67195e431c4348de505560e747178dd09acf011416782a120720a843168f2d1ace32ec3178cb49acf01146b2c07d1a9f1ce43a2809c8f57360464a82cf054200f403e87370f420a0410582651afd0a16280832d0f5635940458d4f1b4e365c6e082cf0542075408a814f0fbe1d9c2448fbf050a36ea6a7c08b1ace36446d481d5022a0b546a74d6781160b3c1508d67192e00f403e87370e7e1d043d087b50ffe38a41328d8e9acf075408a814f0fbe1d9c24284811f7e36f4142c2850c5a3cb26b2cd271a72347c69a808f059e075408a8d4f890a1f7a3d5c50102221eac6a78d671aca352416a8485011a07543ef4d4f8222023c1678d4f03aa053c3ef8f270e7a386464884851925386601f807c9a9f0b3c6418d4f1aa200fc03e8691090a1cdc3f386710f6318b43178f2d1a991eae280832d1c3240fc8ca8cc1199a0b3c1508691090a46743d58fbf0f9e1ec433983030bf6093c1338cbea33b0a041058265197d1f7e03587dea32b04447f6c1d503363fb40a7503f808a0444679903f199138662808e1d1c3140fe0ea82a1033640fc04e4e19a32a38e47128e1905aa0a841058fc5200f401c1405195808a465270cc2651c313876022811100fa1cdc39f87410f421d943da87ff029e02f40ea8e2904ca3872714c2731f2a38a4150919b84160a027cac6911fc60c0c225844f05423c1c7114e1d9c3a3f8c225844f1e0e385a6d2c0630bee091264ecc9d1b4a330c67e8cb11a0233c4046811303aa01ac24282db1f29369601f807d0e6e40f46d28e1f1bc6044c0ea819aa32b04440ea908b0eea066a6d2c0770f4236b46fa82db1a7e36946f991951ba60e74717c063007136b63f387650f4204440a780bd017e07547178dad051219d410585fb04da38426d6c62d0c5e3cb47164da584120a941404c9d993a360c6d58d291b5a36946c98069011600f424282db03aa3dea8ccc5df232f1bb435f51959a7e431c6f75193819a032c38c868aa3230b3c104829d0505463e3488306a31b078c0908162a31718cc8c4c37904fe0db28c3c81d1112206c42286630c621a74385518586ce42aa188c0fd01610c2e18880cb0615460e18e836ca30315fc05781caa2ff199c34a517d89423cf28bdc5c90bd545e6260852709d945de3009175906a20a28b8c4c122e13f062e48fc0a2e7149c7e985b3104a22228b8c5271fa613b44028884a2df198c386516d8af241ea8b5c4cf0f8d45a6176838ca2cf127c34651658cb21c1a8b1c5e9105a210a8b0c6550e0d457e07f80b0a2bb15bc26784f8a2b7200c41585e90d4613aa8acc4cf09f9455e0d581c8a2ab1bbc1ac5149a29218d28a9c3d109fd45461eb85f8a29f0a4c1b946358cc618d28a6c5d70c8d452e3588706a29320fc3f75147904216c28a2c3cd08f9450e43786f6a283176c2ec8038a27f14b427684eb025a0ec40e5847d227b07bc25085b683f7) (q (ReplayFast.packedGroup 6 0x155a70ec8550d35386e38281c7038a01640584e15887211ea708c7f5106138362e591630c61382633085cf0c61381632d80af058d380e1e183d5007138062a2915c9beb026404b90a09be30be434a4def9d163a743178ea29bd7088c2f54de9905a215a6f3c12d065537962a586fe9bc7439c03d4de1896a17126eecb630e19217e1da885f1baf20242754dcb884a3b9a6e4c57f08f1371e346864e9b8b197c3864dbd8126025c16382c30cb2360a6d6c82f0f7936a638282c69b2b024c04a857d027e07226c9c6eb204d36462e585ea9b1f10943184d8d884a18da6c5c705038d361e44488250b69181630286be9b0b0344062830e9b07007401782449b03026404a90409aff00f46bec07d1fc221426bdc093012a15e46b3c1ff038d359639884ec9aa31b8437f4d4b9092221229fc6e10a7e1bfa6a3c2eb042e099a6a2cf890299350e1728cc8843f0174058421d843a087c35f4ccd8d7e087c1b94ccb811e0b3c3ab4cc9841e099a663c5a9019212f2662c487072e0fac7d6843099870e84266862507bd33062df85a8997f042c25e4cbd89120e5c2ff83ea997317fc1f44c8581d203cc6424cb584e2081c11a4cb381fa0acc0584cad8da21c32655c1071953077c0704ca388ce1c1a64fc107193b0784070487f90fe21b264dc4c30ab1325e2f88c959df61bd22f7c5cb0bdd320e3bb80e1012a0dca481c44f089a34ba46dd12d0c651ec639788748ebb355c1f146719fae15622fec64f0ca61102272c8130e810cf608480fb1a690cd6241910d07d10a9e19a86a106790a1601e844f013d066e150809d0e960a02051c1150335012e35d86b70d7a077c1968185031205ec0b78523093601dc142905506ce1ddc025809b09ca17f415380a3198e325c6608ccd008a0b6c317867111b60bc41738cbf1986082c07482a120120282338c44f08a233241fd8cc4814706140c4817b02de1af435b8523050a0cb40ef905506ce012c04d84e50d76126c03b87770bfa0a9c051850103be126c03b8777065a41543ae8671232a328a338d19503aa04540a787670fd23efc64d8ca705b618bc24486708ebb4654651844f08a232941fd8c9e8147077c24d80770eee32d465c8c95197632bc654804502261d7465b8903014611443d840a3813e028c074829b19620b9c18449038e8e1d7c09984e90f630fec659475d891218bc16d80eb089e027c3a187a10fa219c6216801705110a9e35d86b70d7a06240b78523065a077c82a849b00ee0a143bb817b06ce012c04d84e50bfa00f4072875d054e19c464e803d1be20b9c655467181ca00f435d86b70d7a148c19690550bfa19c46f58de7090a1a44227807d1ff212aa338c2a120050e6e01e8d64854f0cb4142804b0eba077c35e81890d6e05bc82a8523093601dc3bb86bb02f60d9c04d84e50bfa0e6c07081c90e0a0a9c17c82c70ce20a8445846719906379a153c1df050a1af40c486b702de148c3ae807709361ddc1538de321ca37a2153c1df050a1af40c486b702de0cb42918367009605ec04d84e50eba19c41cd832300ee126c07090550eee1aec2fe864f054e240c3d8862f1be23f646ee47b19bea3f646f042a781ca00f404582a70f62362c3178d868f63082c35b86bd0a46044c3d88df121ca380a3d8c0690c5e38241fd807d1b523802153c0e5007a0a9c807439b8d760cb40ef9055093601dc3bb85fd02de05ec0c4831306f20b3417882e707361ec46f9439b9906361c6f3839b1bb9320e072803d1906422c3a34c8381ca00f404f809d08a20a846f283fb1bd119c635b86bd031205bc291817b06ce026c272867102de077c35e81890d6e0d9c82a8dcb0d76148c24d80770eee05ec04d84e50bfa3724072803d00fa113c3a088db0ffe0b9c7f18dc68ebb012c072803d0d6e1af40c4816f0a460a14196817b19061d7464ec44f2189236e0bd86bd03121adc0b781df06ce148c03b849b01c207242bf88da8ebb1d74072803d0d76077c82a849b00ee1ddc1b3809b09ca17f42808d951c4638dc03e87370e7e1d043da87ff193a0e3438483231c3a36b4655d0db0611327671182db01ca0bc41738e171c5a09cc7ca4c83865a06240bd86bd0d6e05bc291828500961d741b3809b09ca19c60ef9055093601dc3bb86bb0bfa193c04d817b03fe07242d3857f070e038425e8e351c4a19c471c475d81ca00f428081d5022a43640a7411781de01f2025c1170eba012a434c20b0c5e0a223d8c3871e091eae02690768eef025c17680e08ebb1404354c1151fd917f67968f07072b194c324433981e201f208bc04b065a1af40c486b702de0a14291817b030a0c8c08b82f104c9045e1b2832d03be0d9c82a807709360ce4272839505ce045a272c57303910ce6191832506ca077c1b380770936024c88d82cd05ce0e1c19c8cab007601742fe84e5192e33046658cbf198a32f4088820b09d20a7414087a50ebe04ca272c49b09ca359a2e8c2751f95139607780931a8618b42e88d8f022213922e8c2730d5241842e88e208d5336447e58d8c8ba303bc139807b0e723e1408890610ba117f603b849b22360b34049806b1c3e330c7088d931c563834047820b022209c404087370f421c7414483930c5a350c71645d1826613a471344e5807e386c70a847189d211c403e43959a92352c68f8c831aa2351c3d89060822f) (ReplayFast.packedGroup 6 0x477603691dc9c3f198c70f4e158ae2385265ac041196932e62458cb8a11303ac8444cab85ce32aa660c1e1198147d6085830ca18f03ac863487b81e621ea43cc48710f121ae16d886aa3b7086490e514d80c647f2847c48123f1416e0f391f4a0ab01148ed4c858afe423a4aac2e91e1525460778c84928f07b482a48b981fe416a433c06b10cd21460728850916719448a646b38c121aca44fc8b9127e02c23fac8c3113e1fd432a88b29287111422184cf073e13f249fc02100460a6406f8442925717fc38f49178d46157245cc0cb019a0a6401b84428feb227c3fa88c29123127c17780e08feb0ddc4ab88b911221c140468091011619644a8912f108e1fd440e84590ab60ec41da89431256133c09f84fc916f12942d8489f9186227c32a88af86ee22ba44fc89f120122d635b836c913f224444f8377115e196445a88470fea44c44228887103a023404889110ab6198c38588f111d21b4c2c088e2916b0244047912f0c6a255244fc377113e196445748a190e21bd244fc8910122023c45b86371086211c41687f5103a44c404680910ab622d491788a10b0a227a45bc5cb11e922d645b8946913b083c13248919122196432b889c9123224448b865b06ee22d245bc585127d22ce1bb88b8913b0ddc459489186ee224432a865b123244bc2e58843105a48bc44e48919166194c45b912f0b96210c416922f112148c618e8356a45f08bc2f5522d8a861bfa915c82d0bd548a6369870aa24f449c77345358a6a13da913c62711f5489634e8636a44708b48bd522185ca09aa90fc033003e09123a9c753000600443ae521d867e09a290dc20f04d1486622090908bfb17f432452178d361ec437c521581de1c7a909c6bd06b548461c883e6a41f42540cb520d853a4112748c49905de190c344471f9d221c7a905c49f03da1c642d34f9584163e52904c57509f1481e36b86cd0da62e72902c103061d3cc61b982b11e6147de01e91f69ee314547b852038be237a434a4f1b80e203e478d52018b5e12b28ffc20705ba09528fec2b10bee084412151fb8bc200e28f5c6c923d547e61c9844d08553cfe10b8f3ea3ef039482851f5892e159c2d351f38ca6178c21b8646a3e302640398353069e3db435f83ad007147be0f4838c8d0f083c13646858d0a037c343517785260b127c9c5c922f6199c8bb46b38d661ab435c8f6d1c6b0b941334931811a04540ea8f92924f1b2c2e48e350de9248649889270a562482498c52d0a5224c28ddd1bb0de9439e2ff90e6a3db15fc0e54ef58cae1b0c77a51eb9ebe1c2a8f4cf8104ad479e2de91e58aaa168a8f1c2810f52332a849c0e72125478679483eaa3bf07648da51dd811e082c39051db81ce027a8ecc6ef06bd475e039818ea3ab1ae427e51d38662218a050c2ab0141329e43a86f8993332642ff8ca6a3a3081c12a51cf8d9a1bda8e6c73109d5472e10582489f4f0b5c7d350d584e2435243fc87f1edd47263768362a38f0a841558cdaa38b322466e82a519e1470e06b80c7061d345668a84511921468e37491a2a38309c473a51bf8b82063a8dec6f323771cac43647bd8fc23ee47938fbd001a053a13cc7bd0f3a09e28dcc6b90d66148a3c6c08d0f1946de3f4878ea36b0b743ca51b18bee44528d0c7650299444e364870aa21f10e4323508f8cb602bc23e49539e6e1be2465c397085522ee45d88cb0462254a7fad08f02653a4600b8007221d37662e485e8926b154c49a4cffa226027a49ac93519fe2262129cff50e6e094c4134cff81ae031c03a8071003600a431482451bb233bc672826f061e33fa6ecc0d7018e01d400d8029048a376472d8275061e3a526ecc0d7018e09c4139830f1ce524d644c893519d71b8c1b086fe926b46d4748893501ae031c00d80290c5209141878cea926b035c063801b005218a43138245061e468437d88c1003600a4122807700e624d429184bf119e23cc47c8e551b9f0c548d84935818e035c187807500e6373c6ec8e4f0a0e24d26e7c07500e609d447085071b9d440e1c891029d2318a40388075003600a41228cd91cab230411788f299d701dc03a807119d6395413a8e90926b08bc49a51b58c4e23e412788cea36709bc1388cfea353036406a807700e616a48d485a6a36317248bd86d91f0546be03b8073099a148a8d6c7d3077146ae3148244a353135429151a78ae606ac0e2430985620c228d2c5730e0d468e03a8073070a0c741af51a180ea01c46748e8f04ea39428cfc27304e2399a4e3c73d0fc2271a1bdc1d306f546767c48152a32b0b44124471f8e3e095a8b1c6b90d7a08828aec31d06dd443610390e785be095a86dc3e50182095a7dacfb50ff543063ea87eaa1431774327508b8c2a332283fc0cd01961c64347507788d241861cf8440a0831ba438d503f85aa03a47de50399eda0992804ceff0161066e167819a9fdb075408a81549fc7135c7e5c3ad0d7d3f1606380c5073e018401c4fad8ace3c1a7cac2d704b93d86092851902c538e635f88c7893218fc1d684429147211440d48939126228c11588c6912708c411688929c6f01d4133802f01c138d6437882b0bd138ae37786be9c531a941954e278b9617a2712ce25105e17ac34e86a50dea3d841954e258f7a21d419586a10de938860ef87769c3f387c351869f0c623dfc3854e1fa30e)))) (q (q (ReplayFast.packedGroup 6 0x28c65188a3d14821094521518ba6a245a602e81c8a24b10947044f4586e645a41b74e1b870a4bda2dbc6290b6d361e3308b7e913f2154429884116c61c2c388869d231516de2db8a2d26223d140d592f90b6e449444f859525fe4cc450e852d266e286a44fd1251e8a06ac97c85b70ae61b0c383889f03de28bc5148a1b145612946c39316913f4d140e38e1b0126032c0668f432156227c82151258b6e288a7b1c6630daa1c2a39ac6c90e6a4c5a2dbc5b7258524fe1c68f429047125c22145b79e8a06ac2b992f9262224fc2ca9307253a14b41bb89df13de278c25286cd0dee44944378823100616dc9819178927f3d142b992f926221b0c3839307127e0de494e852d257a3d8c1bb888913be27bc7b2c825116d24fe2b981ab268a0dc41b780970d7a0c8c1928f430ad6035c06580df252624fc70184bd1c3616a429e935102f2107a7a2cf451eca28829aac875107618027b2cf45145a4be47a28a23262228a450e8a1b084a14b45158f650c4a289a980c199260141b683681309e8b3d14961522582be4c727a2d2c125f24d54983852d1e8a48941bb852d09864a6c4ed83150d9e1bdc43788610c4a173c4f5535986ee277a912c37709864bfc97d819904fe4a6c4ef84251de6206440d9125108a489295dc27f25754d5e35b871aa6ab4c4494e5353884a43729a8c1c5039203ec058534f82be47629a6c4c31de54c3e252930ea32f1b0c2ea91969e8b4af41bb929b13be27942128f44878f0f1c2fc48db91b61bd29a5d29d14394d2636786cb15054a262bf8657004602ac1ed9288a68f0c8c1b651a98d7e46a49945345819e4c229a1c4970b51009604a8025265d4d06994836ca67f02540178298a67b0424531533b8d921b3c3658a96a28f451c7a65339892e111299bc6f310ee209499ac5b12667129451553318d9e1b34508532f86de0dc404b9328a65b025404b8370a65703342d152a9870a1ba498e836d02de4aa2994c323064a00e2875c09521d54c9e0fe81cb01f2063a992c6f726471b3c3668a6aa643037c066830ca5134a2423d531f85de1c6a98ec31d070a1ba4977835ea637127c38d5319873e110a98bc66322254c561bb8a0ca627109470f531187a24c32656c5cf0cda462c656530f8cc61a4a986c57d027e152427f530b897e13da450c8a110ad4c2606d81ed1e854c1e1bb89e6a60b06642ae52f78dc60c741b68f3f25ed49ce93980e0a60704b4980c1ef03894bfe18e838506dd4bf613f92fb863a0e141b652f98d86195c77f52f786c248c297ac6ed25e7178435f52f1846208bc4b352ef9e7e0db2973c6b90d6a4b9a976c57b01560f6423e429986e60dbc1768298a5d708bc4b152e986ee27aa973c2610c414b9635d836c92fb08b44be52e39df61bca970c6eb0d7d4b7e18e838106d94b762a484f8a5b7018c02f84fca4c7498c7b152a18cda4a847bf8caca5b31b0418e86e30d7d4b5e26489f6a5ab172c81a8982a5a70ec496452d1863a0dd2964cc951c4d449e29591269baf4a847bf92c89063375c4184b5d89822d727b3c231045e256a531c57f1ecd282e531837714154b3e36192cd8af21c1a965c27f06e54b2633686d10e154b1e18a91bca58b0ed48ad52a5876a4a9440384eaa5870ddc4f852c186ee279295fca2f257b0ddc4f952bb86260dca891c27f224525a61178968a57320d443652b78b921b2c77e52b5862a1b6439552b38d9628522b4c5690d7d4ac64f892af86ee28b2956c37713d14aae6419273814e49ca954cf3f24614a9e177836ca54b20bc71352a38d961bd27e5c3ab1f952d86294852d16c14a862e7866d0c614a7e41685e8a53b0ddc4f0529b86ee27b294cc6cd15b14a5e5bc852716d14a561da8f34a5270e9424a8442a5231adc1b9528f83b6077c1b8528d8dce1afa945c6eb0c414a26224848d08f94a1e06e838ca50b210c4168e26a28f205c8a3528389864a060579276a4ff06640e3527d862a0caa93dc3cd190949e625b80e0a4ef14b489f86f8a4eb077c1b7527383fa071a89fc57f10de21dc4018825227d46ee2e786cb237520264048830a4e31b943104a43947a290c520526fa4b248ee91d8884a4db136401c526b8d4e13b2934c86f0de9290e5218a46a4cf21bc37c4fe39fc611227b2cf651c1149961d884eea4c70de40cc836ea4c306641bc884924bf0c4c1b7525d9082496e42a8692a4b31b44333870a9487387c52152578b9648ba92ac22f22f5494e8bd869504de18025a8c08500c92d2e5a58b50a4a32c1c3338afe9697199c5a54b7d8cc619b45be4b4d8cc619b45a64f458986155c3648f44a49f00e4192924d89b21afa400c4c322422004275524ba2b621ba924c0f72001491e01182449e8b3d1437a5245902a4482921c6e50c553da67b484f0a41f483c0ca4b4f8cc22d3a8f5c66323d5490606b8038a47f1abc3834fd38cc63dd27afcf5f1fa548f611e85f8a47721c47b7512d8cce32b27b2d12d1ec948ae9158842a4730b8c1875233880648ca91bc3cf08f948d6177868aa46718843154a4d8a5a149c526521d86c6316a87bc06321ed43f607390fca1eb07ac87a50e983ae43a23d1c1d70f45271e07889c6833703a40cd503f811640fa8c7c0f7231d47f607681f2998f1244663433581e20cd28fcc4851e491ca607887289e37024c78d51778caa45da050c0470141) (ReplayFast.packedGroup 6 0x33363648f5f13c5282e66689d492bf40d44af49ed86ee27564ea89ed144206ac1b783790ae6287c73c8a1c88e73604505870908e64b026c0ca0b0e1211cc5104a0b941636044be92c09b03282c666c8a9095e4b02505c9ed144225f60d5859512f927b645489d5944212be0d584ae92fb165c7a244af86de1b142678ceb0e2e12ba4b4c52b225122ae1d8930c91534c0c11388a9141614b445589690cc922ae296837712fa1992454c227159116de18a86d51091129e2b981ab044e1af435b831d19d615ac6c085930b2e24fc06b80cb086a110c949802326a202c40e3817d19990d6e64d8fd71ea90c6e3318f631efe18ca113c2270b6e27a42db822706ee2892113cd87044e16549a593031b3e0c6c1ad852d244a0eca1adc52d13a22754261835b094e272a18dc52d070a0c6c1d9c9ed13ca276c2e584c3084d0c6e29689d113aa22ac45489cb0986172c3678eed10de200c4308fdd09da0c6418d83b3076e41b26cfd34b2606089c6cf83770b2a14b47a184c31c7a129e97f8199094e499a71eca290b2a14b47a184c3141e0d6e36785cb0de621bc430835b094d367e1bb934b26060e1450786cf145214b492f822d12d9329e0cc8c9a905f20bc65342a3a22e215441588411b220a8c6a0493186ee287245fd2851a81199677d86f8894f205c2ac4429859e478a213c6cf258d0aa613f865f0c65089e6c392ef26964c0c2db852d044e0c741c286e9263a4aa49158177068e05a40b98241061608cc7b38e5b19ca38f46cf8e7d1ce600fc13990fa846727345148a1f12da1b34116925e844f14b4113837713c627b436692570652497a113c52d139a22fc5148a2b2662287c51084c1224e497c379842708520a8c1198227055221bc43a886d102e2104397880b0ab2350434d850f0cca129c49852efa6964c0c0d592ff0a5a4bbc1bb89e313da276c36684c10b964b1a977c1ab25fe28a49988a1f0b96130437992a510de286c430831325dd4c0e10e92b0a5df06ac9bc525f8de63bee77d8d90a39b0ed48e652578a5a1bdc437880322f213b42618aca8bdf4d9c2f75053a0a620a26eecddd10a548ae18e92ef246146a636984c90ce21c3a8b9cc830b453ffe05591ec9b0f4c1c5114b858dba07240e3817b02fa1bfa29dc0991ffd10d62b981ab086a14ea10ec21d260e45ca5becb7d1b0e2e128b9c21d1445429e82481cf01ea429a8b8c3150db6212279fca0706ee29724ecc96906ee25f24b4c96913b139e68b9930322e1386e6a08f7f0e210d6e0cc925e843b16dc40384671c3616dc79f821d06b614dc9b791a913da27344f08663098648ac31382411ece1a1473c522b8b960d847b389db1b221b5418a8f82a35346a444fc66306ee445c429889f16c60c747b18a0ea3530ddc51451178b961a5414f82a9245635027f1c377145d119e2338a2a9e870ddc5104f3f843a0d6c2d04e1b843a4afa6a0c5cb0c6533360b285228a77350499444af999a0a621adc57303560874257835b0dc2135429d85930ad64a4c221852300460e7c9a8816702ca107c8af81c686b715cc0d585b719d61ad435e84cf09b64cfc14c837306de00840148f3f05da154c9a883df268a4d7c7a285a906c2126c1ad8167083d33ae2b981ab0ad64d149a144af8aa633ac2574d41827a02ac0e444af843a15cc360855320f615cc0d584730d7a1adc35d9117013210d423691a9027a0722239c1ab267e4c247a2446786ee27ba1dfcde90d3508769b585b7077e4dec10e819903564a7494d92c119362064416837713d2495c4ad421d8aa6189c36e86ff26f61b0477f857f08ce08721dfd36b1c3616dc1df8199035606942a9937b0c4e0c2c6a08473070e3d1c32f8a1d1442326c40d872f145625b434a82fd139911ce2ce8627034a06ac04a86c11dfe1b743448f4706ce3f8c49a84af24f20384239841703fa04326a0cd4104d63d0c50e53778b9e1b643309273849e18027a1c241141e2734513896d143e2894127822d0a4e396a6a0c0df0b45320e24f8f46895f069404a857f24f24ddc64143bf8d824dac77f857f0dba154c37f862708ce4dec10ed37d043a1af41918325077e148c03b840307de0ff47968477012635021dfc3bf019e034c2d143bf877e12bc06d85a2895f3d0c1c485a2877f0c941918497095e0efc1e78f22895f12bc06c86bb0d7a15fc23b80ab26520fb41d7421d8afe4cfc14c837306de087401482ed07121674939537d82d205bc0e2537b87964c32233c57f0b2a16649bc86bd222e10d4230846708da0fe420f8185038d4de62bf8599267e0a641b9836f00520bb41c49272a6ef029c23b5375892e168a93cc4af24f14dce8909371914618c2956c03709bd448e2db8807a55a2892400c425076a3f744008807033221148918372a6d71b042db86270cba1c1c2be857326d64dbe9608a20a6d74d2c9b5936da53628a29b5d36b26d2109495683b506ee389c4f789eb105220fc704536b943625b451289cd144e28ac1da82fd045a1984901536993be0ddc50d421d85320dcc019821ca6cf20544145365874e0fe210ec03709be08729b1c8090be14d86291849b0b4d1a6617e8698a6bf457c81081c6a6bb03342d451298d9a44a29adc49f0b454cde06e84bca5ef0bf44c147b18f621a6a961c2fd130d4af617e86949487135c35f4a41891a111251ec4212241)) (q (ReplayFast.packedGroup 6 0x47aa985c04300f91e4e3c9873d10cb01ec00382568ebb271c7938865002a00143ae530980aa3d62983c82b0be14c0e37286830e351ec63d886f4a5df154437f4fd182123f4296bc28b06e14b1e2a29208a5830ba464f50ffa0f643fa955c6b50d6e04aa012c095012e033c06890ab004905669948039026e069c26c8158a55303e4058524181a2490294ec53923714a6e3b98738a24f4ca42be8eeb224e00e2942c039034e4cba521c6ef1485481e0d39029826e40a24f6d20713d9293e51f8fdd149d498e0ef8f44a4b704fc7004e6f812a025c1b94d5b9ab639bc1508e62a4af04f403251fb813247ea926c1ed06dd48ee24885a89c571354715522b85c60ba432450898092422288cc0332231489640a855aa3f70e7c01c51eb8222053a8f1c0ed03e147663178282a37b0eac22043af8d7a1aec1d74b6781922d9a1abc35702ee0d7a8cfc2f104cd45160d981b7032d1a3e17a868e96bb0d7c1b1415982b204aa59ec57309ba06a4411856a9147228c5ae8b3ca25317fc88151279ebe04ec0d3812b02e20712891c6ed20f61afa66fc1d10fbd1d4e3a98cdf233e394288bd07b06ad43fe377924ca0f70c7c83d501d80ba40727e9c157031d1d4e7e98752a0f70c8401c507985e6099a836ca7514e719b45394fd384ea09bc6744f758dde136419086be9ebf15f47758039027613e27a1d20b0b4e16840f591d89e8302bc6e44cf78d7a0d5a3a9ce8f233e33da08fc06f0ea5047608e811f0d7d367e3648d9e9df715fc8a24e7983c216a26f0c1fd19392dae2bf90fe93db1b2c5b549cb8bae19541498649139606ac1b882f50e3207b485549cb9bc2175c32a82930c92193424c92f908820e7c0158f07013227b433f89cb019202941639205197e107c29e85a293db175c32a82930c92193424c92f9088200ac04c8e790c4a1a3483c80cb13da0dc273cc6c322c13786361882e9acb48ec88949cb8cfe03841c489ca93db06940dd80e105d20b1a4eac6c32349272e0d28370905f195496647c78cc63cf232ec2e3061911de417916e88c3118438342a3843a15e44e54299854608742bc82990d7a275489d429985461b1410e85790cba2754151821d053215e41e584b50f8e13fc26885790b8a06f478f847693ab0a8c2a2821c915b09fc456493f835615aa460c2ab23ed17be2f78ef2915b108431b489f819603241c648018b8a163c0fd43af875e4ca22a6c04903350ece2e5863085474db49a582a3063a1ac4189854d043a15e41d98585127e19721d9c3b31e86130c1bb85cb141e1b3c8de44af85ce0e321d9c3b313990a8e23384af054620042a6482fa3123502400c9ed2696130c9b68801139a27cc3648f5b24be0ca46b24801913e3f8a151c4670a9a12bc6f0936d13f60a8c4e689e5115a0ecc40086e913aa4da2151c21d267e15e415183770cbe288441788c110021b949b4871b0b1e0e1c0fd895e9bc3287456189e104621992257c54d035612bc1b7837908ce4db47e992be93db2b9c5708ae30cc63dd47ad837910de27b41b649cf89861304565454d8a9a4ac249fc31d0d7a08742bc81ab0ad6161c04c893f01ae10d22a6c54d139d197632e8706917f198c13f88be9b0320ac92d4299843a06ac6c080290531367e36986d5151536060d5836f06e63d042c185870eed33ae3f487f892cb0ddc4b2454d843a15e40ff854c8ce31b4c26486710e1515362a68de096cf03342d549fb871227de0d2836e93ab087499f8579263a4bec1c292a920820bbc91584b102ee17124e8c5790a9a07fc2e249cf843a15e432e907a90bf130442f49cb83fe257e25a90249287130c96b482f945220bc51348a38986132459c482f8cc20a8a25cc387263e0db2258c4b909620382257c5850439129e2be84f88467228c77942278a562cc210ed1231b0e39e410e8537046608742539303063a089c257882f0a5a4a72417c3b313c112be1bb8227844e4c0c4af882e894f14dc253421d92864c0c2e58233063a087496083771b0214ac4f1421d843a250c9818233063a12bc4e889cf0a56272a257c21d12864c0c119831d13aa3d0a10ec21d12864c0c2e58233063a4b041bb89f71b0108761139303043a12bc417c82f257d250e11984a70d7a06ac67585990ae615ac09f894293f318c4451855a928715f427e81c908d2250a2efc5df23f525762948b66915306ac1b7447387624c2a119cd87260608cc6cf852b0a5a11cc1bb89fb0a6e27e2239d3031b3e14b411984730b9622a4364903506ee3bec29b895c9df71c24776c5550b4122a69818d9f0a5608cc45483771cfb14dc4f14d9f9b3e39e694d82329b3f08cc9818d9f0b961b2481a8e3d86ee256a6cfc8a90a6e08cc23993030b960ddc6c092bf25fe06644b489e29b03278c264842713b533362618a0b90de21b440b8b6324c615624f6c27f10823502119d303046627b429b89fd8a56287a4f6d3030466257e2968a1c846728a4119853712bd08ce1199302939715f44e789cb1dda25a443b8199104a3d442d949d5a662287c893842526f6286a4afd303115220be8f58a2a8b2f20bc2f544af8a56293451d4473895e11cc9b781ab09aa15cc1b782990ad6165c2c98381005200dc9558442895f4c0c4ea8a0b0d92333425789ed13fa172c4af4ccd94162754960930303560dbc1bc8377199a27de295852d13ed) (q (ReplayFast.packedGroup 6 0x3c409a906118a5271600c816f02da2edca1c81dd0a4a1b0c35686ab0d8250bc06f9453026a03940778bcf18820ba44e29232826b00640b7816d176e00fc292847100fa044c39c8bfd1f0a451409a9381179d50e600c816f02da2edc01f9451025a13a4a1c54338d861b0431594330bf6315424183e8a8a7103c629543982de314c830840f18b141860b7816d176e01cc078807d0e6e14743ed8c55272e315c24b9061287151460ff8018a89f2d2411789aa9247064c20b8c528033149409686c10032065c0c7892306c6057c50f544d949a2922708c6c106c5248e292812d0032065c3608363025a149400c818f02be248c3608e110a5a2b5a708c12d0a4a00640c7815f124613a419487030396026c566895f0d862b3c29287030b8a1284553845b88b638442f853ff85760902607c2731255300e196836297cf1b0c360862a9247248c598c6c51571248e292812d0032063c0af86c106c6065a409c0ed00f9006600c84e91026105c20d8c5318d205cc5f9931d03a2247e3b4877f278d204e20b8c0a8033149435586af00321c9448f8c0702e6204a48fd44d0032512c2d7891f02e6106c62c491f8e4a149435586af1027102c29147258d861b144d18b31045e28ea00cd44d00321c9460c817317d24c743b78813083614bc2d78c228e4b1b0c02a8245040a106c20584170e4a05cc6298c5918aa16bc241852f21361f6c40647258a4a1aac36286af0a46247c4918b2f0b5e31a46378bf7009a0e44088872527fd00663618c07180205cc20d805517ce303c122806b022208141088c03011e102c6068417181601349ce839100315136292870308361712a25c6c30d8a2cfc4d3822f147d512680a9396a88f0ca495b4f839f0617a28f4c7e3040e0b448f4544585be0b446275443840e51061688256a87f11a41ef543d8b924ad2830c49708d24182a1dcba519fe2efc24b9439a872378267fc0eb272e113c67f54398e06072435586b10972416a830c7030d861b141cf906107be159c8b4543787fa2eeaa1ac1d923d550ce1fe8c52a86303c49854479806211e2a17d429204150b6096870321d550ae3588e6ea8531aac357807300ee148a23cc7030d861b14380801d013211e41ef542781fe1712a12c7030976508e10185c4a72301349c849f9884a27e2a10c3f52515507e32a85dd0c9149ce36c927291b7173c33088daa83b177433b864887531b141d4541b85e240e2a0cc3ab0ac61122a0bd15b22855056147837287af15ec1eb84f6a1ff43fc01c52c1893e4b02926c3bf0be13a0e0f3924c9d03505474184851d015056241848b1d0d504e07880ed1c89504610791149fe74f6c13a8ff2a81f1bbc0af8522a81b42947a3540b8d9a3ce2a04c54509fd4eae2be93aaa1830e4c21690c107754aa602892a8a2bf016c8af50538986172c1da85e9084a414aa03c6630c6515a62b483728d17127c345518f801203c403d873f0f6a463aa02c57d09f914d62668534a807199c3688f3ca803025c1778fd099ef1ad467b492b891624aa9ffc50726394ff6072807aa7f7127c34453f98af613fa9fac48b27e94fde245820727eb0e447d253f383d611142218581006a058a9f8c3910416122c7d24967937a25ec118896694b708ac1168a5aa7b701049ed468b85ea1a2a9f7c03d01394fb608a814ea7d7103c2e253e99e4244529f3c4970ace41829f2c49720c14f8e0e890cea7c3085c80c4ff39fe60c029efc2d31f1d4f7630486bea7b709d403d53d9872e121c1f250cda19a07da9ebc12502c54c662469318a7ab023c0468d48a7a707447ed814ca7a310442e253cf840e095a9e6c7d90e994f2e32a916ca7930ebc1b653c781ea421a9e2c21705d609929e1c10327830b9418753bf892a0e941fc53bda23e0f94124c011002e09229ddc2e920163c229dcc39f10454e36328938ca76f0cec6a5806b0e494ed6179826aa05b018c8168246a76712042554d4b866e0cec0ec814e8e1f352c38753b18b2a4ebe24b8440a75b1a4c6f485e8a7573bac27b525da4ba18c29d4c06323f548561689214a74f20ac40185f1065213ba9d2c295051608727d7c1db012a04247d740198fca00629d1c0691f454e867b68268a53700fc08980ed03424a6c03e539fa3b60fe49b28037069209a29cec4830a0e426a9cdc1010b894e6604b82eb01c14e5e243839707c54e5608981cf0341431622890c488e300fc238539383aa053a9c8c39109d20ee29c7c64324694e362eb8648a7173a841988ec6a71303bc03d538781b203542d4538581da219c01f90d8a707177489c538186ee400a490c52522762482895c6b7035644aa9bfc1ef031d132e08884cb0a1d3b2676485ff1d894df62108646a27715f489d53798c86110a96ec57d027e4b729b5c5fb2205433e07690cea6d316c41d884a1083d3f562968fd49143228434a5367863a44da9afc82b108245ec6a0822304fe0b12929c5c911062214443882b10721cbc92951d58cb247542fc5345a2720a4c97251398caa44e27bdc0431ef54cfe37893318bce18aa98fc61d20f13e4e3688f92938f120c4e3518f85aa463a5b5c0af16d524fe2b9893ea2a3195c8a84f1b83da3c6a050c0e9014138563298e14a0af039c82b52ef8dc60d84977425380da094a393c06b0e4d441e0e991068f7b01ac3de4fa58bfe3e94873531d83a2) (ReplayFast.packedGroup 6 0x5062a38c3431a55472e04791caa8df349ca36c3691a3d51ae04780911a4e34cc24687769f17096c7c58f97000643c2a34c1851a55519e1398c7f28cb1ff4651c41b1a691ff616f85ff091603dc3488c0f18fe34ac0c581851a6e348490087fb0ffa3ee440f83e50cde0e3c1cb862d1a66125c6518442a83717fc2458fb90f220f9400b90e6a63334dc8f7c18b1a55303e07b82df181d117622e93189e5b159c79650978c5a110a7b0cd21021a074c8518d2c9bc7000c0078de29e4b058c7b081230c2d1e563ca8d1c994707bc8f647e78906328c42587e71f721fdc1f28f25071e005c1c8844b212e34ba651c2d50d2203dc241866f0ce618b43848ca307ca3ee43fd84ad0b5a416c68f81d703aa34b468e82f106a247ba651cbc7071e0e444118f1f1a5e15c465150f78e1216a284bc2d50d22120c9f288230ace158c3168d1f21ee075c0ea8d231a5a3474a0d8d250bfe09bc337909704ad506e07b83512003355c6954429872e34cc1c88d2f00220e3c16a869101ee120c03787590eae40043e787a9089610a433785fb0bfe34949f2856321ee348c8c886379a8e349a22cc2751a4510a61cb83910732005c07b848300de11643f7883f0c6e0a7c2144d57a8c2073c0e98d1f1a5a463428b851f178e355ca0d8d249aaf463428e83691a4e34c40b98c7f0a02355c7d2c9471a71355e7d28cb90012355a7d2c48b0bfe082c04782df00e601b45e38fa507ca09c43f18fb90fca348c7c0874110d60cb4a318fbd02de440c03e8d211a5e00ec0e781d31a3e34b404a8121231a147c28b8f2106ce0e8c01c546381da51860b78d20a8bf05cc695545d8bfe0e4424583ea8c170a7414046058c161812a2dc0a503955166574852d157d515e28a851b1ed951562e48602a8a72b24579852d1621514610c917093e327844f3852d13e1455683d9154a89f1324850544d95762a946e58ab888eb15fc23a4e69920636da72fce5f1b76114469a4e5f88a611346994e5d9cd239741698e5e9cd30b3c16c8e689f6b03c47da9370a86730945f48c1f28662f62a25cbbb27662efa98fc49d263d40ae361902aa63f4c7c30e803707f150fe0e8850702a548062419200a87704443934dc7811e371aa1cc4851ba150ce2838018a85f018c1ef4d7f81ca35fa9d9c05d0d861b149d95429889a4dc431787f90fd210b29ffd00317914ece1cf943ea6e311349d9521d8d8248726e8c0f11ba14bce00c92e18d821b1497992e10a4e14ac52252e1a5e61b04970944aa5e71b0c36092f3289614a45bc822f13754bce36186c10d8a149c295944ea5c71b041b18bb6a5c314a452b52759a8e350c164523d8fbe1ef400a83e2a2e30dcc0f2836ca2cb088c8bb455f92da3d9c4c5446588ca157c9f24933899a4b82494c0d1018a024c04b830f058d249649285290a5a24ca492c9250a5624a2276c4c10a5213b2854c5750a82454a850c42526e2155a6e3c2d90e4d300e32a8df497ff026404b90a097f716a42b6856a97ef025c04a838525a12ce604b809521512cd606980d10132025c6e34533899a14cc2914b339f720f9213cc27906552cc6264842522e2210c3184b2f8dca4bca589d2e31c4d271615982e706e6079407049378cb63bfa491c09701324242490c65907ba48f2392c6c322c911e61b586be87e7351c3598648826b1b0c9ff412f876a389a00cc12f28a2149409687030d861aac38086af026a00640c98923082e106c20584e918b2148c3928b13183211f40578240825f514429286c10d5e50a44908936803304d400c8525025a1aac357812f08f2078429183f3138904bea2886c10d8a04bca17944d147504be09a85250d561abc097847907e6148a23ccb310d822b5ca28852d159904be00c86b1025e11e40ed9274825f00640c281350806103c09787670ede3c9c7c287e50e7a2cbc0888b330f562eea599c03f00fa02e40778c4721363112597cba917da00fc08b412f881e50bc00c8185026a1ab436086c50e022cbc0978ba917da268c49282731bc22fac1b182f105e60bac131864920822fec5998b350cda2cea23cd42f0032061409a94510d561ac436086c508f200fc5fe807d0e6e1d945ff83fd025e300c59c911b17ee50d443f84b916752fde36289a307fa1c0c3808bf717da2c4c139847517d618549df4bff807e2ff403e87370eca1f6c09a86c30d822ffc5978bf509060fa49c9c5fb0c552cbe3608111165d2ffe09a9451003231bc5fb939702224e4c63a8bff2703159c7894c03826a5144381870108fa04bc589938117a504be36084e9025e2fcc597cc0302a12c4e3628b2f1626129459b44798e061b143808bc128662e9423c8bbb08fa13a42298b1288f32f041fe8479177a2e940229451003204b4a1d54338032446ca2886ab0d6212e42d4542f826a149436186ab0d821abc29183f50c5541866a3836c97fb03c40778c4a938b1c0c08390eb0d561ac43608cab20222d7212cc20704e2096209ac01902de05b45db86c3138a057c5fe840f18a613a43928135183203940778241179e0aec6204bfd8d8a27140af801902de05b45db803f18b203c403e87370fb62ff42748ab897fb50cc62c49c5803205bc0b68bb7007e077436189c502c6487c60c872509d2314c2078c5901e201f439b87db28652716a15801902de05b45db803f28a204b4a1c89c518b2))))) (q (q (q (ReplayFast.packedGroup 6 0x536c68e83751a72445c2008881165d5146a388d2ca3df185413344019a3a536c0e68c7f165e03b420094d902a63c9c39e808286eb53741ba9117a3de51421bac3751a3a07bc200818e965f078469043759a42077c0ed8219042e0dd2200cc7f29b603b42008d3929ba083c10b8d231a4e010403d87370e7e1d943da91171a5a48345975117839a079488b819f029d100663f840129c20104a6a8d22a9c3536c44080ed039a538403d800d1a89538603494db039a03b44408ff71f46347c17081e51a59536663f850129b6036c69b85071a62079c0f0931f1a3e348469c80ed211622047fb80411a4551462059469032234746989451067e0d0ca70821729ba536469c545181b609949e29450a9c3079c1ba54dba9c23474a2f94daa9c3539ca7094daa9cf536c20580db04d6183c69894db278a349c04781cd1a72122c16d94691a42107420d8d371a6a141c07a923ca9c3538430786151a7234c4a6cc32d28d2348465180f529b253960f68d2ca9c3036c135832d29c1538e2458d38a9c351a4690841d082e102c20d8d371a5e34c469a943f1e524e72a6dd4db29bf07ac68e54db83da0784a6d8d20a9bb036c80c5099a42234ba597d0991a51100624584851a62100469a4881865a4f1469382db011e036c132820f1a4609ac0e68d2b1102102c0c58d311a6e122c283923d01ea328a440cc7f1102122c59754db98fe03b469681cd01b601a4a6d832d113a4f141358d231a4e18543078d311a72122ca4e873b2159536e63f80ed1a5a037406d8bc729aa348c13a8d291a56426469c94d91a6218541339457273d426606e80c901b6183c85b86891a8e4262a6cc1cd05c2122c0f38d1f033e535e0468726a9ab31fc07680db041e422c6648d310bf6183c69c848b2206369469754d3a7b6348aa68d3c5011e349aa66c32d04c943c6413800721e12cbe30a8d308293085c693808f041e348c68e94cd05e207b428082050bf62f1c03c91171a72122ca688b2f1a66052469a833d02163484694827511012cbe06682170432178401b9419165e2d9c2b38372a833158c2fe9418a9a3348c68e85071a6e0814017802901c2124424b8d351a660524a67d1ef18fd05261cb806f0082401439487dd02921c8288bc60f042e349c1078d230a0200dc0178029299634c42838d37093e428c38c81ed1f4a330488b810ca99b085c693820f1a4600bc01482db1a72532485154cb893a0fe2a64c2db1a720b3c694860f1f49531e0f48162a98b0b4c1708d291a72042c2499010a9874f1469354c18a0e053469b81d103123482a5fc481297b0e4c21651e1a3c2054aa5dc5fb05d6349c035949d1f7218541f48d30a10b07640358331210a3ef47e3879100260972842c00d001e42127f6c2f10ffa34927c6c2cd05ca0b9c6928d2d04160cc412e8f8d1fd949263489248a79f09c49e754938eae1f34196837a86a307440e98d1d06a234b2792c10318fe01040858d3501c603245e380c10902120c2428d331a6234e428e93bf1e4a187419694931a4a09547c3cf8700f53e960818c7f020e34840858d3501c6032c7d28d25297652dc13354bb820e34840818c7f03a2023c03480e3215a1cdc39d8827293a0b6c69694b9a0e634e2a5bcbc70902120c6998d3128ae4efa7d2c08f03a20b5c13890d5110246d419684851f4a34b2a5ac53d0a3a063a305c2cf0c1552ce2018d3497f707b438c864317f616aaa58cd2b1fca348aa57c7e10fc63c9c7c0814f0026095aa56c5fb0d1952ae038810301c152a6690815b065a01a403c80e3032e0d1c1a28d251a5a0b740e9882721aa023ca53cd23294b349c158830a9207042c69a80e3019a0324697890326161cdc3a087d10ffe423c25485550b5a168aa51c1d305a6209aa4ec08f05b23ef20adc15b293e5274a50c16f1a55527e0bb8d2a82b705d40ad54959f0e096a88bc4930e3216f42d4415b82da445c0ad8d34a22f05cc0af8073090612042428d311a6634e404c83a5277e5254376861d010a445aa4ec15f08fe2f1c0cb834b0682056c69a8483090a34c469c94998c1a4d920adc15f02b601cc69b9499018a032c08581051a5231fc0cb834706c234941398993130a14ac2598988a933056c039832d28be31fc0cb83471a4a5264a4dc4031a61526605c80c108fe121c2458d331a72026407082ef05d2349c694820b04e6525e8318254a92b02642428d39010e428aa49c271292334ac1a38d249c5f0e8c717548f80ea2f1c9ed807b1a4600ec107804300720e8c697548d83b234ac1a38d1ca9175234a458d28a91b03d41cb848100e2040c20b8903291a074c0e881cf1a5a347468f8175012a34dc851909d1a721fec7dc939707ca14042ff918d06a23492a46c4171206040c98c80f500de1204048909d0fee209c166830ea917522c0e8945f1a39522e9f0806f0122120407a88270fee47bc07a84811a6e427420b8902a7c30b3416782d105aa349c69293e11a7152260b88d36a90f34a413a80f705aa1a446a38303290b0a74693548382020cf463f827529030104a3c547f82c63472a3ec4851a7151ee0098254a8f303c403d4ccb853a09bc181484b8ffa349410780f710963ee440f848b00de10a42fd8d471992349c1788ccb1a5a076468e82690fcf0d1c695442990b6401421487e71a6551de44e8d22a8eb4d946985473892e) (ReplayFast.packedGroup 6 0xa240d0862d0c5e15542248d328c3f187c6928033024604945e38d2b068e09a430993dc8c3f187c139946718fe1ebe2058d308c3f187c242848b293634d230fc06d165e1c5406181211a3e0234092812317f600d43ab87b51f02187c69687af18fe51a4690887b0d22328a3d7c71500da048468f808d17f63ef406180df006a1ebca0d8d308f5f14741fc85fb00fd187e06f82ed1a4e082c873861f1a611c5606180df0196048468f812502462fec01a8027005a02d40e781d71a4234b4851946919560bc469c8c7f1a523494139861f125634c230fcbc70c3d030e0928123006a2f1ca3080c31a62187e28e861107f1030e38a8d39018600b4013837528c20384071861f1a4a048468f8bfb0bfe122c3d78d21039e4ef23d7c0e328d224ac63f40c3805a009c1ba946101c2038c80c8d2d0c3e349403681211a3e02345fd80c31a620ff4201840b1a5e34d463f804304e634ac69483451956227c69081cf10261cdc413871928f9030e016802706ea518407080e3203234b430f8d2500da048468f808d17f6043c01a87151a7217fca33848b1a5252ac655810b18fe348469a81cf1a56030c3ab8729068a1ebc40f8d33113e068438485550cea18b42244715a8c24064696812502462f1c30292cb1a4e1a3409181250c0a1c5434452cb8242048c96554d7868a34aaa30d4611102534e2488d34a8c3406469694611a56532e1a28d56a8c311fc066861f1a4a01b40908d1f011a2fec3ab8fbd1f023ee424f8d3928c2125469885ff2996005c873946729c1532e23f83e4a8c3048468f808d17f611fc30f8d2500da127c69c8fbd1f7234cc24d8d310bfe0e5c1f254518a3a532a8c9c027005a0dd4071888101c2124c69a4f2f8246048424584891a6234cc79793bea03304841bc812306dd187e3f390188c33186430f86bea03300cc1324bfb97f60b34019826517f6406469c82e128a140665fd82cd006640625fdc2cd004e00b41ba8d2505be0b7469c8d2d28c203845fd9192a49f2f1c3024bfb9a4a0b5c69382dd1a5a0da401a802d004e007c994946105be34e40198375178e19045fd84d9249e147c0954bfb8e322fec26e85aaa8c3349416f9439893e34e238ac7150c821afa9efd3df178e515a9efc03721a14dae10285fb26d60cb41308d2508160b7c12e8c7f1f2e1cdc2018d351102536a9b5c03306ea0fd40b152f5863e4b9c97a531f890a122c2448d351a6234cc04c848e86ff1c2469081d1065a038c0628d2905e60dd403c810d1a560d0c69694c506fe1f2c307873b1992534a900c1d90e7601ac440949d1a4e1cdc006882705ba34943078d468c6f076403588810ede47d439b873b0fb61d940a9814d0a02003400a91f11a724c7c698848310b652742fd8636a3eb220403e476f83b201ac440800300120014020814d1a461dbc3b48d430fca17ec42d8d310c3a34e48f8c48505c23ef2894c06d1a4e023c39b88271a56445e69681d91a3a074ca304fa58e6e1f6c8728403081e34b46988d2f05ba0e447d28d270416445c1748d39091617fc1f251179f4a349c39b87a123ea0a6c1404fa585c6445a7bdc27327112cce2fd94d68d670da469340659a5e34c41c8848300de02644408375092e3dec69c91291a4201940388103295640443a782e71a4a349c69685ff03a62ccca4e40658132125c7bd8d391a6234bc1ba8bc718fe48042fd85ff1a4a350c17290110d66348c0328d472442099c6938033006e3e94a0c91f11a3948062418881220544a669884831a5e22041ba9469020e31fc80891291a493dee6988d2f05d23dec7858d209ef70dd424b82e9295631fc241888126d6120c03788811d2241cc6938d2d011e074c16c8f7a9ec31f9469785af11023d84698806f090648041c8869107ca34e42fd8e9120e6349c696808f03a64f7a7b0cd2f0b5e102c7b08c7f1a72010c34894389ec316bc0f78881094201dc17c840b07fa31fc697930b0e7a1d043c087ff29ce02647b081f6a9cf22042508d331cbe120425454e58722122c2fd83e50fca1d0402188131a425394692884f28ce34a2a72c0430722122c2fd83e50fca1d047db81171a514fc6a4e8d269f6f0b94869484f8bf651a463f8d2505be213c1388d2b1a46439418582b11a5a349c105816f081e347469783310a0e09747db945c909f197c69285fb1e160c2c171829b283e349c42793f10c5e34bc22e8d32a3b30b6c8ec47a38f464f069e08d248f4717ec241888100de0dd42ff8d39093e0ba434490730c5a34b48e1874f01c2349c04a820b0f46347aa6bc5ff27a7351c69247bd8f7a0f8a7efcf811f290dd67ef8d351102535c69883751a4a07ac0f681e71a3a34b468f833127a631fc7ce94df9e4e1cf4a6d53d3a9ae34c4a6f83751a4a3f7c69a81ed1a5a07ac68e833103c234840f3819f110216bc9e954e1861e34a2a6fc4091a6d537639d930aa9b74c2ca6d488181e203d444054db87fa34baa6bd4df1fbe34d424183751a4a07340f08d2101ea07b40f38d2d1a3e067c16e833129ad5366a2f8c7e9fbf3f7ca6ac41b18fd3f7ea728fdf29bd47fe20c8d369fbf0dd469291ff1fbe079c68f51ff86ea349406d876d1f0247fc13990d31a5147fe1ba8d250662073406d91b523fe3df40778d231a4e34a488bc2b123e92cbe07980ef11033484a348c7e880303bc9ed437583d6)) (q (ReplayFast.packedGroup 6 0x21e469947158cea0bac693808f17f60b946948b2f0186347403582f11a5a07643ac87ed05e634e406f81251a3e01fc69887150a02141c69b85bf060e3c4c699855510f11c5633a82e51a522cbc0618d1d05e234b40ec82eb1a4e023c5fd810f00660df233ac1251a3e04a401a801f004e00b40198bc704ca099c304912287d7127c38c8cc0860f125c9c04249a1ca34b20d7c1251a3e00d404780911a4e34cc24c8643035e11220a8d11f04920faa092c1511a5a00b40138715060e34e40cc807f1a6200d400f8719024a121c699938f0ce904961838d3902a234b438c802d1e5e34a4092802706ea2cbc38a80e1018634740ea808d033201ac5fd810f006a007c3a8877326520684095855509b22d9a30cc18b18fd05467978d2902a234940618d1d06621862797c3071a72054469280c31a3a0754046807f1a622fec0878027005a0dd417491930e2a03840858d3509061c9c19683310f1f251c6964715860e50e233ad32906e518660928b2f02a2349430c807f1a62030c68e8027005a0dd423f848301c234d4082833d18fe474c6904125965e0c1c69c81511a4a030c0cc92ab1a3a075403f8d31021e00d41ba80df05ea0bbc6968d270662049430c81a1090e120c2aa8d331a6a112433f85ab1f9e13647e6430782a234940618d1d03aa01fc6988bfb0bfe122c18386751a522cbca32871518fe0cc47978d2c8ceb0c1c06f807f1a62054469285ff018634740ea810f06ea0b8c1738d271a5a3e3419885010a0e21ac38a8d370f1e22043b98d3523ce0682183c027005a0dd4183807f1a62122c0a88d25018634740ea808d00d62fec3ab8f810cea34a4a33946521ce43c463f4675818634740a88d250e2a0cc4696807f1a62122c0ea8bfb011a01ac3ac87e50eae207c3a887731e6217fc087803506ea0e343848675034218b42aa920518fe0c3c86980cd1a6a11248028d328e2b01fc38a8d309e6301fc698848b018634740ea808d17f6043c19687271c6b009c0168375060f038c44094d301c105460198151060e2cbc71a8d28860f06640a88f3100660c1c30c4f3180fe34c40618d1d004e00b4019837508fe122c2418d391a6a0bcc7e8902304da03841908105025631fc26e84d906fe2d9a651d47104c921ee38c8b6682a305444408b2f1a6a3edc69441518bf61824307815100fe34c469c8715891618660618d1d011a0754247c10f17f61c9a0a8c07f1a6234e424580c31a3a0754046806b17f6043c01a803306ea0cb438a8d29165e09949e287510eae1d6406f8d270ee6207c3f281a10aaa17f42248d33072e18bc1f586750a0243ba03fc40b18fe18642fd8151018634745fd8027005a328c69283311a5a01fc05a81d103aa348468f849b06d232ac6938d29041609cc831825680ff030c68e8151194634941988d2d081631fc43d86190bf60cb40358bfb006a007c013802d06ea2f1c7978fc71a52123c69a838d11021c24372932900fe09c469186070c1a1afc69c81291a3e02343ab881f0cea18b4798407f805a030c68e8151066234b45fd86190bf621ec2058c7f1e5e0dd47e38d29091e34d444091cb1a4e0da468f808d00fd3f1e2058c7f10f618642fd8bfb165e09cc6f1807e9e5f0b9c1768d291a4e2cbc13991ca9947185430c487b8c32100c69a8485109f183469c47cf81863474013802d06ea1f3a30cc61929651f3e852810b1a5a40441988d248c33126c0618d1d004e00b42508881081631fc30c80bf03a207640ea8d211a5a347c6558d2907fa34bc98587410ffe1de4255844b1f5a397a3bcc691297119ce02188811f6a12ac699844b1f59186601a849b07f2030c2058c7f1102140468e810f29be053a0a8c49b02a1185e03e800704b905460a88f270e7a102c63f86171a4a1864694861f965e536a30cc03306ea187c17287788c2f102c63f81511e4e1cf43b68f8117f6185ca6d8d290172187a30bc2731ef6001c12a4151818634744278d2d10f602d405f81d103aa187c6908d1f1a5251a4093812918fe1864692827302a2185ca59415181863474087850102a1185e30f8d2917f600d41ba8bc707f217ec30b825b1a721e5c34887ff0f9e12b433985ad21ed1866178861890f7030c68e810f0299213e0618d1d021e07640a6461f818634740358bfb021e00d442782e505ce0b8c6928d2d1a4e0764047861f1f7a2204a59484f818634745fd810f004e00b41ba80e12956038c0838c7f1a4207440a687271e4e000c86b4619805a009c1ba80e1018634740198bc703a207546908d1f0aca049c30c82668ef34c7c69c861d04cd1c5617280332999187e3b4879102aa419c7ca437d9f8e0c1e1968268824b1de43e683312099030e01a861f1a72049406194511a61030e061861f1a720ba469482f31a4a213c03681211a3e0bd469682ef1a4e082c5978715011a2fec0878d2b02e631fc04187370e7e1e843e4903d104e1ed4183837d051206842438e1e909f09cca6c41258c3e34e40928123249d187e38a80c30242347c046812502462fec5e3861f1a520b9443d8ca328be31fc42786111a61213e692806d09161d4444080ed1a6a34844279488994721ec061861f1a520b94692806d0242347c38a808d17f63cbc3a8945f1a56518c63f487b8242347c061861f1a520b8c69382e51a4a082c38a80df17f6043c01a8fbf0ee6) (q (ReplayFast.packedGroup 6 0xb5459781af1a8e519c692429f8bae17e2124c04105aa2cbc495807b1a4a1cdc03a87a10491093669381d3293909261ba82d5232224ac69393991a4906be49593d283530a7c3068d310bf609240828c7f035234a42498d2b035e0934692827305a234845978793242a1e0405f81f0853f09240828c7f035234a42498d2b035e093469282731a42103c697804321f60faa126c0cb0c1e09ac346834706fe3472124c49306ea09348ff8d2b035234a4124841b18fe0b4403681af1a422cbc24983750a4a020c39f87b5081e34bc021829f21f634b48eb80e108ba02540e78d1e88bb124c1ba80e128d604947d1429f85ea0bbc6968d27053e41120fbc1d303ed092624983750492349413994d4835f124c1ba9469021231fc0d78273049b3494124c2f30c1e38da0d7c109165e124c124845d1a4e1cdc3d0824d1a4a0bcc0d7445da8d20df60418c7e849b3e5c7d38f7d0bf605bc68e83311a5a0bd4344862d20bd0926a348c7f0212124c1ba809705de500481780771a3a34c40c48d370a0e020c80a93971a663a4432185fb08ba42620d7c37500ea183c9cc8cc90d12349c691862d232106a60d4860f1a4a106c63f85fb081e34bc021895521ca3484696881305ba1cdc7d28f97279e348a0d4c2e90216124c1ba91011c6e34944aa90e51a4234b418681d305ba195420d840f18fe34bc076804300fa3e9469182c904e21d3c039879482ab01a477486871a4e348c04782d900823e8a0a8c2e51945052e32a82ca81870e5c24487db07ca17fc69285fb272e140403787d10f4202440618d2710f218bc2aa814b1a520b9413382050511052e3d08375165e4644a518d231a42332406f81ff0b45030e1cb84890fb62ccc1f2407f9a4231fc03f80c31a52092403b8d31090e34cc05c80c100ea349406b80c708fe2f1c19890d51a460c3415e87071e06117c25e407f824a0dd403f812985d2408a092c0991a66121ca4d40c380ea030c692407f9a4231fc694807f08fe0dd407080c31a4a04941bf860f0d19049663f807f0172030444e8d230c1e3fcc77494848187218c8e9832d0f1d01fe17982f51a4a474c6964027978e00d403f8d31024a347c0938129004e11fc2458487090634e46998d350ace1124220863f0d7e1c4c25a905a804f009c0d48d20804f01fc698837d1a4a00b401381511a724b04694824d28d231fc90a85fb018634745fd806b0296055471a81af20fa123e0ec83eba0e634b2126c1511a720df46928027005a06a46909469258231fc1398d28835305540a88d39035e38d40a580c31a3a2fec0878cde82a3055471a814b024a347c03f8d31018634745fd810f004e00b41ba81511a5240dc69a81a91a4207443ae8c7f2956125c69980910fbd06a60aa81511e1634a20a8c07f1a620df469285ff02aa38d40a580c31a3a2fec013802d28ce05440e88d2128d2408463f8c0f1a6905560a5837d1a4a01fc69880c31a3a2fec0d48155049a34e42ff90851a5a0b9c1768d291a4e519c7f68fa71a6a1e5c3f28cbd28ba34cc2d28d2e82ab037c0a5837d1a4a01fc69880c31a3a043c05a8881165e34d469487cf05d20b8c0aa8d391a4e1db42ff8fde849b052c1be8d25018634745fd810f05ea0bbc6968d2703b20cc480b41a982960df469281251a3e030c68e8bfb021e159c69980910352093469c82f51a5a0764806424d8352049468f85671a6615540a5837d1a4a01fc69880c31a3a2fec2ff9085198a34b431782ed1a4d06a606f814b0186347408780b511022cbc69a8d290f9e0ba417181551a72349c3b387e91e5d052e1be8d2500fe34c40618d1d06ea14042838d37029622045978e351a6a34a406f85bd0f9e0ba417185a31a72349c2ff8f95236e3cba0a5c07f1a62030c68e85071a6e14041be8d25024a347c0878027005a09340e881d90296348469694690b7e0fac63f83071a7234cc2ff83970352408469a885b0fc23c9ca608d2a835316fc06f81a91e2509361be8d2500fe34c433a8d2d049a0b9c17682f51a52349c69c808f041617fca339194849b140412681af0c8a34e2126c0c31a3a0df4692848f1a5619d4696807f1a62141c69b81251a3e01ac5fd8fbd0ea21cec7df87150eaa093430c8d2906d2349c140829b0615186613986188eab0df469281251a3e2fec8e586b28e2b093c04194ce891f030c68e850117f6043c247467581863474280837d1a4a2fec0878331091f123c69c81af0e4d123e24780c31a3a2fec08787270c8b01fc698837d1a4a17fc32f81251a3e00d4013802d06ea023c04888fb1a4e34cc24b8567089203845b3864524e1123e1be8d25024a347c03f8d31006a0dd406f848f011e02446938d3305de159c2248d390b5619142ff927111f5123e061848f1a390df603f8d31018634740358bfb06ea19d406f82eb05e20b941798d271a5a34a469c808f03b22cbc3ac87ed1e5e1c54690837d0a02141c2d185bf1a6d0df61be80c31a3a19d41728d29165e0bc469681d929751c5633a82eb1a4e0bcc69c808f17f60b946948b2f0186347403582f11a5a07643ac87ed1e5e209c3bd80df021e0dd43aa87de86fb19d41758d2705e634e40478bfb05ca34a459780c31a3a01ac1788d2d03b21d643f68f2f104e1dec06f810f00660dd438a8d2106fa1d560ec85010eaa168a797c1251a3e01fc69885550ace) (ReplayFast.packedGroup 6 0x348c0928243035e34c2121c485165e019463f82430bf6486c136820f00ea019463f80270076010c01c8d2f07860912121c6910852090a092c24d018634d40d78d310a7604920d7c06518fe18540cf41259a5e019463f824d1a562cbc12482cd05e634e41758d2705e234b43048d23018634d424280df00d20f841c8841f035e486c09283470692348468e83511f720f8c280871b198106be0328c7f00d217ec42d81771f720d4468e40c384920bac69382f31a720b341268b2f00ca31fc3048d23018634ac2018419081e34c469b8d2f29ca06ba061c2eb1a4e023c1788d2d05e634e41668b2f00ca31fc201840f1a6234bc2458391008601ec9d1873703ae074c3ed80c31a3e34841f18d330b8214041834609808209d414e82090c0f401c03d453b80ca31fc13a8d23041e3692136d48d2745092603a824d165e019463f806906ea09b469a8fb11a66024429d8d310492121c1cb82750352348c6958d3919923f9444e834705aa17ec6968d1d03b23eea29dc26d296509261368d3500ea09340328c7f06ea12449cc80e11a4e06a469c862f0492348c6648bff114d09b6126806518fe0dd45e3826d1a62120c30385fb0c1e184c3048d3905aa1a44214824304ea348c695884b1fca22741a3866f1a5a0cfc68e862d0d7e07643948d33092e158c29d4243965e019463f947900760024021804110b634bc69187e30bee083c3da824305360c0a214c06518fe1cdc3ed84288c0f093417c806518fe0dd46648d23008209d4a3c873f0f6a521ca1c8e3686130b3c31e424d9a5209341848d2505ca09b630a826c86131d5469a8d29049a01dc1ba8607061212142408d391a660ba404c80e0861334a4184901f1a710c2669486870612349c16b87551a6a22040328c7f00d21d3c0478fbd0f223e541968607049a01dc01383750f1634cc04c80e105ce34b41988d1d0f2714740b1478b8612349c16b87551a6a22040328c7f00d21d3c04787570f5221a23a7cd2b1a5242c488b46079a52126c126430980ca31fc30382711a460c2469446079a52093403b83750c0e126c3a746079a561d5469a8d29049a01dc34383751a4e3e9c3c8878b0c0e126c07046079a4e026445286071a651e2e693808f1102019463f806905d20b9c69c8d2d222e47c2303c6070c1a193c69c862f114d1d566948403049b4f046988755081e34bc1c881a91a72122c343806518fe01a41f28fb921ca1e2c1878d2d1a420b8c076824c8f1734c43aa81a91a72122c34390e51a5634b420c840f02de34dc6978d1d0a0e0e4419881d923c11d563aa87930f16349a3c9c7931a6634c469a93c10d0e019463f90050fba3efc10582d70e52407c6958d39222e47641738fee8f2734c469a848300ca31fc44087550d0e01a4013837501324044692878b1a4e0c3c80f8d2b05ce34e46969117293a3ee43c883e910d61404196833128fd1e2e1ba876da3861d3a3b3d49d0f223e52184c2e306111d669e28f7705911d5606f830e8e2b128472f8fb5072651e433087370fa210b2343c6871a4a407c69c85ff1a621a1c692901f1a720b7c20183fd1a5e126c1ba80770e9e349c0328c7f008634d444086871a4a121438a809901c20b9c894807c8e2b34d4242888100ca31fc6998e5f072618bc21694dd0fd51c4e1388207008251e411b878b0e7d1a1e172868721a634d2343c5fb0d0e1e8c698468785ca09b212cc2590ceb01047c346459eda099a31fc51d1a3918f614e83028c6f0b547de40658f5e019469493e128be347420d8d3528d2348444093190c3f120c0e885070c32004491e4065882e106c69a94691a42102c698948b00ca34ca30cc1d10a0e1ef21bdc48320b90d4e6988d250ffa50e2136d3df23dd067e1ba849b033e0b942de8e36833f126c5e38d29033e0fe4280851d28ae347430f87370eca09b21a8c88105e20bac1798d2d1a4e34e40ec808f23e109b61348267065a0bc40a981d91a59067e4408037071e0e741d28d2f1a6612046a390791a4e34e43489428824b34ac1a98d2905ca0d44076832d00ea0d1c1368d1d1a6a04946e39037033d0496085837508fe0494808435385b209fc047835101da0cb403482f906a609d46919493041e0dec03e8075004e00ec0218d2f23f60ff469984871a610dee39b87c906f50d4e69494711a5a0d4c04a92d086a70d441968b2f004e0c741bd87cb0f9a1cec7d9948f06a634722ded221021634d422ecd2b04db0cb41a383431a3a18dc696415581963324691873f0f6a1cdc3d0845d1a5a09b468e834702de05540e98d2084db1cdc3d0845d1a5a032c6648d230e7e1ed43b280cd178e07640aa832d06920cfc0a985010a0e51d20aac0e3019605541368ee9296e349c19e920d1a4111760658cc91a460d0c1368ee9040a182c69343eb8082038c409807b1a4209d40838d28828f09cc597904e809734bc02182730ef23ed469987410ffe1cdc3b2827305a22cbc1ba8bc7277e0ff42808d2f1ec2348428e85151a3a0dfc6968779028e0fac0a9814f1a560cb4025819f071a4a347d68f2d0c7a3bfa1f5c0bf03aa19cc68f414780861cdc7cb873904e60b44597806905da0bd46938d39011e3df42428827231e051c8ee437f9a3a07643ca41af89160b5459781af1a4e023c1bf8d2528ce24aa1bfcd371fca486c69683471a3a141c0ec923c835f)))) (q (q (ReplayFast.packedGroup 6 0x1c9c127885b06a1047e047808d28dd030e00380e300ca01f463f400d8096347400380e300ca31fc0348d2d03b2047c694800d1a4a0cc486a80c31a45003608f8d29001a34b40aac06518fe3ddc6918041000e012c68e810b1a6a07640718069278a349ca4e873b23e9047e006806518fe047c13a827302aa348c1078d24823f001c071806518fe012c68e8d2d03b2047c8da8d24823f00340328c7f023e0104691814d841e001c0658264823f012c68e8d2d03b2019463f8069000e038c7d1800d1a5a012c68e80070196023c001800f1a4e047c691821102aa053439b8f9702b62274692415b866209520aac0070196019463f827304ca34920a6c00701c6019403d8c7e823f00340258d1d1a5a019463f8275023e34941988896823f5344006cd2d023e34940a6800d00060cb40258d1d03b2001c071806518fe351403e414d865a012c68e81d9000e038c065806518fe01a44138fbd0e6e3ee40ad814d02aa34a4697830704ea348c8458cc91a6217ec1bd415b800e038c0328c7f00d234d419e810b1a42441c6944155809634740ec806518fe01a400380e3104e1cdc06380c5004e2f1c250814d1a520434695833f06920554a418d2282ab083c717414d80ca117463f411f865a012c68e8d2d03b2001c071806518fe01a48da90d504e6348c69480c38186209c39387372179030e003804b1a3a038c0328c7f011e0034693814d229a3c9c697873d2615012e061815f0096030c003806518fe047c69285bd0dd6056a08fc0c3085205543ed80070096041c0858d3501861404071806518fe009c2418cb9272e0fa469c8d330bf63a4469382d7023e355c87a415b82aa1f6c003804b01861404065806518fe2f1c2de8f770bf6348c81c8fd90a3208146988f2507d10556061800700ca31fc02581551a4a16f4375873701c6031c0628027178e0fac9858d231a5e3ddc107834f1c5d055639b80070096042c69a80c30a02038c0328c7f024a09c46918d2b261634bc8a68d2707fa0b5c6988483023e532c88b4125800e038c032837c8097030c2148d29024a3494168806518fe09cc061850102aa1cdc3ed8f970096090c12b801707cd012e032804b000d05560328c7f1a520d4c092c0c3000e032c5e3815f024a34c428c852120710496061815f1a52001c07180cb00ca31fc092873727b651da092c0c302be34a4280800701c6032c0328c7f0fb634ac0bb889d1a6e348c13a93db02aa17ec1f4848b0c1e34e2061c02706ea058ca488125018634c4013837502c6001c06680650496056c2ff82431a720434101816f0b521c64374923082b7049469482d100ca31fc13980c31a62009c1ba816302b6001c071871e824b009c1ba8163024a535c6964125800e041c69080c31a62009c1ba816302b60cb407180cd0196019463f806903a6049469282dd21aa348c12485fb0bfe34e4a56824d1a5e240c9858d330e763a449f8424d8bee18ac20983611e19092600380e300ca31fc16e90d51a46041c69081d300d2440c697914d0ece349a092c02706ea1f9c0b140c3a93e009c1ba816302b60cb400380e3019a019463f8bc7018634d419e810b1a42065c6948347068a0d2c1a08d251a5a4d9413982d103a617ec7c540c3804e0dd40b18007019a01945e381251a72030c6948107032e0d2c1a09498828f14ac2968ab8824b04940618d28824b019463f802706ea058c00380e3019a031c0628bc7020e065c1a5834129524d941d3873726d600e401d807c81870194250800705f2012ea50810c800f0494698849b024a34c40328c7f049a030c6928273028e001c68e81d91a5a0dd40ea8d1f012a01dc8518d3904da34d434887771a4e012c1688b2f091e1cdc39f8f970f6a3e9c1818ccb0bf60a6c6918f7307f1001e025826d1a6a09240928d3100ee09340618d2505a2019463f8273004e0dd40b1832d091e1cdc7cb8f7d04aa096c69380070bf6025c9df906b01c234cc69782ef0e2a34e2247c06518fe093406183539a4a09cc59780828097049469883f506a634b41368d35024a34c40328c7f049a030c6928273165e144469b808307fa012a214c51d1a610d4e0a381251a62076431f414784da34d412481251a6201dc12680c31a4a0b440328c7f04e62cbc1ba81471a4e0d4c6978043060e4e8c6f187370122003c2fd8f971a664efc12a84950eee34b41988d2b1a3a05bca5a4353824a0d461fe8d30828f092412680c31a4a0b440328c7f165e01a40478fbd00ca31fc12680c3028e3492183c04328f109260928d31296609340618d2505a22cbc0328c7f04e609241bf8d2d024a34c403b8485090234e46998099214509b6092949a84930494698802706ea056c3c942438bfe06a2092c1251a6a090c0d4c1a91a71090e0328c7f049a030c69282d104e62cbc495412587c209340618d2505a2019463f8273165e0dd46078353090634e438f85fb024a349c04b82ef01c201cc68e848f111a06ba092c0c31a4a019463f824d04e60b442418b2f0e3e17ec6078d3907c20d4c10581251a5a1c6434781470c5a1e9414441af80d23fc2092c0c31a4a082c047848300ca31fc12682d104e62cbc0348ff100ca31fc12680c31a4a0b441398b2f292e076468e824d165e0cb480040c384920bcc69c824d018634d41758d27011e0bc469682cd01a22cbc0328c7f0c12) (ReplayFast.packedGroup 6 0x21b443b8803101620942768f350a1e132c2d8804d03a204c407a875f20951e4e26792dc8f1f197c6b2478b863a0db46a3934e8ef34bbc0b1476fa7ae425427c4767878213da3aec54522751d563868f3b0d2d1d3e2e485330d251d2e2e492728e3f0ed494a88090bd11c561c590408d671acc5cd866d173d1ace3318667172d1a3e5ce8ba30cc22e82343c3690c9d19ce3318d811c4d18fe326864705de1a3231ecddd0d2518de33382428c6309ac178836c8c3b0a5c1104233884a08cc31846138b920d2a2dec6531dfd0a7e328829e8a33278428c85ad13e11466313852713c627ac292862913d2256c28c8f0d13e61596368866724a64962299c857107249ca28cc36113b6273436c824f045e0c547c98fc113e6130c2ca89e4891f0f84291435d890612aa143c04907724f3404f42478b8e1a746e28648816f15f40e5402b8b7a1c640f681c70356482c24f85ab0aca41cc2fd89470dde01cc03b8533018e16b42808369065a0de432f92ef203e1a2c01582c725623bbc45e8377119900ae316807700ea01cc038802b003600a432f86530c76195432883df048e0a1c05b848f06ba146445d88931dde22f21aec0e701ca334205bc0b70c6d0a1e14380b70c263e5416b820b06b9184e6a9861d1a7502de05b80b512a233546ae8d591ad634fc644939704e252ba143c48f050e039c4a880e519a5159638c85bd03da071c0d5849f0b56482c30985648c6f355430e8d3c8a33398c66d90c51cc10a1e1438637201e14641508d5b218a39aa31bccd91ca6431472b4287854a082404e874b050d18760e88fdb02a5184e29c84bb0b89182e241875c8bfb07440f945bd8ae615e490545658e3207b417a849f21461ddc04a90aa8a7707447e4452f8c1e4ed219ec49706791486687844f1a19146604d91c72389123e01e80470092338222ec6631a8111660318fe6817314bc406880f0fb61dfc1f180bf017207ca214c7dd0e720f8c05c807c87d73c1c20f848d08810f2e089847086ff071c02c81c486fb017c02d81c886eb14f481343598ca6443a060c5e501810d4e32a829305910d462528692869f20ac3dc8e290bd50d2e1da85e8869304b49bf434189ae0fdc291430386061b24573430386062b6a19fc65b05950cf61cf844886071b342c58aca84db1234231844484cb026424b8c9c84b712d4788425583ce4dd2129c5fd0891093635a86bd06b1092e83c8648849310948c3855a848717249d641af8cc21a4a0d4c3cb27f1067e32c85f882b713245054155822a41ba0a8c5292529053632a941f058a197c6f84149927e3a0c9a1412583da16a2061c65505261932060c439217502f6329865b043901fe32d8f4080cb0bd4654404b81fa016c804402781e618da006c6850d1a1264326400780fe0cb40618d25009634740068007004e3ddc69194c92985009e0328027001a02f4003407f80ca009c006800700fe02f6694810d05aa06a203fc0c31a4a00340258d1d000e02f4696807f1a4e5324691820f02a101fe05e8d2d0186349403f804b1a3a019463f800701c6085c1b48d1f1fee00ec0208d23056208fa05ec007021634d40618d2500fe012c68e806518fe003406080bd01c60b843b78d3900f61cdc90091a0818734ac0258d1d00ca31fc013800701c6030c6918041001a0b7469682d71a4e01fc08f832d1fee51b208fc3630dfa063a061c00d05a234a416b94a480ff00340328c7f00fe349416882d704e2529c694407f801a030400380c500ca31fc1ba807f1a5a0b4ca628d291a6a11740aa407f801a030408f4027801a001c08393e11a510036025800701c6019463f800d024a009c03f833d090a030c69c8d2506fe1e3a013c1491a52019463f8273004e349203fc0650292001c086800d00fe526a013c1491a5200340328c7f004e11620a4c00d00fe34c4025800700ca041c203818e824b003403f8d31017e012c68e800701c603340328c7f065a04946928149090a120469c8d33074a18341fe83f91a5e14048ce930a8293012c68e800700ca31fc69a833d021634844318d28824b01fc69894b3018701fc698806518fe121469c861d033d01fe0258d1d000e0194241848b1a6a0cf403f8d38804f083c00380cb04ce422c30794e31a61003600680271a4a030c08fd4710096347400380e30196019463f826504d63de469182751a52042c08386151a6a348469881490eb9030e06181250e6e1e840258d1d03aa347c00680271a4a047c0d78d2906d2349ca5882090c15030e00680271a4a047c0258d1d000e038c0328c7f00d23e8c00280410e4e348c196814c804f019463f80271a46081c00380e3001a030c0ad87371f2e09543d082431a52182c69382570096347408f836904a6075468f415b81860492013c2431a52030c006804b1a3a001c0328c7f023e056c0ea81d11a3e348419e81250e6e1d047cb87ff004e34c46078d39128e0cb47be86b2804f001c0258d1d03a2348419e81d51a3e030c00680cd018e03140328c7f004e2f1c2b282491a5e19cc348884f0ef10926031839d0072081479082570a3617ec835415b8186056c00342438186003408f81af8096347400381071a4207440adc0e300ca06bc63f40c3801a012c68e800701c6019463f806904e634a408581071a6a34840e8811f104e3ef439b8fb92616030c6978009000a)) (q (ReplayFast.packedGroup 6 0x449a6cbc01b23f5360600d8f5e8963006c2584d6b803641ea21ac01b086935a600d92789abb006c9944d5b80364cba6acc01b1c05355e00d8e20993f006c64f477780361dda655c01b1955355600d911a83f7006c0fd4d53803640826a6c01b2145351600d90a49917006c81140e180360382259c01b096500e600d803892bf006c7754935889a3ce2487c83724e524264208836920b06ac97f48ff8c3644e2400c01b10010a8e78785bd054523e600d80af230232145b58faf039120c6351834a8d3f0ed43e7869d0d3e20c42f448f3a58a450a477c22f1b9d239e0578b6b0392108498248e18cb602bc16448dd884a383246bc0332559233e962926691330a4c97280c2911f127c8214243876a090a405c2051b2d186e00d861a8f1f19dc9c14731870e19fc38d452186864f12287c01b0caa331414980c30c961aec8b881288a1b041c91c44cb8a42322a251c6bd12bd110e295940a869309bc5d8433f8cb6110a128c56f22b1035e24183e281ab155422040c78cb20ea203ac0af067d01ce05a807c80e33e244254067a71637ea014c73109d9006e03380d7018e01d4038801b005201cc484862911320c3c122875280e7035447c890500ce035c063807500e601c400d80290de22264187862b25461d4c43a886d047e20ec5b18251119e0d548d18379225a243a128c90526ee272c47f40d98d9e228206ac0d7018e006c014862511320c3c122806700ea01c43a94077a54617249aa4067920a226449a89091a8a238436686f510de200c3c7890f00ce1614473854f00ee237406a8d2921520ec44798e55192d035649a89091a8a238436686f510de200c033878f121e1614473854f00ee04fc46e407789921b3403b807300e214a47b58f35025a0ec48df841e80cf24d46a280d901aa23bc2d183490a9223bc48488e10d9a1bd4295886d101621d441d886f1006223c03388dd09823dac7ea8f351e72143c28684cb03a203d4251825103e10d2648488e10d9a1bd443b88250a5622dc46b807300e245ac46e84c11ed60d247ea4d45926a24243c7890f00ee01c4373859511ce162c477853d235e237429686f910de21dc401882526d23f726a0c67724e11e3e4828d450f1e350429e88e08f1f1c243c7938699df09d46774d459a8a24146a689090d921bdc4368b630de2241403b80751aca496498b865f11f223fc2ee91c90c41351648285250f1e3514470478f80ee01cc8dc878f121235363138629113223e42b288f28f1f1e3c93788f88f1f01dc03a878f2515351636985010a4a1c2406c80d50b56351448489050c4e23e4333857903fe45f42e24d458a52496c46e4d418e1214049c34d3f852e0dca69cc06122d134de32a914b229d34d62be84fe8f7b1ef46ba80f71ad11ef607480eb1d71004691e80110f7934ce0e881d91c9934c604580911a9934be2b18497237934b624583e89a1b34341078d472436467c8c14d2b8896110a5a3c6ef0a4646e435e8d24963b2e345b98b47269a2c72694c5410aea13fa693c3911a45349652190fe9a4701bc2458fba9a43132455d43bd89d201341de4d0d80aa343268fc6bf09ba347a26bc37509ae49b268fc4db0071347677186911d7534361078f9884b7196c12d4ce18e3616aa4d7c5290a5a26ba66fc4850d2212b266dc05504892cce2eb8b330c7d13d627a8f1899b30d843718de485530e1497d82a90e35236e36588da99ab030c24c913899a7016c122420385f24592086c20302192d065a08b8316da149c5ab480f86624114169880f0f65334610582d70505332e32a85e505221922449c07b112600fc0034cc585261e9a660c49926f1224604b88908bdb172411785ec997b50843154cb9890a4922654d3291e89328e2459102993b4b0438d46b3811e0b3c7de468f8d661a3a63fc38b26050f5e1eb86b922a106a62a481a8981f48ac8694bfb894a1a6a5e3c52d1e952e8e33b9108974317540cf472d81d61cb25cec223033d0f361e6829e97370d8c0c84b97893211025b3c09305852cbe3778b2e966719ec8844b2f8a46093417887ea9547034483d86ef1f364552396c44f09021cb24f6c30f05850b6616e82d91d15257e35b852292b7048ca6349558b963e0a0a0cd9f0db62a8a09cc139028200e2427c1cf109d1e962de87a486eb1bac1ba4951839e4a6a30fc0f50c3d24ce3628932920707448f148cd8cae3bea14cc5e70531232e24388ca917b1134a5f48bb8906426a181c5ad0605229e15a8f56914b042c85b468b8e321a2a44ec0ef2825225e07290be912700f49fe488d8a9e5092012c031004921a637888689103022c9ea487980e24c22435c49f1e8510d604c8434804b007401248698d9227b22bbc57712bd219e1208245042236a212ac56704a9218e02f8f58909f039c0f9484b83aa4fb2025c2bb009520e62bb85c4901f1da43c8947b21f11d5e15093ee80d701ac0ec8756901307943bb47fd8ace3c7a3f6c2ef0c8644ca3f5c6b524251f9e20d841719091f7e178826a8f9f0ed429694168f9b04fc2a491528f9716c42ab84a1084211d23e4d24b0df11ebe260913e8f530be4250869a8f4b24dc10e47238afa3d3a128c1d1072201343bf877b1f721da4391882706f6219c12885d30cd618023d1cf37239d14d62be85348c7b199c31e425d85be09723cac4c10d9a14b437b8fd510de) (q (ReplayFast.packedGroup 6 0x4a0251dca49147614ac51f49cf827e3daa213c427145513b64e78d2088e7172c2f484730e55109e4b69377144d05460a886cf0dea21bc401842709da2c4a6adc2230f5113b62bc81ff0de2153c6ad86c3025a13b450f83771e6a278a589cb130d863cd49a54b138af21f32213c1510af207fc36786f510de20ac40b8427162638040e2918d0de2153c5cd4e018d9e1bd44378841100620ac0968f5909da172c7138d91076a2a9c7d28fc69627054436786f510de20ac40b8427157e1b3c37a886f105636444018faf1439109e2bc81ff0eba04fc2a28e01097e071469a81990762389c2ac8adc82a305447e68427157a2b34260879594460c548dd862515d5109e0a887950d9e3f340a386f310ee2094213821d24f644f48c0479582a23f3421386cf028e1bcc43b882516261e5450f83151ebe273c8dd862515a11e5626086250f2a0c547b491bb155d3da631286cf0de621dc41283151b9746ec45b8b00962721dc412886f102e3d7ca2644278d9e051c3798875107621bc401812d027a04dc10e829922f23da44728a1f076237c45ce8f2485332b144c1862526ee2b020a8cfcd02a21b3c0a386f310de21044158abd15d223cc2e58e271b222aac1d88223053105463678fcd02a2051c10e86f310de210458980af0cb62afc56784c124ed05467d88fcd028e1b3c3798877104a21bc40b8151159e2ab47af8dca82a31b3c3798877104a21bc401882b0b9636440a88329084e3f4c55c84c91ebe2aea7d8c12d0d9e3f340a386f310de200c4158f591f6236427e9c6f310de200c47984ed154d3f363678fcd24d13f468a18fcda61a0ec43c9882b102e389c9bd9311155a2b3c6e5cdcb15b93f261bb8a1e9f8f287c1bb89e291bb0ed446e4b6b96d6283a7ddc2fd13c53ede03a850d11c122b6379886f1056389c1d88d910446172c4208fb7115a27ba7dbcac511e62aca09dc143027637c27dac24f144d3ece6428d9700fd1f3e71383b10b961b3c29a8fb3206a288c50d87cf14393ece4c188f313013d9e7b3855f045a27327d8cfaf02a3287c50d815114393ebe1178329130613b44c247a98f5201d268accad1601167e2cf8d149627497c2e58b131f4b088c1d888ac9f4702940704299915a0a627cdc95f051e458a7c6c0e51f1906b601681ac93ef0e0c4fb469f8a5a1a7a151c57f0545337e07b8cde82831b340a0475781ca1d5a1d5c49707553e1e07a8f868c1703b43054f998ae6455a27ac3a109e92cf601a8b3c9a630234698495b869a256a7cac48128511826167860899730b5465c49c5812627126eed32d1bb93e3602490c49f1703cca5143ab8756506212cc27104b13e2624b93f292570b7c4954f87890642727bec273242937869968de096d70ddc4ed48ad91c222b45b54f7982b62b827bbc3a300c20f7a0fdc1fb03890fde1fb86209a43348455c4f6b8a9e07fc2bc8d5a9c7b38f44b64f61a5d2289a473c3b111cd3d7e8d381ef0b653d6656784ed157d3bee33192289ab72e6c8c681c4951306ac7a2431185760c42540c28f044129fe53f8a89150129fe296852b14fd2926296852914912d863318b8a96bf40549ec47678a9213e42a4876702712cee7a584ed16bd2a262948a8892bb2cec296895c95232a4477d41ad806a007c6f08d5b051606b4070415d8a7a0574548c6bd1d05089e5b08226950f1b3c9594a83952214b454146eb952a14b4543415d8dd60fd40ae4f57876a2ada7a7c65b21d93d0e9c690910cfa11027a0c05b00be072a79dcdc7039535ce2c78d729e6f00e46f88a429e6b19649664f31863a32b2797c00d27193c9637b886f10061ee4935832a92c70ddc4b1430d81b6032418649af8196037c25e49a3935e268a78fc95f02724b1a789c6c30bae3dd2125cd4704952d1609b8fd296772d142958b3a828f051c566852915790f761ee8df09b030f046c046459a8e3324162424d849a1912788c0c926b93c3e02e81ca967f1b1426786be868b063c1a28196844f089c59f49a3934614ac4d3457b87020e0c07043d98af60f6427c84f7078a04e21ecc57b09a2257c09c83d909fd3bfe2d48efb83ce15aa775c2c519a60b1a76dd0cb03293b360f680e098ff163c63f8d72816f04fc05b4ebb82c22d1a6b9c54f0b2212cc6b94e6398fe39862a786839002164425946818d061a040704e5786f2091a68ecd1d1dbd3956096940491f315fc47c4e53815e15fc0e348e78afe239a33cc6790cf60382726c4c921bd27de18e89f68f4714ac3d14e37a7f61c6a6b9d42301c135be264943c8e0b1c1416542a98dd20aa268ac59d01c1323e71b8c8f089e11346b74c8f9d9a114c6b944cb899634542268453191d38de6ba8edb08a23b3a454c31d070a27ec45491729c6b43ac07081fb20362002717c13f0afa07fc2a281cb0b8a407469a47a98f523212714c2910c99224616290c9059120062bc88008037006c4484b4780362d1a68fc01b1a3d349600d8d2489af006c26b48638036218a64ec01b193904e600d81389547006c5514ca9803632a2404c01b1011099600d82648bbf006c2ef4e2180363ec2706c01b1c5d380e00d93a88253006c0944065803601924e2c01b138937ee00d91229be3006c8a04de5803650326f1c01b2755378600d93409bbb006c9e44dcf80364a120acc01b02b1371e00d8de0875f006c1d74dc58036) (ReplayFast.packedGroup 6 0x3c4c59085d7053e248c328831d0c3a085c0064f6b8cbe4df27b4c6e9063a3d7e1c29041254e38da18fcf130bae248c361831f16f93d661c2878a863f0c7c6ac4f439a5e191a734c26106bd04ee35c813b280917661478dcf134e17640cf4dfb882e17e26e2c413033d35069548196949f057c0c849a9852e269a006c25f00191fc63f889a89373104c9f549b58052272c378836310ca37ec71e49a787aa0f0c6e7499d8bae39a46a04997937212944ce4965852e37123f8c86f1006265c3f889a71fba26d24b0c86f1006265c527896506ee1fc44b04a4f90de200c52787f112f13ce62be819f0276475279ac651259d396e6ae94148fe321d4397886f0fe2396a797c62512ed3c5e0f380e0932f265c7ee89989da3065c0c981dd02c5396e22a83510842396a73bcd4704be2242734c60d1e0e22ca72dc65f1165187630e8d589c03175c3288413082e0c2c3d78d470496097c7974dfb853e105c185875293db032499b422184421afa068c0970126031406889ec844308844af4dcb81924caa6dac9af21a536c60c293d09ab710cc0704d25956a2c242128ae48cfb19fc33e80e08623016c1884d218b9e1984212925c92131094704890926ed33be26085272549243e2e5935f121d339625985c495272a4c5424c95a52e2d22549ca8b0a4e2a4a4d1c9a3137626cc29389aa96872d0c1da8b18973b12c478b4b7d89aa4a325b0cfcb08f5273e4e78b2896b33d0c1cf90908bdf0ed42f7425187a609425aac6490c96178c2204b4f95b214a45644b4d893e18fa541c6cb0d9e2a0a5a5c36d22e20e3259ac49f0b5518e62f2861b0c72025c3e7443f835615cc26d843f0ad52c4e06f9286929b25345a68b4a8c83032c066868c8c731a1430d86410c720344589494d96b22d3c5aa493996fa2e02496cb570cc62d6a492c925125a253429389388c7b1b4431e4b21966a3492589c5e30f9e3c8c3464a3f8cc22d824e7c3b516ad26de99d86f692fb4cec37a48f3889e17fc59048eb9cbe39a46da48e78442006c3104865a78a14bc9c6400d801a1922418c7cf1e1200342f18f228f9f192432580990c351ebe3d791b319ca09cc73947af9d2a33bc72d47a981ce3e3a152ce511abe0a94745479181de0b4418087b30e761e4443246f388a635fa2efc03f007a001a299c99f084a26da278c2e90d1110d66fe8df90d2237b2213c53306a1096e95c86f482a346642ef8dfa825f2aac1da8abc805300a453a812f02a200a45248b6a825f00a40a8825b025e29c45b584270d924c8c2c58a7a825f29c4097858b14ce29ec36484f0825f04bc43793230de904be538882b14ce04bc534425b82a21bc429b89ce82a3096c3d481510cae00a410e8a6f0de629a421a928314d91bce537865714d628fc534425b8f5200a4379825a8f534dec0a8425b82a200a437c886f108220ac538821d0b961f3c713415182a200a412d86f394de14b4534425b805229bc01486f910ee209453388b714ed0546988802914ce29c4537869f14d214dc53593230a563f42014c02902a24db2014c1510d9e2c1c01485371586096c0ff86f3230228a409686f5062a21bc43a87b910061cbc21a832b15c2088c26192650f511bce0a8825b0052162c5858b070d9e1bcc37a886d16c6189492c8afe8de70544014853715862ac457b83b502a21b3c51486f510de20ac2c0c831274d096e0a88b07005214dc5618aed0a5a1b3c379886f10ea1cbc43b8825116e2ac432d80af227e1a8c12d829915ed096e415915b04b617aa014c1510d9e2b4c2c08aed03fe1ebc8c0812d027e1bd40148ac28f5f0544569858115da29240a88ab115a6160457686cf0de22bdc4e78ac30f2b14a4479458182a22c1c367852b0de621dc41288b71562196c05787af26f62b0a271cf4b1fba04b447344278dea21bc420882b1159096e1d88d5a82a3096c0a884e304b6087214cc57f0e49096e14c857f0e4a0a640a884270b1602bc36786f504b62be42c08afc84b74b241d8825a884f054414c86cf0dea21bc420882b084e10d43ca88ad8b964b243e7cfa51b211e5632d8ae925062b7221ac4d5127e10d44be44278a6e1f3c55f429982a2109c14c84e38b161b3c95f84670b021bd214cc42702a20a64271458190da2d8c7b142998b161b3c31286f510da0a645b18ab71ec62aca14cc58b10de21b44208b630b020a644568f6314562b8c3ca8b00915b2b9c58791251609138e0a884270b162c4c14d86cf11d62ab450d8aa5156e1bd496485cb062a21bc436886116c6138c98b88ac91d7109c58981510b161b3c2788afd0e6a2be2278cc95025e1f3a213c21d084e054429b86cf11d61bd44ea862510da0a642968a2309e22baa14cc87510760a62475c6cf28b21bd42e5886f10561f3c296834b15551f3e96a8a1c8f2b173c26192b4884f109c10e44f18b9e4ad42618ada884f05443e789d50d9e1bcc43a883b053213c42138adb09861e52213c6cf0de621d441d8299084e286c5548315098646ec3128aae884f1b3c3798877104a21d441d86f10a7a18941b18db1084e0c541948e770bee3b442738dca89e321bc40187b9025a04dc09e84f11e960ec44ea8a2111d649f46f88b9c93ab19644ea42998a6e0a623e7c1510d9e1f3c5748aad15f2129479c47cf8d9e1bcc437882b0f9d2c4e29b8150949319649674a3f8982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1439b810b1d1e0414674806901fe357c04581091c7e12dc7c58e970eae0da474544b78916122474d8e9d096e3eb2766c77b01de421a6f8c6c10f4935a60d58d3693a717ac2f4822313a533863bb801b19c124fe32d8d69127e3eca6e7c0ed1f1d2c962b393ae94b71244766412b8d721aec09540778d9601da502c08f216500ae78d802a93af426c1f48ed30bfe3a624decb25165249645964967937a259a11fcf41047d26f64de8a5b25e2275a4dec9bd14b628121edc1ed0eed0f1e77a838525fe4bec48281a707b60f1c14b828f0439195e3618f3687b70f6c14f9288878f195c6f883c71b9d236e01492fd11b53f565cc87f09cd31af435a8e689fa72be44c582fd13d13f4611e823b0071049e35f8f21024e380a7e6c0ed01053f160378091090e3ef27e1c2d104de47427ddc45316771d1c3ea8fb907220dec1dd85fb2661218e08c83a310c5157e59d855f144a08ac4f44fb785c648127d8c22f131d054659c81509f5f13047e04a5794ae49627d2d14f0d76030a7cac5cb1de64a7c40c4f6b8356469435883728ce70ed43394f67827e50227b2c51b0a2a3c82675c87d19d6423a7afd15f05823c0a7a9c2b104813cee437886d102e2d8c5ac487d8902113443e4f398a3a463246bc04300fa50c40768e4088c3235c790445f88be1182787c0db1e1d2a2654485aa9e27126c9b24f0f81920c3a778c507196d3a264c28e779f762b5270ac0df201538069e29221058537d6931836e9bc73f2c2204dc9820a4e6a27dc95f09f5370e1738f469b031f7c9da8f468d1b1b8c37f44f589261a32279c4f309ea107a6bbd19f20f23d1a2fcd0b50319176e32c85db047617e2490c6b91242257a2a2cf531e950f262ba85451e3e257c1e484f6990b1b8c916485990b233241798f4687bb0f7409d424b841e092a5c8c667172120c6915883093a7238403a83b105c6434c6424355a5d6274a126c6e30d8209341aa41438afa050c69c94049ab7050c1e9940484a3050c1284d07863a2e8c7af4a579f863762526ca57149a2912607cb2d076a2d6a5d1c31d070a44da3f5c15f06ea135c13087ea96cf33345104b4d8d924a620a8c31d02a12cee2f38f66965f0a3c9a34793a61a1e4c96e83c10d721fc2551caa307de2cba541c09716cd29fe6c08de2886f15e40ff9024878b194c9768a8d0ca60f1421b8474927f15fc055923682bb057425a815d127e07fc41c493f8a9e0572447c1a706e51bae5a6864686b310dc01c411b815e194c2bf8fb711c201d48c081c7051a0a44869811b061e37247e2847c82bb4dec01483590dd61bd4437882b02ba02bc3298353198a088c2f885eb0762171c6078c8486b305743788363015e0a6c2258dc30fce35dc6bf8d0682bb05749bd893e82bb4dec014865302ba10e499f8ba306b1057699f80290bba194c6fa86f910de200c2bf934b22b60ec470a888f03f205740d28e01152207146ad812d0cbe19dc6b28b3a8dd7194c36486cf150629fc1e786ea927f361c296934a86b324fc35c83589c6b194c2bf923f127d1f261d887c89c2b12dc5314e01834e04dc0e24dfb8ca610cc24984749b8b2e644314dc3882610646424d5ba3e60e5414b8038911f19e44474a91827a3ffa49fc439127d223e32983950c8e4e946ad43598afe10e41ac81ab1522223a5ccc037248d2a567b28876951b2e646e746eb952a1bac295909f151934561498b4a97330a5c6f043cf8bba19dca0e83f5278a49c2056c0ad079e38525acd1131ed6155a5a8c293270619ec5a54b338cbe4e0a540c3d309fd29661278a588f2b1b343ca44ef876a13ba518c6670e95271629489ac92c309cc4b046098ca218220a0c50102810eae35c83aa936b15e471a41fb8af207ea4d4d0eb1e7515b62b685c4934f0e4c7ca496189064852304c0df166504d60778608809704d4025494d81fa2712455ce271bb22e620e6c1cd0b4521a62e590a08fe3030c66a84408bb30a4c0a6438390560e0a2c0c22f260d13664558e2687ab1b142be916087070ed42c0431f82fe13fa0e5c4bb010e04320cfc6f10c550036312800d033e0f446ca8f38833f00344da819f001a26d459c89cb063e14940e58a8100662cf40d389a725fe0e0c0a381618dde058426c9360863f00344da8b39063e0e1497d85d907aa2d4218fc00d136a0c7c0cf43c3960e3454587419f833e1ae459c831d16a2481c6f8431f936a003459c8a81034e0ec44e589d50d0a0c7437c886f100604dc81484bf0d7213ac6e2894d14623a241948dc2801b00341e8829f10d100360e5800d053e0872006c1cb043a26d400681cb07860c7c5ac8923070a26a218fc31f028d0f0e4da800d0dd21b0c1ea83c3124635ac2eb86bf097e0c2c20986511bf60ec40e586f910de200c4b08b591a8e13ac3d787f092c3003448289b4801b072c10e83d512c2072c4da800d028d258632881cb076226d436186f91c0246944b04cad9b96006a434c1cb0439187605492568397072c4da8f351ed1072e30e8d7b039626d230ecf35136a32b443486f5063a187495f4cad8f160de443f92be96a302a409e8b50839715e40ff8cad1502067c6f8813d03952a0632c831d07aa35646f88e77150132b618e81a7026e055c778812a964304f478741cb838a072c0d380a91be118764368b6310de21049b68cad1ec1003618e85d70d86) (ReplayFast.packedGroup 6 0x74474b895b1bb5032606b80790192104c0ca40fb8a0e182a064c19d00ae0324091831d02c5035e06b8e99018a03340658c9f1d1e03246aa8d5f020233a425b8e9f08b2113c74e839f2006067406282ab1ca2018c6ae40d7819a032c0648d551abe040467484b7218e3a7a02bc4b71d3e140402b8e9901ae33a4a1887370e7a1f6c3b2878111763a6c288851d1d42376c0fb884b1d2e384ca1a81d91b4203ec093c1b11c7d03ee2d791fc81af015c74c84b71d3e038c07c810101ae357c71f8e9b0a2214747508ddb0b5e3e443a487810bf9035e02b8e9901f2357c02484b71d3e114c28088bb0fba1d1479b4057896e3a7c02b80a189063b4a02bc501033a12dc74f80a100ae3a8428885131d36376c20a8ce9138e3c9c093405781ae14940ce86b70d7a031402b80fb0a460e746ae40fb81f2357c02b8501033a12dc74f80c50a3a3a6c0b38da1008a33fc74e839f1ab9035e0508501033a12dc74f8ce901ae38fc1298ddb0a3a3a6c4e38781278e073c07d4253896e3a7c06b8e3f03a2247c0fbc501024e067206bc501033a033406480cb1aaa357c44b87370fb61d9406b8ddb024f212c07dc3671c25035e280819d0d7612dc74f80cd069a147474d80d7272e227c4a3838f1d3a0d942ca8252814314040ce86bb0d6e1af425b8e9f019a032c0628c2d1d2e03ec6af81f71c7e040464f8ce91d1e0b4c15681d703b2384c6ed851d1d36225c39b87db01ae4e5c1c78e9d164a049c22580a0855b33a401e808b033a038c9d18753042636920fbce970a02038c0e981f719d2040c74782d3055a3a8428885131d3600446ed42ad83ee33a40818e8f05a6074c07d8d5f096e3a7c2d7808b0f52072c47641f783a603ec6af808b033a12dc74f80e300d200f41568ea10b5e204c39b873d104e1e0416c884f06d6384a07dc4b71d3e038c07c80fd01f633a47478e3f03a60ab475081f7000621ea156c5111fbe3a6a0fbc5af2199067625b8e9f01c606747508b7d19d20ab46af80fb1c7e16bc3208e9903ee145428f860510263a5c39e81d3210114566168485090612047518e9b1d3a145428d84691c7118160fb82ad1abe190474c805d033a3a845be8ce901f638fc25b8e9f0b5e03f474780e3185a147c4098dd10e821a443ff8ea3095241cc2258cc30c09147e0fb85010c823a641568d5f01f638fc5be8ce9096e3a7c0628c2d007e01046d08e511afe3a6c3058ddb0a3e145c43141f7833a3a845be8ce9055a357c07d8e3f096e3a7c2d780fd1d1e01a40718d7f1d36120c0fb8ea305aa1a4466f8dd10fee000c01f88271b42073c2b6c1b71c2507de25b8e9f1afe3a6c24182ad1abe06747508b7d19d203ec71f80fd1d1e07dc409800310f615b474b487b80d2074c7c58ecc83ef12dc74f82ad1abe067475080fb1c7e16bc071873d0f0215b40fb8e968adb033438c887b0ada04926bfcfb30c8306747508b7d19d20ab46af80fb1c7e12dc74f85af01fa3a3c34488d70e7a1d043c087ff10fa3a7432080bf23f9116622c8d7e9fe3120474e42ad818a03340658ff11c7e327c7478b7d19d20ab48014fff985a1c1a7f8cb7d19d200f40ce8ea1096e3a7c2d788130e721cf43a28781109e384c7ff8e991fe23fce225844f1fe53ffe5be8ce9007a204c39c87451f2312dc8448e9e96fb03e46af84b71d3e002474c8453033a3a840808e3f0b5e038c84487490e9a1e043ff84a9017e4f1a004c00907fe3a6a004c0f91abe040471f819d1d4212dc74f80e316fa3a64004844b089e3a741cf93e5164a155470981cf1f224e540d08da1022a3fb27c8c5af207a3e42004c4b71d3e120c0808e3f01f2357c0ce8ea11f0e1fec3fc8fb90e8a41546d08f3700120f8c2838fed82ce376a79bc0f91fe2357a5bec1011c7e03e46af84b71d3e114c7c387fb1f721f549ce93911bb6059c6d0419d883a3cdc6af84071d3633a40ce8fed018a03340658e3f193e3a3c44b87390e8a0ab442840a19d1e39445be8fe101413fb679b8d5f096e3fb474f419d9abe33a401e84b71d3e120c0718fdb1fbe1d1c3ba877f0ff6431c74c819d0952213c225844f1fef384c7f9d3e71d39067625b8e9f0b5a372c2aa8ff1089e3a742b38e13039e06727f8c0e3013d3f7e28085130c16376a79bc4071fbe1a2607d8e3f01fa3a3c07c8ce9096e3a7c74d848300de038c06680cb0086440c03e85fb0e6e1d0439d87d10ffe3cdc3488ea320e61a2474b862d03a6527445e8e8b0c863a7279bc4b71d3e1f6c45d850101f638fc07e8e8f090601bc0718c2d26e212b474e85ad04aa384c04681cf1f16009c3598e971d463cdc7454fef880e3a6a7f6c4531fbd116614d82ab0542394422c8e8a9fbf104c74c4fdb8e76225a5becce90ea652047284641896e3a7c07184a908963c1c25b8e9f185a337c751860d118e4efc5be86409f670ff474c4f4182ea376a79bc64306ca51cc302907e896f038c07f81051abe33a401e84b700f93b4e1fe8e9a8fdb412470944b78e721d1425b8ea3020a33a407f8d5f007a042c74780e31da6027481d8757053639443f68e8a9da73a7476987370fb612dc751810519d201a407f8d5f0116042471f810b1d1e121c9ec8f8b0bf641cc74b4f1b88323a8225bc10b020a03fc6af81091c7e33a401e88130e7601a474784b71c26073c81f848b1da7100c74d44b78e72)) (q (ReplayFast.packedGroup 6 0x7ce6748e511d1e1d4c4604127800a368408987370e7240f43a281a10012075c74b84971aae32ac0934071800a36840898ea103e61eac0388ce8850f00146d0877520910a1617481e31d1d07ce0028da1039e4f1c74f80ed07963a642d2855512a107c62aa85a483c703cc0f8418183d607846ed85fd1c7d05f60c38ce882ab50c47fc887c8247100c74f409f880a3a6a02cc043102500ae2088e9e800b00142d6802b1abe06f40db8e3f1c26073c02c8e99013e3a7c07a81f30efe1ceca188ce9024606047504123800a00ac6af809f037a15e429285c4813f016474c802b1abe06f471f81b71c26073c00285ad083633a402180ed219901660158d5f037a38fc0db8e13039e001402c809f01f71044674409f8b5a03b40f9877f0e76027c8568e50813f11bc6168f5e80b300ac6af81bd1c7e06dc70981cf011a00142d68e9f01ea07cc3bf87830e761ffc02c8e9b00de120c7c7809f19d23f348568049095a0bec72883111d1d027e74f80591d36120c0158d5f037a38fc00285ad01ea060407d8ea080b301641ff8ce880b300ac6af81bd1c7e06dc70981cf000a16b474f80f503e61dfc39d8009185a42b47288ffb2599012622584691fe212a2015c0050b5a00ac74c804919d2027c71f812300b23a7a091c1231c26027c71f804919d20554002416b881a3a820aac09501ca16b400488970e721cf43a2878103e6074c74b849110123514093ce8b0eae3a3a091c09f013600142bc927e813f07fc00240498246027c74f800500563a6402481811d4216b41ff8e9b090603ee7f681d10bfa141c051877a813f00ac038c4111d3101260738118805700ac07280e7024633a2015c00500563a840248ddb030216b467490c71d3e170c71f85fd1fb61dfa024c071005700ac6ed8049055a384c00285ad112e1cf43c0884f050d01260158ddb076200142d68009185a078c0d88e3f013e3a6c024844b08a6114474f8e9d1c42059c67488970e6e1cf478185670fb61e0452081f3052a18ec05f92df13ae140484a404980920454156409f836238fc04a802b1bb6012400285ad001203ec225809f0e921e040f981d31d2e126c2bd8f3881f706c471f8095009200142d6800901f6027c3a187490fa21e040f980bf03a63a5c24d8fad1012353474e8def297903ee2288fad1d3900ae01585071d36001402485ad01f6027c3a487810bfa04660ff8e3e81f701242298e9f080a170467493e31c7d00ae002804901f61f843a4802b013e3a6c22584511d3a3c1c2aa8fad1c2607540aa40fb800a16b47938781109617f40938e1280570e4402485ad273a0f9c1f193971d3e17ec05f848b1d3a17047518e3f21fa0a6c4528e8f05423a447454005985a0014015845f01f5045644b80e5218503ee002802b091a002425e40a194762932038c16b1d4100ae038816719d200ac74c8e9d072600142018e9b090e02846af889708a2067439b85010fa210ac24881eb23c9028674e800508063a6c243802b1d320024038816719d2010c0348091012606f40db8e3f1c2603b440981cf0e6e209c24881eb059a0382038ce9d000a376c20c840308363a8474d8ce90a0e00ac74c80431f1a357c0de81b71c7e384c03888128057103c002ce9f022a3a8400285af1c7e05946ed8e9f022a3a840158e9902fa3a6c283841701f633a2002c02b1d323a7c00281651bb602840158e99022a3a8408c85071da50466002817d1d3604640ea82aa82fb00ac7d94119822a3a8474f800101461cdc08c833919d104660bc800580563a6420b800481471f6c3b283e3002a053a002cce91d3e38fc07a802b1d32045475080591abe06dc70981cf278e1e0439e90ad1ca200140ca405981ea00f444b87390e7a1d143c0809f050a213c2258ff6800b0464674802b1d3204547508e9f027e002461681b71ff6384c0e793c70efe1df43c187810e761dcc3ff8813000a06842aa884d1e563a6c4e38f870bee140422588a7048211841888eea805700ac71f8179005638fc74f839d19d100ae1d881151d423a7c09f8c2d0b5e028c6ed81eb02ce33a420f94311e56126c28e87370e7a15542d487d1212a1e046758f0d00563a744928e13074a4efc2b1884f0c22357c02c8d6a8147074474f81151d424f1c3be87730e8a42246af81b70146384a08ac1151fdd00ae24d825503ce3a7401585a2822b104c0b58ddb02fa38fc74f818119d2120c07a8e99008650c41c891030e6e1ce439d8765218e357c2b6860b0a12142c0e8806901ea023408a8f9d0e420c642e9886120261f0c8f88336873b06f48638d5e869b0e5c7e293d9085a0b34335862d27f63a8a156c16719d103ee4e380fb1e4e38fc42582ab8362384a143c1651c7d094ea18844d072646b439c41f58a0e0676a248896824705e471f41019b06371206bc1711bb50326229828680af3f84879402b8aaa423a004c0091d32067402b80d71c7e040425b8e9f01c603247098123020603e47478d5f1b160124229908914c61d243a687810ffe47e4751802b1d2e0b4c46a81f50f1a16bc2418ea103ef102474d412380123a640ce805701ae38fc0808ce901fb010c86740c980123a640ce805701ae38fc08086bb0d6e1af425b8e9f01c630b45be8ce900d2235c863873b1abe03f434480a71d1e11e47d68e8b1d3a1204359400981920024674410183a6) (q (ReplayFast.packedGroup 6 0x3a8c75080051b42006c674803f10261cf43c087390fa602fc23f800909d20e4c1dc84510846357c4a880931c26079c14280e08037005c74e800b090e3a6c24080d6801700ac75180491d2e074c05c8ea1002e3a7404880051b4200240058ce9007e03b440980510e721cf416982d90e8a1e04747801b024206040f38d5f0b5e384c1598e9f0796407474c400b80563a8c0248e97017207bc002800902fa002c05882d902aa006a005c0b91d42005c74e80051b42002c0378e9b013e3a7c1ff8e9909d21134064409f80de027a0bec0b903de001407a80e701e63a7c6af8e8f012604a40aac1eb032102c60248e9701723a840e980171d3a0244413877b278e02c2090c1d3000a368400a905703c60a6c4528e8e80a301a4028402b80923a5c17081d3002e3a7404880051b4200ac6748069007e03b4028cfa1102500ae0288e9900923a5c17080b91d420ffc74d806f0056074c00b8e9d012241c2028c0491d2e0b840e980b91d42005c74e8091000a3684274807119d20144005806f1d36032422680d7880a3a7a064c0171d3a0e4c0028da1009a0ee43eb87610265014600b8e9d012202e475080491d2e074c170807119d2014407a80b188363a7a028c0171d3a02440e982e100e233a41c980051b4213a40268fbd0ea244743af87d51f7e1dec1dc844b08a2357c02892a90536078c3d58e8f002632cc8ec8e8a80e301a40768fa100b1012605c81ef000a065c20d80b91d42005c74e80051b42002474f801501ea16bc6af80931a9a3a8c0388ce9007e05544098dd11d321cdc3a0869100ba1e843ff8e8f009202c4659831105363a2c728820923b101c600a8d5f01723a8474f80f5002e3a740028da100e23a6c20b8e99089a0324226939080e300240498d4d1d4607b400b8e9d093603843bb82e71d163a3c34889a700e102e62038e9b002e3a740028da10826153c05c85010a264e5c0d08dda8173106474c80171d3a101c74d8397090e3a7c07a844d083a33a4a1891030e6e1d0439d85fb0fb61f443ff908f085a0d742aa86611d46127c0e6834c816b3bfc2d04017802e357c0908014802f02d424b81211d3e035c71f80b91d32005c0028da102fa140428885131d36376c241909b03433ca498e417d81ae38fc00b80051b4205f474d8f071f5a15542048e1312a233a20bec0d7002e0014616817d19d24aa40d085b9038a45842b39338834305f467492a9053601440908e9f090601bc06b8e3f01ea00146d082551c2607140468113039e15cc2d1844503da3a5c8748e8b0c8632cc7518e8f05c21a447d4417d82423a7c05c8e9901ae38fc0028da128621cdc81e817d0b5a09543f6417d82423a7c05c8e9928621cf43c0848300de035c71f80f5013200240c080e1059a05f47098567164a16ac2228023075a19f489c80b082fb02340e78dce8243106400b40d7802e106400b8e9f01ae3fba075c5550891035e00b80d70906005c07580b91d32048467494310e7603c403480090b7e09541328e13059a02340ea8fbc8243061c00b40eb81723a6400b80eb0e6e50c40be40eb8a0202e474c80170fb622ec2888e9a8173104c00b407187fe3a6200bc01700e2357c05ac46d08d63ffa00bc497000a368400b8e13022601c46af8ea1001202e474c80eb01624aa40118ce90f560f2c220875b016a155484640eb81723a6424b80051b42005c709811300e2357c75087ab0eb640f40908e3f037e03ac2228555034202d40ea84711bb6049e0b68ce8824300146d08ea1002e384c08987ab0ebe0a1a075cc2d22c102e60388d5f001230b410f846522c24ee203bcd5d06e5005e03b8e9f1d4201c46af84970ace41dc74c80051b4213a402681e70012026407080b91bb604443d5875b0ec61e843ed87d9273a3a6c7838f2d08960ee400b862d059a0a541448e8a817301c46af914500e2357c0d98e3f0ace048424b90771d32079c004809901c201dc74f8ea100a202e4225846d01d61ff414a8a8d1a9a1f3a075c0051b4213a4026838f074a0ee474d80c98faa1fec7c340b980e2357c0288ea100ee3a7c0d98e3f0b5e159c090849720ee3a640028da109d2079c04c800925524ebc7d68445071e3a6c47f80b90cfa140459a4077985a00240388d5f08c602642b381e7164a09b401185e30162195489c8f030cfa3f3a038c0050012026c03b801500e2384c0f38e2123da44144d7407180ee38fc0028da1002a3a8408981cf050e1d7c3d580711d321df42d2877320d101de7508099000a36840648ce901ca225c03b8e130796049c00a81f11d3101de0648ce91d4203ac74d88970e7a204439c87d30e6e1f6c0028da10ace00542d28f151d32140427483912136484429883bd091601da075c0c919d20e9415040c9883600560648ce9002a00146d080eb0226384c74f80451fe60452075c015000a368402280c919d2045444b900308961ce414d8f850266138407585f7205903ae14d809b001207cc32e82a48193105c00ace9f1d3242243a3875f218e33a40028da1008a0aac750801509ce032409881f721121d1c3ea8fb90e86114c045806f072222ec1bd83bb0e3a1b5c11483171f8103260028da102223d0200ad0890e8e1d7c07580450192005409942aba1121d1c3af80eb09d21eac00a80c8854302640028da1008a225c08a844b1e0e2c942aa81271c25) (ReplayFast.packedGroup 6 0x28a2074d11101ee03a46484225a44637a495e41f7906a51520fac3d70019007e4c18f6f10de21b4415881716c6195450e922f003a171c3518b591575002e00f800a83e7486c70041f1864240a20f1c57d1ecd005e0f5801683bb178447341cf812e25920e6c5dd0c7106fe1398790834317241da8f82833b06ec662419b8b9e363a051c803102e028a0cbc6dd1a0d06461b180b0830f0e147a341818a7a293a0becdaf0dfa36fa0b8c33b0f8220a20b5c0e51a9e224a0b1c0292561055e33e88fe82ab48ac86441318e9645d46ec41279ee63f9c90c41239ee61102090c045033504664ec89bf140e08ac52e41158e0e1ac41b64113974e2ebc9798bc281f719e49c140d7942e093c4bc40c9879a003205fc4c31e7502f69648a2881730de48ae40b1849e0002051c4c309c5027e365825b0c0101ce5508a970cc22a7202ec0091385014605482c6805b08f432b401d8ae635a200bc51727ad005618582410abe119c00e92b1100e0ddc0248e6706c60cb431592b7005a149400a85f11cd6325c901924d10660ff420b86cd090a1e7c7368cdd1c7a0fa407882770fc61f9416f8f810e82185a00ac377009200542e685eb106620ac3cf87ad10aa1a6c71e827704fa082c86382ae802b399c1b1832d182e005c34e86cd0bd620cc415879f10aa1a5434d865f002a337413e840b010a05cc44a8050802f399c1b1832d182e1bd477e88a10f6221d42e5865f002e00543ce8a2917fe337413e840b010a05cc028c97125ea2d1a016c5970d3a17340168c9680930bf44b6402d9cce18ac739921711420d8c0c5832d00a100762af8467100e4ac4120830b1c7a00740168e670c560d8c19680490b2e39cc90b869d0b9a062c64b88a100a3005466e404993ce27c42958e7c805b279c016852b13e214dc73b402d843a279c37c859710de21dc54a86a3102e4c1c41289df076238d405e87cb13c90076717854f256215e4403855f256e2734712812d1ec24d2c0ff91a7220a2794261801d06c605746a0401d863a22c463f89f314163dba00dc5790b89005e37a886f1056399c2f88efd06c61734196801519ba062c20581731ce639b42838dd2802b17ec24280f1220650c473687370c2a3e5c12e8e4e801700b40198eba8013199c33189c0800b29b4570937715c500060008fb300163a840028da1001233a401f8001002e3a7427482530245002e20380008013102c000c00b1c7e00040b68ce9000a368401f80150012005c74e8e9b072e01bc0058e3f012230b40ce93970852357c3f28f8503661d0470980811c32044c077872102623a3c1128ffd1ca2016c45c4015801638fc74f8001002a03c40934015802e3a740048e9b272e1f943a0800b1c7e00040028da11c32049a004c00b1c7e00040b8801b19d214040058e3f000a014400f8ed103fe002467b8072801300740058e3f0002077474d8009002a357c74f805d00923a62028c501003601440058e3f0002077400b809f27ae058c8c6810f014615cc2b540a39d4233a40028da1007e14040058e3f0b423c547868e9f01e201f439c8f850266149c2948af0813f002c71f800103ba140400d8e9b00a233a40028da1007e005c74e839700de02440ab807319ee00246af80930366384c08980151d3e107c07883a100fa202c01c4015a4760e2c6a94009801638fc00081dd002e3a7474d8397090e002400a889709223c5491d87371aae155438c87d11bde10c2039c01b19d200146d0803f001201cc6af8015022a124422584bc80e70014253800b1c7e00040ab8e9b1d42140c282801b19d2368401f8501002e3a741cb848700de024404981b3037e384c2b581130b423c547868e9f083e0284078807d0e6e1ce43a087db0e3a3e143ff93d9040a174c18b81331ab21cac2938529105212a41a58b7880a3002c08c401b801638fc0b680019d36002c71f8ddb0036000428381871d4100060008ddb002e3a7474d9397000a368400b8e9d072e121c00487dd0fc21fa4793842d109650d47098e97012a35341b48dee8037376c74d80171d3a00146d08ce9007e006c0289396803733a40008ddb1d3614042838ea1001638fc2df81e1000a368401f80171d3a3a6c1cb848708323a7c078807d0e6e1d043ed87d10ffe4f64465842d003612aa024c00b1c7e078400b8e9d090e50c407887370e82440c3e887ff117a423c9b8801b8cc215549ad8ea2800300146d08ddb002e3a7474d848700023a7c00d8e9908a2357c0248ce900e6141c78d4073809a426c028c7e10fca3c9c3a0807323d501260028da10222005c74e8487001638fc0d981871c263a840ea85070f56028c3ad401b9bb6000474f8e9b0036357c07d80171d3a10340fa8ea08037376c0008e9f002e3a7474d8487001638fc0028da1185a06cc70981d500363a3c2088ce9007e03bc0b5802b8a0e01f405187368037017445c8ffc8003112c0028da10222005c74e8e9b072e01bc0058e3f01220024227844d1abe3a6410f81b31c26075400d80f101ee33a4747818705660aec7508e8b1ca2141c00082092105006e0ea8e9b001638fc00b8e9d00361da47e282cd03c2355424f8ea305aa0b6c74782b31d15006e0ea80051b423a6c0058e3f23d6141c750818719d200fc3b8807c8017005c74e800b090e120474d8e9f00360fec74c401b8172005c74e800b0912)))) (q (q (ReplayFast.packedGroup 6 0x23a489788fb224223d446f8921232d02ee00186f91ede1bd448886cd11c6162c29b88f10a5a237a059c8c3115e000c46886cf0052023404886f510de205c00e88e92242157446f84c90a6e238a045c54114fd003e59988fa8007242c1018003115e230a001cdf10006022c04880b3011e358c1498d3106d20694145800f1e3a02ec2d383b909220d346bc84a5120d02ee3138e368167003c0598293267102ce00780031102069405d80b3267102ee1b384970d8211146f18cc50dc61b7425740b386a6272c9a288c71fa9003e0018089011a022c047857303563e6400e8d31038e3524147828b1be22cf46e3813d08763c8a001c1cf04a6029405480af05361b04059800f000602ec044808d0122023c97f83bb077a4ce471182b505660eb470786231c5a179c7748e1704de08dc3c487b306010eb604486c104a6073c1de83ad11e90ef6052859b234a0ae42cc8371070e03821d6c089015202941dd80af011a024404793391c460ae41d483ac8777453c149832506e20e240ab43ad91b223a446f90531201073e05781cf120e0eec0468091129e251448e83ad226214dc3f79245125d0eee12981cf120e029405480af11e202241dd914f0caa0a4c19287cf1a9a0dc21ddc0910776244c70f8918839f23c40e78959012200744ab8dd7244d073e057801d11b224040e7891087770234048808b08ae073c3f7922512810ee604689151292252c4a78249127907360e680c2875b0234048808b12b2251449d8457226a3d321cec0a5015202bc00e81a5034e0a4c8bb80fb07160734418434d8122246c48e89191c3e06ac489425383761b043fa870684a3161499c42038fea45b20e7c0910116023c8a4845682931ae426780ab89a21fc203bc01f00ee051c0a4815d01564c9443781cf0406277c3ca89e08407205c0ae8029040604be00e812f1551080e40b80290f2a00740978aba839f01dc0a4815d15561e5455e407782ba00a405580770f26279a03bc57d029200a40558077028627944b487a303323d42097c969025e3b9a0a4c01f005202ac4f18149003a2b2a0a4c01f02ba2a9c2aa8149028e2ae427691cd2649052600f815d0156278c3c98028828700a40ae879280ef365403b412f833210847d240bf8d3e288a00fc537017e04bc00f8af30d3e2b2200fc0290156050c00f89e0828702fc34f8f6f10de0e0c51140bf825e057401480ab156e2aac4ef8537154a14b47ad8655003a2aa405f86bb199904be0ae80290bce1bc40a18537029204bc4938aea829300a40a485370de2179c0a181cf0d3e00a49a48ac51582129495b82030f61073e014815d039e052437885e7028609445438a2b146a1bd495b887504461cbc2ca829322ee0be434a865f1c2a2d52128c15d14ce14dc37885e70052050c0ae86cf0dea21bc4018aa5155e16545549447178d05260ae80ab13be1bc42f38029028605240ae80ab13ea27fc49383b1076a14d455e41cf805202ac32a8d8702ba1bc42f38029028619544ef81499ec2249c34f83b10a6a4d2a0a1c3cf0caa0052055c0ab02863f8a03bc251087e06ac0e780768287094c29b8253053615f443f837902920dbc35e831d0286057409f935082930a6c1298377144602ac012821d0292066450f896914410526267843f035605240a18d5c84a70d340558377053628bc50e8f6f043a094c71a831d16cd0d3614d815d06ee094e6c3934b0d3e286a055c37704a60e7437c8877104a0a6c10e80ab266a286a055c8c505361be443b882502ba0e1497d92ff052e069c2d884a1078a02ac3e4934a815715fc329847508fa02ac1a6439d84a614b414d839d0a6e4d2a1cec9fd04a50e4e7f582ca871700dc32a85e505220ce21aece5b00710d6696d824482cb05946c9434d81320d6219cc649172e1932190cced0b5e333a18cc6251eb10c5e29e940e85ff2cbc10e42fb80c6015420f42df97be1c1a0a0cd9f02822dba16ccfbb21e50b4e1078cd2855f2e64a1742ad84d6037c9cf42aba78a488416242a58d821b7478942a18c4e4342144c28f06d9035e06b8a5e850f3ba48ed863084fb0c5436c87c1106a4ad419d8603097e05142474011849e0c5436c85c9045e48bc41488330f8220d43cf833706761804a2a827703b20b8433482ff002109b6165805510cd08f635b913683eb0ed49b184ee83c732ac64e41a984fa06a4292802903c61ba42c8831d0972163c09f89b483c709f401481a90aea1b1429282870d9a1bd4437882b102e38bc0fa81ff1af61d7492d81e30e460c740d284bf09a209b41d88b2103323c7c147836d0d163dc42ac92f511562dd20fac27d0352149414481f5047608f432c892907910a2613e81a90eba496c0f183b10d7a1b3437a8f790d9a1bd4964873502b62dca143cad9050b0a14569427d84fa14a45618029035209f42948525050e2d3c39a8ac4850f2ce418e86e909721a0a13ecad304fa2d3c142c73515a909f60d485791af600a40d48c7f1ed106a60a381a9005109b626984d11fa207d20d4c13f043a149413e81a904da003432c83d1047608f449484fa84fb087413e852515a6239469a913b07620f4c4af92c9051e4bec5a6427d8a4a14ac3668aed25a634d2136cae90a562b3a0f3c6e925fe0e1497d81e7195a1c6a12ec86d16c64c5a12dc2e91b8509568e08d0484a70ddc51142299b22) (ReplayFast.packedGroup 6 0x25ea11dc5cf0b0a10a452489dc828f173c18a8785108a3494704412f8dba4aba058d34b0122292404885850dba1ba437286e701622c0c4518a45150a2d2447789aa8163024437480290af21aac8b0934a81231ba404881470dd201dc0978ae90162051c3748077047604bc36386f710de205c40186e705560b8c7ee42ab8e1244ac002412f8d8e02c40a382ab0dee08ec0978a23152a286a097c23b028e1b1c05882ab0dee21bc40b86e900521b9c2158377025e2a544e589e6825f2aac09789de88572b3454a8aa6855702c40a386e900ee08ec155912b15c50aae37386c70856003451582231e4a0aac577442b89861b9c36386f710de200c40b84eb15d20b8e5568acf126a3b9a155c2e315a908ee0a386e900521aac2de41918b92173c5c74147828e1b745164147828e1b749584147847606440a386dd0dca2c0c37486e70d8e272c89588a3161219842e782ab08530c544248861108620dc70493770a650aae5458a8f289e29f211dd2f9028d064636e8b57028e1b743728b030dd21b9c36386b713222a7c5b68315098206445cf85cf1092218442187c31e920ddc1bc8a0d06da44ac14c827f16ee363459441918dba1ba454f89910dca2c0c4328190828f051c36e8afa828f08ec15586dd13561b9c4d983150162051c36e86e516061724363885e85571b743728b030dce23bc89588a284771b743728b030b9202c437486e70d562a14545871f0f4a29f20a3c99f0d560a8a058c6e90dca1b9c36e80a11682051c5818a930162325400889a281631b7437386e9028e2a4c3728b03085202c411d82690322268a058c4290cb21b7437386e9028e2a4c3728b0313460d8c15580b088531b7495881478dce051a059c0b30a4e2b5a171c7a312d2429c22140a396e2028c55e422587462d82067c0cf01a616a20fbcae717022dfc0cd8b1a830f072c4be414d884625b204fc09f15821894059cabf012202cc56381cb10de20ac50e814d08522b0a0a6c091269605345d18ac8829b02440598ac7039621b45b191132696027c5608ac50cbe198c21640b383ee027e9a58ac501661984561809f13962afa059c09f157e02cc3148ac6816702cc564926f158902ce0a68ac70d9605340598ac6829b17ec048893105c502ce56288a1029a02445628ba311b62b0a04fc091065a2b142e48a1d030e2b1c0e586cb256e40d41bb88750e5e02cc04f86950d2603dc7e182d10ed502ce0598ac9143a2b14048837713c219845d18ac2830f02cc5648091044a197c0c3422581662b240488ac50bf6260c11282e3832e2782059cac50bce17ec38480b31305053697b89e081230534563862901210536048842b0051024655f8091158e00a41718ac908622b042ee8ac514d21b3c37a88750e5e057450e837713c2007414987f117320532218cac514d21b3c37a8875107628c44c142e381222b1c55f8a690d9e1bd443680770b0a162c50e84ed062a0ddc39589e10b920b8c5604091812207de3138ac081232afc5348ac5143a260c008c3150db2093c008822f24aa3f0404888290a1207da216d383158510ae4e5934a88533644117898288473ed450744159422093c52544119ee6446426f43198d7a0c4c6f384fc85831b0c2fa870684c719dc32885d5063a3d0c8cb41cb84c61bd436681cb143d098e13186f9039606a437a86cd06ee2e8c4f142638dea3dbc3668ad9039714dc0e541dd8de200520e5c1dd0df2072c13183190a4a057c2ce8bf7070a1e3c20682ff0b3e371c26b8087027a063a131c58b039507767ac81cb8dea1b2c7b78b05039610442bc83190df2149437a86c703fe10dc4dc84bb083618746bd83f50b1a057c2518ce504c6077426b41cb8df2104418c852508462ce420a8655057a0b041fa815f253a072c25185890b1a038413194210d164d3a211c3f50a4a1abca074415a59a104637c8f6f0de2514a18cc3191ede4afa18cc6f106320052206c31d0702098c9a74003800650ea038c00300e110260018d26880b000c691406b800601aa1ffc0031f15009e001802687f7000c8f843e9800632e21f1c003276d0f5e0018726879f000c3a843cd8006209a15ac2b518b50f2624f871902490f169208266877b163c67043b9a4360aaa1d6c49f1cf10d3657e8f5715910c0e589812483cf243c514412982523792002cae315ce4dbc00283031492272c014831903cd0c0e573936f000a0d341818add0dea21bc41583ad04464adc6c88ae10f1e2b7a1d6c3030dea21d43978d7b086e398425087b10d260be432f871500520a3482c434d95ba2b6c03b834d15521a7c55d853703cd0d3697d828b051e0bb697f831d070a4cb4176400595ce001457242ed93f6069c49f42e38f1e00a2002ca21000a261c55d85530c523c343138add06c22b7c1178a6d062a1b647d78010800b288431386290d820ddc4c38adf13ca2b742be916124aa065c414883500090ad600c8bde84a70cb412c420385da025c6ab8eda839f18ac2fb841e82e30b8c1b640bb8dba490a059cabf159215945604091a2f6093c0b8408f89223c5a046c653086637ec3234089851e2482007c22f1321000e46188af0166241c0018091011e02ec437886d10822d8c04489110c6a24049b383791dde44b40074089817621bc42088170166241c0018089011a024418e8ba325f6241448088db051e)) (q (ReplayFast.packedGroup 6 0x30cc5f5809903d61a044ca41bf8bf6038c5e18c4d18e2103c020827501de31ac03d83910e6e1f6c7cb83e5091631f43078c370323081c86d4115925a2d4a07fcbbb177a2ebc9fb8bb0809f04545dd804f175d00fe129803e81671c0c17a81ed19ca0f2201fc403007e0a32032c0e30d861c041078347278a3bac120403f8d861b0420c862b007e051436182411b06064407187010166063c032820f1dd60bac6a94065828a063c08486ad0d561ac43608621092601945ae40b38d8609046c180e30d5a1aac35886c10e02504488a8621072603fc6a68b5c807f1b0436181910c5617ec120829b01c600fca08816917d606fc5f6403f8d821b0c0c8862b0bf600fc5f18bd700860d8c0718bdd065a0d1c0b88bda807f1b0436181910c5617ec20c86c50d5e00fc6c98bf917e6063c27480190b822af429580b2807f00fc0718e11065a0d1c1558c2f02e23112155c03f01c60cb41a382ab186e05c462642ab89d21b1404f428d83221b0c36086c5177a2eec1c884190c562f0c2fd8263175205a45d384e9013d098e361824101c61c04283801907ce2e9c3f091151e4e0e4c42581b7175506460c88c5304a7018c07186c30d8a1c041208b9922160f7c23783928323038c36186ad0d561b043628b9918822edc021862b080610642fd8c5518b60644000862104e63dec7be8737090e1f6c7cb8c5724223e9c2808c3d134612d4660419181c631040779033194631720b8c27305a252547bd41158086010460e40e3a856038a07acbb92206317a001cbf9182231e461b8c6318e22f9419880f505ba120c00140e385561c0c787817105ca038c2a78ce481c705c417290d30d820aac38186c30e024814315830f002a432430780e305361d64130819104a6098c815806305c63e7c08a41918d821b0c3158701002a0b94864875904c20a6c70a920521a60a3411180a10592064415a841305da0b8e5e782e318b10bb61968f9f068e060c5f08c0917724e145f842e3976e1bcc62942b598c6148462d419186f20b9438181911351094e6008c19175e308c5e48c27068e0d0c034889717d2306c39d81d107f505c60b882b50e0635cc17686c1051a1b0c902862b061e005486485fb01c60a6c18b82e30142094a18bc2b502e21aac3818d7305da481418b86b1070a0d5a18bc6c5011a1b041b192e300023064138899285db0a343808263061e3dac6e542b582e20a3415a830e85c74ffc5d74253a43a2f0c1298c36856b223478841718d620b9c0b842ab9e160b9c358850d06d905e60b6840b083a05e45f78c5518b6141c15a40a18d861b0436280a113464b84117822716d1054e86c8152851b0a3436086c505560b8c176808d14f10aae14682ab0e022f9c35682e721921d644a3942085db0a341558e150e0224a414d8f0f0d820d8c5f386ab18a20b8c38d859503c64c0c6458677180e52ac8648c5903a64b8c3ac8bcf00d2000401e82dd06620fd43968bef18ae144c19e841e85c70a341558e1517ce1ac489b87030d5a1c0408a93c5246a5082155c6c106c61b0c120855f18310a365f386af07ea0c5a131c6c31ea5003e0078a2a847708ec33686611729091e5c38a3f171108ee5c88b8c832304f409b82e527861c0c35587010d5e0a6c49490d32192385493a8261007206440c181690b8a0d041f8841f0c1e365c38d80b483232edc8018bce82c74d9c0ab837906a6091c6f54157814a02a49b3831d0af6453c66a81a70c35051e3318843110a11da097c6f117460052058c3231a7d023604680b1025e1bc400a86c30f4a0234014812f0de20054491800d1ee644640a3857303563ccc1be8038828f023409786f1002a0d8c0148865000226745b58f61049e38f2097c029017f1bc44e580a78f1e18aa048c093014a02a41dd81a7034a055a046c0bf0de22e8c00a80bf25f602c49d2890517464bfc18e838501221b0c2eb8479011a00341318cc9269e1042046c6510bae1b0c97d829725fe069c18e89fb17ee0e14048857f078e383404680e1014e4cf41128a91151902fe05f86251ed102fe0e58877104a21bc40b80b125fe24140cc812f017e2c745748abf0a5a16c42528aac817f02c404f8147039621bc40b80bf193628ca0a3c1cb10de200c384838315560014558852d1e960ca4332412f816204bc97d828f274a0bb2097c21d016302c46bd812f1cc62e8c7b4412f816235ec01486550af216140ff8d730aee037c33f828d16a902c62c5812f00523cd49a581471f8e1e540ae93590161051e09780291e6a201a097c585039621bc40b858b070a4bfc0cc812f028e058c2ac8f4d09862cda0b1c58b070a4bfc2c281cb10de205c0cc812f15c6051e048871b0cbe06640e588750e5e21bc40b85850d2a13b42ac92c2825f1c2400289430ab102ee04383448163201c50d8795143d024604880b10176194435592cc81631ba4014812f0122161436e86e711461b9405886c70d56058c516802915f600a458181910b0a08ec18a8f83076a4ac449b8147164d058e04886ab05563bdc0b142ab9456024437480290dba161409786e711461b1c5cf8b93153e273c18a895482c71b743748162847700a453c412f825e1b740488a2b14924c52097c12f1dea0242097c12f01221b7411d8a49141108ee36e80910b0a04bc37388a30dca2c0c37486c70476286452a8a371212) (q (ReplayFast.packedGroup 6 0x311202bc057009e084488580630d86090414d8fe9001e009c0408273186a2f2c3798c2e8103009c0278fe90422442c031803b0d86090414d8be70d822f045d28bbb21e6114c3a68b3b0ffe2ef48fc860d1789015e0278fe9004e0844885806300be00ec361824105362f9c00786c11322015c0408bc1174a2eec34890f308a62f1459d860d17790206040816b17a502062fd8691010230bc63689610c1a3192040c5fb060e1cdc39c87db0e8a0dec8798bd50c1a2f4202bc0e318962ed45e68c4500ae0c1a027c0e300d6305c0078c2b040e2ed4020802717fa312c360806513222f9c2fd86c5009e0a6c82382590e261cdc39c87db1f2e1e1c12b910d196a511406c83150c1a26ac623833506f6216c36d84c107323e0a035c00f00ca26445f385fb004e038c380806b01022f045d8869128862f143cb804f0c1a1f941658097977a4f641bd944a81032f9c0078065132201ac2fd802701c61c045fe8081186a1a4461c804f0c1a0b2c61890470e6e1f6c802837b18664ecc617408197ce003c032899100d601042fd94431f2e1cdc7bd406b8bf6003c0138baf1826308c4b08691183e1834613406580ca01ac5d78273182501ae13a834880cb038c5da8c1704e230aa027cbe70bf61b0c360804f001e009c071899100ca2ed460b8c2b17fa096482389670d9e1cdc4508f97221901962fd869100ca2ebc6098c2712c2183460f40658d861b043628967011a359408c404f801e009c0718bc1186a312c6118bfd04e619d4a21400f8d861b0431586c10d86185400a829b010217ec01380e30d861ab436087010d5e01945e0860f178a1a445db806b009e104c5d782cb058a2f0c00793b3278a2e4c32383471b2606a2035cbc10d220b545de80f717760dec18287e280cb020401386c300d201ac637860f18e61a444c8827518aa307c02782d31fca01946328bd118c22fd422981d907d101ae307829b010217ec01386c3012e02640358c6d00860dec3ee87e50e8a1d04879813517aa0b4c613406b8906038c0138bfd010217ec035910318a501ae360836309060d0c1a3806b22062fca035c48301ea1a4416a848300d2076403583e9080a1024394881f08960e3c6338497212e19ba04cc0e317fa31ec6518c68812f038c380804f05960b149d98097184631d40208b5f0269025e04b8c2718ee010409a90152009025e9e282d50d22264413a8c2118321ca42908347183607645f440818bf6009c071870118962ed430a860f01e2311c627809701322f340b282c5278a3104290834718862fb417081d908121ca40408c448133038c62580970d861b04380809b0596005204bc0e30d861b04027902b05a60904622803b179a0a6c16c4081a7663122027c063205500fe248808f03f612f2013c419092200fc36186c1004e309420181bf0c55009e07f8027007e038c0898403081e013c04b80990212020439b80b3182e3dec60940b381c604d48708c2a8103038c38082c50fb63e5c08b80b30d821b1413a80ef026a510c040873f185e30a43da92110ba20a7418485010c5a14642e081a91401045e0718c17182630541398fa68133038c0eb87370fb63e5c04c8c17183e304c08b80ef04e624ac17a8c268133038c04c80b3988e30ac622839104e2064204cc27528860204617839127b248441f28c330a02122c04c80b31871025e01f802701fe044c201840f009e05c404b82171f3e04240eb87370fb6301c0768c5518a6440c908848b0a0202cc62e41d781c6204c6028135180104260848d5682e3038c38082c502cb1b0c3608014826b09d49c44117983e30741c893d924220f946108501091602646a980b3184d044e2fd8be681ff1b04361939308062ef42078bbb007e2ebc5e180e3176a009c36186ad0d561b0407f8bb124660bd4089826f23d1044e90893d925c22efc25d81ed1c4103fe01386c1176e0d0c1b1408181c6311ca218c30804f10645f385fb007e038c36086c50806009c60b8baf183e3094207804f183a0e4404087370fb63e5c9ec921107ca3084280850709162fa4613860f182609cc0b88fa713460cb460a84b50c863e22040c0e3022e305a013c40317ce17ec07186ab037e02045da8bb9177a103c0378bbb072203fc1378027176103fe040840f17762f9c2018bbd01c62ed40df85fb007e128436186ad0d561b144c881130c422ec407f94430f2e1f949ec9211177e141c28292e101322ea425a84bb03d61a0479e834c82272ef42078bbb072201bc5dc85fb0d56009e307871b178a122c1f28fb901c62ed401f86af026a009c5d685c1014205940894135892200fc381870103a6075c5d68bab02123c142e08567097a044c0de847a8103100c5f385fb01c61b0c0208081188e318413a80ef00f61cdc39f8f970f6a510c6188135187e025c1758d53181a3eac2af4081881e01040348be7080606fc2fd80e30102317c622827501de01ec39b87db1f2e510c617860f18da122c69683ff25c217046054081808217ec071839104a602041388c411856183c627848b07ca1f943a08813180a05ec5ee85c125e5020602085fb01c6020439b87db1f2e0f940c8848b1856183c6274253872201042fd84a10d561b04362827501de264403d87370fb63e5c9ec83e507ce122c283850525c212ec79e819104a6183c38d89c51391094e35686ab0c42) (ReplayFast.packedGroup 6 0x16442c7815d019633847868db125be0e1c0d683710ef207fc0db811e82bb3554a1380e080db08ac569806d143e095c535815d15b222a4129898482bb26141128acf03f62a9c56a822102ba21549878acc84af287c1128acf04562b4c56a8985044220dc9bb8ad10c4e01b2129c22502b908ae7e381fb00da19549e58acd052600741c58a1f044a2b3c56a8fc703f62a9c4c28eeb04420be442a8bfa844b18a403641fb943e0ddc09a89e282bb01b431381fa80db2b5c1128acf00da4dec0ae886f039600a403b87931c5d0576036930d07624dec1128acf143e20ac1bb8e2713c61e4c569406d95ae08945678a1f11ca027c0468ad9169a0ddc7b789e310de21b4415884107062d8c553815d115a01b4569422595ae089456c9311011908967e489e315ae272c14242219056088492a8ad0844308bc40b882b1b220ddc56989e30526177432a864d245e10843518557011107ee567822f15a207ec95b8ad683f72b44567822f04420014112834f106e161456c81fb14622b52112c12d03fe469a110cad1159e088404f8543044a04b490484bf11de33645354225959e088404f822f15a245ec41987bf24fa29ac1b08c8484432b4426188ef03f74bbc5354003800608920ebc0030559002e001800a82a3000c0a841bf80063d920d1c00308c1040600181008323000c8b0418b800620ba0c4c003044105e60018f7682ef000c7e5417580060a8a0b8c0031a3d05ae00185bc82cb000ca2b416380064bd20b0c0030ad1055e00193e8826b000c49b412f80064e82095c00310f1049e0018a42823b000c71541198006047208bc0031ed9044e00183a68213000c83240ff80060e8a07cc0031e4103d600186be81e3156498085b281c7000c3d240a180060e2c05080391eea04ac0d1816081b315ec3c540b38072028604a90b8813304b493e409780061c1a045c5710009022600e8004810306ac002404f8cce1d52002c04f0c522b74002804f0c4e261c571856515bd01b632a829302c50196149865506da2d2c58982f516a9015e0ab8352809f013c570800515c62b94027802904ba072a027c057009e2b7400a800315ca19549668076809f013c56e805793964dba027c5e7002a013c1118ae50236015c1ea808d00ca2b9a035cd5b01150196572926f0446072c43a872f10de019411785d914a101964b989990706269202bc991045e294a027c5e7002a195457281cb10da2d8c437882b0bd604bc14993671cae2b9a01fc0032599009e25086728047175c328909106720e7c21e8023024e0a7a00cc0031ded003e001831d0dd24bec04486be8007009c00c85250006003c38186c30d5a1aac36086af00ae06140bf804f0b8a102c31585230c4202846869432804f0064292800f0e06106c0b9816d0b8a019200cc00f003205d4007801902e6316a00cc00300d631f40718c4d05aa2fe400786c30d5a1aac36087010816105c20d8c7118d631e434880f7145618ac4c885fb0c42102468681d9184a0ad4115822f058a280a001c00f00ae1c0400186c304820154885817f01c60e4c0b980f91b06061468686ab0d6235341af80968007015c007818b001e102c0138003003201b4a16812d00ae003c07187030d861b04380818502e6021ca19896725c20b142e284b505de00fa001c06d004e50b40968057001e038c36186c10e02309420d840b12ce0b2c16280f9030a05cc1778c1117f207446a680030c1e1912013c057004e003c0c58080804f015c00786ab0d5e149420d840b030a05cc0bf80270a4602845ec406d80ae003c0c2942b00da04b404b8057001e021c0b9849f0d561ac46a6835f05e63a0c0704097801e015c0b9818b0d822e6a036c057001e05cc035805700da2f94362808d0cbe003c38186ab0d5e359420d840b0b8a148c4ae406b80d6015a040c17f17c901b60bf800e80d7062c007405780ae0196007841718a6107462d840b18aa106c62c87030d561b1438086af02f2301c2d78abd09d20b7c0b3852317de141c5664057809e003c381841d02f21712027c41b001d009e3819024801f003c01380e317ce17ec027805700ca2ed461d8c2b17fa418c7d3406580ae013c5f385fb001e009c07186c30e0201ac1208eeb040a01945fe806d186a418ca20406d81c62ff438080e30d8609047758205058e2e642fd80830e6e3e5ca20808080cb013c38080e30d8601ac1208eeb040a0b1c02b899117ce17ec007802717822ec43489441178a1e5c30687e5012d015e0278be70bf6003c01380e30d861ab4360870100ca0904163805701322f045d88bb7176601b405980d9177a18341fa8407178a19245e1869103522c3206cc3b1178203dc1f0848306f6107c7dc817703121acc5d481d1175902ce3618b990d8a2eeca1b8413276650bc5de8bc3177e112c1cb93d904c63ee45d487fb02de3e1c5d640998e02038c36182411dd608141638b9904e630d4040cc29059e0a6c2fd86c30d821b140408c2f28621cdc3a087a10fb61ffc141837b0c5a30c430683f5080e30e461b869123f2337c0d48b57172633bc5b640818d861b140404057809e1c0407186c3001e01941208eeb040a0b1c5cc80270d8a2ed461d8c2b17fa015c6228081815e50ba02bc04305ae1b0c120829b215d013e01380e30d86013c12082111fd20a6c885806300ae312c5da8bcd0de6))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c11f857d269502b600e818710de205c86e404b801a01dc06489cb12460c3499085d70ca248ac070810b00962334050801d024618fa055d3c504d21f7c9a34077803a067a014c9eb05fa2c0200ec029001a177403b80ab270619ec00e80c30c4a046c5a8921f0d7a1adc1918e03020223e200ec00d0bba0a4c0568625173200743f840ad81960032055c78f001901de18e8029001a01dc05e800d0bba1bb4051c0f519aa030c05991bc80ef003432a80770bba1bb407a84bf0396189400580a30156023411380ad0167030c1498160815b21dc412886d16c621bc40b800b000a155c21091090cbe444c5bd8b1f116e2e52055c5dd0dda03d459f80aa8147003403b862526f619542ee86ed01ea12fc0e58877104a21bc40b800b044e15fc0578003015a00140518f1901e102b660185dd016602b203bc077026a02da05ec5dd0dda3be407a40b7801a01dc2ee8933023a1bb407a84bf001a194c2ee8005011a072c312800b1e763cfa03bc00d0bba047409387f1005318940ee400f9ac209cc6b6400d801e003403b80b7017a031c14c89d50052072c04f80050c4a0c746668029039621dc412886f10821bc40d68ab728a622da05ec077001e00a40e5886d16c621bc4208625063a0f0a05bc21d001b02dc2bc80770582003205bcef500ef003c0058afd0052072c4368b6300162bdc98b8af8801f02342be800f00ee00a437486f1002a030405b831d097235ca05bc00b15d1003e014808d063a0e145fb836f034e0f740078e2f043901de0468077005202f49bd800d17ee02da05ec08d00ee14dc0d4802900162be429b8acf09c204340628aac80ef16b410e401f9c7a007c4e580d9003e264405e8077011a050c29686f905322a544d040d9932201dc2d6937b0a6e03644cb84431361050e05e808d1359036600f899100ee18949bd853703521be443a872f01b212940d7898c81b302f44d088db133502f600f80bd13961c246b2862500b902f600f80bd132249bc79740bd803e2644312926f12c502862b981ab00ad01de005898b131215e43928e3c80af0df483a401f9316002e0a180d9017a1af4005801f0142052402b81cb099e0014266807704fe01b497d815b1615036602b81cb10de20ac26c800a80ef01dc02b81cb001602f42678005003e02840a4886f108221b426684bf028e172c06c41479b1a28a4193806d0d9a1caa0a1c0bd0016133400f80a1029206a42be8057039621dc412886f102e20ac2678005097e36442f8822907620d3c0968d2901e22bb205ec00b003e02f40a140cb8caa0b140aa82c8817b002c09f80bd0196002c0e5886f105650141d88e2701b33ec451440cb839621bc41585f10762002c1148e55069d01de0508077017a00a40e5831d10de21c442080d90b96032c1548ab681b3028455880bd803e19541d4800a80ef0284559400b8016015e014801f031601da005c0570142072c04f80bd10e20c745588ab30016032e3648146817b072c437882b06961a7405e400b811a027c05085e7156e233c0058b4e817b072c43783b5070602f202bc31d003e2ce404681cb10de205c4158655229e015c00e81990276088c0028421122e17aa056c0ad02e103066c180d081670a4406040a1826a007a032c1cb136d007e2f381dc8017007c032815f0dde1bc429e80150a6e0234005818f027a2d1405080d1033e0d041fa837509ae35ac97384d504c221aa050c6f1002a072c43788170dde2e646c19115042a35ac08e800506ba04040cc84bf0ab1002e378801f002a14dc065806502fe18ac042808d003e14f40af86ef06820fd41ba800b09aa02cc0b180a10d1639a2065c0150a7a057c0c08195027a2a8c9028dbd0fd618aa032c6f1002a16342bc801f0a72171403290d31b7a12ca032c537011a1624065840d01b1007e0fb802902d607dc0ff801f005214dc04681fb0d76201c00e806483f707dc01481ff003e14dc04681f903f6201c00e85a683f707dc0ff801f0052335440341f783f607dc2968537013d07ee0fd81ff0a6e2af40468593000a130c18e81cb14162bca0fdc537011a07ec012840d1b8d07ee29b808d03fa036601280d883ef07bc4a941cd953e2a6c9898a7c835b24e40fb411596a62c5408a886882bb0afc04b413b834e0a4c0e680c30c9601442ee93ba812302441a9410d894a4bfc0cc9147120a0012062cf4f157d02de00785f3167204ec007404986c209a2008c5510022103c4e8401b84620122008c01108062742008d2ef0c4e02dc314801b0022197c7a38d7b070e1a0a008ce3d083e1284008846706ee1a6442a882b100e08b48bd8a268023119c4e689eb13d200444ed401b9e1a061420d801a816f031405b8579021102de0ae85bb0e4a162c062921f173206b42c286dd021a040405b8f18821b03142a8858b0b22487c3bc81ad021a063a0d6c5c102bb057406286291732162c150415d8aa2043420f80c500c617dc5cc81ff02b9068e64c8ca082bb20e42e2857507bd043606285511e1a161436e818500aa106c2e285750b16068c8d540c58aa204340ae810b018a096c400415d821a096c187410d8dba0574161858b021a16142c883bc821b057438285511b9212ec086815d8af21544541858b0b1e16440ae80cb0b0a1b7467088e1035a062c12880a9086e100c1d784b8835b2a0c2c585850dba) (ReplayFast.packedGroup 6 0x15e40a3805304460cac096917b024e07fca2d80fa80a71954012839d06a500d602585b700c900560058579005a051c00a803506e245741b7827f05260c4c03b85cb00ae01344218805011214dc0ff8053038902260a0884900d713240364053825a046c26184ef016500d600580190016014c01681470af234dc03b85cb002a009401a84bf0d7a0dcc13f828f009a257c4238115103a4d4c05940358016014c0f6802500d600d40f88ca880a707b4012857901520df41bf80531a72022410085bf0b823d142bd849b083d01ae005802d0af234dc0f6868b06f20054012814706ba01ac0508f4516260e3435b86bb04520bc41fb816b00ed028603b85cb063a05441b9812701ea09fc0268e1b108604744168dd880d7002c012835d006e01aa044c31d06ca12bc161405783fe394a026c6331b1a08fa00ac00b0af2359c0058025014a07dc02681ef00290136052800b026a15e469b81f707b6015c025400b81c6002c0d68081004a025c026837106de0a2c15c86bd038e001424b8dc6809b013400581ad0102012c1bc8057051e0ae41b281c7039237d40ef80a1000a410c0e581af0111028603b84212542049c37681771045022609e8f2280af0de403b81ad01020dcc35e86b70d760c7400284212526050c4a392a105e21884093404d8112002e06280e30096013402b80770cc600b40a385cb2626028405b8537017e130c005827f0636386c05c80bc80170dc41b9837906260c7438786d50015028698984c90da6057c441884110c24aeca034057809a0a4c8a783710d760c744a39138809b028c02b80e3005a012c0cc80a3047602340268147014202ec29b80c90492159433880771666049a05dc0a102022af42c085f102aa220c4148077102a28f406140a38332012c01681470146023405d80770b96038c03b800b0daa0c5406593130cc63d8c3388883016e205c29b8c9b017d032e056842521be067c26180cb0a6e007205dc0a30096066405d8899268a108432f855b103a222438586d500c902ee07180a300960694059822b095e0672051c0a30246205c410804b103a222418e81a5045603140dc81b5262622dc92c80770a4a049c07d80bb226d08ae0628191262601da091c0a30332156c115842100ee195409d40a38332028c29b80e3016e057c7eb8f4c81470664025802d028e038c18e80bf1936206c40e88451112048c376824700ee17740514247815a08fc22e91890e2108ae212855a803f008c00f811d0455089614981490caa1a4c5fd865f05f2014447f402d8c4a00b20d3c0c50cc6012a016c24b005a272c03b829902d7049c07a80b30b9e012ca27816b018d058e4fc80b282870dcc1b881ed230904362128dd6805b00b412540c7813e14dc036402d8cb200b41d8803f139601dc14c80c70166041621280c50236437440d810d0fe61152066c4c3023500b64e58077028600b406980df019a091c0b1402d939601dc0a18299044a196401680930152029401f8625024e091c06d93a5070e47946ee83ef1bc100b60a189cb0532089432c803f00ee00b40824143853202ca082c425020900b62ed8659007e24a41b18143063a4bfc4fb8ba1034e00b48f2414386c60e144fb878b23c904162ed8c8f135e32fc25e862504ce3adc08280011a0609cc0a1424b835a1c92123c59f048e198406242478b9e513c0364225892e089211fc0ad0cc6008a11dc147045e02320d5c00d035613e2118c48d01a908ae2618f94845315542d542278aaa169a112c555088908862aa8446800b15ac00241fb887200120fbc583000907be2c3800483bb166c00241cf8b3200120e6c5610009072e26d8004835f137400241ad8ae600120d5c56f000906a626a8004833f1b4c726404f8da2013a0c0c4cf0301066e36c8f4881f7300c07d408f812a023a074c2f901d1061e0088df083031334279405d8e1201720b8c4a1084201fa0b5c5cf0da2066c21284c310864dcc93092a08187030c44c85dd06f244b409341638c4a049a0b0d407231245ba0afc0ad004648a477d81230cbe4e0c03b415b8b2a00120aac4c30bdd0526192888e8017002c0e64115801604520a3c00b15f5050e00589928283002c0a0412780162c0a091c00b137904760058c0e8237002c563410d80162bc2085c00b121904060058b4281eb002c34740f180164ac206cc00b0a61032e0058b6c8193002c5b240c580162c3205fc00b162902f60058a7c816f002c58b40b380162ad2056c00b165102860058b18811b002c516407780162c22032c00b14f1015e00589ba809b002c5c1404b80162c42011c00b1659007e0058b5a803b002c5ab4015a5ae0382007c23b048d003626780048017003400580bf0016023437893110029002e00680771e6a00340b5800f000a002c292800d00ee032437889cb1246175c328801d00460a5c14a8f7322323f9c6ac805507d622cc31f84f5093a073a007c00d00ee03244e580a080170074032886f1006002c7a5800d00ee272c32883a92695002e02b801d001a01dc4e5806510de200c02586510192175c125862d003e002c0568fdd08420ec402690911166182431f8fe91fce13d423f80552182132c228844d001d015e05981ef016e003403b89cb0192015c2be8953157902de059800d00ee19440da8096816700340b58555001a01dc06489cb0046)) (q (ReplayFast.packedGroup 6 0x351c6c08d771b4e0d0c12f91910c5a38da062c0ef05a20c02043c003017e02e40688d9d0536189c031840b082e36e46db80c51b46081c9fa8dc102e606140438d891b36203c6a68db2818f0d8400140c580060d846c040bf8006367431380bf00c5030e0018d9d0c4e018c05d80bf84de368c05ec361050d02ee00189910172189c4c686670c7a37041bc806b0d0902e600186290482157c6ce403d82e6362200bc0030a8e15f427f84f91b7e018c1fe8db906c200f428380171b1100f6001937b0a8e15f427c86b50d721af427f83d30c4e00f4003806306c202e46d58417194a36fc29b84e101b2204439e8e89080204246ce40b9812632cc9108311031100f600185470afa13fc20b8ca501ca00f41fe8db909f236fc270806300fa1cf440880d90a0e36241b080168167152c00140ad951a0bfa051c0031456189ca018a26811b000c05685ad0e12018c046816906c2060c05180b3027a00940d6800316260c0c0f690430dc206a429183a5195102ce001808d0e12018c1b080ad162616b411381ed0119028e0018709011a018c1b08b13015a16b40f2822701010236001812d015a018c1b0818302d2028c04f896d011a381c2a28a0f06623ab49e280af81020dc2046c00300c60d8404f80ad0a4e05fc0bd8169030616b438486fb0c4e0234012813d01c602ac05780b31c82107c1858415014a0fbc0ac408d8006018c1b0862702d20234055814d1bbd02360518003015a018c1b0809f0c52189c37d852702fe05ec0b481830b5a038c05580af011a02e40a683208173074c07e408d9d4e0cc404640af800618a41fe8179094601b2051c00300c605a40bf818306c23b946ff80b9000602bc314805f04822e641228d83014502e6001806306c202b44b7896b0a4e1aa4719835b010102de2fb81791e020902059ce4119ae09cc72240af9a16000c73d827504e23afc7528627244102b621b8a22814f2c4c54440638006154c34680030a7e000c2a98edf00c646346fc80a71dae141c03640a78006154c031918d081606540d88192810b01f427280d880c7000c31480631cea157c00180630aa63c3431380851d62351c00080a7015a3b841498684815b000c75885531e1a2654313829300b9029e73a826f04aa3edc75c4085800609fc2a992910dfd018e00186291b062e6490f824106ba000c2a98edf1c620214031805b00be34147678d751b5e03941e540a5806e028e6ae82888143000c6ae92d91695008e0118766811b284c50b8637142902260268a2680ff173c330842680ef06b4040836f0d7a0012035d32d0caa02441498353073a0dc2032c09f00da149c4c440578c46000a029c50715a101363138002806b18a4001402d803e0992011c54909a2257c09c8a80803f036c7ae401d83f6194c00286b90dd500668f2931b1dd9005642a885310822d8c0b0400b89320352001c0f1026a000c00a92ff010206643748385005a051c00585cb0031005609a801d002a1c8c00e8537005a051c00585cb011a008c0404015803a14dc00f8003002a0e24005808d005a051c01a91e50102013201ac035039d01360018d95070e15f429b87170712002c316808d005a051c8f2804b193e003400293b9104605dc1b282c3044636446d68318803b000c00a801f07120e1c016800b003a02040d681cf0096071c0858dc68097024c7d1401f800635ec00a83871cc1007600e8146802b04d40058003011a00b40a38015003e012c040935706dd012e0a380358b96008e03280b300da0c5421286db1c99007e29b858b02b60076059809f076a041200ac01504fe00b40a3800b0b96023432f8633108e207400f8199010201940598b310039007e01681470016005432f828b265a18b4001808d06de1adc71b801f035a077404b8681057207f46c5401f8b9609fc3198847103a01940598b3126a6031a00ed34d018d005601681470016172c001837106da066404086b7002a381400c401586da1adc1b88081033200b40a3800b0b96000c00a865b00331c6c32f8162802b4d1c7ec803f06da1aec35b86bd06e202040d28149005a00541b18891240a3c2c0ab90f50319005606f82e9197a4792005c003005a029c03b40038016000c0c580768007005400c836906f202040d28199005a051c00184af1c0a031400e8537028202cc212804b0cc645bc7bf83b2803b007c12480b2800718b400a801906ce002c1b48081034a00941c080230a6e1bbc0018035003a130c03f40038af2196c0578e0500062e7470a80ea806b008c29b802d028e172c00a80810332007c33180b3084a4dcc08d402380da00641bc8015010206648d4804a803300d429b8015010201ac00580350a6e005404081990af200b40a3802306da4d1c35e8313063a050400c804d00ee0d64029404d8b96212440c8ef30165008e0058537002a02040cc802d028e09fc14980770b9600640268847108a20744438ef3016e008c77d80ac806b00540408035226e0db403b828b00ae01fe01681470b96005404081a50332002c012811b034e08cc9b980b3084212c403f40578986027a01ac0150102033400a836b0102066401a881900ae01dc32a813b0842448404f405790ae206477980b31c0a0be406281a70aba05c434b4035805a023418e814700ae01dc2e5803480af20b43dd800b005a02341898015034a) (q (ReplayFast.packedGroup 6 0x37cc44e8ec3059a0104699807d0e6e44741d58ec0807739649108e708037004c004801b009e000c13886270c52018c37d805b018200ec06b817b00c2493434d8855105636442f58a290b8e195408c805900be2e64037c35d0372025a02cca29053609c471d80590e6e1e8466882931cc9018652c8a1280b70c2c1208e70809f000c00d82710c4e18a40098015009e220c02d8b01049e29dc0308829106620fc3df8377065627bc3538197026a2c3c5598f3103ea2c1c1ea809e80c3000c313917b1601016e001862915f1013e1a78af8802b000c31386290d3621543dc834f24fa0cac40386a506261a8457a8a71032e2bf4027801506f24d9c57b401b8006189c31480131322006c02d8e1d069e262a02dc97712ea0efc8bd401b80361e1c39c90e28037081c020801b046e0ddc11c401b840e010402d801b0006018c37e857d0a6e264431380130d362154429882b1c7a0c9c4c6806d03221b5c239898e80b7264402080130036027c34d885500930e0c015c1751301006e11a829b1c79004e00180ef005609cc0098041040e01ec39c873f0f0e1ed431489910092006c13980c4809308dc14d8fd28087154c00140138006018c1b08003005609cc077800900c6004c2d6816902f6020c39e873f0f021ed431480431baa17f471d4013807a00ac009800880870b44120829b0601004e001827300f2018c0b489910dfa18a4313817b002644545cc801700de107a009c0ef04e6020c39b8f970eca0b440348e851baa38ec8ef81d11cf60f340328501029e004ca2089470cd23a1a01ec13f001100ae004802b0086000c31480630a6e2e6403c86fb007a055a021c02b01de002401d804909a2010a024c00300c605a431386fb0a8e15f427084f7025e0ff472c8ead1d52377c02085070109010e001853700f200f615081808077000c1b080628057000c004803b007a0184015806306c22744021803700060be431483df00ea38f2021c003006e018c13a8e590df618a410d8117042e14bc1ef83951e020872015c003001200f4030803b01de0be4031802b04ea396437d862707fa40c47cf8d4723b609a47408e7b1cba03fc1968347078a375408781d907ad00ae0018009007a00ec03186fd0c4e0ff4024806101de018c72c8ead1d52010403d87370eca05a40bd8ddf1c82141c0e8814f0056043c2438d971d5500f6001803b007a016c0048627010e3a9c031817b1c8205a46ef80430a75021e001804900c5016e00180ef00f2018c13a8e591cfe1bf437d8627233e099c8ed8043083e09a473d80df02260cb41a383f91baa14040ec8152807b000c01d807900c60d842a9841f0c4e00f413a8e5902ca075a01ec0030012189c031817b02d20d8407780830e7a1e040558ddf1206390201dc00300f2002401d8035222a2e642a9841f0c4e01ba01dc00900c6005e00186fb236218a40ab8213016d002600180630dfa18a431380b90536021c0518dab001236ec00b803d194a03bc5cc82450076016c17d8007092a41441398da31a8e3bac3d3833e807b000c00b80870c52336a00bc003001236ec0518087017218a403186fb01f2005c0648ca4802f000c04382111b4e083c6d18205006e00840048dbb014636ac05c829b0c52005c13980c31b6e0f7c2258469000e177c4288fe127f9002600180bb014636ac04380b90536189c3148017084200f46528b99017e00841028215041e08446d18da704e626444ca80c31b6e0f7c85d868500123702061c27305a203bc0218606817f000c3148087007a32940518dab01de108405c829b048a369401d805b1b6e001c72f8d7c80df06fc868403d8006021c3148055048a000c2058db9090e00f47df80a31b56021c6868da305a202ec05c829b0c4e08141088da70506476431686851b8100f60518dab010e34346d182d100c606146cd80f3081636e403783cf03a200f205dc0030146021c05c86270c52018c37d8d831732487c05f8da30176329409580c9018636ea064d4731a5e19540c8846b04d9030e00180a31b56018c0438627017e368c05d8ca5030a366c079840b1b72105c6db839105a205f424381730c32362205fc859000502ee0518dab01de021c05c829b00c60b4413980830e6e1ce43d087450176466c6d340bb800618a45cc86270dfa3fa41088007048a369442882fb11d6112c9d890d08147000c04380b90536189c03186fb1b0a385415882bb1a86369c0038da304160b5c05181e304b6366c90280e7194a177c85740a38006021c05c82b10c522e640518ca5240a01541738de08147021c05c82bb000e177c072807d000618a40438b990c4e4eec6e08d431b4602e41588da704160aec0038e1505361cdc39c87a10e8a33448ec88510c5a34ac6dd4087800602e46ce8627010e36ac05d80a304b6481465282711b46065c91040a3800636ac05180b90c4e005c05f822f148e298453285c90d362154415861313a628e205fc0030c4e4eec6e080a3017218a45c5800f0caa0fcc6d182710bfe32942058db88147000c05c86270c521c2405193bb045e3704007865507e6368c1388ca5081636e42ff8af48177021c05f80bb132902fe0018dab01720a6c12d9205219232948fb8006810f02fc04380c31329021e00180bf1b3a02e414d862700c61bec0438ca501de010403d87370e7e1e843da80c51b46) (ReplayFast.packedGroup 6 0x4a3c0538de080170f4c2be801709f2134c1e083d1001a030401c86b903564dec026800b00221a1432a8e28802314dc00b81ab0afa13e435a81e10e320042012ccaf196204846404007a222177c03e87370e721e843a28f85013a001c09981111a7634f416b8280800305bc000401f82fe000200ec1850001006e02d80008033345c7788d10802f05ec0004015818e0002009d333143500460018018801b38bc006400f800202cc2be8417063d00366c385ad016615f4986813f001e003410e8025231602c41ec400d800202542d680b32276003400784d10d7215f4063821d034a004c008802280272c4c1c6836905ea0e5406a864e801f0004059913b0d7a1ae435a813f261a15f429b80c7001e1dbc05b821d1cde1cc48c5932701c219f403d84970d0d003e00080c703f207ac20b811e8003010c0004005826a2602000c017006a000471e800108ce0004120880700020c2c00e85650052399c11683548003021c00280750002463400a836e800b01d4000918d000a020c589889f12b6080c1b94001800a020c0008b13113e003c6de802d032a1ddc0c981b1037a04dc09e82c705860d7432c8b98801f3c3c25740018002020c00b8685047a0102000c075000a0004787920f032614340d88370800300140ca800100ea005c00983f90062003c6e3828b05ed004e000800501a603741f68013032606c409b813d06b9004e03a920e8003007c00d800f002e0004009800500ea020c2488497005e3bb403b402fa68a010435b836d007e003c000801d056e0ae43a987bd1322017421a91df1a11007e996800500ea020c00f80410d6e0db41b7828b005e12cc0708229039a508a017c1db0329007e0028075010639e40ca401b800a3c3c70a801b1e1e01d4083920e80371db41b680158d6e0102009c0751bee3b2476280531d8d0016020800501063c3c2578e1502061db445a4005800a106c21b4005881601d4041803b0fce004c2108015006e3bb40d68004802b005c00780010fce007c03a840b0836105c017801502ce46340b681c2802b01d40098421191e006c00b8083002a052c342401580ea005421a8507154d00ee35a8040806f46340d981b70bf100be02a84170836102c21b80410d6a00d41228211042a2e640608083005e037c050402f806a0914108921f173200bc6d480c103760d72017c0410d6a01d40418109005e004c21080b4805f196c23e400f802e00bc043809304d21f7c007402f810e005c0f9402d83be07a40ca401f932229dc1278b00803b005c0418b050106265400f801d05e2021c134821920c1007600e8083132a007e000824f010e29ea009c083198e020c00a804d003600bc03180f70906007c01d800105a23c440098edd005a125c01b85a90c3e07ac6fe401f80c6020c00a804d003600bc01e801f000100f634885ff160100ee0268083003f007c00e4037802a020c725801f092e416c09285a91c16391c0f580851b9a09ac2838873000100be75b84971e22331c0168013024a16a40318e431d7a3acc0f582e10c3e37b200ec08704d5006e041801b198e018a00dceb50106006c3488ed9009a004a00dceb501ee00540418aef0b5e39247888eed1cf20eb4016847f1db23b54026801b09562c8c3fc87e9085e19b4595401b835a3b54227844d1ae23b2c10f80a9037a06cc0d58005074200d41ef4015802a005e0278040802b020c788801f00260c3c77180151a3a2c3c0418f11003e0c3c0098ee3002a34747768b010cda2c1c23382930102050a00ac0831e22007c0678eed2476331c52d808f03d6022c00e808504d6019c83680728027007c8b34011806e00bc01080ac801f00840524009801e00244ca804d1322500c4c640098026004401e800f0012018c00a8035009a027c4c5898d018e05a4051897f196e056c676832f0666130c0d0802a802b00f4001800f0026004402180651a2d003e00980090076003c008801b196e005400b8cd6803705a40314017816633b429b84e1002e013424d857d0a6e0fe483584d109ed005e68b8d110a0e013406c8ad1101a093c3b2943e802b05ec031400f8012018c0bf803b0012004c01a8063002a003c05e830b1b0a3c2c8648cd7192205a465b81d1002e338c023829b2125005e02f8b99243e0af4037401599da00d40318cfd04de338c02f91151732487c6c18241002e0d7410282111a1e06dc679854d1921003e0098e15009a3c2468c830b1e1e0be401d8ced001200d403180c702d212bc65b8d0b268a0cc4039800f011a29cc11780151531004600d80088007004400140bd84b6000a05dc129000502e61528002816f061c00140a39b02000a043c68d00050216126800281073c34001407b9906000a03ccb85000501d66a8800280c33d1c001405b8df6000a02cc6e10005013e36f800280831bfc001403b8006018c31380bc803705fc03140138006004c004806300360d8400186270c52018c37d816902f6013c7498e41061603b402c81570076010403e87390e8a03b402d81c102b9016e14d805a80b33a4c185829b01da016415d839b1ac1016635e8e9306160a6c0768e150076010403e87370e721e843a280611d1a0164104894d06a60a0427882db1d5d018614d82b300b702746b040598d7a0db2027c0030c4e18a403186fb00d24884a088d470a5e04bc3ef826b1ce2)))) (q (q (ReplayFast.packedGroup 5 0x16d415381d500e1004e00080210006288c04f8019002a25b45158035144a01340a680a3144e010c50784a10b5e004c32d8097011600941d884e9083e007c00e8d98804b130c36c85c9026237647c1866110520c4c5148815194e453a00cc96d006a28940108a2b009a289c0068015029a028c02180031446231474a8f0f017600647564021806a0004512809f00420ed4011c135143500865128a2b004228bc0268a271bb237a48bf4021806a0224512896d145600360068015141e179c17e89cd05f200843a7865f0cc228a466582930caa3baa010c2fd139a000c5118019826a004a006c5fb001a0054507400d945e289c17e82f9001a00d4512400d8002093c4e6800b013e295c7c983b50446286c8bb865b03cd001e4b68005802a26440028003001a38f40038035131600ac0008989013e12941218018800f088c026898d0cc202444c740059c7a00044ca897f0daa027c4c8800d044600844c58005004626440068223132a197c3318007131d008e386804911050016000809f06f201ac4c780050cc623741da88bf015d008602b8659131a025c4e5898f000a04340d6401b8942500a006c001001a26544c88e3d013e001401a898b076a295c00cc04d131900364c88001000626244b680b71302129444d809f1c7a00644c58383002e2154006401980ae272c392898d131e34840d64017876a116c829809b035a020403c400f802a25fa006c225131d000600780430afa1f3400a8537001a0304011802100660294a63813f261a00040c7400b8016199c008c01514ed002e005866d0cce197c19687091452119c32a88c9268a0a4c89c81490d76186c68a82e700a1002e0058667002223bc4c8401180860ddc005832d0cda199c384865f097e005c04f85370afa01b427b83b11bb200441118018802f12fc00d804306ee002c18a866d0cce1b4432f84c100da00941f085ff0a46051419d87331116005c7aa40258b920c5436880250c0620f43998017066d0096127899080332c1c00389ee802f0de4583934513dd004641488331ade1efc04c81aa80170ddc336866715f22c1c4e589ee800f45dc9a29139052612bc35d917080030f441e083d30afa005c27c84d3001a030401c828f07824dec00b81ab0afa13e400683d309a60f4406080390016332c11082050536000400e80150d7a14dc270804d0022018405c80a3081e0e1c7cd8f0b0212001c01480e90032068c0128111005a00bc64385ff191900be0228ff5013900b667a812119250066568801916021a4468d8d130a0e32ea014ccf11a0233ec67c8ce7191233f431788f280230f0400b83d30afa13e400a86bd0a6e) (ReplayFast.packedGroup 4 0x4e0008aad15d229c404f852700da2be42528db5135e27b4009859d0096056c4848cc515ed004e57c940315f90046001843703162bf42508af70f8e2be2007c005006a2be40078003086e006c57e400f806a0014005800714e22be409a8aad15d2003c32a807f15ed003e01a8005001604d455685fb000e29c41278af915d2129402188f70772025c75681ad1b6a106c48487af15ee2e641188fa50376143a005c005006a201a002c001013e0054006800f045e45ec4158011000a29ec368800a80230034007822f000a000c00a9255105621545b5801314de004446984a5002e089453a4013802a2dac09a8a668017220c005870a801f003c002c00d008600142e488ef049e130400985ed105201b402c827c802723bc26084c5098e093c11786d9062a17241db84e724fa09e41a787b700d21e643e1883704ee066c6a5833b07c61d2ca2a80ef0ed20764106848b140900360268a2b12da289c00689cd006a289491188330f3e157c17e8277002a108a006c001013e00545078035144a0134513814d0b921b6400683e10c0620dc415861300450036000896d006a28940108a2b013e0134513800d0b9200540a68a0f0006288c00c852700da004c3a7869b0cbe19ac334885510ae2174030882b102e1e6c3e2882506f2056c2f48c9b04f6)) (q (ReplayFast.packedGroup 2 0xe00280030017013458040038002027c0018009000a00340268007155e23f4575822f076a12941bb930713d6215400b822515fd0026002804d15e9001600a85fb0156000404f800f006a00140058135155a29c436c801115d2001c1278af9094a0034009800909d23a9c00c83291cb100660008035055d) (q (ReplayFast.packedGroup 1 0x24001800b0002027c002800d009a001c55788fd160a08bc1da93071ec221540078aeb031610dc0138afe801f12941a8930f044a4942005c0050015) (ReplayFast.packedGroup 0 0x3502ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34266 : (runProg 6 (evenMask 217) (s34266,get4 s34266 0) p34266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h76 h78 h84 h90 h93 h96 h100 h111 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z799 78),Z5296,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1849 100),Z6294,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2635 u52 52),Z7271,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3881,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1044 u29 29),Z5466,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1981 7),Z6714,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2868,Z7547,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4455 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u32 32),(R (R (R Z5644 u32 32) u96 96) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,Z6838,Z2189,Z2189⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1590 93),Z5849,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u111 Z2428 111),Z7041,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R (R (R Z5344 u32 32) u90 90) u96 96),Z859,Z859⟩,⟨Z1871,Z6378,Z1871,Z1871⟩,⟨Z2665,Z7335,Z2665,Z2665⟩⟩,⟨⟨Z270,(R Z4163 u84 84),Z270,Z270⟩,⟨Z1079,(R Z5507 u120 120),Z1079,Z1079⟩,⟨Z2030,Z6741,Z2030,Z2030⟩,⟨(R u57 Z2941 57),(R Z7593 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4554,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5743,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,Z6886,Z2235,Z2235⟩,Z3319⟩,⟨⟨(R Z625 u29 29),(R Z5147 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1694 65),Z5871,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2448 111),(R Z7097 u28 28),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5378 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,(R Z6494 u28 28),Z1919,Z1919⟩,⟨Z2758,Z7418,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1121,(R (R Z5612 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z6767,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7718,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4635,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1370,(R Z5771 u120 120),Z1370,Z1370⟩,⟨(R u100 Z2279 100),Z6911,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3359⟩,⟨⟨(R u78 Z696 78),(R Z5183 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u100 Z1740 100),Z6010,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u111 Z2489 111),Z7166,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z5411 u90 90),Z958,Z958⟩,⟨Z1953,Z6574,Z1953,Z1953⟩,⟨Z2826,Z7504,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4434 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R (R Z5628 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6798,Z2136,Z2136⟩,⟨(R u121 Z3047 121),(R Z7762 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z535,(R Z5066 u84 84),Z535,Z535⟩,⟨(R u76 Z1430 76),Z5796,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u111 Z2325 111),Z6966,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3417⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5237 u32 32) u96 96),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1765,Z6134,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z7226,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z5308,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1853 100),Z6314,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2643 116),Z7286,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨(R Z1049 u29 29),Z5474,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1993 7),Z6720,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2874 u120 120),Z7563,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4462 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5648 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2204,(R Z6847 u28 28),Z2204,Z2204⟩,Z3211⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u93 Z1595 93),(R Z5854 u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u111 Z2432 111),Z7048,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R (R (R Z5348 u32 32) u90 90) u96 96),Z873,Z873⟩,⟨Z1888,Z6402,Z1888,Z1888⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7342,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4189 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u30 Z1087 30),(R (R Z5600 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2052 u36 36),Z6748,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7613,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4564,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1305 30),(R Z5750 u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2245,Z6890,Z2245,Z2245⟩,Z3326⟩,⟨⟨(R u78 Z632 78),(R (R Z5154 u84 84) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1701 65),Z5962,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2452 111),Z7117,(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5383 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1923,Z6510,Z1923,Z1923⟩,⟨(R Z2767 u125 125),(R Z7446 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4304 u90 90) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R (R Z5616 u32 32) u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),Z6774,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z7740 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z506,Z4659,Z506,Z506⟩,⟨Z1376,Z5777,Z1376,Z1376⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6920,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3376⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5192 u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1746,Z6046,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z7182,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5433 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z6610,Z1957,Z1957⟩,⟨Z2831,Z7513,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4439 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R (R Z5632 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,(R Z6808 u28 28),Z2151,Z2151⟩,(R u121 Z3057 121)⟩,⟨⟨(R u76 Z575 76),(R Z5072 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1487 93),Z5805,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2339,(R Z6982 u28 28),Z2339,Z2339⟩,Z3425⟩,⟨⟨(R u71 Z748 71),(R (R Z5241 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u36 36),Z6178,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7233,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5318 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1857 100),Z6334,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2647 116),Z7321,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z5489,Z1056,Z1056⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6726,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z2888,Z7581,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4467 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5652 u32 32) u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u111 Z2220 111),Z6864,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u76 Z595 76),(R (R (R (R Z5124 u32 32) u84 84) u96 96) u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1663 1),Z5859,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2437 111),Z7056,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z5363 u90 90),Z882,Z882⟩,⟨Z1897,Z6422,Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7357 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R (R Z4204 u32 32) u96 96),Z296,Z296⟩,⟨Z1103,(R (R Z5604 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2058,Z6753,Z2058,Z2058⟩,⟨(R u121 Z2953 121),(R Z7647 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4594,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1358,Z5755,Z1358,Z1358⟩,⟨(R (R Z2266 u12 12) u36 36),Z6894,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3337⟩,⟨⟨(R u78 Z679 78),(R Z5161 u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7133 u28 28),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R Z5392 u90 90),Z932,Z932⟩,⟨Z1931,(R Z6534 u28 28),Z1931,Z1931⟩,⟨(R u126 Z2803 126),(R Z7491 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4319 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5620 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R Z7744 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4683 u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1384,(R Z5783 u120 120),Z1384,Z1384⟩,⟨(R u76 Z2287 76),Z6931,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3384⟩,⟨⟨(R u7 Z710 7),(R Z5200 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1752 100),Z6074,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2521 57),Z7203,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R (R Z5437 u32 32) u96 96),Z973,Z973⟩,⟨Z1966,Z6638,Z1966,Z1966⟩,⟨Z2849,Z7517,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4443 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R (R Z5636 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6818,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3071⟩,⟨⟨(R u76 Z579 76),(R (R Z5079 u84 84) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5817,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R Z6994 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3441⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R (R Z5245 u32 32) u96 96),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨(R u100 Z1794 100),Z6198,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7242,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5325 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6362 u28 28),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2655,Z7327,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z5503 u120 120),Z1072,Z1072⟩,⟨(R u71 Z2019 71),Z6735,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7589 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4539,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),Z5736,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2230,Z6877,Z2230,Z2230⟩,(R u111 Z3257 111)⟩,⟨⟨Z599,(R Z5140 u84 84),Z599,Z599⟩,⟨(R u1 Z1675 1),Z5865,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u111 Z2441 111),Z7069,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z888,(R Z5372 u90 90),Z888,Z888⟩,⟨Z1905,Z6446,Z1905,Z1905⟩,⟨Z2746,Z7391,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z306 7),(R Z4243 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,(R (R Z5608 u32 32) u96 96),Z1112,Z1112⟩,⟨Z2071,Z6760,Z2071,Z2071⟩,⟨(R u121 Z2961 121),(R Z7692 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4616,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1364 u28 28),Z5759,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2275 76),Z6900,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3352⟩,⟨⟨(R u78 Z685 78),(R Z5174 u84 84),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1734 u36 36),Z5994,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u111 Z2481 111),Z7153,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R Z5403 u90 90),Z941,Z941⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6550 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z7496,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4427 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5624 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z6793,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R Z7753 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4727 u120 120),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1390,(R Z5787 u120 120),Z1390,Z1390⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6948,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3390⟩,⟨⟨(R u7 Z722 7),(R Z5207 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z6114,Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z7216,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3641⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5441 u32 32) u96 96),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1974,Z6674,Z1974,Z1974⟩,⟨Z2863,(R Z7530 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4450 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R (R (R Z5640 u32 32) u96 96) u120 120),Z1182,Z1182⟩,⟨Z2185,Z6832,Z2185,Z2185⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1553,Z5841,Z1553,Z1553⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7022,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3447⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z5273,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1817,Z6218,Z1817,Z1817⟩,⟨Z2611,(R Z7252 u28 28),Z2611,Z2611⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z802 76),(R Z5300 u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6302,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2637 u52 52),Z7278,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3882,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1046,Z5468,Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z6715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2869,Z7551,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4456 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,(R (R Z5645 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2191,(R Z6842 u28 28),Z2191,Z2191⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1591 93),(R Z5850 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u111 Z2429 111),Z7042,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R (R Z5345 u32 32) u90 90) u96 96),Z864,Z864⟩,⟨Z1873,Z6382,Z1873,Z1873⟩,⟨(R u116 Z2694 116),Z7337,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4166 u84 84),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u30 Z1081 30),Z5508,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2038,Z6742,Z2038,Z2038⟩,⟨(R u57 Z2945 57),(R Z7596 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4555,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5744 u120 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2239,Z6887,Z2239,Z2239⟩,Z3321⟩,⟨⟨(R u78 Z626 78),(R Z5148 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1695 65),(R Z5872 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u111 Z2449 111),Z7102,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R (R Z5379 u90 90) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1920,Z6498,Z1920,Z1920⟩,⟨Z2761,(R Z7434 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),(R (R Z5613 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z6768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7726,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4639 u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1372,Z5772,Z1372,Z1372⟩,⟨Z2280,Z6912,Z2280,Z2280⟩,Z3372⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5184 u84 84) u120 120),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u100 Z1741 100),Z6014,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2498,Z7169,Z2498,Z2498⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,(R Z5414 u90 90),Z961,Z961⟩,⟨Z1954,Z6586,Z1954,Z1954⟩,⟨Z2827,Z7506,Z2827,Z2827⟩⟩,⟨⟨Z334,(R (R Z4435 u32 32) u96 96),Z334,Z334⟩,⟨(R u71 Z1158 71),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2138,Z6801,Z2138,Z2138⟩,⟨(R u121 Z3048 121),(R Z7765 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z545,(R Z5068 u84 84),Z545,Z545⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5799 u120 120),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u111 Z2332 111),Z6976,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3420⟩,⟨⟨(R u71 Z742 71),(R (R Z5238 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u36 36),Z6138,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2550 121),Z7227,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),Z5309,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6318,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2644 116),(R Z7297 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1051 93),Z5479,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1996 7),Z6723,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2875 u120 120),(R Z7568 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4463 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5649 u32 32) u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2209,Z6851,Z2209,Z2209⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1597,Z5856,Z1597,Z1597⟩,⟨(R u111 Z2433 111),Z7052,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,(R (R (R (R Z5349 u32 32) u90 90) u96 96) u120 120),Z875,Z875⟩,⟨Z1893,Z6406,Z1893,Z1893⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7345,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4191 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1088,(R (R Z5601 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2053 u36 36),Z6750,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2949 121),Z7618,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R Z4579 u120 120),Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5751 u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2248,(R Z6891 u28 28),Z2248,Z2248⟩,Z3327⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5155 u84 84),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u65 Z1703 65),Z5966,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2453 111),Z7123,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z5385 u90 90),Z917,Z917⟩,⟨Z1924,Z6514,Z1924,Z1924⟩,⟨(R Z2769 u125 125),(R Z7447 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4306 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),(R (R Z5617 u32 32) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2099 57),Z6775,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R Z7741 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z512,(R Z4663 u120 120),Z512,Z512⟩,⟨Z1377,Z5779,Z1377,Z1377⟩,⟨(R u76 Z2284 76),Z6921,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3378⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5193 u90 90),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u100 Z1749 100),Z6050,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),Z7187,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5434 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1959,Z6614,Z1959,Z1959⟩,⟨Z2832,Z7514,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4440 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R (R Z5633 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6811,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z576 76),(R (R Z5073 u84 84) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1490 93),Z5810,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2346 u125 125),Z6985,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3427⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5242 u32 32) u96 96),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1791,Z6182,Z1791,Z1791⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7237,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5321 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6350,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2648 116),(R Z7322 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4126 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1058 93),Z5492,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2013 71),Z6730,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7583,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4523,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5708,Z1235,Z1235⟩,⟨(R u111 Z2222 111),Z6868,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u111 Z3254 111)⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1666 1),(R Z5860 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2438 111),Z7057,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R Z5365 u90 90),Z883,Z883⟩,⟨Z1900,Z6426,Z1900,Z1900⟩,⟨(R (R Z2741 u54 54) u61 61),Z7365,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4211,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1105,Z1105⟩,⟨(R u100 Z2061 100),Z6756,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2955 121),(R Z7688 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4596,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1361,Z5756,Z1361,Z1361⟩,⟨Z2269,Z6895,Z2269,Z2269⟩,Z3339⟩,⟨⟨(R u78 Z680 78),(R Z5163 u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1720,Z5982,Z1720,Z1720⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7140,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z5394 u90 90) u120 120),Z935,Z935⟩,⟨Z1937,(R Z6538 u28 28),Z1937,Z1937⟩,⟨(R u126 Z2806 126),Z7493,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4320 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R Z5621 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6782,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),(R Z7747 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4686,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1387,Z5784,Z1387,Z1387⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6933,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3385⟩,⟨⟨(R u7 Z713 7),(R Z5203 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1753 100),Z6082,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2522 57),Z7204,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z5438 u32 32) u96 96),Z976,Z976⟩,⟨Z1969,Z6650,Z1969,Z1969⟩,⟨Z2850,Z7518,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4446 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R (R Z5637 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z6824,Z2166,Z2166⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z580 76),(R (R Z5080 u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5825 u120 120),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6995 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3443⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z5246 u32 32) u96 96),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u100 Z1796 100),Z6202,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2596,Z7243,Z2596,Z2596⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6366,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2656,Z7328,Z2656,Z2656⟩⟩,⟨⟨Z247,(R (R (R Z4140 u32 32) u84 84) u96 96),Z247,Z247⟩,⟨Z1076,Z5504,Z1076,Z1076⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6736,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7590 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4543 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),Z5737,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u111 Z2232 111),Z6880,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5143 u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u1 Z1677 1),(R Z5866 u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u111 Z2443 111),Z7077,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3510⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨Z897,(R Z5373 u90 90),Z897,Z897⟩,⟨Z1908,Z6450,Z1908,Z1908⟩,⟨Z2748,Z7406,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z309 7),Z4246,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R (R Z5609 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u100 Z2074 100),Z6763,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2962 121),(R Z7693 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4619,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1365 u28 28),Z5760,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u100 Z2276 100),Z6904,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3353⟩,⟨⟨(R u78 Z687 78),(R Z5176 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1735 u36 36),Z5998,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u111 Z2482 111),Z7158,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,(R Z5406 u90 90),Z942,Z942⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6554 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7497,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4428 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R (R Z5625 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),(R Z7754 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1391,Z5788,Z1391,Z1391⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6953,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3412⟩,⟨⟨(R u71 Z733 71),(R (R Z5209 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,Z6118,Z1757,Z1757⟩,⟨(R u121 Z2542 121),(R Z7217 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3868,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5442 u32 32) u96 96),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1975,Z6686,Z1975,Z1975⟩,⟨Z2864,Z7534,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4451 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1189,(R (R Z5641 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2186,Z6833,Z2186,Z2186⟩,(R u116 Z3106 116)⟩,⟨⟨(R u76 Z584 76),(R (R Z5086 u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5842,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u126 Z2391 126),Z7037,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3469⟩,⟨⟨(R u78 Z788 78),Z5281,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1845 100),Z6230,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2613,(R Z7253 u28 28),Z2613,Z2613⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5301,Z811,Z811⟩,⟨(R u100 Z1851 100),Z6306,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2640 116),Z7279,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3883,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1047 u29 29),Z5471,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1987 7),Z6716,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2872 u120 120),Z7557,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4458 u32 32) u96 96) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1206 u32 32),(R (R Z5646 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2197,(R Z6843 u28 28),Z2197,Z2197⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1592 93),(R Z5851 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u111 Z2430 111),Z7045,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3477⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z866,(R (R (R Z5346 u32 32) u90 90) u96 96),Z866,Z866⟩,⟨Z1879,Z6386,Z1879,Z1879⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7338,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4172 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1082,(R (R Z5598 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2044,Z6743,Z2044,Z2044⟩,⟨(R u57 Z2946 57),Z7600,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4556,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5745,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2242,Z6888,Z2242,Z2242⟩,Z3323⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z5149 u84 84),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2450 111),Z7107,(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5380 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1921,Z6502,Z1921,Z1921⟩,⟨Z2764,Z7439,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5614 u32 32) u96 96) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2091 57),Z6771,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7734 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,Z4647,Z493,Z493⟩,⟨Z1373,Z5773,Z1373,Z1373⟩,⟨(R u76 Z2281 76),Z6916,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3373⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5187 u84 84) u120 120),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1743,Z6026,Z1743,Z1743⟩,⟨(R Z2506 u128 128),Z7176,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3575⟩⟩,⟨⟨⟨Z87,Z3839,Z87,Z87⟩,⟨(R Z964 u84 84),(R (R Z5416 u90 90) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,Z6602,Z1955,Z1955⟩,⟨Z2829,Z7507,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4436 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R (R Z5630 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2140,Z6802,Z2140,Z2140⟩,⟨(R u121 Z3055 121),Z7787,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5070 u84 84) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u93 Z1484 93),Z5800,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u111 Z2334 111),Z6977,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3422⟩,⟨⟨(R u71 Z745 71),(R (R Z5239 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1788 u36 36),Z6154,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2551 121),Z7230,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z833,(R Z5310 u120 120),Z833,Z833⟩,⟨(R u100 Z1855 100),Z6322,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u116 Z2645 116),Z7309,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z5480,Z1053,Z1053⟩,⟨(R u71 Z2007 71),Z6724,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u120 120),Z7573,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z386,(R (R Z4464 u32 32) u96 96),Z386,Z386⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5650 u32 32) u96 96) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2210 u47 47),Z6857,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1604 u96 96),(R Z5857 u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u111 Z2434 111),Z7054,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R (R (R Z5350 u32 32) u90 90) u96 96),Z877,Z877⟩,⟨Z1894,(R Z6410 u28 28),Z1894,Z1894⟩,⟨Z2719,Z7347,Z2719,Z2719⟩⟩,⟨⟨Z292,(R (R Z4202 u32 32) u96 96),Z292,Z292⟩,⟨(R u30 Z1090 30),(R (R Z5602 u32 32) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2055 u36 36),Z6751,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2951 121),Z7623,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,Z4584,Z440,Z440⟩,⟨Z1341,Z5752,Z1341,Z1341⟩,⟨Z2254,Z6892,Z2254,Z2254⟩,Z3328⟩,⟨⟨(R u93 Z637 93),(R Z5156 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1704 65),Z5970,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z7127,Z2454,Z2454⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z919,(R Z5388 u90 90),Z919,Z919⟩,⟨Z1925,Z6518,Z1925,Z1925⟩,⟨(R Z2770 u125 125),Z7456,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4310 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5618 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z6778,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),(R Z7742 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4668,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1379,(R Z5780 u120 120),Z1379,Z1379⟩,⟨(R u100 Z2285 100),Z6926,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3380⟩,⟨⟨Z705,(R (R (R Z5195 u32 32) u90 90) u96 96),Z705,Z705⟩,⟨(R u100 Z1750 100),Z6058,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2516 57),(R Z7192 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R (R Z5435 u32 32) u96 96),Z969,Z969⟩,⟨Z1960,Z6626,Z1960,Z1960⟩,⟨Z2836,Z7515,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4441 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R (R Z5634 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6813,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z577 76),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5814 u120 120),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z6987,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3428⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5243 u32 32) u96 96),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u100 Z1792 100),Z6190,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7238 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5322 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1859 100),Z6354,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2649 116),Z7324,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1064 93),Z5493,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2016 71),Z6731,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7584,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4527,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5715,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2226 111),Z6869,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3255⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1668 1),(R Z5861 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u111 Z2439 111),Z7062,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R Z5368 u90 90),Z885,Z885⟩,⟨Z1902,Z6430,Z1902,Z1902⟩,⟨(R (R Z2743 u54 54) u61 61),Z7383,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4231,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R (R Z5606 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u100 Z2067 100),Z6758,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2956 121),(R Z7690 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z466 u12 12) u14 14),Z4598,(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R Z1362 u28 28),Z5757,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u100 Z2270 100),Z6896,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3341⟩,⟨⟨(R u78 Z682 78),(R Z5165 u84 84),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1729,Z5986,Z1729,Z1729⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7146,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,(R Z5395 u90 90),Z938,Z938⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6542 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z7494,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4425 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z6787,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),(R Z7748 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,Z4691,Z519,Z519⟩,⟨Z1388,Z5785,Z1388,Z1388⟩,⟨Z2295,Z6934,Z2295,Z2295⟩,Z3386⟩,⟨⟨(R u7 Z716 7),(R Z5204 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1754 100),Z6098,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2535 121),Z7210,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R Z5439 u32 32) u96 96),Z982,Z982⟩,⟨Z1971,Z6654,Z1971,Z1971⟩,⟨Z2851,(R Z7526 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4447 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R (R Z5638 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,Z6828,Z2171,Z2171⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z581 76),(R (R Z5082 u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5827,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6996 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3445⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5261,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u100 Z1799 100),Z6206,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2599 116),Z7247,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6370,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2658,Z7331,Z2658,Z2658⟩⟩,⟨⟨(R Z268 u14 14),(R Z4147 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1077,Z5505,Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z6737,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),(R Z7591 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4551,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5740 u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u111 Z2233 111),Z6884,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3317⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5144 u84 84),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u65 Z1689 65),Z5868,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2444 111),Z7090,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5374 u90 90),Z909,Z909⟩,⟨Z1909,(R Z6454 u28 28),Z1909,Z1909⟩,⟨Z2751,Z7407,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z314 7),Z4250,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1115,(R (R Z5610 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z2080 u120 120),Z6765,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2963 121),(R Z7696 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z4623,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R Z1366 u28 28),Z5766,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6905,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3355⟩,⟨⟨(R u78 Z689 78),(R Z5181 u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1736 u36 36),Z6002,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u111 Z2485 111),Z7162,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z5407 u90 90),Z943,Z943⟩,⟨Z1951,(R Z6566 u28 28),Z1951,Z1951⟩,⟨(R Z2821 u120 120),Z7501,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4430 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5626 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R Z7758 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z5063 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1392,Z5794,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),Z6960,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R u71 Z736 71),Z5220,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,Z6126,Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z7221,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3875,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z996 u28 28) u52 52),Z5462,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1976,Z6698,Z1976,Z1976⟩,⟨Z2865,Z7535,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4452 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,(R (R Z5642 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2187,Z6834,Z2187,Z2187⟩,(R u116 Z3117 116)⟩,⟨⟨(R u76 Z585 76),(R (R Z5087 u84 84) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5844 u120 120),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7039,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3470⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z5288,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6254 u28 28),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2626,(R Z7256 u28 28),Z2626,Z2626⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5302,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6310 u28 28),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2642 116),Z7283,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3884,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1048 u29 29),Z5472,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u7 Z1990 7),Z6718,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2873 u120 120),Z7560,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4459 u32 32) u96 96) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u32 32),(R (R (R Z5647 u32 32) u96 96) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2198,(R Z6844 u28 28),Z2198,Z2198⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u93 Z1594 93),Z5853,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u111 Z2431 111),Z7047,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,(R (R (R Z5347 u32 32) u90 90) u96 96),Z871,Z871⟩,⟨Z1885,Z6398,Z1885,Z1885⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7339,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4176 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u30 Z1084 30),(R (R Z5599 u32 32) u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2050,Z6747,Z2050,Z2050⟩,⟨(R u57 Z2947 57),Z7607,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4562,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1293 30),Z5748,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2243,Z6889,Z2243,Z2243⟩,Z3324⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5150 u84 84),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u65 Z1700 65),Z5958,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2451 111),Z7113,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R Z5381 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1922,Z6506,Z1922,Z1922⟩,⟨(R Z2766 u125 125),(R Z7444 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4290 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),(R (R Z5615 u32 32) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2093 57),Z6773,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,(R Z7737 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z505,Z4651,Z505,Z505⟩,⟨Z1375,(R Z5776 u120 120),Z1375,Z1375⟩,⟨(R u100 Z2282 100),Z6919,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3375⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5191 u84 84) u120 120),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1744,Z6030,Z1744,Z1744⟩,⟨Z2507,Z7177,Z2507,Z2507⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨(R Z966 u84 84),(R (R Z5432 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1956,Z6606,Z1956,Z1956⟩,⟨Z2830,(R Z7512 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4438 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R (R Z5631 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2145,Z6807,Z2145,Z2145⟩,(R u121 Z3056 121)⟩,⟨⟨(R u76 Z574 76),(R Z5071 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1485 93),Z5801,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u111 Z2336 111),Z6981,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3424⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5240 u32 32) u96 96),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1789 u36 36),Z6174,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2560,Z7232,Z2560,Z2560⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6330,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2646 116),Z7314,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3923 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1054 93),Z5486,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2010 71),Z6725,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2877,(R Z7578 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z387,(R (R Z4466 u32 32) u96 96),Z387,Z387⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z5651 u32 32) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2212 u47 47),Z6858,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1659,Z5858,Z1659,Z1659⟩,⟨(R u111 Z2435 111),Z7055,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R (R (R Z5351 u32 32) u90 90) u96 96),Z879,Z879⟩,⟨Z1895,Z6418,Z1895,Z1895⟩,⟨Z2735,Z7352,Z2735,Z2735⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4203 u32 32) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1099 u54 54),(R (R Z5603 u32 32) u96 96),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u100 Z2057 100),Z6752,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2952 121),Z7626,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,Z4587,Z450,Z450⟩,⟨Z1355,Z5754,Z1355,Z1355⟩,⟨(R (R Z2264 u12 12) u36 36),Z6893,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3335⟩,⟨⟨(R u93 Z644 93),(R Z5158 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1706,Z5974,Z1706,Z1706⟩,⟨Z2472,(R Z7132 u28 28),Z2472,Z2472⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R Z5390 u90 90),Z926,Z926⟩,⟨Z1928,Z6530,Z1928,Z1928⟩,⟨(R Z2771 u125 125),Z7490,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4318 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R Z5619 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z6780,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R Z7743 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4671,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1381,Z5782,Z1381,Z1381⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6927,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3382⟩,⟨⟨(R u7 Z707 7),(R Z5199 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1751 100),(R Z6062 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2518 57),Z7202,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R (R Z5436 u32 32) u96 96),Z971,Z971⟩,⟨Z1963,Z6634,Z1963,Z1963⟩,⟨Z2848,Z7516,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4442 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6814,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z578 76),(R (R Z5078 u84 84) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5816,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2380 126),(R Z6993 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3430⟩,⟨⟨Z758,(R (R (R Z5244 u32 32) u96 96) u120 120),Z758,Z758⟩,⟨(R u100 Z1793 100),(R Z6194 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7240,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5324 u90 90) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6358,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2651,Z7326,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1067 93),Z5502,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6732,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7588 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4531,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1244 57),Z5723,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2228 111),Z6874,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u76 Z598 76),(R Z5138 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1672 1),Z5864,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2440 111),Z7063,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,(R Z5371 u90 90),Z887,Z887⟩,⟨Z1903,Z6434,Z1903,Z1903⟩,⟨(R (R Z2744 u54 54) u61 61),Z7387,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4239,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1109,(R (R Z5607 u32 32) u96 96),Z1109,Z1109⟩,⟨(R u100 Z2069 100),Z6759,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2957 121),(R Z7691 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),Z4614,(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R Z1363 u28 28),(R Z5758 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2272 76),Z6897,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3351⟩,⟨⟨(R u78 Z683 78),(R Z5170 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1732,(R Z5990 u28 28),Z1732,Z1732⟩,⟨(R (R Z2480 u46 46) u64 64),Z7147,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R Z5401 u90 90),Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6546 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z7495,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4426 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5623 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6788,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),(R Z7749 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4711 u120 120),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1389,(R Z5786 u120 120),Z1389,Z1389⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6940,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3388⟩,⟨⟨(R u7 Z719 7),(R Z5206 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,Z6102,Z1755,Z1755⟩,⟨(R u121 Z2538 121),Z7215,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5440 u32 32) u96 96) u120 120),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1972,Z6670,Z1972,Z1972⟩,⟨Z2862,(R Z7527 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4448 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,(R (R Z5639 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2183,(R Z6829 u28 28),Z2183,Z2183⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u76 Z582 76),(R (R Z5083 u84 84) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5835 u120 120),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2388 126),(R Z6997 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3446⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5268,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1805,Z6214,Z1805,Z1805⟩,⟨(R u116 Z2602 116),(R Z7248 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1866 100),Z6374,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2659,Z7332,Z2659,Z2659⟩⟩,⟨⟨(R Z269 u14 14),(R Z4159 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 Z1078 30),(R Z5506 u120 120),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6740,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2940 57),(R Z7592 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4553,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5742,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2234 111),Z6885,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3318⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z5146 u84 84),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R u65 Z1692 65),(R Z5869 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2446 111),Z7091,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5375 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,Z6466,Z1914,Z1914⟩,⟨Z2757,(R Z7413 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,(R (R Z5611 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2083,Z6766,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),Z7700,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z4627,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1369,Z5768,Z1369,Z1369⟩,⟨(R u76 Z2278 76),Z6906,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3357⟩,⟨⟨(R u78 Z693 78),(R Z5182 u84 84),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u100 Z1739 100),Z6006,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u111 Z2487 111),Z7163,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,(R (R Z5409 u90 90) u120 120),Z954,Z954⟩,⟨Z1952,Z6570,Z1952,Z1952⟩,⟨Z2825,Z7503,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4431 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R Z5627 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,(R Z6796 u28 28),Z2131,Z2131⟩,⟨(R u121 Z3046 121),(R Z7759 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z5065 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1393,Z5795,Z1393,Z1393⟩,⟨(R u111 Z2323 111),(R Z6961 u28 28),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3415⟩,⟨⟨(R u71 Z739 71),(R (R Z5236 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,(R Z6130 u28 28),Z1763,Z1763⟩,⟨(R u121 Z2547 121),Z7222,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3880,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,Z5464,Z1023,Z1023⟩,⟨Z1977,Z6713,Z1977,Z1977⟩,⟨Z2866,Z7541,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4454 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1201,(R (R Z5643 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2188,Z6835,Z2188,Z2188⟩,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1578 u32 32),Z5846,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7040,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3471⟩,⟨⟨(R u78 (R u76 Z797 76) 78),Z5293,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨(R u100 Z1848 100),Z6274,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2632,Z7260,Z2632,Z2632⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34266 ok34266)
