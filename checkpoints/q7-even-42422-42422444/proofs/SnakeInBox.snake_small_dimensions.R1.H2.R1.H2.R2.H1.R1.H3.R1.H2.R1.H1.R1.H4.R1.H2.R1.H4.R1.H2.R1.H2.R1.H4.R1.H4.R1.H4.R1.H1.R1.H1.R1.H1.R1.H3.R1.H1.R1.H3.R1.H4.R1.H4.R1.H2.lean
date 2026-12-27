import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s35069 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85764591550475) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 8633941003393546321948) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495239061920055308) (lf 8486457142587358347328) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773485263) (lf 7305631313796454940698) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81000834017446539126980612) (lf 954868679756480523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 1080963973643681832) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 8855491114249139077204) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310388927) (lf 972878685588357156) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161240211) (lf 105557411561496) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159933780124) (lf 6051252709085342334988) (lf 123159933780124) (lf 123159933780124)) (node (lf 3391789) (lf 7969930285327948841008) (lf 3391789) (lf 3391789))) (node (node (lf 10537312397) (lf 1035951066443415576) (lf 10537312397) (lf 10537312397)) (node (lf 106115288670369) (lf 1053958868151468084) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007367) (lf 7231871355800711905300) (lf 15504007367) (lf 15504007367)) (lf 3539303))) (node (node (node (lf 1204359) (lf 1116978478555529244) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 9150539909450900865052) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893198023) (lf 8855473088855513284672) (lf 13893198023) (lf 13893198023)) (node (lf 202317723467824) (lf 6125057710773940551712) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 647215) (lf 139646433067019) (lf 647215) (lf 647215)) (node (lf 62125695672361) (lf 981901273039798312) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577716375) (lf 9372026973210245202010) (lf 16577716375) (lf 16577716375)) (node (lf 3383707) (lf 855785095410728998) (lf 3383707) (lf 3383707))) (node (node (lf 30238650343447) (lf 1080958476085461016) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819259563) (lf 8265123224305089069100) (lf 12819259563) (lf 12819259563)) (node (lf 17114587355) (lf 855785093665898508) (lf 17114587355) (lf 17114587355)) (node (lf 3326271) (lf 999907981276201030) (lf 3326271) (lf 3326271))) (node (node (lf 14966595743) (lf 864776894657396764) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1080990361923141684) (lf 14161600707) (lf 14161600707)) (node (lf 1974503) (lf 7674728321559367811092) (lf 1974503) (lf 1974503)) (lf 3506545))) (node (node (node (lf 2483134469) (lf 136348502523944) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 8855491083462813499420) (lf 11611234467) (lf 11611234467)) (node (lf 132506252353681) (lf 1008926169741606988) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 909828290536620064) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 1035951066443415563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 1144040757645852712) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510288921) (lf 9372063014101892137072) (lf 6510288921) (lf 6510288921)) (node (lf 3326223) (lf 7674737338654227218470) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233365) (lf 954863182198259736) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956087) (lf 9372026947921477763116) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179345) (lf 7969930265536739541004) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375437) (lf 8781587032269226901566) (lf 3375437) (lf 3375437))) (node (node (lf 87045020344130017658339344) (lf 8264916049926136627228) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1468229558850871362) (lf 1116992771199696950) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 131407411765419) (lf 6272631657866327261206) (lf 131407411765419) (lf 131407411765419)) (lf 3383707))) (node (node (node (lf 335897) (lf 5100699659) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 100059182432296) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1117024657037197388) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 8191291205416773091360) (lf 17114783927) (lf 17114783927))) (node (node (lf 14027071633) (lf 85764591550488) (lf 14027071633) (lf 14027071633)) (node (lf 65424633159703) (lf 1144008871808237612) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967070923) (lf 8781316788803793485836) (lf 14967070923) (lf 14967070923)) (node (lf 3211553) (lf 891813893100847152) (lf 3211553) (lf 3211553))) (node (node (lf 2214830107) (lf 123151745384472) (lf 2214830107) (lf 2214830107)) (node (lf 12819292319) (lf 1035933474257109044) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 7674539170375017906196) (lf 15504007331) (lf 15504007331)) (node (lf 3490139) (lf 7969903275824812474438) (lf 3490139) (lf 3490139))) (node (node (lf 2885984291) (lf 1144000075715215388) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 9371954895824997842998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324271) (lf 7453367393773962166294) (lf 69826438324271) (lf 69826438324271)) (lf 105557411430411)))) (node (node (node (node (lf 155659) (lf 864776899422322716) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 981870486714155036) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 9371900858127027437632) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017742) (lf 7453223280784909303834) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6346382602072256233604) (lf 1035933474257109003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 981890277923356712) (lf 16040468655) (lf 16040468655)) (node (lf 14564352199) (lf 9372026969911710318676) (lf 14564352199) (lf 14564352199)) (node (lf 140204243140798) (lf 7453376408669798318116) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 46731190542357) (lf 123151745089560) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 1008900880974053420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701855) (lf 7305631306099873546252) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309873) (lf 936853188446388286) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 1144037459110920216) (lf 2214846487) (lf 2214846487)) (node (lf 106115221553312) (lf 1008926169741606964) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040911015) (lf 7305703368091958116372) (lf 16040911015) (lf 16040911015)) (lf 3457387))) (node (node (node (lf 1335435) (lf 3489988619) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 8855419025868775440412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 9150639008433912496192) (lf 16040714439) (lf 16040714439)) (node (lf 16174948529) (lf 7969732118148251156512) (lf 16174948529) (lf 16174948529))) (node (node (lf 1302673) (lf 1053958868151468043) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 1117009263874179112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568621060246) (lf 9371981940512506298464) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3260681) (lf 936849888703545382) (lf 3260681) (lf 3260681))) (node (node (lf 1252030385236410391) (lf 105557411659800) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12752142506) (lf 9371927868729675431980) (lf 12752142506) (lf 12752142506)) (node (lf 9371954918371161129118) (lf 936849886958714892) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211591) (lf 972891881070067792) (lf 3211591) (lf 3211591))) (node (node (lf 12819095703) (lf 1008892084880736284) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1144042956669141044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16644964582) (lf 7674737328758622568468) (lf 16644964582) (lf 16644964582)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 9372026939125384740892) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898670224) (lf 1117012562409111628) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 1071957877122252832) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1117015860944044043) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1144046255204073512) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 6051198665889813790732) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 7969930279830390702118) (lf 3227927) (lf 3227927))) (node (node (lf 10404098780955983101962) (lf 1116992771199516696) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732417495893667069982) (lf 954863182198259764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101272225) (lf 6124994653782087483412) (lf 15101272225) (lf 15101272225)) (node (lf 3490125) (lf 7969885260326791331908) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454623) (lf 9150359765465805717532) (lf 123708011454623) (lf 123708011454623)) (node (lf 581701) (lf 8634031089679745056822) (lf 581701) (lf 581701)) (node (lf 130857655943338) (lf 7305658333195195957270) (lf 130857655943338) (lf 130857655943338)) (lf 3506559))) (node (node (node (lf 221195) (lf 126450682724363) (lf 221195) (lf 221195)) (node (lf 95119165653132) (lf 119852807651368) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 8634058127770183745620) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7305658340891777351716) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 864776894657298456) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8043600165833586163756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698504347) (lf 7305586270103599759372) (lf 14698504347) (lf 14698504347)) (node (lf 3227941) (lf 1071957878195994672) (lf 3227941) (lf 3227941))) (node (node (lf 2214830101) (lf 139646433067032) (lf 2214830101) (lf 2214830101)) (node (lf 140200551833775) (lf 1144019866924613684) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859749) (lf 828750302298767380) (lf 1859749) (lf 1859749)) (node (lf 3318163) (lf 8781623065464292442182) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 8043600157037493141532) (lf 11208532131) (lf 11208532131)) (node (lf 1053955576127045770) (lf 9150639002936354357302) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110621361578709332299202606) (lf 7969885235038023893014) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 116557561364504)))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 1080949679992700956) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 8855419045659984740416) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762097385646) (lf 7674611231267590848538) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 774704907278172292) (lf 1144019866924613643) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819226791) (lf 1144019866924613672) (lf 12819226791) (lf 12819226791)) (node (lf 16577667271) (lf 8855446081551400173658) (lf 16577667271) (lf 16577667271)) (node (lf 3195139) (lf 7969930278730879074340) (lf 3195139) (lf 3195139))) (node (node (lf 83418980732527781374738436) (lf 136347495235608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1116987273641558060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321435) (lf 7453223273088327909388) (lf 15101321435) (lf 15101321435)) (node (lf 3522869) (lf 891820490707484740) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 1117021358502264856) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1117012562409111604) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 882806691967041556) (lf 131407143526599) (lf 131407143526599)) (lf 3285391))) (node (node (node (lf 1597603) (lf 9060319272) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 8634085118581622439964) (lf 2751782949) (lf 2751782949)) (node (lf 7583965263) (lf 9372062987713613070400) (lf 7583965263) (lf 7583965263)) (node (lf 974899) (lf 7305658338692754096160) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 1008926169741606923) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1080983764853276712) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 9372026976508780085344) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 7305766428382346068006) (lf 3244301) (lf 3244301))) (node (node (lf 12282224791) (lf 123151745187864) (lf 12282224791) (lf 12282224791)) (node (lf 104465551409306) (lf 9150593961442522431532) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332689952801) (lf 7305793435686459179020) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 1071975470918910040) (lf 3342663) (lf 3342663))) (node (node (lf 53328528793629) (lf 1116978477548240924) (lf 53328528793629) (lf 53328528793629)) (node (lf 5704884293) (lf 7822284278442500816950) (lf 5704884293) (lf 5704884293)) (node (lf 58830516477995) (lf 7969930269934786052116) (lf 58830516477995) (lf 58830516477995)) (lf 3449251))) (node (node (node (lf 882795696851353733) (lf 1008900880973791243) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 24741897609229) (lf 94563100622888) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1080987063388209228) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 7674728328156437577760) (lf 8523800679) (lf 8523800679))) (node (node (lf 663569) (lf 1080990361923141643) (lf 663569) (lf 663569)) (node (lf 12282388627) (lf 94563100688428) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 828743704692031500) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 8781623047872106397734) (lf 3162395) (lf 3162395))) (node (node (lf 10537361555) (lf 981890277923356696) (lf 10537361555) (lf 10537361555)) (node (lf 12953575607) (lf 1053942375476805684) (lf 12953575607) (lf 12953575607)) (node (lf 1859683) (lf 7674521155976508391444) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 8191264203610218119236) (lf 3424597) (lf 3424597))) (node (node (lf 864779649745649808) (lf 85767007666204) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 663621) (lf 8265123229802647207990) (lf 663621) (lf 663621)) (node (lf 62129856929895) (lf 7969786155846221561878) (lf 62129856929895) (lf 62129856929895)) (lf 85770966892568))) (node (node (node (lf 1269899) (lf 139646432870411) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 131948911951912) (lf 3288719399) (lf 3288719399)) (node (lf 12544182333624451366932) (lf 8486511196778003169364) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 25233924184) (lf 828759099465662500) (lf 25233924184) (lf 25233924184))) (node (node (lf 1812127763) (lf 1008892084880637976) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 9371765739143089799212) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 6272586616372495335436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 7674728336952530599984) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 1080980466318344216) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592305) (lf 126450682921012) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 7674566191972782178324) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 8191327257303536304202) (lf 3440993) (lf 3440993))) (node (node (lf 11476983971) (lf 8855256896282189807644) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 954868679756578880) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090799) (lf 7969930271034297679894) (lf 132507192090799) (lf 132507192090799)) (lf 123151744958475)))) (node (node (node (node (lf 1138821) (lf 1008892084880637963) (lf 1138821) (lf 1138821)) (node (lf 10846928735012546469922) (lf 8265096193911231774748) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14027448523) (lf 8634085138372831739968) (lf 14027448523) (lf 14027448523)) (node (lf 202317723713616) (lf 972878684917268506) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 647185) (lf 126450682920971) (lf 647185) (lf 647185)) (node (lf 35737416622121) (lf 128649974612008) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967005335) (lf 9150621008329054142554) (lf 14967005335) (lf 14967005335)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251))) (node (node (lf 116558232961156) (lf 864785690750451736) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261814) (lf 8634031084182186917932) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321375) (lf 7969759128750899150860) (lf 15101321375) (lf 15101321375)) (node (lf 3522871) (lf 1071964475802632260) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 1144050653250650136) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1080987063388209204) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 999900282278887444) (lf 135805726941351) (lf 135805726941351)) (lf 3408241))) (node (node (node (lf 172037) (lf 128651921014824) (lf 172037) (lf 172037)) (node (lf 10994466657705893576714) (lf 8634112140179386712092) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7584096337) (lf 1053958868151468108) (lf 7584096337) (lf 7584096337)) (node (lf 1666396739890462770) (lf 7231916398394055458848) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695879) (lf 1117012562409111563) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 1080987063388209192) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901717) (lf 9150666050922397696102) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 7674728331454972461094) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346069) (lf 136347495333912) (lf 48929945346069) (lf 48929945346069)) (node (lf 434221) (lf 9150620983040286703660) (lf 434221) (lf 434221)) (node (lf 1585320401054597152) (lf 7674755338759085572108) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162443) (lf 8191237178713918963774) (lf 3162443) (lf 3162443))) (node (node (lf 53328528777233) (lf 7084324429206577840156) (lf 53328528777233) (lf 53328528777233)) (node (lf 116561454579844) (lf 9371810780636921724982) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630361895557480490) (lf 828750302432985110) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3187075))) (node (node (node (lf 204805) (lf 1144008871808172043) (lf 204805) (lf 204805)) (node (lf 11068262641749675245580) (lf 1053936877918584872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 1117019159478976588) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 7674737335355692335136) (lf 2040055) (lf 2040055))) (node (node (lf 10805715085) (lf 1080992560946429963) (lf 10805715085) (lf 10805715085)) (node (lf 1387137825643986964) (lf 1035922479140732972) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224209946) (lf 7453151215494289850380) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 936849888971980842) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 1080969471201902616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117047) (lf 105558217064500) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859779) (lf 6125012668180596998164) (lf 1859779) (lf 1859779)) (node (lf 3359067) (lf 8191327254005001420868) (lf 3359067) (lf 3359067))) (node (node (lf 1008911880453079184) (lf 1035913683047710748) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 9371927874227233570870) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 972878684648833046) (lf 69826572574823) (lf 69826572574823)) (lf 2684551179))) (node (node (node (lf 42334217707533) (lf 1080963975187660854) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243499) (lf 100060658843688) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 9371954912317672259668) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 855785095276511268) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 1116978477548142616) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 8265006130714777223212) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794205) (lf 7453178237092054122508) (lf 1794205) (lf 1794205)) (node (lf 3195179) (lf 7674737344151785357360) (lf 3195179) (lf 3195179))) (node (node (lf 10537361549) (lf 1035947767908483096) (lf 10537361549) (lf 10537361549)) (node (lf 1441187619047604256) (lf 139646433067060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219110) (lf 7305649324896429572116) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359079) (lf 8781650092559614853200) (lf 3359079) (lf 3359079))) (node (node (lf 15235113123) (lf 7822284264148849655836) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104516) (lf 1116998268757835840) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203907735727) (lf 6125039693076896153626) (lf 140203907735727) (lf 140203907735727)) (lf 136348502523928))))) (node (node (node (node (node (lf 155653) (lf 85770967089180) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 9150449837458353291292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695823) (lf 8634031095177303195712) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 7453205266386399789082) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95117487743109) (lf 981890277923356683) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 1144014369366392872) (lf 11879702699) (lf 11879702699)) (node (lf 14295802005) (lf 9150639019429028773972) (lf 14295802005) (lf 14295802005)) (node (lf 140203773386943) (lf 999900283352629284) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7748434236364146507923) (lf 5100601368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 9371810775139363586092) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 6125039685380314759180) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 8191291214212866113584) (lf 3178801) (lf 3178801))) (node (node (lf 720662262378037388) (lf 1053965465221333016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624272048) (lf 1080980466318344244) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007335) (lf 7305658332095684329492) (lf 15504007335) (lf 15504007335)) (lf 3359083))) (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 9371900838335818137628) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 9150620994035402981440) (lf 14966972619) (lf 14966972619)) (node (lf 16175194321) (lf 6493992592248802672672) (lf 16175194321) (lf 16175194321))) (node (node (lf 9961593105864873607178) (lf 981901273039798283) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 62126769446957) (lf 1008922871206674472) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577519767) (lf 9372063002007264231514) (lf 16577519767) (lf 16577519767)) (node (lf 3178761) (lf 882806693175001126) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856673923090) (lf 1116987273641295896) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12819259547) (lf 8634058105779951190060) (lf 12819259547) (lf 12819259547)) (node (lf 14967070879) (lf 882806691430170636) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 85767007567900) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1117019159478976564) (lf 15235342531) (lf 15235342531)) (node (lf 2040039) (lf 7969876226739257507860) (lf 2040039) (lf 2040039)) (lf 3359091))) (node (node (node (lf 4630618117) (lf 136348770959400) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 9150638988642703196188) (lf 15772000427) (lf 15772000427)) (node (lf 131956429430990) (lf 1035947767908483148) (lf 131956429430990) (lf 131956429430990)) (node (lf 1859763) (lf 936849888300892192) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 1053965465221333003) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 1080992560946429992) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769369) (lf 5534689831825006821388) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195157) (lf 7969885243834116915238) (lf 3195157) (lf 3195157))) (node (node (lf 5972893717) (lf 981884780365135896) (lf 5972893717) (lf 5972893717)) (node (lf 69823350956063) (lf 9372062976718496792620) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025179297) (lf 8191327223218675843084) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391821) (lf 8191327250706466537534) (lf 3391821) (lf 3391821))) (node (node (lf 87046200935750735069642768) (lf 8486276978811053899804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503777987) (lf 1144014369366573110) (lf 15503777987) (lf 15503777987)) (node (lf 129207851638955) (lf 6493992586751244533782) (lf 129207851638955) (lf 129207851638955)) (lf 3408255))) (node (node (node (lf 1188972293469110276) (lf 116553870114827) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 792728653582860428) (lf 105557411659816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728659) (lf 1144046255204073548) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 8191327234213792120864) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 774704900767711256) (lf 14027202705) (lf 14027202705)) (node (lf 11437260579116744491030) (lf 7084369473998944649260) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967070875) (lf 6051207673089068548108) (lf 14967070875) (lf 14967070875)) (node (lf 3244321) (lf 936849889374634032) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 126450682920984) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 1053947873035026484) (lf 17114325175) (lf 17114325175)) (node (lf 15772442819) (lf 7969687075554907602964) (lf 15772442819) (lf 15772442819)) (node (lf 3162463) (lf 7969930297422576746566) (lf 3162463) (lf 3162463))) (node (node (lf 2886000675) (lf 7084369465202851627036) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 9150620988537844842550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291535) (lf 7674728322658879438870) (lf 69826438291535) (lf 69826438291535)) (lf 9060319256)))) (node (node (node (node (lf 286731) (lf 864776894657298443) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 1008892084881031196) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 8265123235300205346880) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017710) (lf 828753601236353050) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 702640716170477700) (lf 1053947873035026443) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 1008911876090232872) (lf 11745452199) (lf 11745452199)) (node (lf 14564352151) (lf 9372062998708729348180) (lf 14564352151) (lf 14564352151)) (node (lf 140203706269886) (lf 7674737337554715590692) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 46732801155093) (lf 126450682626072) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 1035922479140929580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393756454942) (lf 7453205258689818394636) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 972881985465417790) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 1080990361923141656) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1035947767908483124) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 7674638249566820237332) (lf 16577781959) (lf 16577781959)) (lf 3506539))) (node (node (node (lf 1597579) (lf 9328558120) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 9150566931048665137180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 9371999937318829768768) (lf 16040845519) (lf 16040845519)) (node (lf 132507124760752) (lf 6494001599448057430048) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433745) (lf 1117009263874179083) (lf 1433745) (lf 1433745)) (node (lf 91882494582086001678942224) (lf 1144030862041055272) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108004269683425430) (lf 9150639026026098540640) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293449) (lf 972878685722574886) (lf 3293449) (lf 3293449))) (node (node (lf 1252030385236402194) (lf 5100699672) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12752142490) (lf 8486511174787770613804) (lf 12752142490) (lf 12752142490)) (node (lf 1843297) (lf 972878683977744396) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 999913478834339920) (lf 3227975) (lf 3227975))) (node (node (lf 14966579351) (lf 1035913683047612444) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1117024657037197364) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 7969885233938512265236) (lf 1925227) (lf 1925227)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 94563100622859) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 9372062967922403770396) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670224) (lf 1144034160575987788) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523817079) (lf 7305766425083811184672) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 1144037459110920203) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1144050653250650152) (lf 3691421747) (lf 3691421747)) (node (lf 16711950553) (lf 6124985642184786214924) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 8191291208715307974694) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 1144014369366392856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732696719620923834398) (lf 981884780365135924) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101206689) (lf 6493929535256949604372) (lf 15101206689) (lf 15101206689)) (node (lf 3244369) (lf 8191246189211708604484) (lf 3244369) (lf 3244369))) (node (node (lf 106113677893777) (lf 9371720694350722990108) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973352519) (lf 8855392018564662329398) (lf 5973352519) (lf 5973352519)) (node (lf 129207784521898) (lf 7969741119849947774998) (lf 129207784521898) (lf 129207784521898)) (lf 9059893259))) (node (node (node (lf 352267) (lf 131948911951883) (lf 352267) (lf 352267)) (node (lf 96768634421388) (lf 123151745187880) (lf 96768634421388) (lf 96768634421388)) (node (lf 46734814781461) (lf 8855419056655101018196) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161176) (lf 7674593222366639472676) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812111379) (lf 85767007469592) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503480342) (lf 8264961094718503436332) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066955) (lf 7453160222693544607756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 7305766433879904206896) (lf 3162407) (lf 3162407))) (node (node (lf 2214830093) (lf 1008922871206674456) (lf 2214830093) (lf 2214830093)) (node (lf 140200551833759) (lf 116553870311476) (lf 140200551833759) (lf 140200551833759)) (node (lf 15235326117) (lf 7231844334202947633172) (lf 15235326117) (lf 15235326117)) (node (lf 3342687) (lf 7969930299621600002122) (lf 3342687) (lf 3342687))) (node (node (lf 11476967587) (lf 8264961085922410414108) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173398212746) (lf 9371999931821271629878) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192090855) (lf 8191246163922941165590) (lf 132507192090855) (lf 132507192090855)) (lf 119855827861528)))) (node (node (node (node (lf 548899) (lf 981870486713761803) (lf 548899) (lf 548899)) (node (lf 30239724199971) (lf 1116978477548535836) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989319) (lf 9150566950839874437184) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 8191120065332397817882) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 139275) (lf 116553870311435) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 116553870311464) (lf 16040452263) (lf 16040452263)) (node (lf 14564253847) (lf 9150593986731289870426) (lf 14564253847) (lf 14564253847)) (node (lf 3227907) (lf 8191327236412815376420) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 139646432772120) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 1144008871808434220) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862875) (lf 7969732107153134878732) (lf 140202833862875) (lf 140202833862875)) (node (lf 3359031) (lf 909834889216999492) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 1144042956669141016) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 1144034160575987764) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526567) (lf 891813891221798932) (lf 131407143526567) (lf 131407143526567)) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 119855827861544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 8855446047466539712540) (lf 3288670247) (lf 3288670247)) (node (lf 6510223437) (lf 981901273039798348) (lf 6510223437) (lf 6510223437)) (node (lf 811091) (lf 7969741125347505913888) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 1035947767908483083) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 1117012562409111592) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288981) (lf 9372063005305799114848) (lf 6510288981) (lf 6510288981)) (node (lf 3260685) (lf 7969849215037097885734) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 126450682724376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532533) (lf 9371954890327439704108) (lf 532533) (lf 532533)) (node (lf 1585320401457315920) (lf 7674728317161321299980) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424585) (lf 7305793463174249873470) (lf 3424585) (lf 3424585))) (node (node (lf 53328528793625) (lf 1144000075715117084) (lf 53328528793625) (lf 53328528793625)) (node (lf 46734412128261) (lf 8043645207327418089526) (lf 46734412128261) (lf 46734412128261)) (node (lf 1630363545429098570) (lf 8191291198819703324692) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473785))) (node (node (node (lf 1237127) (lf 1053936877918584843) (lf 1237127) (lf 1237127)) (node (lf 3020251149) (lf 954857684640038952) (lf 3020251149) (lf 3020251149)) (node (lf 5704933443) (lf 1117015860944044108) (lf 5704933443) (lf 5704933443)) (node (lf 8523800631) (lf 7969876233336327274528) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288604689) (lf 1117019160485757030) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 954857684640104492) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 7010429357724455305228) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7305703380186586021930) (lf 3195163) (lf 3195163))) (node (node (lf 14698127515) (lf 1008911876090232856) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 1080963973643681844) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 7969669061156398088212) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 7969930296323065118788) (lf 3473749) (lf 3473749))) (node (node (lf 1008894837821505680) (lf 954848888547082268) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 729157) (lf 8634058111277509328950) (lf 729157) (lf 729157)) (node (lf 69826572574827) (lf 882806692101259286) (lf 69826572574827) (lf 69826572574827)) (lf 85763786211339))) (node (node (node (lf 1400971) (lf 981884780365135883) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 136347495333928) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 8634085149367948017748) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16711884985) (lf 7305703376888051138596) (lf 16711884985) (lf 16711884985))) (node (node (lf 10134659219) (lf 1035913683047514136) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 864785691555921964) (lf 105015777091751) (lf 105015777091751)) (node (lf 999919527894007962) (lf 828747003226963980) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309863) (lf 7969876242132420296752) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 1117009263874179096) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592289) (lf 128649974612020) (lf 4362592289) (lf 4362592289)) (node (lf 61029808365639) (lf 7969714097152671875092) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473761) (lf 8781623067663315697738) (lf 3473761) (lf 3473761))) (node (node (lf 12013854883) (lf 9150404801462079504412) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 981890277923455040) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735783) (lf 8191291199919214952470) (lf 140203907735783) (lf 140203907735783)) (lf 126452897726488)))) (node (node (node (node (lf 1204357) (lf 1035913683047514123) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253730) (lf 8486457122796149047324) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14027448519) (lf 8855446067257749012544) (lf 14027448519) (lf 14027448519)) (node (lf 202317723713584) (lf 7305793443383040573466) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 385035) (lf 128649974611979) (lf 385035) (lf 385035)) (node (lf 62125695688745) (lf 131948912148520) (lf 62125695688745) (lf 62125695688745)) (node (lf 14161600663) (lf 8855491117547673960538) (lf 14161600663) (lf 14161600663)) (node (lf 3482023) (lf 7305703377987562766374) (lf 3482023) (lf 3482023))) (node (node (lf 954848892909928580) (lf 94563100622872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 8855392013067104190508) (lf 16644513974) (lf 16644513974)) (node (lf 140202833862863) (lf 7231916387398939181068) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244351) (lf 909835988728627270) (lf 3244351) (lf 3244351))) (node (node (lf 10805829787) (lf 774704900767809564) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1117015860944044084) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1071957876316946452) (lf 131407143297191) (lf 131407143297191)) (lf 3441009))) (node (node (node (lf 303109) (lf 128649974317067) (lf 303109) (lf 303109)) (node (lf 90068884478223274941366282) (lf 8855473069064303984668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 1080980466318344268) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 7305703374689027883040) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 1117012563684425818) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 1117015860944044072) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973385241) (lf 9372063008604333998182) (lf 5973385241) (lf 5973385241)) (node (lf 3244303) (lf 7969876236634862157862) (lf 3244303) (lf 3244303))) (node (node (lf 2214797335) (lf 139646432870424) (lf 2214797335) (lf 2214797335)) (node (lf 434205) (lf 8855491092258906521644) (lf 434205) (lf 434205)) (node (lf 15101321433) (lf 7969903243938975268876) (lf 15101321433) (lf 15101321433)) (node (lf 3195211) (lf 7674737351848366751806) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293661) (lf 774704902915325980) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 1008906378532192310) (lf 1630279) (lf 1630279)) (node (lf 13355938164155175485482) (lf 7305631311597431685142) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3219847))) (node (node (node (lf 335877) (lf 100059182432267) (lf 335877) (lf 335877)) (node (lf 97318390292645) (lf 1080958476085461032) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1144040757645852748) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 7969885240535582031904) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 1117021359777448042) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1053936877918650412) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 7674512144379207122956) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326235) (lf 972878685991010346) (lf 3326235) (lf 3326235))) (node (node (lf 1286173) (lf 1116998268757737496) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 954868679756480564) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859747) (lf 828747003763834900) (lf 1859747) (lf 1859747)) (node (lf 3391835) (lf 8781623064364780814404) (lf 3391835) (lf 3391835))) (node (node (lf 1008911880453062800) (lf 1053928081825628188) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829174317131) (lf 8634085132875273601078) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826572574799) (lf 999900282413105174) (lf 69826572574799) (lf 69826572574799)) (lf 94560952975371))) (node (node (node (lf 42334217805837) (lf 1080963973643681803) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 981884780365135912) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 8634112170965712289876) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640414) (lf 882806693040783396) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013723795) (lf 1144000075715018776) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 8486367059599694495788) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843413) (lf 7674539165976971395084) (lf 1843413) (lf 1843413)) (node (lf 3244331) (lf 7969885249331675054128) (lf 3244331) (lf 3244331))) (node (node (lf 88521223348365) (lf 1080983764853276696) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 981901273039798324) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238163494748198) (lf 7674584206371291693076) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408231)) (node (node (lf 8338730055520019054755) (lf 8043645193033766928412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12248998395249496195084) (lf 1144019866924712000) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485287) (lf 6272613645666841002010) (lf 140203773485287) (lf 140203773485287)) (lf 136347495104523))))) (node (node (node (node (node (lf 286725) (lf 85765396856843) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 9371810766343270563868) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436465227) (lf 8855392024062220468288) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 7674566195271317061658) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 95118293082253) (lf 1008911878707740736) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 105558217064488) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 9371999948313946046548) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204243271902) (lf 7305766427282834440228) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1220629) (lf 116553870016536) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 954857684640301100) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 828750301761896460) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 8781587024572645507120) (lf 3211569) (lf 3211569))) (node (node (lf 1302559) (lf 1080987063388209176) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 1117009263874179124) (lf 106115624272032) (lf 106115624272032)) (node (lf 16577847527) (lf 7674593213570546450452) (lf 16577847527) (lf 16577847527)) (lf 3391851))) (node (node (node (lf 1597575) (lf 1116978478823964700) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 8486484144393913319452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 9371981922920320254016) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 828752502127362080) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187979) (lf 1008922873824018516) (lf 1187979) (lf 1187979)) (node (lf 62126769446953) (lf 1053958868151468072) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568621060294) (lf 8855473106447699329120) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529))) (node (node (lf 1252017190694215698) (lf 1144008871808172056) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819194011) (lf 8855419034664868462636) (lf 12819194011) (lf 12819194011)) (node (lf 17114587343) (lf 891813890684928012) (lf 17114587343) (lf 17114587343)) (node (lf 3440961) (lf 936859785516154954) (lf 3440961) (lf 3440961))) (node (node (lf 12819095707) (lf 954848888546983964) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1144040757645852724) (lf 14161633475) (lf 14161633475)) (node (lf 16712081639) (lf 8191237155624174780436) (lf 16712081639) (lf 16712081639)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 94561490010123) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 9371999917527620468764) (lf 15772016811) (lf 15772016811)) (node (lf 123159329751184) (lf 1053962166686400588) (lf 123159329751184) (lf 123159329751184)) (node (lf 1728691) (lf 972878685319921696) (lf 1728691) (lf 1728691))) (node (node (lf 139277) (lf 1080987063388209163) (lf 139277) (lf 139277)) (node (lf 1080969475564880016) (lf 1117021358502264872) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8120901657) (lf 5682263784414951669772) (lf 8120901657) (lf 8120901657)) (node (lf 3162391) (lf 8191246172719034187814) (lf 3162391) (lf 3162391))) (node (node (lf 5972959257) (lf 1008906378532012056) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672815) (lf 864791188308672564) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 8781623033578455236620) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440973) (lf 7453376426261984362564) (lf 3440973) (lf 3440973))) (node (node (lf 87046201075363972919787536) (lf 8633850931400998748188) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503843527) (lf 8265096208204882935862) (lf 15503843527) (lf 15503843527)) (node (lf 130857656139978) (lf 7305649325995941199894) (lf 130857656139978) (lf 130857656139978)) (lf 3441023))) (node (node (node (lf 1138699) (lf 116557561364532) (lf 1138699) (lf 1138699)) (node (lf 96768634470564) (lf 5100699688) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569923) (lf 1144050653250650188) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 8781623044573571514400) (lf 16577781943) (lf 16577781943))) (node (node (lf 936845490254913676) (lf 85765396856856) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11437512784544503578662) (lf 819749695282135084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569931) (lf 6272568601973985820684) (lf 14698569931) (lf 14698569931)) (node (lf 3277089) (lf 972878686393663536) (lf 3277089) (lf 3277089))) (node (node (lf 1946378253) (lf 131948912148504) (lf 1946378253) (lf 1946378253)) (node (lf 17114325167) (lf 1080969471201902644) (lf 17114325167) (lf 17114325167)) (node (lf 15772442787) (lf 6051252713483388846100) (lf 15772442787) (lf 15772442787)) (node (lf 3244383) (lf 8781587036667273412678) (lf 3244383) (lf 3244383))) (node (node (lf 3422871587) (lf 819740899189112860) (lf 3422871587) (lf 3422871587)) (node (lf 129207314768067) (lf 9371981917422762115126) (lf 129207314768067) (lf 129207314768067)) (node (lf 110620845065368920025317422) (lf 7969876227838769135638) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 5100470283)))) (node (node (node (node (lf 548875) (lf 85767007469579) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1035913683047907356) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 8486484164185122619456) (lf 5302214727) (lf 5302214727)) (node (lf 8855513644349823500462) (lf 7453232287984164061210) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 774698310208405636) (lf 1080969471201902603) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226795) (lf 1080969471201902632) (lf 12819226795) (lf 12819226795)) (node (lf 14967054535) (lf 8486511200076538052698) (lf 14967054535) (lf 14967054535)) (node (lf 1148553160883421374) (lf 7969885242734605287460) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 46732801187861) (lf 128649974317080) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1053936877918847020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913288357932669026334) (lf 7674566187574735667212) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3391797) (lf 999903583229689918) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 1144040757645852696) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1053962166686400564) (lf 4765294659) (lf 4765294659)) (node (lf 16577781927) (lf 7969786154746709934100) (lf 16577781927) (lf 16577781927)) (lf 3162479))) (node (node (node (lf 1335443) (lf 100064618266664) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 9371927859933582409756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 9150666030031676768320) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 828753601639006240) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 1144030862041055243) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 1008926169741606952) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568620961942) (lf 9371999954911015813216) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3178765) (lf 999900283486847014) (lf 3178765) (lf 3178765))) (node (node (lf 100615985488019) (lf 116553870114840) (lf 100615985488019) (lf 100615985488019)) (node (lf 12752076954) (lf 8634085127377715462188) (lf 12752076954) (lf 12752076954)) (node (lf 53332690018385) (lf 7453340366678639755276) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260743) (lf 1071971072872398928) (lf 3260743) (lf 3260743))) (node (node (lf 14966841503) (lf 1053928081825529884) (lf 14966841503) (lf 14966841503)) (node (lf 5167947843) (lf 1144046255204073524) (lf 5167947843) (lf 5167947843)) (node (lf 61030076801099) (lf 8191246162823429537812) (lf 61030076801099) (lf 61030076801099)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 954857684640038923) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 94561490010152) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429430928) (lf 1035951066443415628) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147495) (lf 7969849211738563002400) (lf 8121147495) (lf 8121147495))) (node (node (lf 270353) (lf 1053968763756265483) (lf 270353) (lf 270353)) (node (lf 1499315) (lf 819749693805723692) (lf 1499315) (lf 1499315)) (node (lf 136904298930389) (lf 6272559594774731063308) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 8781587019075087368230) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033136959498) (lf 105558217064472) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 96114251527134608588390430) (lf 1008906378532012084) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709622460577) (lf 828744804740546580) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375445) (lf 8781541999571487998020) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454621) (lf 819740897712701468) (lf 123708011454621) (lf 123708011454621)) (node (lf 663623) (lf 9150539923744552026166) (lf 663623) (lf 663623)) (node (lf 1071985919098699946) (lf 6494019608349008805910) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060319243))) (node (node (node (lf 614411) (lf 136347495333899) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 126450682724392) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 9150566961834990714964) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 25233924214) (lf 7969741127546529169444) (lf 25233924214) (lf 25233924214))) (node (node (lf 3422724115) (lf 954848888546885656) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091763) (lf 8633895976193365557292) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 6051225687487578062860) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 7305793455477668479024) (lf 3211559) (lf 3211559))) (node (node (lf 1946329101) (lf 1035944469373550616) (lf 1946329101) (lf 1946329101)) (node (lf 9371810785588483047582) (lf 119852807847988) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1613989) (lf 7305631310497920057364) (lf 1613989) (lf 1613989)) (node (lf 3375457) (lf 8191291228506517274698) (lf 3375457) (lf 3375457))) (node (node (lf 12013838499) (lf 8486322014807327686684) (lf 12013838499) (lf 12013838499)) (node (lf 1053962173196812426) (lf 9150666024534118629430) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203907735787) (lf 7674755344256643710998) (lf 140203907735787) (lf 140203907735787)) (lf 119852807421963)))) (node (node (node (node (lf 9518817198302440800260) (lf 981870490002604060) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 56628003266595) (lf 1144000075715411996) (lf 56628003266595) (lf 56628003266595)) (node (lf 7449731143) (lf 9371927879724791709760) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 7453277323980437848090) (lf 1974385) (lf 1974385))) (node (node (lf 253969) (lf 119852807847947) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 119852807847976) (lf 16040583343) (lf 16040583343)) (node (lf 16577667223) (lf 9371954915616207143002) (lf 16577667223) (lf 16577667223)) (node (lf 3318163) (lf 8781623046772594769956) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 94561490010136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886417590) (lf 8043735273822407524396) (lf 12886417590) (lf 12886417590)) (node (lf 15101321423) (lf 828753600296828940) (lf 15101321423) (lf 15101321423)) (node (lf 3424567) (lf 936856486981271620) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 1117024657037197336) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 1035951066443415604) (lf 6644359235) (lf 6644359235)) (node (lf 127008828350631) (lf 936849887495585812) (lf 127008828350631) (lf 127008828350631)) (lf 3342703))) (node (node (node (lf 1089541) (lf 123154362794024) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 9150593952646429409308) (lf 3288670245) (lf 3288670245)) (node (lf 7583965261) (lf 1008922871206674508) (lf 7583965261) (lf 7583965261)) (node (lf 811059) (lf 7305676353091263610912) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 1053962166686400523) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 1144034160575987752) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769429) (lf 9150639029324633423974) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 7305793449980110340134) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 128649974415384) (lf 18143619768341) (lf 18143619768341)) (node (lf 532525) (lf 8634112148975479734316) (lf 532525) (lf 532525)) (node (lf 1585320401457315872) (lf 7674737324360576057356) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457353) (lf 7674728344649111994430) (lf 3457353) (lf 3457353))) (node (node (lf 35736342732825) (lf 774704901304713244) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295802051) (lf 8633941017687197483062) (lf 14295802051) (lf 14295802051)) (node (lf 1630363545429098538) (lf 8191327227616722354196) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506553))) (node (node (node (lf 1368199) (lf 1080958476085461003) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 981879282806915112) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 1144037459110920268) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 8191237162221244547104) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 1117019160754192486) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 981879282806980652) (lf 1466515) (lf 1466515)) (node (lf 1558297154224275530) (lf 7231790286609372577804) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 7969786166841337839658) (lf 3244315) (lf 3244315))) (node (node (lf 14698143899) (lf 1035933474257109016) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 1116992771199516724) (lf 12953575583) (lf 12953575583)) (node (lf 1892579) (lf 8191029990041315360788) (lf 1892579) (lf 1892579)) (node (lf 3490133) (lf 8191291225207982391364) (lf 3490133) (lf 3490133))) (node (node (lf 1008911880453079196) (lf 981870486713958428) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 729169) (lf 8855419040162426601526) (lf 729169) (lf 729169)) (node (lf 62129856929871) (lf 891813891356016662) (lf 62129856929871) (lf 62129856929871)) (lf 85771235328024))) (node (node (node (lf 1663115) (lf 1008906381149601846) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 139646432870440) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 8855446078252865290324) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708208312) (lf 7674638258362913259556) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12013707411) (lf 1053928081825431576) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 7822284272944942678060) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843419) (lf 7231817308207136849932) (lf 1843419) (lf 1843419)) (node (lf 3326247) (lf 8191237171017337569328) (lf 3326247) (lf 3326247))) (node (node (lf 10805813403) (lf 1144030862041055256) (lf 10805813403) (lf 10805813403)) (node (lf 35738356162593) (lf 131948912148532) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 6125057704176870785044) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 8191327260602071187536) (lf 3490145) (lf 3490145))) (node (node (lf 15235080355) (lf 9371765730346996776988) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1008911876090331200) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 8781587010278994346006) (lf 132507192058031) (lf 132507192058031)) (lf 128649974185995)))) (node (node (node (node (lf 1335429) (lf 1053928081825431563) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109426215) (lf 8634031075386093895708) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14966989007) (lf 9150593972437638709312) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792661942320) (lf 7674737332057157451802) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385055) (lf 131948912148491) (lf 385055) (lf 385055)) (node (lf 62126769446959) (lf 136347495530536) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577716423) (lf 9150639022727563657306) (lf 16577716423) (lf 16577716423)) (node (lf 3514795) (lf 7674638259462424887334) (lf 3514795) (lf 3514795))) (node (node (lf 116558702747780) (lf 954857684640038936) (lf 116558702747780) (lf 116558702747780)) (node (lf 136352328261814) (lf 9150539918246993887276) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862815) (lf 7453277316283856453644) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277119) (lf 936857586492899398) (lf 3277119) (lf 3277119))) (node (node (lf 10805829783) (lf 85765396955164) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1144037459110920244) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 7305793440084505690132) (lf 135805189808295) (lf 135805189808295)) (lf 3457393))) (node (node (node (lf 565253) (lf 128652189450280) (lf 565253) (lf 565253)) (node (lf 10994736874783047434250) (lf 9150620974244193681436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 101553901350691461298487312) (lf 1117009263874179148) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 882806692772347936) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 1144034160575987723) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 1144037459110920232) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865689) (lf 9150666053121420951658) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260687) (lf 8191237165519779430438) (lf 3260687) (lf 3260687))) (node (node (lf 5972893719) (lf 864791188308672536) (lf 5972893719) (lf 5972893719)) (node (lf 368669) (lf 9150638997438796218412) (lf 368669) (lf 368669)) (node (lf 15101321425) (lf 8191264172823892541452) (lf 15101321425) (lf 15101321425)) (node (lf 3244363) (lf 7969885257028256448574) (lf 3244363) (lf 3244363))) (node (node (lf 53328528744465) (lf 7822194192156302082076) (lf 53328528744465) (lf 53328528744465)) (node (lf 6912794691) (lf 1053942375476985910) (lf 6912794691) (lf 6912794691)) (node (lf 131407411962059) (lf 7674566193072293806102) (lf 131407411962059) (lf 131407411962059)) (lf 3416479))) (node (node (node (lf 204817) (lf 105562176487476) (lf 204817) (lf 204817)) (node (lf 97318390292621) (lf 1116987273641295912) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 1117021358502264908) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 7674755349754201849888) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940557) (lf 1144042956669141003) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 1080958476085526572) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287405265141786) (lf 7969660049559096819724) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 7674737340853250474026) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 1144019866924613656) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117023) (lf 981890277923356724) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772475619) (lf 7231817312605183361044) (lf 15772475619) (lf 15772475619)) (node (lf 3440987) (lf 8781650085962545086532) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 1080949679992504348) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 8855446061760190873654) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574767) (lf 7305766419586253045782) (lf 69826572574767) (lf 69826572574767)) (lf 9328558104))) (node (node (node (lf 80999653353768227677749252) (lf 1116992772475125814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1008906378532012072) (lf 4228243495) (lf 4228243495)) (node (lf 14564368581) (lf 8855473099850629562452) (lf 14564368581) (lf 14564368581)) (node (lf 1720444884563640382) (lf 891813892295540772) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161207443) (lf 94560953106456) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 8633941012189639344172) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843357) (lf 7969687071156861091852) (lf 1843357) (lf 1843357)) (node (lf 3309867) (lf 8191246178216592326704) (lf 3309867) (lf 3309867))) (node (node (lf 10805813397) (lf 1117012562409111576) (lf 10805813397) (lf 10805813397)) (node (lf 106115691389089) (lf 1008922871206674484) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012120989734) (lf 6494001592850987663380) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3424615)) (node (node (lf 1351717) (lf 8265006121918684200988) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 8043735284817523802176) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994831) (lf 828750302701420570) (lf 131407411994831) (lf 131407411994831)) (lf 139647037456408))))) (node (node (node (node (node (lf 548869) (lf 85771235524636) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 954848888547278876) (lf 11611185315) (lf 11611185315)) (node (lf 5436465223) (lf 9150539929242110165056) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 7969714100451206758426) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 1008911876090232843) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 954868679756480552) (lf 12819243183) (lf 12819243183)) (node (lf 14967054547) (lf 9150666041026793046100) (lf 14967054547) (lf 14967054547)) (node (lf 140204243271870) (lf 7969849213937586257956) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 29139004497941) (lf 119852807553048) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 981879282807177260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701903) (lf 7231844329804901122060) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244337) (lf 891817192172601406) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 1117015860944044056) (lf 2214846491) (lf 2214846491)) (node (lf 106115624206496) (lf 1144030862041055284) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911047) (lf 7969741118750436147220) (lf 16040911047) (lf 16040911047)) (lf 3441003))) (node (node (node (lf 1204363) (lf 1144000075715018763) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 8634058096983858167836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 8855491103254022799424) (lf 14966972615) (lf 14966972615)) (node (lf 132507191877809) (lf 7305649331493499338784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187975) (lf 1035944469373550603) (lf 1187975) (lf 1187975)) (node (lf 62125695639569) (lf 1080980466318344232) (lf 62125695639569) (lf 62125695639569)) (node (lf 999917878626533526) (lf 9150621011627589025888) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913))) (node (node (lf 1252030384833749010) (lf 100059182432280) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12013887643) (lf 9150566939844758159404) (lf 12013887643) (lf 12013887643)) (node (lf 17114587295) (lf 909828289194442764) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 972888582535184458) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 981870486713860124) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1117021358502264884) (lf 15235375299) (lf 15235375299)) (node (lf 2040049) (lf 7453376399873705295892) (lf 2040049) (lf 2040049)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 819749693805658123) (lf 11074117765) (lf 11074117765)) (node (lf 15771984035) (lf 9150666010240467468316) (lf 15771984035) (lf 15771984035)) (node (lf 131955422773392) (lf 1080983764853276748) (lf 131955422773392) (lf 131955422773392)) (node (lf 135255098540210) (lf 999900283084193824) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 1144042956669141032) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272277) (lf 5903624713299868942348) (lf 15101272277) (lf 15101272277)) (node (lf 3211543) (lf 7674755353052736733222) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1080963973643681816) (lf 1269787) (lf 1269787)) (node (lf 69823216672799) (lf 100060658843700) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272273) (lf 5903633724897170210836) (lf 15101272273) (lf 15101272273)) (node (lf 3457357) (lf 7674737355146901635140) (lf 3457357) (lf 3457357))) (node (node (lf 106113677910173) (lf 8855211860285916020764) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177349128326) (lf 8486457137089800208438) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857656139946) (lf 828753600967917590) (lf 130857656139946) (lf 130857656139946)) (lf 3473791))) (node (node (node (lf 106507) (lf 119852807651339) (lf 106507) (lf 106507)) (node (lf 96768634470540) (lf 116553870114856) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 828753601907441700) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 819740897712504856) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 7822239236948668891180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569883) (lf 6493929530858903093260) (lf 14698569883) (lf 14698569883)) (node (lf 3195173) (lf 999900284157935664) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 136347495530520) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325151) (lf 1116998268757737524) (lf 17114325151) (lf 17114325151)) (node (lf 1859781) (lf 6125039689778361270292) (lf 1859781) (lf 1859781)) (node (lf 3277151) (lf 8191327255104513048646) (lf 3277151) (lf 3277151))) (node (node (lf 6644097059) (lf 7822239228152575868956) (lf 6644097059) (lf 6644097059)) (node (lf 981897982089117834) (lf 8855491097756464660534) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110621361578709332567638062) (lf 7674737329858134196246) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 116557292929048)))) (node (node (node (node (lf 286739) (lf 954848888546885643) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 1053928081825824796) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989323) (lf 8634058116775067467840) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762365821102) (lf 7453250302382673575962) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 774704907479523466) (lf 1116998268757737483) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452267) (lf 1116998268757737512) (lf 16040452267) (lf 16040452267)) (node (lf 14967054487) (lf 8634085152666482901082) (lf 14967054487) (lf 14967054487)) (node (lf 3162371) (lf 7674755351953225105444) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 131948911853592) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651826838) (lf 1080958476085723180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357932668928030) (lf 7969714092754625363980) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3473717) (lf 1071961177267748926) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 1080992560946429976) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1080983764853276724) (lf 5033730115) (lf 5033730115)) (node (lf 15503777959) (lf 855785094202769428) (lf 15503777959) (lf 15503777959)) (lf 3260783))) (node (node (node (lf 1597587) (lf 100059182333963) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 8486511165991677591580) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465229) (lf 9372026958916594040896) (lf 5436465229) (lf 5436465229)) (node (lf 974931) (lf 7231871362397781671968) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 1144030862913814612) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 1035947767908483112) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1108007568218308758) (lf 9150666047623862812768) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149))) (node (node (lf 12282159251) (lf 119852807651352) (lf 12282159251) (lf 12282159251)) (node (lf 11946770586) (lf 8855446056262632734764) (lf 11946770586) (lf 11946770586)) (node (lf 53332690018337) (lf 7969849200743446724620) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 999917876880851032) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 1080949679992406044) (lf 1318945) (lf 1318945)) (node (lf 5704818755) (lf 1144050653250650164) (lf 5704818755) (lf 5704818755)) (node (lf 61030076604459) (lf 7674755343157132083220) (lf 61030076604459) (lf 61030076604459)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 981879282806915083) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 864785690750451752) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1053965465221333068) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7305793446681575456800) (lf 8121147447) (lf 8121147447))) (node (node (lf 401425) (lf 1080990363466727526) (lf 401425) (lf 401425)) (node (lf 12282388643) (lf 864785690750517292) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007636) (lf 6493920523659648335884) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326231) (lf 8191327237512327004198) (lf 3326231) (lf 3326231))) (node (node (lf 10671595675) (lf 954868679756480536) (lf 10671595675) (lf 10671595675)) (node (lf 11732696719070564040734) (lf 1035927976698888244) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1013431976446263456) (lf 7305586274501646270484) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391829) (lf 7674755369545411149892) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454609) (lf 864776894657495068) (lf 123708011454609) (lf 123708011454609)) (node (lf 729159) (lf 9371900852629469298742) (lf 729159) (lf 729159)) (node (lf 1957999) (lf 7305703369191469744150) (lf 1957999) (lf 1957999)) (lf 123154362793995))) (node (node (node (lf 1155211) (lf 136348770959412) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 128649974415400) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 9371927890719907987540) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 206716307161176) (lf 7969759141945038684196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570207763) (lf 981870486713761816) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 8855256905078282829868) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 6125012663782550487052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7453367408067613327408) (lf 3227943) (lf 3227943))) (node (node (lf 10477894764999764770828) (lf 1053958868151468056) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 123151745384500) (lf 1581121) (lf 1581121)) (node (lf 15168209060) (lf 7453205263087864905748) (lf 15168209060) (lf 15168209060)) (node (lf 3408225) (lf 8781587038866296668234) (lf 3408225) (lf 3408225))) (node (node (lf 15235063971) (lf 8633895967397272535068) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 9372026953419035902006) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090831) (lf 8191264178321450680342) (lf 132507192090831) (lf 132507192090831)) (lf 123154362794008)))) (node (node (node (node (lf 1106053) (lf 1008892087498440732) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 8043735265026314502172) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 8486511185782886891584) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 936849887898239002) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 119856096297036) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 123151745384488) (lf 1450033) (lf 1450033)) (node (lf 14967005383) (lf 8855473103149164445786) (lf 14967005383) (lf 14967005383)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935))) (node (node (lf 116558702747794) (lf 819749693805658136) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 8265096202707324796972) (lf 136352328261814) (lf 136352328261814)) (node (lf 17114603743) (lf 7453250294686092181516) (lf 17114603743) (lf 17114603743)) (node (lf 3473719) (lf 972885284000301124) (lf 3473719) (lf 3473719))) (node (node (lf 6375596055) (lf 1144046255204073496) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1053965465221333044) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 972878684514615316) (lf 135805726941383) (lf 135805726941383)) (lf 3375473))) (node (node (node (lf 106501) (lf 126453166161960) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 9371954881531346681884) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 1035944469373550668) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 828759099197227040) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 1080983764853276683) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1053965465221333032) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 9371999958209550696550) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162383) (lf 7453367402570055188518) (lf 3162383) (lf 3162383))) (node (node (lf 1677910037) (lf 131948911951896) (lf 1677910037) (lf 1677910037)) (node (lf 532509) (lf 8855473077860397006892) (lf 532509) (lf 532509)) (node (lf 1585320401457250336) (lf 7969885229540465754124) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490121) (lf 7969876249829001691198) (lf 3490121) (lf 3490121))) (node (node (lf 53328528777241) (lf 6715389547731715719196) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295801989) (lf 9150449851752004452406) (lf 14295801989) (lf 14295801989)) (node (lf 1630363545428901930) (lf 7305604289999667413014) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539321))) (node (node (node (lf 1630343) (lf 1116987274916986924) (lf 1630343) (lf 1630343)) (node (lf 3288702989) (lf 1008900880973791272) (lf 3288702989) (lf 3288702989)) (node (lf 1745107) (lf 1080990361923141708) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 7453376406470775062560) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436219409) (lf 1144040757645852683) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 1008900880973856812) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 7305577262904345001996) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 882806693443436586) (lf 3277083) (lf 3277083))) (node (node (lf 14698111123) (lf 1053947873035026456) (lf 14698111123) (lf 14698111123)) (node (lf 17114341567) (lf 1144014369366392884) (lf 17114341567) (lf 17114341567)) (node (lf 1925347) (lf 6051225691885624573972) (lf 1925347) (lf 1925347)) (node (lf 3539285) (lf 8781587035567761784900) (lf 3539285) (lf 3539285))) (node (node (lf 8265006124671624773776) (lf 1008892084880834588) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1477229061658427460) (lf 9150566945342316298294) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 62129856929839) (lf 936849887629803542) (lf 62129856929839) (lf 62129856929839)) (lf 9060024344))) (node (node (node (lf 1155085) (lf 1053942375476805643) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 864791188308672552) (lf 3154468903) (lf 3154468903)) (node (lf 14564368595) (lf 9150593983432754987092) (lf 14564368595) (lf 14564368595)) (node (lf 2089087) (lf 7969786163542802956324) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 1080949679992307736) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 8043645201829859950636) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794261) (lf 7305604284502109274124) (lf 1794261) (lf 1794261)) (node (lf 3162411) (lf 7453376415266868084784) (lf 3162411) (lf 3162411))) (node (node (lf 10537361557) (lf 1008926169741606936) (lf 10537361557) (lf 10537361557)) (node (lf 4362477601) (lf 136347495530548) (lf 4362477601) (lf 4362477601)) (node (lf 13208400242012121219142) (lf 6493992585651732906004) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 8781623070961850581072) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 864776895462899740) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 1080969471202000960) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735759) (lf 6051252716781923729434) (lf 140203907735759) (lf 140203907735759)) (lf 131950455947288)))) (node (node (node (node (lf 1597573) (lf 1080949679992307723) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109418018) (lf 8855392004271011168284) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16040730831) (lf 9371954901322555981888) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792661942320) (lf 7969885237237047148570) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647199) (lf 136348770959436) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 139646433067048) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966907031) (lf 9150666044325327929434) (lf 14966907031) (lf 14966907031)) (node (lf 3547567) (lf 7969786164642314584102) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 1008900880973791256) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 9371900847131911159852) (lf 16644571321) (lf 16644571321)) (node (lf 14967070927) (lf 7969786150348663422988) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 972886383511928902) (lf 3309887) (lf 3309887))) (node (node (lf 12819112095) (lf 819740897712603164) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1053968763756265524) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7453367392674450538516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 131950455947304) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 9371981903129110954012) (lf 11745468587) (lf 11745468587)) (node (lf 132506252353743) (lf 1144030862041055308) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023603) (lf 891813892027105312) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 1035951068658057312) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 1117019159478976552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120967257) (lf 9372063010803357253738) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 8781532975879558823974) (lf 3293455) (lf 3293455))) (node (node (lf 2214797333) (lf 100060658843672) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 9371999926323713490988) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 8781559983183671934988) (lf 15101321377) (lf 15101321377)) (node (lf 3342667) (lf 7969930293024530235454) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293657) (lf 8043555121041219354652) (lf 53330676293657) (lf 53330676293657)) (node (lf 6912860231) (lf 1080963973643862070) (lf 6912860231) (lf 6912860231)) (node (lf 131407411962027) (lf 7969714098252183502870) (lf 131407411962027) (lf 131407411962027)) (lf 3359103))) (node (node (node (lf 335889) (lf 105557411659787) (lf 335889) (lf 335889)) (node (lf 95119232770189) (lf 1144008871808172072) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794259) (lf 1144042956669141068) (lf 1794259) (lf 1794259)) (node (lf 2089207) (lf 7969930276531855818784) (lf 2089207) (lf 2089207))) (node (node (lf 11879587985) (lf 1144046255204073483) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 1116987273641361452) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070931) (lf 8191020978444014092300) (lf 14967070931) (lf 14967070931)) (node (lf 3178785) (lf 882806693846089776) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 119852807847960) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 1008911876090232884) (lf 12819292335) (lf 12819292335)) (node (lf 15504007363) (lf 7305604288900155785236) (lf 15504007363) (lf 15504007363)) (node (lf 3473755) (lf 7674755370644922777670) (lf 3473755) (lf 3473755))) (node (node (lf 2617548835) (lf 1116978477548339228) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 9150593966940080570422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 7305793441184017317910) (lf 69826438324327) (lf 69826438324327)) (lf 100064618266648))) (node (node (node (lf 81000833945388945089052676) (lf 1144014369366392843) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 1035927976698888232) (lf 7449468967) (lf 7449468967)) (node (lf 14564368533) (lf 9371981933915436531796) (lf 14564368533) (lf 14564368533)) (node (lf 1720444884563509310) (lf 936849888569327652) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013756563) (lf 3489988632) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 8855301941074556616748) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745053) (lf 8781343810401557757964) (lf 1745053) (lf 1745053)) (node (lf 3326251) (lf 7674755358550294872112) (lf 3326251) (lf 3326251))) (node (node (lf 10805813389) (lf 1144034160575987736) (lf 10805813389) (lf 10805813389)) (node (lf 106115691323553) (lf 1035944469373550644) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911075) (lf 828753600833699860) (lf 16040911075) (lf 16040911075)) (lf 3457383)) (node (node (lf 29139809902627) (lf 8486367050803601473564) (lf 29139809902627) (lf 29139809902627)) (node (lf 1495237412451287052) (lf 8265096213702441074752) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994799) (lf 7231844337501482516506) (lf 131407411994799) (lf 131407411994799)) (lf 139646432641035))))))
set_option maxRecDepth 524288 in
private def p35069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242046c06f01193e2e02a8f8a844b015411243e980ea0fa21f6c07507d908b602a822c84530154114422780aa089a115c055045509260398248878f015c1e3413380a604ca044c06f0111023e037808e9f0701c47c1415980e205627bec0551ef91bde37b823aa0f741ec03150df833a408e0299022a1bb01a4075815d0291436e2b18032a0ab033c82a50d981b2022e037808aa1af014c0ce8132a1ab09cc06983750551434e010802f078d434631190cf8a9a112a866c1a10a86074a865c5ed0d151c7e3b4871e8e7f1c8c39f46d18f721b42864c06701920954020807ca18f03a409a8122a18b01c40d3909ca187067406046bd851e184a051c6bd01454306071841b018142760719051883a0302364d05101011aee05186bb0f521b2484e8122a17f174456450bd80d6416285dc7a50ef5427e1c8909ea06b40d4051501384ee404a85cc0e3216d1ca6394873b8f761cea85bc073050603021f5c07507d542d615d80c0a06f028c81b8124a167131c1dc43ef80ea0fba858c055050a0302856c19100d242b2857c20306660aa2379c2df0de542b607890ab85be4162854c0ad0589429e01b8080a14b1a9c37d46c18d82028a851c481099d428609d8124a13f16bc1f1509d85b60892838c13b20e11ade35b80a2a02b405410d509b8ce60c623d2c7bd0f4a18e284cc6290589425e118803b00c542563538706a12704ec066823304e21bca848c375055d410e0c280a9017619e42f4834d0c2a40861b782c48de7410c3b486f30432003c0029020a0871aac3669042a06b40d410e471d8f221c72847c6290585409605190250389423612582bea11740e436a46fd8ed21bf2844c6251f39421e0799016a10b0e1c18f47318e461cc2841c17b1f75414682880a2a103011c12f907f83d6082a35cc6b9014541f61c0831ea0f741740e0507986f60c4280ec1e9203941860259060a0ef19a418d50758d4e1ac23cec0550f3941ce228846c847301ac11c5071819a06240e0812320721b8a837c673063d41b637e87690d69414e03780db04c2414a392c7af0e4941ae8358935170204244ed506ba0d6041c0858a1ca0d725bc08688f4a0d30a141124ffd88a212f47fe469d8d3a1d523cec2850f39419e325866c8eb71ef43ad4fb9889a19ba3d7c7b10f5d1afe35f80a28e9f1ef43a746f78dee3ee41545065839a0e1a3dfc7c10f7e3fda831c41f018141860f4820aa02f014c0d490168bc71af437880a30bc6087a82fc7b90ded1bbe3d486eea0bb1b8c353c7a90d4d41561199054a0b704ec0e05059814640dc095505781c215340ec50558072018a357c7bb0d5d403e80782aaa0a7011c04446f98f761be281ad0350ddd414635b87b90d59413e0648255055541362e98a3e8d2f1cc405186970d81412e35d80a28e571ea439550498de61da4397504783c6086a822c3910781263e4c589970bbe263a821c0630006048a820c07d055240fe35787bb0e0940f603a8419018140ee81b80a28e131c2405150398f521b2281bc6c9206b1ea435d47098d7a3ec409146958d2a1c22819c5df15b11b163dc86c4a06300ec066813b201b018c051900d0d454076148805505e6089236bc7910dad1bae80e86eaa05f063c091502d8f721baa369c7bb0da540ae36f81c2a053034c813c1c10146409680686dea04703cc09946cb8d961e4437850218246018c80fc6c5203b1ee435146c38f761b0a80dc6950de540663e187858f7a1e1280bc2f50265405637980a30d2a1afa809c1e304314046154900f81461c0c806c7b90d6d402e02a82910f3b07a4112469b8d361e72804c64b0d4219f2803c01f0062082a802c4a90956109c7ca4f878c963e1a801c5f30d0d1c6625f84391fa11a7e34f8718a003132433a4fff83e607d43234ffd88de3fee3aa866f0d3b1a743da46a18d421efa7fcc64d0cd53fde325867e8e1b1ef438646a18d421eac33741d781c2075a7fac65b062619d27f9c64b0cdd3fc60f780329fdf1d442374fed8ca619fa389c7c10e253fae2998fe98e9e1ef43b74fe788a211ba3d3c7a70c711d463d887509fcb195c3434fe38e9a1d663e087589fc31d643e087aa9fbf037c15f46998d321c541734fdd86560cb416982489fb70e1c7ecc2bd056a03027ebc1f9051e09227eac28b04913f4e33d86190f7e1f043cb4fd18cd63f3e299844d8f5e1ec43b84443888602b42264fcd8ca60d041724fcb803600bc1dc41ed83da07ac1974fc986560cbc7e3c07303d60a341244fc586ae0caa7e1c49f092e040a7e0c4fb03aa074c0cf83829f7f03d408944ad873e12b27dec07508420e7c1f74fbb81e6044a7dcc7b90e053ede05680bd03a53ed602b8663078d3ece3968fb18f221b2a7d7c3c71f5b16042c586469f5702cc05c803283df07b40f786469f5319cc2674fa7885603027d2c63b0c8212a23b1c19d03a5076e3dc876283ab076c05481d49f47195c33a4fa18a8a3e7e20e844a9f3b037c1c082c49f370a2430844ad80ea10841f344a7895a18f42534f99834214fc0e94f9380ea0e647c94f9788363e5602b8397078d3e4e20c83e69f23193c261866e9f1f0f742db4f8d87ba136a7c5c59b1ef93e26325859f0b9e3e1e336867d0f563e163e087be9f0704040ac4f81897e19c27bfc64f0cdd116e22d845d00653df60f8828b04593dee21a843918a5) (ReplayFast.packedGroup 6 0xb8e171863105d546f61be90c6a377093411c51b9806e0fcc03f51b789a60f7a8dac3d507a237928d9c04b023141b60f1807d20da08e28d8c4110b5e09ec06583f300fe1ab482f872707c2004c11e5075a0ea01f28d7c0d1080a40da8d6c5af0bcd46ae039828d018146a607480f1198942968528238a34f093c8d2c1e30471468e0278032a343157c8cfc6650c8d467605680ab0d06183a81fc26f03c2093411d408187e60954040903f055521a621088689aab354c6aa848d1a9d40ee0c4903b0251466e2da9199867e08dc19451738ec21f243af87830ba616cc163c62d0cf50b0616380ab058145c60be8384a2db0d44166832891af10e47e948c18eea1f2208bc11d0036045a459c5d30cf9229e146836c913303742244869873e0f1a40dc86911ae01a4036806722da230440d88a709ee22648cc88b2a2b301241cc83b8903745cc460917109ea13f43ae88991166206c3a883b108a24564239517380da019c259919b22e6206c44c843307620fec3a2875122b211d28cdc06d00ce1d7c3a3889908660ec41fd5199886646143af874707f914d62828534a32f199c25751958cce0c2a8c9d1890b6d464622b8484a31f090c19745b78ba616da8c6c5570b89462e0e68384a3131de43a051878ede14ca8c2c50509b13fbe034806d22a211447f7875ca30718bc3375181837e14e28bfc55b0ab200ca434c869118245b627e916ca2fb01b403585b6a16b0acc85a517b8bf203028bcc7af1efd45de32f8688a2eb10d41fe517180d201b427a84fb22e145ce034806d09fe13e48b8c8b322a2229a466c2b9070d222612185c690d321a43c5874900da019c468889890d32224466865f00da01ac2db85cf10d21a1a8b1c243065121a6434833322c52226034806d00ce222440d84ff09f2229c459889922a21d7c3a388d188660ff2444c8d1066e2222468c65f06ae1a1c2f688d122e245b68b6881aa2e301a403684ff09f2229c459889922a245948b7c7470ebd45b619d8868a2d70ae43155169851e459e0f58248a2cb01b4033915ca2c70d5c444516186ae1a243438329051e10ac306515f8f5e1e1a8aec43707f9456e14b81af070d45660868868a2af1ebc337515586ae1a1a8a9c41d088203028a8c45109b51cbe397872b2036412c005821aa29f01b420886b6a29b01bc06c80c0a297006c10550bba17615e2370c1c10dc201f2828c04901153ece0d080e120a11ea63d48fb3025545260b3807ca28f09cc1ba8348a28b15742e2514384e60dd435f871f0691450606483f500861b2289fd13f1df60f4c776513f87920f3c779513d850e0dec84c513b89ea056489cc01b011544de2768f82a26b197c3435133834604ca898c375225f062c83d512d832a0b7c09150a184ee078c850512b858602fc22350db8aca436a2cbc5910b2e191a6b7c137027635ba6f7cded081237ba894c2f105f60e861d183a10c8d449e0bf808aa24b0e741dc512388360f1a890c5f70d09447e22884d4a22b036c88a511d85121a1a375c1df212e1bac10c509981c6426288dc54503b1446632f85170d11445e0258fbaa22b0984023808ca22706ac09951118c2a1792815c6c52055443e2f685c8a21b0a2431282c2a187014c861510b84f6412a884c0bf0889441e2a58444829306440a4510586da440e166832ea2030d5406050ff850e06b484e4fa7835a3e9a87ec6110c1e43ee2ae85caa1f317bc06050f78ae20f1a370c6af0dc143d621590f485fb0c0c17e86469f4f0a547d3505d8aae172a7afcf4f1f2a3d7a7b9d05d03853dc67b984171ee143d634190e8a1e740e409250f1806e031485050ef88361112876c2db062d43ae35b902aa1d30a5430850e783da082a872c15b0225438e011820aa1c3092c04650d988523e52863c2db062943061be8314a15b197c34250a78d060a541b650a180fa41b411d46f780d609340f086f6a13f03840e9439d873a0e6c323509380c6407c81750918cbe145c34250458eea14ca821c4ff02313ebe064804104aa3eba820c0e1088940c622883b108d905ee022817b21b10c3e3338308860f0c1c31f830e8d77015435d4fc1882e410a37bc26f0ded3ebe03390408d93019c36445e384fe178a3e0c0571f5d1ef60c490308f7709cc84847b980da427a3d8c27d21591ea620790448f4f13fc7e047a38312431a3cfc05721811e560c490a08f270624849479180ce429a3c6c04b0415052603481488103019c040423b80d608ea0a5c06902950536034814c80fb019c03e43e180da0f821efc06d07bd01fe033807e8f1310dc1fc423d80d608f21f1c06d07c51df63d887a68eef1ec43be47338f621cca38ac7b10e291d0e3de87428e031ef438040158f520052374c7a90dd11ade3dc86b68d1f1ee434747398f721e32393c7b90e711c4639387108eeb1ddc3ba47618eee1d823aac7770ea91d263bb87488e6f1ddc39b47838f3e1e223bfc79f0efd1d1e3cf87468e6b1e7c39a46398f8218e23bcc7c10f051dae3e087788e471c8c3ca47698e461daa3b3c7690f251b9e3c887668dcb1e4437246918f761a42349c7bb0dcd18e63d18638802b1a4c00a46918d220052347c68f002941ee066907aa05f03c481750dd830e4372834c05520d1400632c90009faf01cc7eb4fd580e63f527dfc04b1f7d3e860708fa087cf01d41f3409180de)) (q (ReplayFast.packedGroup 6 0x1546c287df0ada35ec11892a990823f3e7e78670a54f331c0c48cc2a54b11fc267529d9e3a4a361e48f14a14739c49464e01a14638040b18d08a147059c0ae8cf69aab1b1409148cf87a20f541e687df00ae014c94e8d55254a233c8518ddf0276393a952c0b5014e05f40e94e1b9e661ec470d4d55a53a0f541e687df016a029c02b80531aaa4a8c0e992a7026e4a946f452a7879a4a7402983d51aaa4a8c05a80a703a61f7c02b8dab254b13fc2674d55827e04ec6aa52a380ae014c6dd81371ad94a0e325867aa50308c43eb51f385be09f481d4db9897e13043fc46978d2e0f0241fc37d03b120b60c791f28fbf36e43ef882d0ce64a0c05b80a700ae01541e68ea50b4e20fc1629280a50719cc05a80a703b21fbc1e69282905b20b43f7929d1b714a8615c8388a53b10cc3f1482d8fbe01540298673105a0d44183529780ae4a4e1e683d11b3922960298d68905b1f7c2648db9105a229245fc3cd07a23c42452c7df0ce601540298021002e371c09b81191afd21e608584748fbf22946dc86750fbe22fa416c879107e20d23efcff500ae015402983cd252637a4761837d0fbe3cf403082df105922fe05a80a703b2233c2d388bea527015c02a83cd119e3b0c3efc8bf0b4a1f7a467c05700a60f346f4813b1cb522fe3f784390fed20fe2d38439107d085e84b86a3042e1ada452c659114921e62d185a7117e10e443c8211119d49fe02b80551cd339a411a8e9a9d3b015473582351d3936e693f8db925464a4c94e9296a5271f5c05b80a7254208cc9498f010b4e0b12950c05525414a8e05a927f014e07646dc92a300a604f40a292931b794a8e95192931cbd4a8e029813b252637c294fc233028635da94ec659253949fe32c8db900aa49fc94f92a19d924a4e05c80a725254a7e0108017253a046494b805500a604f40a18d48a4ff36e432c927f114b229494ec05700a6115c25548a5914a4a5e3f784b30fcd229625d84c1114922fe43a8211117d4a4e2d3844aa4ff49fc1898db900ae014c0108017251637c432c84ab08ae04646d881370b461f7e3eb92930fbd49fe33a8db9a52e49fa6b4cd69027604fc6a64d699ad204dc6dc529b843e1b2c09552998042005c08c52978992008400b928b0ce64a5c08c8d94a52f014c94ac1371bad376e6ed81371b3149fe94a927f09621fbc3fe86510a661db47c2867b0bb2169c3fb52958b461fca822c67f208a1f226a8c13b027e354293fc67324fd4a4e10887f2a52313fc1dc528f86ae0e1a943c2cd06214a0e02b80531baa04ec71f527f8172029c02a80530b4e112c943927f25054a3602a8e99046a399a945c0b92513029c2224e71846608c473852878172029c02a80530896375c754928306ae3c2416f87df00c220b2941c0551d5202dc05a80a703b20b149418ee3250b08cc3eb528380a6375c09d8e42a503015c1198ee0a45f02e4053922ea4ff0d6418351478316451a93ec271202949ee166832aa4f3077c93bc27f043549d608c84ff022549ce00f8025005600c422d8484a4e33eac1e3526f88520f1a936c58f23f549ae05e80ad03b149a61cc83e6a4cf1984343526584ea032482552639ffe0892930c4d30299497e0c780f1025549760cb86bea4b711841d38646a4b309dc10f5257832a04aa90fd21f0bc949561db804b0add494e32384250b7a0e9c1f452518f0616ca927c7830ebd493602a8227005203022f9c5f324971974342524988ae491e3338646a48b19841ac8688a2e714148b986330c5e16cc80c867aa2e714148b99240a487199c25252418a0a135291fc5d10aa616ca87dc04901213c8e03a807321f53c6678c83c91e4548f675183c91d4948ee74b8ea70b5e3aba91cc70d05b148de08282d8a0071974801523587e63c52919c655042242ea918c4350c3148be311844aa45b10cc1d88f14a457132c33a52299f0a19f2913c5030b9e1a2a6adcd691ab6057c668522580de01cc133522380de01cc15c82669a2301ec1ee8d10a44317a490fc7670d7d48766b2815f1991204627a81d28fd30f742d947dd896e3f9a3eac7d510221f7408687e89023042408388648fab1f54403810b1021410e0378027003201c48218182a4370064014820aa43300dc03152178afe191a90ac69b0c31484e22f852109e5484632792108d331a643e2520fa41e0b9a908c2e70cde483e34f87b6a41b1d54905c7b51efd482628284d68ceb196433a4cfb82ce057467d52078bda18aa687c1631a1d481614581f1044d480e80f8122a4030a148fd51ff809202320fbc1f703f2191a8fec06b04de1afa8fdc1e9044d1ca6206839107821ca41f151f981c61122347c1df0d1d47de06f8381057d47d620883910aea0f028f9c0f1206d47c6036840f0d6d47be13e81992095080e11881df040547b609e81288a5b14b428751eb81b6097404651e98b5609228f3c6510cf9479606f91e3833e03028f0c0df034203028efcf1707a23ca28eecd9507a236428edc2830b8a09228ecc6290836111a8ebc38106fa3baa3dfc7bf0f55475622884d6a37f014c8df51d3a3560304038832ea3a30fcc1f88cd4a387470c18e51cfa2be16d28e6c61b23971a6c3d951c98ea21e1a8e1c659033e470a8e3ccdd027a330a8e2c3e70b99470e0ec84cb23830c5433a51bf80ae129a318c4290d090bae07080d919b5) (ReplayFast.packedGroup 6 0x3a402a8e31020a4a8c82a82710d46417c362912d1c960ebc3478d091c020c948d38e348d1f0b840768057075e056c08292a300aa38c482a86ab0d2a09c411980cf014e005c044824b066e0aa21d7c05700a636ec07481052546015471890550d461a9436186af019e00e408884691b5a393c1d883af00fe4a946848e352102389c3e6868e81db0b8401c805700aa014c09f92cb1a621f3c3e8809d0312062c6ea8dc91bce373c1e883d520aa08cc6ef8de90d461a94339902d0d8636b42348111001e03b410c92110ff11f46170813f00ae015402987d11d82379c77c8da581d24bca3e8c2e1027e033401c805700aa0f4470e81c30dc61a9c031927f0fa241542b68eb48fa3015c2b68eec8f9f1f443e784fd25d91f3e6d28e1d07a21f4469882e1027e033474281890f9e0dec0e186e32072431c3d14e1d8a564b523e7c7d109fe0b846988da507a21f4476e8e8501d238741b78189027e033402b8025002e4b0431283b91e663d3413e82df081613f438492d50f9d3b7602b8055004a005c9488eb49d0b015c0298025002e4a446ef4e1d827e00e402b818920e241ec16f82311e6615b47424da59a624b2c170805700aa014c78e8ec11bce03a470e836f06f636948384e1d816e029c162805500ae3b043128f6504fe38723e8cd3105c204fc3e84ed38666070270ec05300ae379c02a8ec1027e033401c80170046387484b8e8b0416092c130825b1a6a41b476e4e1d81d24bc2698d2cb05c204fc06680a700ae0154029801702b6059c0ae8d311d82379c69a8e1d031202241258ed320a609747458edd212e077c13b90a49da7014c02b8de700aa3b0477c8ed320aa08cc37986a31e76417c19291a51db934c6170815b07a20f540b3805725be34c49758d36a5e74154978c6a30d8a1e52769c05704e209f413b8eeb064a3b4a976d2cb05c204fc02b8f1d25aa1fba965c0b9014e4bb4222527fa596015c93f8e73846239ca977c0e921e54bb6170813f09fa4bb43e850e3802e438a976c0b502b6008402b82e125da380427a8158a5db056c96fc0a7002e022a96ac531119d4a9603581e30d214a2633383109e73009400b81e69c37472c30c42e1a5aa0b842a380b925120b8617083d11e724b5402b8e1b1b513c4616f87929c37008400b847f0231131e33184ae88e3153494542e19e724b7c96a82e100ae3c446ce84c71c3611c42a48e4e88e3015c7a3840900a6377c09d84709c37015c7a3840901a2014c6ef8e1b1ca214c409d87ee9c37015c02a8eb500a6377c05a80a703b2074c1be81711c35131e94592df1e72015c0298ddf25aa1534727813b085a3c4425883d70ce61cd43fc87b30ce111c60cb84b10a56132c26387f90fce19c43d6874f08e2115422881250a161da43674f39879a0f2496f92d51e724b8c6d04f39879a0f2496f92d525da3c5433992a51e724b52976c0b9014e3ce422252eb802e009496e52e98d824b9e3b4850aa5cb0dec31292c08aef17642bb52e38a8e4a2a39bc73707ad4b866c983cd1b294b7e012801725aa4b7623e83b8a5b7191496cc63f095d4b5e1e783d31e211a7634e846ca5ab0b84969c503237d4b46067823304e24b0e35b90370d46000c03152bb870242627a5c0570c7318e41e783cd1e5118e678f83d51e390b86170863925763d2c1e683c9079e4b0a967c629088d4b0e9618f590a7a3d4a940c1e320293d2e17092bb00ae014c7a58d89259e0f4c1ea8f471bce15b409e92811d154b3e02b8f6307a24b0c7a452cd84ee411a7a5c63905c24aec29e8f4a8dd708c437552cb852e08cc93f4f4b80ae3d9c1e992c31e954b263df9066a58f095480752c58bf61a1a961c025002e120c1dc52c1816e029c16252bf82a649ea95ec35120c94aee1708f390c714ae672183cd1c7d394672783cd1ca14a667aa854d1ca93ce626392989deb3ce489e8ef49ee73dcc84b5297846239fa6d6c025002e0ee21cac3951d2136ae33392869b4b0b7c79d4d8980ae01547618d7987aa3b02420ce8d07aa3a2a170c2e10c7321046d242e185c2015c31c8da907aa36ac6d680531a9e150c6b6813b00ae4a5c02a8d830ada4a046bc463980ae0b846d6853d10820b8402b80551b0602e4053844b0c524adc6c442e190820b849458638a56f08cc41a463987920f3431c8da09b4b1fbc03088348c7318e42b68d7a8c7301546c28395846220d2170c3c9079e0f34012801705c236d48598da485c313ec012801705c20ee46d042e1804a005c2a083b91b45079e27d83b883cb079c0f2863885bb15d413f904b0e560f0400883950726416417082dd256b19ac959c6390f55210629588408e5b1cb43958fb12096002409252b18ce21fe2957c6410c7612aa39bc7370f694aae2d492a98aaa15ba420c7df25564a944204db9859a4922420c8cf1b720f3c7e7884091a709f437948419b720f3c1e488cf0fbe02e4053805511a6112c7648f530ada3a44118884091a736e41e783c9119e1f7c02a85a111a64aa4958856d255d4ac67a9922f1eb54abe42092af046208d476486291d3d4abe7368e91046618a473b52a9879e02e405380550aea11147644db98fbe36e446787df0172029c02b80551ec63b0c225862925523bea955c8cf0172029c02b92ab088a36a2954c23325514aae46783c9079e4a2c9558da0a55b02d405381d8a557))) (q (q (ReplayFast.packedGroup 6 0x1e8c17084710ada04dc1d580b70b421f5c7ce81e5072a3a723f1c149004619cc3d184b105c2009400b81370ff21fcc326866b0f6a1dd485987df896214e43f747d1885e1ed23e7c149004a005c85946a18d4219ea3d1c3cd01d91ce62778158822306240884725841615ba37dc2390dfa47f2370c1670db3031c37043798172029c1bc468f831203a434790390dc6070c0e2816706de426468d46918a56062406680a7002e0c6434790390dc6070c0ad808a8d1f079c8968ef4842b05249758214886319c416ec4510d39085607683c9079a015475c8189019a0b8401c80e90172009416e84f907ce3d3c036840d07221e5481b86c70d9e1a44398821507810b760a4802301da0f241e6867300aa3ae40c480cd09620b840538017011634cc0338167102e208433887b50eea14cc20991f325a20b7479a8ef125ca3d5a1cac2311ce9079614b805504663a742b68eb882930e5407683cd079e0f240a48f391ea505261ca82e1026e03b41e48039079e03a402a81490f964b4c21884fb0a2e14443f387fd0fd61144236874d0eb2135426b840d0722063c09286c70d9e1b4c3488731078219440f290dd1c6518e60b3815d19f910c607683cf07923ce47ac414982920e56969839505c204dc3ef87f8872b02e4053844501da0f341e483cf00ae014c7a984a70a063f3c02a8ec90ada0e52217c7750a710446069903680470b840118137022203b402983cf1bb104461708105004622940768053079a11c494a40238046017c3eb402381da0f3402b80550046044494e8ea9212e0ebe2b68e7e82230b8401180ed07920f3c05c80a700aa044478b8ea320aa3b7c1bcc6290a8e112a088c2e10072008c03181110ada428a088c0b9014e4b3a011c02302224bac7a5411180461a3c35186c50d4a0b8401c80ed079e015402987cb06f24b8c7228dd91d5610bc3d1818901d23c9c206839102210de617080530d461b1407683cd1c86375c109c189040703a4092411182221a420f3c1970249044610986b680471a8c36280ed079a0f241e782e100a63c5c78a8dd301d2008c2a687951c79008e07683c900aa3a8c1e68f150d561a543518739205a02e405b80a700ae008c225922f0c2a18a478c8edf082a15d413a82330556411c2f2824b23d23b5a076c0b9014e015c076811103ce080c45f86c31e39080e07681e70a920444170805300ae375409b80e904063c840cb81250222015c17080ed00a6375409b81e708e23c7406880551d4a3ec435490970ada39f2101c11100ae03b40298dd503ce11c478e84b100aa3a9428187df119e231c1018379067e0b7c183887486f3015c77081af1e0e0dfc44283790e4a19c2101c057022203b40f384711e3a140c4678055256e3a920f3c057022203b431c928b029315148df411181da02e40538057004a005c1d786fb0222052477d83d503ce3be20a4c1110df603b41708149040510be01280171f2613dc1dc4203840604dc01c80570632362411990550d4a1a4c2b68841085e34d41ea8d36885f077c12a8204863302e40538025002e079e0f384448407033c01c805700aa014c6e48de904660f540a18de700c61aac34a814919d2014c02b80551b9209c405c80a7088e18542b682ab04aa37120a4c0a7002e449a088c6fb05c203b41d7805700a611c4339856d24fe0c6409b805d1bce373c6e281111bba080c67492df029205cc0758db68407014c02b8055026e372401c80a700ce0954217815b020e43341018deb0dd210248f7442f83be09c47d7842f06de1ac437790ed04310526029805700aa372413884711bce029c00b92df02e605246db86d90dae01a40c88695014610c487082aa8293014c02b815b02e605246db411186fa0442217c25500f90c6617080ed075e015c37d856d24fe19cc01c80530f9e034403186a30d8a10bc9428dcf01d244b48eb8eeb255a0c642a182db1dfa065c091442f80ae15b433983af007201540298dc91d3603a4029805700aa372406887cb24fe018c35186c50fa23ac413981950d6e10bc3f147d180a6015c02a8dc906fa0c6495682db0a86048c0cb8ec486330df418c47cf81da015c23883af00aa3b049428ef88f9b1a8c36281248df703b405a80a700ae1a3c1d686fb1f5213fc0e946fb80ae03b4347854907591b0e2a684448d1f02e40539106875f0e0405b8f9d2112426483780b900ae009400b8d89075a0eac1dc84f70ada16842b383e7108217141188839106220cc1ee8f5f07aa3d821d6c3ad07aa0f4c7a343ad9e920f447b141118a924ab2076c2e100ae01540768e3f1c620ebc71d8111075a09847138231014e005c0458057017220c427e8445106a10cc72c43ad814e005c046411180ae014c6dd80e900aa38c408292a30072009400b8d0900ce031434786fb0d6201f403f824b21c6389c84b81df0d4a1a4436183ad0222393c23483b88df7015c68480c500a636ec07480551c62041495186a72072425c8968e271c9615b489e8e4f07a23962347c0571a1203140298dbb01d201547188105254600e405b80a71c021bec725819504fa0b7c89686f30d9a08c438f8e2706920dbc15f824b04b61a3c71a46fb816e029c02b837b064a38d4846868f80aa015c71881e304ee031403382390df61bf435380150d6a425c3c88e27075a15b472743af85c2015c02980ed1b76) (ReplayFast.packedGroup 6 0x191c32492e30f5a1f0c3368baf17464b962ef867ca5c71d0c1d883f89cab12d472a45bb89ea08dc1ec8b7916ee2dbc32584b50b4219ac2dd8b70a1c7274419b8b589d3708dc27c83d90b423a6c871913309723952776c4191dd94b7e3c387af1ff14b761ab868909d23f1631f8fc4a5831d0c3a792c0a5b3195c71c86850642139492952d586c64b4e3308688a59710cc1fc52c188ea05b41ff52b7859a4682959c39f08420fa2882c15922094ac668d8688a55b4ab40d281a925b20cba956c329065a18fc0d184aea54b0b341b08328a54711440765299865e0ca40d28158a52b0cec407528b80d2019c945881aa52304347f7528ba40a15d467752858cbe191a883d10721c549fe0dd88f4a4ef02f409952658eb6461a2ddc7ad0f0a16ea930c33312b949661998c10906312d4418522f887218628f9c10b23df0b2c16c51e986663062615c333185547962308032a3b30ccc61451d782163ff28e1c333181146fe1998c30906320c42dc51a78666304a8d2c333181d45ce3bc8796a2bf194c1a0867ca29300bc00f8118a27b0d8c89e40ed8aa61934076513d8cc21a32739c5530ca239ca89dd24f09b544de32e859ea0e32dec8388b80a267276419b8b609ceb39d43e25131861644b60d180f902b1449e31b846e8fe70d5c3f95107867643b61998a02a1c7277c19b8b66a1c30cec50f50d5828e431e1a8927aa1670cec52150a78f5a19b2838d071170d42963258d0f9a1e1e1a851d1c908dd41b68368e9aa11f0cfc0a3832aa11b0ccc601508b828e0cfc3be82c9065542263c287990c3141d632885d90cf541c65c18deb16f938c68388c80901338c4404506f867641ba838c5d918f541be19989faa0db0cec1998a0485d3084417450558ba6177c65250478ba6177c63e4fe1821a042c47d4fd7874a00bc32c84af24b60b340994fd58ba6177c5d04fcf88a2490277ec4512482192c77e4faf80663d9616a8f6388c6191a7afc4cf09493d5622891511fc611b27a6c5df1f0d3d2e2ef86a09e8f118c09791969e77177c8044f39821a042c4744f358676278a799c7590ed93c660848ffc9dfb3f843364ef98eb2454277ac19b070d3bb6212862a9dd712d423a4edd856e09aa76bc0bb03b13b1629c844d0ce139ce73985ba98ff174463f47bf8f7e19ba2ddc5530bbe16ea75ec1eb0add3ac62e990089d3b277419b8b6490bb21747bf4e9b93c20cdc5b44e85841215ba6c7cd8f1b3619e46cc4e758f5e419a739c77d0f0d39a62ec91e69cb30cec19989fc9cab192c2ef8553106216ea728c33b1439393e14182c49c97457c2db49f99c960cec19989f89c97274c19b8b5a9013276c19b8b62900720244014e3b837e23923f9c68b0d1219743f94e398cae1a2271ac62b051e38ce2d086129b6b35cc6d885311b69202619d8333101138c6199833b140138be147860e9c4f192c3278b5690bb457c2dc480390060cdc42e45778ca215da70ec06724c914b6204852c8f53065c3d4434f84f20d3a703c643065510c60cd84309bd7174c8b94de7832649826f2c0e323b1378e14391e49bbf13f489d4ddd81c6423a6e9c03f229108e613c82388f77034c3dd47b9881a1ee2420c1f3108111c60d384708e73069c39c4dcf851242226e4c3411fd937160d690a69b7703e48994791818a1e420f2c58303c936de0d391369b5b16fc7eb4da5803a007c6c4c249017e0fa269ac5530b7134ce215828f018134c621b853290930ccc19c88489a3718fc1944d0f8f5e19b267ec35722ed33a60f48224919f0b3418448c78e921e82452c65d22a922161ac926690eb0a14115484185de08a241cc1e9045120d61d0912290670f9c82e4831a2be19ba410c63708d9205e31091cb0ce120461be91c28ffb04fc01c91308ff3037404747f7849a43523f9c425051e170430647ef885606b434185288fd7078c92c47e78cbe117c29084a48fc7012c08d47df86760cf456f47d791da12e447c46398c72343c70347cf865e096c7e4460b806e182a3e5c1df04fa08623d1c99900c22b2a350c64b0d411a462c3926e8d1f07c47ea460b818a41d403146099cd208cc7394471884613bc294443182ea20440ac439581be074427e81d886f306a41b643198c1202fc30542e18486099210ac5d90cfa1f1438a877705ca18d42bc41e58c7619047ff8285044d0526845814c81db4acc33640b78aea49da011c0b7004603b402983cf079237941e683191be102de01180ed029202e40538025002e111496e80b68293151c07680231e7202de02983c9079a378a011c0ed00ae05240f283c9079a02dc01182151ca2150c94c819707290856011814901da0f241e681e5016e06241ca853b1ea9008e0a4802301da0f3405b867305c204dc25892b10f6a1dd410a87de816f052423880b9014e111417081370f9603b41e481e5029203a401180b700aa14ac2a08379031203341ca8ebd1b4a1a4434743958a560b8409b80ed0792052425880e90826079c27d86cf09961f9c3b487f90862142a1bcc0551caa38bc0cb841306f24b4471c41e58292008c33982e103ca04d43d184b100ae014c3e787ef099e4ac423c87b50eea14cc18d8503232d07960a480230ce61e8c25882e100ae01543f181e5026e1fe42b685550b42198c2cf87d70fee19c42e787b30d36187c11982351c4107963f180230292)) (q (ReplayFast.packedGroup 6 0x30ac5d4469d8b4e1a7297ac33317e91de63ac877925e91a760fc869d260b3d7497fd2df09fa0fac1f680bf017a1094776802f074e0e648b5910504b615ba96fc41907d54ab619993128d3b07e434e8f5d8e4a0fb27abc339137d3d369878b5e8d3b07e4982869d1e9a3d7498081f907b20fac1f68419084a0e642d08f571f9e14143b087c9237e0ccc61151bf8bbe194433d4f57993231242ef83b108663d5a7aecf5d07b2168425c8ff306661eb49568c169ebb07e41ec84b51dfa16847f987ad0f0a0ccc6c48c0c9e9b1a740fc83d907d60fb421283990b4246fc5c88b9b16ee3d3428283b11eb946fe8df8b951b1212e496f51bf896a3bf47f98b8b255a1eb234ec69d237e4bfc25a83d90b424c641998c250c9a0ec4219931ba2ae1d141fc531986662fea34ec1f917262ebc5ce8451096a2de42d08ba507621a747fc52b585964ad298bc33916414c5619c8b32a6270ce45805311866a2b7a987c33515ad4c365ae833515a94c2e983930986660ce4581530795c20cd45b4530585724c0e77683eaa6030ccc60e52ff8666307a4ffc72513fe0fba97ec02d0491022606c8088a5f7196432352f9821224ea97bc3eb07da1064212916b0e4944160ac9104a5eb36245c58fcf17294416882832ca5e72b4c19e89d2a5e304cc25752ed86ae4ac2975c2cd22da0d4432d83130d1e0c22972c33d13994b8e19a8b58a5bb0cf44ec52d98cb60c4c18452c18ed61eaa956c7851b1148b6332830c89e313c432350ed967a0ce45d34b63866a2d8a819c68f119d3d7e14783289e9b2ebc2ef8ba29e7740cc5704e51973a38d62ef8b9485d3195c34241f985d207e47288f3b25ba13e471a49b9867226e279dc4f925ba3a6e4da8335139d394617481f906764b744fe49e38b9e16ca0fcc4f905d207e44f18e339a36274a6d2cb1906722e024f1c1f905d2278a5f4c0470121278e19d89e283f313e41748da51c662fa417481f909f2369471985a10b4e394472ac33913913946274832d067e0ce44e58f4d138538d619c8333137138ce03a83d913c2276c39283e9017e16844ec85df1b121e0c3e391e7067e13a47ee4da585d2369419d8b9e9b4b0cec0fc82e91b4a169c3ef4da5867a2b8427a84e915ae0cb42d084b5067e3cec56c47258062007c39249ff817e02b44ff4d898aa6177c2d949fd866e27f268dc33913792bd6199833915e9278e19e8ad283f30ba44f181f897d30ce44e24b9f867a2b6a57ec33915f927fe15f8eec93fb0cf456749e3805a00bc6c443ff8e920ffa0fccda503f200c4392c3a707321c920fcc3e91f5607e40f585f3877215ba272c04701150ba62d382e909f2139496e89f889cb0ba427c84e51c6627e2174c4f905d24b742f9880890630a5c13245f389f20ba427a92dd0be60f6441889e3140627f44ff84b50aa6193433787ad0f0a16cc2e790ac93c7139427c8e5105d24ac41b384f510624b7496a8075062e13a4197863f22420fa40128399216a030413380dd0666275c91689d090630ba427292dd25aa17cc27c8e51066e08ac274832f0c7e44841f4839906760c5c5ac8b61168a298c324c21107623a8a174c2e909f21394719864909ea2e7a2ddd2430b75192627a833705d213e42728e33106116ee95684a506da346a174c4f909ca38cc40484e509f238cc2958e511c6a4acc3248be9140a280c4e789a10c9612d433787ab1f0a1c4c2dd89e305964ab41b683290c7e12bc2d0811f05d227fa728c0ab017e0acc1f48267003e022a719c2b91dda09941338047011602ac06e8e3322d538d632284f1065d16ee501864b059a0cbc19484f1067e19f42ef85bb13fd2fa65f4833313bd2fa625a833313c2192c33787ab1f0a2fa44e6915f0bbe16844ec4be9859a0cbc19484f1067e19f42ef85bb13b1192627292b3066e192419d84b507b22da45ac8be9168a3dfc3d683b125812fa625a8be90f8a1ebc7f94be98c960b34197832909e20cfc2dd867d0bbe2d825cfc9fd0666275a418c33b16bd192619d8b668b7719947af44e589f213d427292d925ba27e440491070be64b5411b83d90c9220c42dd485d866623a22ddc9cd13ae16ec4ec464986764b542f9823707b20cdc8998b5f168a16ee2a984b510b9139627a84f90b4e16ec2728649104339445c046498b4e19243e8cb8506762882324c5a1046e0f644fc82b91dda0fa471a83a7088a03841c383210c8e192433687ad0f0a16e42a98b7f0676286a2ddc4f90b7620843e88c5d148604342d084e9196a0ccc61482b9218e3bb45f48f7d07d200bc00f8399158a046c10883b11b011f462dd882109ea13e42d084e9067629145188a390c9612d440482b9218e1f444f781af05963fcc4d683870f56084419f871305c9208627a84f9174e2e5c4ed8ba916e612d432585a109d22e7c19b8b630572431c3e88b51035e3fcc53783870f5a1eac10883b1067e1d3c389882105c91f467768e35085a1f447f945bb89ea13e41ec85bb09ca395419d85a11d360ae477683e91c6a0e9c216844501c20e1c19f83210c8e192497187ad0f8619b452592e514793a6e19d90ed046e0f6419d85a11061395611b83d90b420cec72a8a12906320c472cc33313fd20c62a9864d1062396272aca151416395450645bb89ea0f642dd8e9b05723bb427283e91c6a0e9c21685a1088a03841c3833f0642) (q (ReplayFast.packedGroup 6 0x1d1c3a951e795ca2bcc58682cb0c9e0d5c33787ad0f4a154c585865d20064d2c28191e6a2af0ce45988b0915d62c8425c8ffb8762193c7fd4e9b8b5a13fc9cc8af506722c1458e8ae70c9e12fc219866f16671ed43ba865f0a66140c9a545ad89fe056c74d8b33067216b45938b3d16224c645a145ad86660ce425a85ad15d22c1c594864f076210cc33787ad0f6a1d0c3a7877508023bac2998539007e042c578c5090db116b625a83390b5a455c5788b3f0c9e0ec421983dd2635455e25a90d58c96141486a45ad88a212d419c8ae516262c34165864f1dfa14148ab866f0f8a1eb433d85ad0f492cce27f8e9b06722cc45848b331642192c25c83b11ff73fec8394e9ba7323a6c19c8b1f160a2c743258505097e43562198fd096332c649a893ab25d92ea65b58b7b17024df45be4b1989fe2c649c692ad21aa2ea45bb8baf17222e9c98cc3dd076210cc7e7916f07f12ea65d49307925e01845344ba9a6121d745d48147218e4c1c56d92e307ba3f3a984c7af0ce12ea6904915116f20f745d450d596de2e245cb83dd07623d5486a8f4ca55b13fc5b58b7b17020f7483885a126392c6658c930927464ab2984c4ff26324ab4863814727424d0419c8b43164e2cf4588850526f92c669848b1909fe431c9d1814722da4ebc19c93b3015602fc141828f088a18ac25a86710f5a1ecc3ad869b27722cfc5898b29277711447c653b9a4122c8c5928b07276f10dc9dac5d30c314ece75e82492763007401883b8a75f431c0a384b906722c2459093af16592c669848b19274745b49d59350963313fc98490c7028e4e6419c8b19162a2c7c582850507ba10cc25f9370a6134c24999814727460ce41998af915fa2bcc57b84b5275f0f749d6c3b11ea94eae3308363059a4b549338dad0932191a9d4c3b117e5467e2aa919ea6134e8c984833906662be457e8af315ee4e9e1ee8efca413114490453a5876231529d1c4ff15e94e8625d9388a39f473c3365311a55a4c429cfcaf527214e7663c84c312e94e6e1509336a7330ce458b539785a60ca210ac65304294e562598bdea72712fc5ff539195a60cd45ad538f9926114463b538da7162e6c2598b84a71712fc25c8b7c978b12e45e25389930e12cc4b95373a6e62e3a9c3cf5519254e169b0832897cb192c327864d17c94e0e1ee8f6aa7032ea42828b8ca6ff0f749b8537d87ba10cc9b8537b87d6108c21282e8a6f30cd456652e3a5c62b429bbc4d526cb051c9b253758aa617442da537395aa2e345ae8b8b054610e42e88f04a6e314cc79984d8a6df10cc30c4e1b886a386a9b6ca63066a29329b5cadd066a2d929b4c0db05854d9e195832d00e64d829b2c5031f894d8e038807306593d0e06d91fe9c9b393479f85311e854d8616982d5006546be03691aea6bf156c0fd4eb39c9a3d0c759818d1ee54d76196832b00e618fc9aa535b817e02b41614fc59f8a4d2a9acc35707094d5e1418248a6ab0d5c7ee832d26a70a3c3435351859a0d8c330932d06214d3e2158686a69b0ca46d68646a6970d5c344534987320fa29a3c5d325054d16169855b0c8d4d0e1ee8deaa6830ce4598533f9c363fca8f3c719161d466e2a985df2336479a99ec1cb070d4cee2ec8fd2a673156c2aa9270a66f473483353358bb218625b1c4391c36419a59bc5051bd62d8c59b4af986720ccc57c5333859a0d8c1955331846e4bb616683630651494e32b8e3905d20c8c9295033a2da0d4481947f38fe64bb2982c64b0c9e2faa5cfc27520212bf61998afc93b74c145cf89daa6234c445b3530f889e490a852c33b14793d7685283eb261e429497b8f5ca5bb4b7456c532f95c20cf44f04f5d83f213fc85283eb07da00bc7ae80bd017e44141f68399074e0fac21284190ade096c3154f5da14a3d72996c68f06514cae197832b051a0922994c4330a654c9e1198ea895f70ce457d5325817a0562991c64306511f7e3ef89de9cab0cec72a50a589ee07e2847d0a51b11423633186469fef0b341af83289b4b1e1c3bb857893ff14143ae87c5230a1a768478ff683f31a744ff8da503f21a744ff83eb084a10645c0916b211940662ef8d892032479a4ffc1f907d627fc05e932187da3ef47eb531f859a196c32349ff83f24bdc4ff4ebd9d7a092298ecb7b170e2df498e8b7ea6330ce458e4e9b86722c524ffd3190d3a07e44ff8e9b17fa30245ff850507b216845b18c00a63b14145b14e9b86663a6a97fc2cd066146fe16a83289d3707e48df8e9b25fd4c4e2e79090a5ff46fc0fc89ffa5fe27fa8dfc1f926261a745be81f916f62e1c28283d916c62dfc0fc869d16f62e1c28283eb07da02fc05e83a5256e2e1c5ad8b4906da0d0418b8f0c96c7362480c91be95b72d8c56d4e9b87d60fb427e80bd22423bb401783a7073218fc0ac87cf0add27f60ac832e937326e44fe8e9a93730ccc19d89b88d3b1a7498cc1f926270fac987c65f22414c1619c91e9867627128eccb61066a2b6234ec1f90d3a30ae7de83eb07da02f47eb469d83f24c1434e81f91856476275ec55b1d7947661ec91e926264c3c98c91d919554c6677e9318a61f4c3c989531986722cb2989cb2306722e328f4cba906722cfa8eccefd06722cf2615c1f90d3a0fac20c842522d60f646159313234a47a461593131dfa4762989cb8d261f2e9c77e8b969857) (ReplayFast.packedGroup 6 0x171c2e5842500ea4ebc9d9832f0c7e4eea9d7c60301820d9c9d753bba7660cb414a93b99f4e0de42575261a4c224ea9d9c14f02f203041448266a75713e412185570b96171c21293ab00ea0f9c0129101065a053c06082b102f2099a880c35322014ebe0a7832ca757021415b8266a747174c7e94f4b9e962bda9ccc4c512594e4625c84c5123925be25c84c512dd4df625d8998a6e712ac88984a4a6d7192c3278beea6cb0954305535d815602a41b653558c7e47025a8c33316a145e61b1911895ff45e457f535386662eb29a8c5d3239a3fca996c3572231296e19c8a5aa6370d9c0a7832aa6330d942fc8686a62f0d949a98328a62b3f641c4524f8b66493c26c4c0b97fe302c8eb8952949f0ccc19c8a4e8d3b114426bc7ad0f561d6c7c2869d09ad1efe32587bea5d709cc06b9010a46748cc59351a7a34e2e42971c3630cc2415295aca750672297a932cb1f06722e1a3bec2cb0ca61df22afc4610abe423291cc50512f948ce19c8b90a4531c9c35646fb84de1bea913c0d70c2e09d480752118c9e4ad2906c3391709482e99e80c0a3cf08dc2dc51d5a4521e5a82ac2cd265a233a7a6d31717112be657c8f4c9eff41547bf8cb0858f0b1c2da51878c5e135a6e8c1371ba145e6199936a95ff2bfc5b2515b86722d727eacfd522af17445d24aff86722bfa85dc5530caa1744838c2110af1400e7f2842b1c713f8e8a8924f0b650b9e38982e687f30f741fc4f4b86662b5257ec431070d2b6e57e8ada9dd7195c8e04b23981e0cd45914ba995e60ce45ac4b29895212ac21385288ed710d41fc407989f201e229bc439102d01e677585a700f103b605e844480f313fc03c876b1dd614dc5be8f4d126212ec07645378cae3d2c59983572696051c7f285030b9e2ea429b8b28975324b42608ba88a6f3f8c21c853723aa4c1a29bc75f0eb61a6c3b7861d22b614da7f1cb8f26ee2dd27a5cadb27224c349bb92e29a1f1934687923e8c5b1d743af87af0f0619b431685b49e0b0a9440b4e5181c207646d6c0bd08912e36230928497030a8c1508a8896e72c9419a8c108ef3108c1f540798ef201e259fc3ab25552cee2308646966f0a8440b4b358ba64cda595c1472775235e3c28f8523351de63b584ff0b46169c59592eb08862cb446b8b6f172e2e245cc8b9d07ba394421a87790f2e1862596cb6b16f62e041ee907091af235c9c08b2996e62bb45c648d78632235c5b68b9315aa2e3c5c58a69169610cc7ea82a104223c1443a8ecc91af235c5948b7891af3f542828b2916e22dd432888d69657169c2d1876b09fe3d3422182c106324dcc9719391165312cc7a54b0d803a00b408c4af58a0a2bb61d8843309662b967f590728ed73bac57a876b09f2169c22185a325d613fc19c8ae515da195c1ab937b26963f9428185250b9e18341448383070e19cc0d78b29165610dc5864b2b96362c941ee843309663daa594c43316762c3630c853716171dd43d04aed86322bb4586843716164ddc59485d309663ddc3398f2c96172c545858b1e961b2d045928b0b87ba2cda576c433167e2c8c59d8aed166a1414329933a95cb2c145868ae5161e2c1c5288b0b08a20b2c2a985d124652bd627c876b09fe2bd252ac2a514a92bd619c833315ea2bf4579937715ed2bae1798328914f0cbc453832a8ed73bac3b586571b5a2be459983572696054c7f2842b0b9e13fc2d385a30c1a0a3c19482c906722cb458b8aeb14ae2cac59082110aa6195422890ba9b5b0b341b1935125da4b547f28dad09324a123b5c76b26293f6e91c87c28ed73bac57c85a725d6168c19c8b09165a2cbc52b8b2b15d6415410884350ca2154c30c85790ed61e5a7bfc5d119513bae27c8078974f174c329867a96670d5c9ae4b1988460fa24f1c5d305464cda4cad33523963fe2432c5cf0d091f764ca85e182161f722d6c1eb26ad0f6e16582e684a73fec89a863313c503b65b78b89172e0ec422883dd20e63f8c7fd40798b5a13fc9c68b191fb601e45bb8b8517222e9c228931a80f316b427f8b191fb64e3443280ed16da2d2c56a8b8d08660cd45ae807917262ccc7bf407996da10cc1d88867241a11b477586330c6e115480183db0c9e19bc3d687b50e861e143ba84010a6614e403c82530a1216d42f08679242204d481b500387620fe48bc874481db03b422883b1263241cc1ee875524162d427a5c451076210cc98c907307ba1d3c9c0918681db11445b98b470c9e4b8c7a58b7906ae19bc3d9869b01da2dd421c8719244e1862076c35716e6400c5b880ed05920cac194817527660a0c1c34ffb89aa4d9426d4f4b8c9e141438c8b750b423d2c5b848658b5a13fc58c8fdb271a2dac5bd8b8115a610cc1ee88650c66455c3d687430f0a0ff412985b890cb2e041ee8ad310ca3fec5c3865f22ae1eb43ad8f8d066a051c9aa8b5aa2af3dfc5a44ffb8a0a49949204fdba71a2dbc5a68b9b16fa3fec5c445ad963216b259ec14f16793a6e956846c967b05d47ed45ad82b616b474d91570672479c5938b3d16224dde22883dd09664c661d884332631479e1998339096a479c5838ae90c9e0ec4219866f0f5a1ed43a1874f0eea100477585330a7200fc085931d831a1b628f3c4b506660ce422891e71ff64c729a0c3dd26ee3e3298ec45115da4c6e1d8843307ba4c6623683f9255b))))) (q (q (q (ReplayFast.packedGroup 6 0x44be72693df1d26398c7678231225d4f7e28486791d2a3994768823120f54f7663c8f5519291c86140834b0bce1c8c3905387a70e31da7b9c0cb1ee54f260638f72a71f155c2e385cb0bde4e0639283e69e870ae41354dbf826e04fc6df4f0f98ee0ec462946998d3205fc9c092a107123d0c78753818d3205e49a9d0c70635328e65f8c6526ee328a739d38f18a6329c64983dd1ce54a8e18d92a0a4874e3419c93ca964f2c445938b1d27922bb253dcaa914f62b12173cc2517ca419c5e287ab05960b9a11dc5af04750e961d283e68d3313fc34c5237866a2cc25e2c4bf1789483e6458c65275a328a34cc4fd26aa1a6255fc4330762100234cc6991e1e021427e8abf21de133c18f8f1f9e2e0f2478f4abf8d3213f426790808ffb3e1c96484f90ffa2afa840c31f23bd3cbe77282331d553c3e27e80790aae15bc023820b02f207b2785c291044d3c1e14a86129dd3109c1e34ee781b64f52724c4b1094d38d65548ac514f62aea16ed35305b936663d6874f1b321ed43ba875b246e14cc26a8451086630fa6cccc9518f24e948394b9788c6040a565cf0b1e5e19e47984abf9c6a2e5a53dcab326ee2a723fed3810a0a177c5c5469989fe168427e87fd00f2155c8ac85cb231a173c2f7804902b642043128f95011a13e40c0817f02f20ee4054839b0a520c7c34c88a7099e490a34cd205059218fc16683211b3239c4257811f261629ec34c92a28ffb01241dc8025010a13f40ad856d27c2188c3148445278a13e40c0817f02f2099405e831f07360e5c9ef92051ce20b2431f82cd06424f745658d8f096212bc08f87fd1b3229ec33c8e491e0e3a842ba8abe9c93192c9078ff29b33366477347fd9dd23c3c3fe8e48a7c301241dc839b072e3f2c27e93e10c5647ac0bc832f0c7e0b342679372a7c301241dc839b072e13f4312826502f21af405e842b099e4f749efc39d0cce229a9eec63f09494f6e55d843315394a8e545850515112b2e5658ac115562ad49518ac6a7b319949e38646a7af03a40c49036a3430e5c9384e71a34239c473353d5a79a18aa9d5d3ab1e553d8e3338f62a7a741cc59053c7859e4f1a9e8c2f10c8d4f3e05e83c69e1b1254723c48b0c8d36667418d991c8e3c348d087fca79b02ac0568612a7974e449c453c99662141459351a1846a46829e3c2d100654f1620e8444a7870a4c11353c1837e4ee62198538a7430c7c9ce8eab04623a029c4d3a12712130463b53b39e520f3478f5253984a494a9d7c4450c554eae79686791e114e765658aab15822ad453a8913021619347fe53958cce118c168864694f729ec2828a7c982b305460e539386662a3a612cc2509724e729aaced906664e329a9cbfb0762302291acd23246a3c4a929d2530ce2328c6458c6515da32ca929c7ad0f6a1d3c3ba923720e630fc9948c78a46f32549948c4aa42b182c69551c18cce191418450a1a72a2f3276cced9180e12cc60e4ed989724e4a612cc8b096632ca60ad0a11db10b766188c251812305416e8ff8a34339c474c5183809a0462850cc130a0a307234cc65322be0d0434c40f581ea03dc3234fd7863e0c227e6c2111f993b665fc8c1315da301a628c50518da1f746244bd781f612aa3eec43317ad192655d8211194d16ee14482c480874854387402589f24eac2ab82430b8e172c2128075095a0f9c01283a52342010c2f686250be2099c0428179065e0cb431f93b8808713f42ab82430b8e172c21283e7074a0e648d0856f03fa00bc0128031230612b49d5807507b2173c0ad85ab0b76180c2fd93af2782089405480c3010a0b2431f8267052e47e406f84ff0fba47049aa84b10ce6192402184390c3e1e843ba85330a063f5a021c24b26a634a47548ed91e2a010c8504649859248dc9298bdd15723294628864918e94d4e97a843306662fda97ac43316e9494e97a84350c3e1e64386875b05b24d4c0828182a46f29ac5ca8b7d169a2dbc9e18b98a3830e941cc93c5238212c433993c7276610e430f87990f421c343ba85330a06494c91b8182a7672f546238ab1192e10cc9d953c7969629a45c78b8b08724eca9e2cc8d19222f446338aad18824f0e10883b1086a3ae25ebc3b109663d4a3eec31717ae1f748d981828fbb4d4c3ae875f0ea21a6c30d8caf190e1f745d54bd798922acc6498bd7193e326421b93b384223aa22ddc4fd0aae090c2e385cb084a0f9c1d28025095a4eac03a84ff2766168c26785baa767184487480ab27660cb22ddd3c304ce0a2416280a90a5216ea9e1c08502f20cbc196863f1f4e12927edcfdb0cf94eee5b38bab054a29ca8c1c5570486171c2e5842507ce0e948d084fd230539d673a9282a343009412182cd25da4a948d0832906be43a48e98625010a099a8c1c5570486172c2e3842507ce0e9401284ad00ea460c31285f104ce02140bc80c1065e0cb40d4863f1f4e12ba8c1c5570486172c2e3842507ce4eac33483a5004a12b41ec93bb230617ec2d453c186524ef63408646a6a7051c19184d90a064ac28c1c08504ce0a5c05480ab0b9e4d74294832d09fe051c2dd84b1277a460c9e0861b26a630ba8c1c7990f361d6c3d7918309b54f067f986a10a0a1eb43d9875b0d36454430d8c74a77f0d0480453bda77a30541998b92a77b3fcc80487b30d36186c5ea834118214eee9d585570486) (ReplayFast.packedGroup 6 0x463276cc29707053b5e444824326451bee2ec864d247e154c2da9335266e103c2bc81e301ae1bea1a7c191069d084e09a82129ba7031c6e94ed5827243ca767c2811f813ace0c591429d2b08c494f46f18aea47d4824821c800b1bc43548063000a086a749c06910593a1e27e80789cf30adc15880c09ce701347e58114976b1974303868696a32d445da4e65809a0ee271ac687051e4c5c19680ff02b138662fb917a9bb30e0c6dfc28923c10d761ae835b018134ae0e783869a4312e425f8c729a3f365c09b8dd8994745b41a8825b070d32560428edc982b01240268182981704bc2558ee909512f16097830c8ffb4f1c7b146998da61a9226bc5990c8d0bee228847285cf2f14850401789fe168400b41f981563b5a00bc4fd099e0b9c27c831f002e092c34c815b004a07e417d84d704ce481460587fd27123cbc71a4c0b899e309464a47fd899e0c7c83387ad0e9e4d547938d2b1e5e3c5c1fa921514ca2a5454b85e11525135e00b84d7004a13e40fc82e709fa133c18f824b0d32056c12d92010c4a4d5476d8f271d5634ac798827703c616bc87844d785f6005c01284fd099e13e4173831f04961a64134826b0ade481431486431c32135c9c491de89af135c19f832b02ee348226bd0670c9613e40fc84fd25921ff468f8ed91816135c2828ca285f7005c01282e70d3215b47e5918309f213f4267831f049609a413592051c3236fc60a938905f639bc7558e811b2e042c1188a729b7f481427e8d2103060e540768dbe9c33133c61293a09b7f481427e84cf1a42060c1ca926b033a06847ca8e492765348627e84cf02b605d41938325061e36ec6b48dbf1a42386476c4d219cf23484732860a9cdf0ccc5c24e6584623a82731c55b1a5d07e63bc81f89c9b00cc0a8936697e711841d444d7a46a135c5f8845117e538661a08bc49b7f3a0490a82311d552cee3338b3a9b332df48398b889a3f0ccc3fe44d78f5a1d3c2368bff17fa141426b4d19897e29aa689ca6718f30ec45324c778bd6171a637c07100e60cba633c0751b7d2ea62948471035a0caa593cb271daa347c1288e76964f2c9c12682551a312c9e689824f1cdd27fe22f92468f6f02fc3db42dd85060a242e3401789fe13f400b82e726a9005e00b82e709fa13fc27c85a105ba305491b8335164d005e27e8079002e05d427e84f905ce4e3c1228fdf18ee4e048c685cf035e27fc98593bf20120cfc19582cd15f30ccc9bc49ff8ce21ed43ba8af927722ea216ecc6f05b903b605480ec81030cfc7c3401793fe13f403c84f918ee4e048c6862309fa01e427c938f048a27fc63b86990102319c00b804b029e060a040c2e709f213fc27e89ff00f2168463b938126aa4e3c9028c790d3218542678e811a5639147948eab1e4e3b9402080c7045e09c40404017a71e01cc633801701ca0302651d3a917f931e6173831e98cf41fc9c749ff85ce13e427e807913fe4e3c14182bf015a319c83f4c6f866a2d0a633c01f07ce29ee312918c93ff155c2b78625231a171c1cc828307ce1ede05682be85cf13f427f82e685f736644c342e798ce0bec0ba84f903fa1a6430a90c726a631bc125802505724c0c1338383046e168419f900b13fe30949c69389097225bc7c387b705ce177c09c896c93ff133c63c8ca313fe3cbc53d4d99932225f44b98d43a6ee259a63cc4cf18f232567558ee504664e7263cd0091c323aac6958ee51e4e4b24062823300d2064c13f840f201d31be17d817518ce07b40e381cb09f201e4105938f0032005c6378245018231de2f78eed231931be86384cf06fe0cac322863f05aa04cc5944c5185963f6a5bdc0ab017e4eba59ec02d22950bee17d8b1585724a841c3835106351ede5e282cb05b21c443db906693ff2e6c6558bdf059639ca17dd24305f51c863ac918485f7133c03c85570b5613e4633836f0d321854821938f20fe07ac00b804f0096060c0a38325064e0e141c38b3d063618a4312840323b60f64210847105f627fc390920e93ff31e464a93a51ea91c863388e4d1b321eb40cc875b0e42398c6378f5a85f7133c17d8c7718a23dd41e88f5885f73fcc3d6875b05f63d3498784da85f73fcc3d789ff162a129c17d8647089e2dec6a14e63a2a24992637cc6f0762312a63bcc7719263c3c7aa4b15962a1f745834b7b86722dec1d88b6c9b7f0e640194c678d323d0c27c8c67039605d40e38079218e155c9c7856f00e609147e581331b7e133c8c684ad0e4a0f9c21184a69b7f17bc6a2c023018132ce1f68559073215ba633c6991e86319c1c2838909f201e42ab938f0ade091c192862523b6060c392804d0be5328e6458ca3196534be00e80310be5319e27c86991e8616841b7861502b601e42d585570ade0eac9c792050636431c1a8814702ee0e1c3148625231a0f64392847107720f9c01a840324860c6c2678c6727ba133c726939d24a606643908e9504623b42633c2cd1a5e35146a982fb0c8e113c63387ad20ce4e1a633c74f0eb611b426d8c669aa736fc6b9813b1aa535161668db51b7e0bec323844f1a8635142828f5526e210cc61e4d459722042c6364d43a0ce1eb43d787430e9e27fc23692cb186534be8978d2f1a8606640c58e629a87351433c8d431d26398c7678f731ee9351674a8e651da24f246a24d2f9a5e3a1c79f80cb1d65)) (q (ReplayFast.packedGroup 6 0x338405f80ab0816105420b841119b6335c66f8cd907864acc2ae8c77238a1444225544987aa3372a21d43d03890c06661830119a550fe06180e319b6037c663943f199602aca238cd72886089aa23c0e3288b0f3466d5443806202b41e35441880e102466b8c1f19bd50fe035813b031209dc11886eb0f7a234c16d8409081633446698cdf19c20dec6e2543d827650ee0998cc2a37709bc8dd5439893e337aa1bc00f043550d61e683cf19b6150466e5433831609cc35b427980d609e482550b984e209dc66790b9199950c61188cd105ee332a8d1c39d234550be66882f7198550b61268ccca8570f34175542986f63342a13c1f103e60ca28d6c19f072940fe1c08cd08dff0bdc66843438b5e09bc035903f049a1bfc37c87230e0a1ae48d68343055950966748cc8a847490ca10c2f319a14a060359280a83f188c223541d80d601a4666941b864a3312a0cc271202a1afc80781dd03c61d9c1258ccd0bca0c942d5832126551bce66191c70de5505e3c78cd0a71308d46645217891e44861e78cdc8f1f1e3c66390d701f603e466281930322337c6698fc3091e204466b8cdd07960baa3c7c1871b763312373c28108160f1c24f84930ae2337c66e8679033217a429686e70f1d0e362ba838d082a0f0282dc585242d3d4e0608e19224210743154dc387920f347a94d5ba712351e25c84c5097e25aa478c8ed11e212d447c46ed8dda356a3a6cdff0e99339e24884890c8d307e24b849d1ffd30266048c1f096a30c2671c13d028605146a34251819a416a127c24f04a20934673424f99c6093c6e154159fc225d24dec1310cce12a24dad415282e26f408589b4a82f041c0848ad2a82b2474471810d122947468e88da0a827504c6d783f519b5504e1fb83f119b1504609d81289a5f07d4697540f882e1adaa06c04d023546b613d91aca8170cbc0d28328a81323cc50d810b13b14be612182669fc33f8497c89e0a80f03749e254058c8616fc197540388ae4232a00c0b1014a01bc03982c504cd487621b85389ae71144084846e8c7318e46b950fd80de01cc1344e01a44a082a6fbd0fd0b91355e90e8d569a0334046fb81631ac9340e0b18d029abf38046af53ff80e601c41b192fea20701cc0389102a7fb117c279539b8ba64e6a9fdc03302ae4d9a9fcc557005e090c16a888920ba0cbc212815707cd4fde039807520b93a161db8e84a7eb090c17093f384d24fc606d808aa7df148485653ed924e4fae4a0810d11cd4fa60a990c6a41739e490553e78832111a9f2c24322d94f8e009821aa7c314ac22453df83d6319a9eec525224131c663884c312d94f2625a84bd13014ece510810b13bd4ebe3328310a277493c1ee8f8f0c6644ea927c3dd249d4e862ae85c6a0e3195483851cf8aa617448e7539d8342066c7e24dd986ae400c71c8dd91fc94d661938db7269937666ec9358a71f08dc4184e8b810a09aa4bbc357070507de0fb824889bf0f3c74544d58b4226142aa865d0b4624244c3938f0ce21eb43d9875b0d364e742278961086a18642e786850a06137c4bb84d507b20f748a289829de70f44779539d92c2155432e86470592168c4c389090b4226149c786710f561c4c3d9869b086a205c782861912a6173c4428687128a0cfc327823305c94e3e25c896b12c210d49c786190c42173c152895306ae44d29c7c79b0f5e37f46dc89448ffb1ff40194dbf885636fa9c3c5fb05d14e0632f85270d114de622f83a4a4c7122c9315095a60608d484a52838a0a4a0a9b8c4f509fa05627ddc04d1f7542be2e985b489e313c41974dfd8c9e19b2679c243065a0ca432180ff0e72172a63bc55d18ed1bb69b88dfd19e51a4e37686ef0d261c1c857537182ce33ca677c16702ba33ba8c3c3190c1a10ac3444dff8a0a3e143ac91870cf5341e1ae868899eb33d40b1815d1a0d33d667a81671bfd357e6af8cd69ab335646654d7399ba358c0af8d729acf35740af8d6a9abf35b40af8d5e9ab335640af8d6699e734140ae8cf29bfb058c6fe4f0f9e1e1882981c03b26054d4e119800485f308ac11382f91ffd4d260168112a66f108c934533589a20562987c04d0225425684a82a8a60708d403152eb81c6111a965c0a9017a111a94fc4192691499685b916d0635494e035806919e11bde6678cc90dee3332913c40b04aa489a923c9eb13520844517524383e20a2c1124a37801a004c80a4a05946e307c4ae81b7140928de9218a37036a2622921c1bf037623ea91bc1e5240215ba2edc417081614ca283c5db0a0e19ea91ac293045548560848474a41f197c342852123c3108c1f351cb8c8a18fc254517ba2f6247c25a891ca2f7130c25e8b16a2973e1c76c9336a28722cc76cc33f1db144be77685ef0b8943ce204819925d51cde39b866a9ceb118c25546fb8ba6419c7c38e7527361eb43d981990f0a1dfc34d86faa113035c20490108103174c0408387052e4cda2d9d0890b65319e0278c6680a7014c9b380f9006543c67d9841b09494286122823f00f141267ff8228a087163c7ca4203832e080a7efc07305160302075c0eb030e052a7edc4190ff2022c00f804705c20fa27e0c19702553dce2a093c49ec7155c2e34f5b8bda171a7acc55d11113d361ec85c486971c741a54f3185b60c6a34ec5050d393c3e8e5866c9dbb0b348b14edb8bda) (q (ReplayFast.packedGroup 6 0x1e3c1788328834b0a24831419f84f608ea02ed01b0fd500460cf8cdb01a2178c66b8011199602f41ea83d119ba33547ca848d0ae2161c2498cdf19c2330c1a7805d04fe087c7498cd3034a3312396c48d19b9178e0cf9444869f104c3d88cd6833f0d3c669819f035206946638cc32352178c313cfb10f29178e1a78cd3035a337c31381a5033e331c06685e319ae1ec466280690022332c0c286a9212e332439680a28f63105c2078ce10fee3362396c011199602ec13b82710f79178e1a78cd3034a3314034819f198e03340d68cdf0352330c8d486270022332c0c280bb0826079c968882d1f62333c13b86a9199a425c3968cc8869f00446658185017a02a405d827d0bc6330c0d181ab033a331466f8cc700d203343d8834f199e18a43e688d30dbe4f840e248d3830a47c435b8cd9082e104c6708cd70fef0e7c34847cd86de42621a7c7b10bc6330c0ce8cc7019a068c66280690356337c0088ccb030a02f4054823306ea0d3c0e2852b08960044665827d030a185431187bb19c2503c381434f8f62178c661819d198e03340d18cc500d206ac66f8011199609f40c286df0dca1adc00284130ae20d3c66b47b180ba338431192ca8bc702f405485e300ba1ec409d8ce121a2331a2f1c01119960b7c0c281290022332c16f827d030a02f405d86cd1f621c7c80d87cd046208cc6648ccf19a2377431490991f3a096c1b78cc7199a0d34066806b03c61fac33b85e30ae23e6c67047cd8022332c16f81850176234c3e59013019e33243decccd199e1cb612d8ddc8df3124c6614627833e06a4663813b198516969b08646869f103c11cc86919b104b60679302824b33547cb8cd68023049405d801100ba1ec46708cd105ee08ac2cc926280231694092819d198e03340d58cdf0352334c0088185015202ec03186a30d561a9c82f8695025a089492181dd03d2333466487f704f208e466784170812092c1618ce10c4e336a096c6ff024b0044661812d19c2049402e87bd069d1aeea108cd28bd3163c1134125825a33846618011030a02ec02e834f019a049466e91ed1f621aa403183cf0076335c9368cc8825b4f8c0968cc302761f321a7ccc7033e334c0d08cdf0336331405d812d044e08949f1857105b63384817841705021b3435d871f0ece033c1a7412d998e067c0cd81f303e20cc2092c011019a04ec0968ce127c607a40f88cc9199a00ec03186a30d561b1434a81251d9e334a092c185034a46a4092412da07604b42d2c03b28aa3322096c13b00221ef40668185025a018c0049202825b01740088185019a1ef4849900d198a0a040d28cd28023018400840b5882a3382008c185017600448fd8227240a08ac66492bb199a0b6c11a943119c201ac13d8ccf19863344a1182f321321cb466d8cc7288203440cd91a90e1100460c280a9017615c42c4858f0b1a338466b84150022330c0d481a3035606746698cc519be331c140867900d203341e486b90d7e335437c87670bd2185405a822524860774666823904960a841618cce816b02d4057822328620bfc09691a3199100462c48ce10b1e335c20a8011015202ec11281e9199208d46678cd128460b142d28316a847334411a8ccf07020dec3968cc68023335c6708571030a0b6c09486cf0e620f0402f800d00221c24140827b2846334a9f1c0bb0b12089a3e6c18503d2332401d92bb27c6334c0cf81a9034a331c66191a9019a1f3403153e383e207cc19f93e3198e066c19853e383e233340f492bb199200ec06680630d561a54767c7f71d9d4aee66482351d9f5164667405d80ba1ec666e91c7028a0674663405d8f62017466347b1817604ec6618cd10f62332c17b822b044a16342458ffe8f63516c09d8cc30926335c06681850352334c14081a3198a01a482586ef0e561ec41e0806127c51ec62ba8ece80bb516c05d819d0336067c6618cc519a601746688ccb0f62033c0688ccf2576336aa2dc4172076337c0d591c6a077105420b8cd7091a337a767c49319ad0d3e7678cce80bb04ec6638cd1023e471c02e819f19a60a040d08cdf0cf2105c0cd8cc500d2061405d80a30d821c74391903b0bd215c4115920505b60d3c666503b817a02a405d86151f3a333c30b90cf19b51ef616d9243199a09ec03580bb044a07a4664822b0f7a10542c78cd68e5b02ec39682db044a08ac00e803103ea07cc2c7858d0c8e335c1e48cd5079e337423c83b88e5b033466980bb28aa332411a8ccf28b23384140872d19ae163c1139205199a307c0358cdf082e40eaa2cc0a90b12443490282688e5b061414084150e5a40ec0359457801a33341e085712409515605d926d19ae0f242b68cd4a28f1c7c8a35453a6063322a28d24300d6333235dc0f100d2061405d86baa89f0b6c112543f84f633841378ccf0b1250faa11d423199951361398281199e3384071841f2161487e9218ccca187037c86146e799c2185c20580d70ae209b405f86e71986065410f8ccb051633348fe87670bca17a42d7867919b2337c90f84ac843f065416f929b20964164377800f043d4a6e004800b25351b9e1e186e6a89701ac0f1823324f9487e1e18237238a33842b8806b04da02ac24f851109de330c662818f2896333c9e28b1919b616ac30b80d7243d512e1368285050e332c66981e305be087c365925ea38b) (ReplayFast.packedGroup 6 0xfba397c6cb199e0a2436a80131986065c1f180e7027640da382c57504661b0a365c0cf0026330c0cb812719ae1aec66283e3005e08cc361857519c21b2c1f7c06b00da333466c84250b82055c1f746cb8026330c1f1819719a2039c81b90590276471c16d82df198e334c1be909a8d871cbc51b83c08d77009c0108013028e00bc00d9361172d1a060938cd70026330c0738021004e004406180d10182336c20e841919be1ea466c45c3a84208922c5c41b19b5049e093858b0b023d922ceccd3235633322cac0131986008401380110b29049e0178127078d165687f80e319a642c416f8cca89430c946664127824e0b6c0098cc307c6039c01680bf015a100c2138421083608b466f8cd919b6332c0cb806d01a20b7c6698cd1206e204409d8cc6824f004c66183e301ce049c20184270842106c66f8cd919b6065c03680d120b1049e2508ccf0b3a336c0178463078e004c66180e7024e123466f819702563ec42ca813b198e0bac3614595819e15c40098cc307c64d4c66585950b3603fc6708cc5082e3a4a093c4a1199e033c01783c70ae2118c7da801307c612a48e381271f624d4c2c78cca8943167466d802f078e008401380110942038c3cf81a5216e47122cec59d0b7b337c24694488b3b034401783c70ae2118c0098cc307c6039c0cb840920b201a494d8cc5199603fc2ca41278026330c073848d238e049a250c0131986039c01784a1050a0a1c1418ccb19a633341e3857124ae164e36587ea8943004c66183e301ce00bc01080270022030406180df198e04ec0c4870900d2331407f81010f81061e213842119be134c66c40b787c6039c016905905b608a2009c1870026338414780f9052a02da009c1870026333c07c8287050602de07d83308027004c6658cd101f603f401682f70b0608a2009c233019e164c66f8417094203e4662806907c6412c39586bf2036167466b8575002602da2cec187017e03f407d802f0f81164e24f921719ad12860c380ab01f233140c98cdf093e335c181c3cd286a4f1466d418781f233142de8cd7030e064ca1c4187804e0084008878f0182061c66382eb060633848618ccf0c2e102c6f180c30d76334c2c98ccb01f2331403484a12831061e1818ce10b3a061a250c5bd19ae1e3c01790f6830f03e466281870f1e16f466b802f21ee164c66580f9198a01a41f18027004200443c780c10186028c36b85bd19ae128466c8de301fa03ec073802f250233340a684d107de170c25186468b7b0c0c6708de3004e0084008878f0182030c2c98ccb01f2331403483e30aea1054a158cc7030e1cbc80a801380260f02250c30319c21044013802100221e3c06080c301f2331403480fb07c6039c3408cd71f8642e466f430381f203f407d91210606501432343038b7a1e3c8f686110c2a004407c80fb0d76334c890919d19b2378c01380210182030c66283e301ce0c0c1b6836f1fb2333c15787050da6379c2508cdea3db03e407d80fd2242467466c85970d02335a8cec5c1065d44862de878f0d76334c07e80fb005e3c1c2cb8cd70d020fa466c4681804e0084008878f0182030c07c8cc507c6039c206868121a3485c66f5097a856331a340c069217116f6013802100221e3c06080c30d76334c07c8cc500d203f407d83e301ce00bc34086830c8e337c0c985bd19b2103c84b4de38f1e03f407d802f1bc61f0466b4de3804e0084008878f0182164c6658233288e333a3c7cde30f1d42e60c9909781461b5c6f34de38d76334c00880d119b6106c66b80cf019a333c663837f20ae44823c7c6bb19a6378c66882f50f1d378e6f1842108321f3a831c4d107d9378e07c8cc500d20f8c20180a30dae039c66c8de719be109c20e87cfa88a335a36ac021004e004406180d10182107c66d46bb81f20cfc07d832a8b3b03ec07c8417082a337c7e18cd68b271bfc2c945958b2a167432345838cc6160c3234593805a08921f1c3e304da00b411283e30b26338414086ba8b27009c136802107c600bc00d802d26c2118c11384d78b26135a1f1c09704da039c017801b0042009c0168011199609fc13e827104ee33846698ccf199a0f8c6f180c1198e4d841928cc50daa09243e790b5199246743068cdf20b603f42338cc307de04ec66c90970d32379a36acccb04ee333413e8cd3064a00bc013802100364d8413f8ce1005a16fc36a8cdf08c63ebc25081028dab332c13b8ccd04fe33842e08cd904fa334c1928cc504e2333c01383e30042378c663902f19b6028404e80e70a62134c6f392e70db50f8e665827f19c2109466c842919ae0e442158cdf004209dc6668271199e09f466980a10136039c017801b004e4d841928cc509a6379c36a86db0e7e0f8c2d587cf1992077c01d8014a05f09fc6708011083e42e2809c4930f993e76174831c8b7b16f41f44ecf83321e3c17a8cd29bbb07cc0fa8ce72891234e20584150822336c66b8cd900ea1e7a416c2891c320304162842b24891c6e33b8cc703120b6c06180a5199e0a4c008813b01ca33441798cd3289a0dd41a6871b0b121a9c8fd94528fef065435380d104f2333435180090d6e09f466592050b361f361e68cd68f7b0f341ea8cd719ba079467347b1832a034400080030076048c664903924020f3466b859b19c2178e2058281209508ee66981951986)))) (q (q (ReplayFast.packedGroup 6 0x1f3a141c3cf0896153466e40b999ae02fc05c9099288902e61418ccb288a40fc66380cd080602fc05c80b3002203fc84e8419205e338466f8cd9031a01b4825872b23e90a0e14182b9079a336c17492430f3a09a2174c00d0022110c9b890c6850702fc16186292889067e2508ccb05d20d2c670857519ae0d34174834b19c21284665857519ae15c44348cd9082201b402b827f001a0044068819f050642dc15f842704b6337c664823103be00ec1ea8cdd098e412c80686ef04320e5416d84efa87a331a263c18d198e1524935419f81a20ba41a58ce10942332c2ba8cd70ae221a466c841100da09fc66681e307a233541cb8f951dd21edc66f824b033e0f5437e8cdd24ba1be21a5c6250b750ba62508ccb0ae20ba43128629056a338466d827f0aea335c068801111a60dbc2638869084e336466f806d2852334c33c81990696028a174c4a1199615c4174910d0586338405f857519ae3e5466a83d1069b379466d42e98942332c15884ef19b61f342b885a90942332c2778cdb002221a4263842705d210a467042e999be3364202806d01a20dbc2e7827f231a0ba4a148cd30cf2066435f871f069a084485f8ac6898f015c26380c089df15c400880ff19c215d466b841b0f3e131e01583c6894315c41429201240a128466d862904d20b0a250c57100220a1492687cd050a0f8c2c544959ffe089a1f7c27520950c060cb819906010f8e6ee85e8871b04eca1742ef99a20bbc3de428d998606543794125879e0f4c09241a58aae15ba095c133091612549e840ff871a03fc667841f0c46334414683e3199608cc1388cc7019e0034008812b0ae2161c2bf858519ae069466e83c919aa15b466481df043640b43519303027650f466182f11c8d04ae20f862319a204ac2d4867319b90f8e05585890456184417b871b19850e3620f941e851b09e40d28cdc84f30384311841f219d069620f812a829315b4664412b87a60f3c66a8cd70b0e3e52093c3970d2103fe311841f25d502de14285c2813306348f8409581c60692010c02300ba00440108289213901760068029003200ac03a8cd9081a335c2c392708043331c66780130806004406080211996017404a871b0132454c2c4861081330b6c6638013013e100c0088529016e13448d48cc50292504204accd306ea004c09d8099014233a46648589212a3df4a16405d998e008466580130d06025402e80b788e233642068cd70b36307c113405da35201746624095823e100c008854122a643d42cd859919ae103466c937909550086009813b0132027c050800d00221e4c78882db19a637141b780212352331402e852b22a6510c87a86e50ae24d4a02ec09f0fde13440a4879480431a0c008800d0646008466c840d19ae017427187ee80bb454c27e90f51b6e165a010c47109fa1ce2009c293052a332c7888cd2801b00bc0938cd70d76331400684030826103405b8cde801b1aec662801319860f8c0738021004e00440068cdf00ba025467083ef085603042c98cdb05d643146638ccf0276044205bc4c719b1025602e800d19be008435d8cc5012a333c862859319b502560938cd7016e332c2ba800d19be017413c801319860f8c010802704661b0c0c48cc71f66511202ec0b71996049c66b801319860f8c07f805d094233842ba821f19a60a1c1468ccf199a08cc1e692cd19b61bd439891f5071a33647c98cd480bb02fc05b8ccb001a337c0938cd70026330c073809501a2033c66d8ccf0b2a0a24141812b19c23334366857500b9128605b8ccb0026330c1f180e7052a0a3c6698ccd032a0b7c85e40ff816e332c0068cdf0d7633140098cc307c6039c2778cd900da03fc2508ce1052a334c0ca90aa894303fc35d8cc5001a337c2778cd909a202dc665812719ae004c66183e30aea087c3948cd30b5e0a3466640ff817e003466f80131986039c04a80d1019e336c667859505120a0c0958ce1199a1b1c39d84a0816f02dc35d8cc5020203fc2c144a18d7633140938cd709a213bc3dc8cd8816f12841428ccf019e004c661829119a606541458ccd00d602da250c4a10b27049c3e644c789de0f9a250c00d19be09e40098cc30042009c66d8fb3198e062409d800d19be1aec662812719ae004c66183e301ce40dc03683c919b233542778f9284f30084013801101860344060841d19b50036016859319960034148944f0b26332c00682910026330c0cb86bb198a0f8c073827920b201ac2504279805a09e2006c593199600b4263800d019e333c14282798d0215c4113400d99a61b2c0938cd701ce004c66184c71f821b3c39890390b26332c0cb86bb198a03fc1f1802d20b209e40068ccd07820a2c2b8919504591b2e0938cd701ce004c66184c71f821b3c39890390b26332c0cb83e30d96416413c94568d971aec6628101019e333c14282f90ae21a02263c59319960b6c00981270a061aec6628101005a131c11445938026330c2c982df0e5e334a2c9c6cb199e049c66b86d519c215d42c980131986065c1f180e70d024a6c82c472f8d96333c0938cd70daa33842ba85930a06004416d8cd106f63e741b645938026330c0738283050e333466982df0b263f0236ac6cb199e004c66181970d7633141f180e700220a2436a83ef20b21cbc16f8cc719a60dfc06f815103a10fbe35d8cc5005e) (ReplayFast.packedGroup 6 0x4c0c38ccf01c60f4466d4187829a002416d80051986065400983d105d6331c09d8123228e1b320a6c2db029a05241a6414d8026030c66d82eb01c6331c7598cce8293004c056842d05de0394092d42b2086335a07fc1e92345026602b801280bb00141068daa80af038c1ca4005802600140718cdb07aa404c66e4005999e015c665823300ba335c249849b0946337400286a301320f5466d40998026030c05380a5001a038466381452606018c0928cc9006a0f0c7f8400580ba335c2498cdd199e015c66582710466004c06183d519b60bac04c8cc7024a1b940a28571000902660ed805d19ae127c66f849319ba333c02b8ccb04e2004c06180e1198e05140c6852f0132071466c8cd106de0dd466982f526ba19dc287850d082e134467088690bf63ef202ecccf00ae332c86882710466004c209805d031a425a02ec01301861b0c17b944480af003400886ff0265004e009805d19b6067c66b8057198602e60cb85bc80af017466d819f19ae124ca24401380ba336c1a680ff199a01cc02e8cdb0026067c66b8057017205246658271019e00441cb814d209601b466c842123560304669828f0dce067c66b806d19b210847ca414d81fe3334039805d19b6067c66b8057017200440a683c723560304669828f0dcd053637780b9019e004c0a48ccb04e2067c66b842119b201b435c86d30466109c66f91f10e06017466d842919c2185c157836f017e03fc6668011043a334c0fb867706da0b6c1928219198a003c0c3814c83ef02e40a48ccb04e2033c009819f19ae108466c806d0d821c8c3b4823300ba336c2148ce10c2e403c125842719be02fc07f8ccd0a5a179c66e85ab091212440fb421d817205246658271019e004c0cf8cd70842336403686c10ed208cc2138cdf23e21c0c02e8cdb0852338430b82af06de19e43dd850f198e14ac93540ff80ba336c009819f19ae02e40a48ccb04e208cc06781e3250247f42b886fd07a233541cb886924de336411d8ce080bb03fc0cf8cd700ba43bc10e8cdf031a152c663421d893e1514953405d80ba3364036819f19ae106c00980570172052466582710466033c008821f250208742ce421f817205246658271019e017466c806d002633848a78703033e335c11980110ae23e5c0928cd519ba00f4249900d198604ec1808cc6843b004c05c8149199609c411980cf001a004481a82db047901760cf8cd710d215c402e8cd3033e335c00980b9019e05246658271043e330c24d839f08361f04006801102660bc4668405d833e335c20d801300ae02e40a48ccb019e00448d58ccd10d215c4174944b19aa0f4c66e8493091a330c0cb8cde8027067c66b801319b601741458ce1082208e2009c24d19be02e40a48ccb04e2033c119821d00260a34669819f19ae015c205840519c2336403a8fa6851700440cf8cd700ae0174670841119b240f420180b90292332c13880cf04660874009828d19a646ac8e2405d849a337c05c8149199609c40678233043a004c1468cd3033e335c02b805d1f4d093605c8149199609c40678233043a004c1468cd3033e335c02b80110812105c2078cdb19c2336414a903c802708746618403033e335c02b80b9002240ec670824d19be10242078cdb19b240f443480130bea433c663424d833e123466b421d833e335c24f834f19bd067e145800d0022087416d943b049a08740cf8cd30022065c0c48cdf198e3344a1a883e82430b6c0068011024250ea10ec3cd19b602e40a48ccb04e208cc17b80ff19c20f2466a821d0dea1c8c3788cd908324a7c22385ab22210bde2ba82828517104c1818cde850703fc670424d817205246658271019e093467084150e0909361e680ff19b5067e0ca8cc305b6505a0a4c14919b61f340a48cdb033e02fc821834c8293067c1458ccd0526338405c814919ae163c8918869074633642e685af049a20e459d884119a1093666682971992098c11a824c8293067c145829305ee052466c8f63253d05260cf828b199a0a4c67085af05ee10541488cd3017e02e40678297029215b466486f706860dd430a8283198d052611a814885ef0f2466a42e9888e31dc94f424d849a29620cfc0550172033c008819f19b640f466c806d071a335c174840d072208d407f8cc919a233848fd901d19d20bdc13a857119a6330c0ca8696871b067c66d80550022106c060802b0b1e448a174c19f19b6015400883d905d2337c20e8fdf0182333407f8ce10b5e03fc2e4883c85d3067c66d80b9001a00441e780ff19ba338417482750722103403680cf20961cac1e08275019e453c38186a3001a00442b891fb19924c0c1808cc7071a50f2180c2750a9a415c1b782af0c2a110a174c301032e50ea0cfc3e30f9902e666780b905d2336c0cf8ccb050a0f8a11ec2df287508ee2d7823c833f067c11884a11991067e1748cdb01a2333c05c8057033e0044668823b216e12842018427084210a46648cdf19b233840ef806d24f209fc80d857f202908ee66882e919b6034466780b900ae067c0088ccd00d609dc96686ef203608ec26380c10806109c35f8cdf0aff3b3c92e8cc2898f333403a8837098e336211dcccd00d60344144828719c2334c11d85e2898f16042c385cd19c216bc41e44a185d20e5666d856d069b0f4466a42e9999e379405cc0b9259e)) (q (ReplayFast.packedGroup 6 0x221210fc65d0d11087620c83e68437103c8db4219846609c480640f781ee479210bc41b094d07de12193f9004a4a620f8c6bd1e0e0ca20f2c1b7277105860b084c90f4505860f2847709f605846568c5f132612c40db81f10ee21ebc7c88beb1ff232dc0f9c2cd233d07c625893b882c307940b081f107ba07ca0b0c1e502c207c619d8b7882c307c40b081f389ee0cec5c941f189f60cec5ce4161896210cc0b083fd03e218bc33587b502d610ba0f8c16b02ca14e47998f8c82c31d143a087470f5e1d643b9866b0a7205843178f8c83cb26cc03088fa83c328140ea8e4483bb17b489a41db887210cc623419f833e08d41188e2a833f388c1198e20832b090c1344187874e0fb20a6c3572005052e2f686868293431c8b6835101f2481418841298bd63d62092c5f121f1048e23083c3095504862aa8db881ff18bc23740b986b2446205bc68f275d02d6017801f0225029e053810902162772053ca1f020e2e0a050d3c918e1027e6eb81371b29027668f813d0286353204cd3c30b8d01766c485531b49015e15c838280ab196c7fa92d906160e0c0f28e468077015407f402181c63e7a009c5d10c31004612185ca801f190c31d8308801b0a548f1400981a60fba003c40901960fcc269814b0db61b5c39f86b307be001c03f40058632184421285ca8007003416d800f199600146618003002600243ce8cc9287e487a004c00900060044009400d8012000c009800d0023333c0728275050500360078ccb0006001466180130022334c0068ccd287e33240f480b6801b0044669800f199600340028cc30012331c09d8013018607c41928cc5212600d401d8cc904b6082a008c01301c6336c0078ccb001a00146618009198e04ec00180a1013a030c14087b119c2018c35187f71aa9003e668800519860024663813b0026030c0078cc90076000c13e8cd304e2333c1bd8277199a003418a82db2126506a007c00304fa334c1388ccf06f609dc666827f001e3382006c003001a332c138827f04fa09dc1188ccf19c2334c6668cc919a20dec007c62504b60b02006c00300260294008809919a609cca268ccf19b60bbc02e40098026037c66780092856335a004c00304e6334c1378ccd04ea33841388ccb28423e2a001c0130012003400180b505d500360538ccf0466003466540038012029c00980e5001e3364663802119ae001466180571996000c35186c5205a21a42b894370f29003e0028cc30822103c0074003998e015c6658005198604ec053801301ca333c04f80090042335c06180630246000c66a8f970ae2189c9a94057813e004c0559425000a330c09d80a7199e004c06193030d46417c05c8057199902e604f80090042335c2c78f7c801b029c6678009001a4e22053c0090026038c05a8cda813f00240108cd705b6027c66580a7000a330c0098cdb05d6038c6638793199d027e16d809f000a330c00980c3001a332405a8cdb05d6038c6638ccf02764c0c35186c5025102d60108cd7014f10242de4021800a330c0098407082a104c66d82eb001f33840108cde801b07a400980ab044e49b42c480b519ad0026004800d1996003c04cd421002602ac115900b199208d466780e30b1e1f3a007c00d199600240028cc3001e04ec6688cc705e64302007c125001d015e0f091ba801f00240068ccb283a0014661801301864034001803b0e12332416d8186801b003466481df0026030c004800f01321a8c8168219014e417c02b8ccf2376333410d8005198650741928217031e3312053c00d1992077c00780990d4640b410c80090026030c090941d0d6d02660068cc903be00ec0078009000a330c00980c3015a018c09d8cd1198e0bac06f83d1079a333c66a8cd701723e542b8927d237a4a6a006c0051986004c053800d013204ec66382eb07a233540a4901b029a01ac0368ccd27be33620a6c013000a330c09d8cc705d6471c061925d19be12343e64149801e004c0028cc3013204ec66382eb07a233540278149001233441be91c704320b6c84d414987a2335400980a7014a00340ee8033079a0e5c66b40998012507409280988173004c0028cc30312331c05c82ea824b004c0028cc30312331c175819719be0f341ea872d19ad026602b8ccf000a4b446614057801e0024a0e80051986004c06f8cc70312030c961400f802608cc1188ccf00ae3322004c0051986004c0618cd3001e333c06f8cc70276002466582df0dd602646644009801e333c004805d8026038c66d906903e61ef2007c009001e08d41198149199207a4665400f8026030c0028cc319a6065402e904b0dde40e40928ccb05be05340079256824b0024092803b1992061e0f4801301560892092c009000a330c66981950026030c02e86b70d46048c66a800d00224034a1e8125198d048e01e812280bb002466980051986004c05580a7001a01ac03680010016333466c805d199207ac6338cd50292048c351902d029a33a4665414d85be08620a4c013015608cc1128cca8247004c061800d00220f4403182eb09dd017600480051986334c11a805d19960b7c417405da8a200260028cc319a6065400980c3014e003416d805d19960534035806d0012333466c81f1030e33546338cc90292336c17580e3198e333c09d8122824b004c05681248247048c80f9302830f) (q (ReplayFast.packedGroup 6 0xa2e011828a905b008c416400d80460032666c0231ea5332e011920a9993008c9ec4cc7804645fa662c0231f5d330e01192649983008c6834cb7804639e21aec02306b931de01190f098e3008c70c4c678046393260fc02322012fae01193c69753008c98a4b9d80464d825cbc02326cd2e4e01191aa96ff008c8e94a7f804642d2537c023229929660118fa6946f008c7ec4033804600ca22dc02308b5200e2f6824310051dee3c2877a9007200c3424a0582a64cca4fbc8371111200e88788031eb5271e07d9016926b10dc79248d38a06492a44cc65d2589219632182cd1b8a171a41fc24326460042048c09121f6011c0d2483d8ace191a41bc02321b520462fd8f58900f144c34248038ac647823fecb0b26dd1fde2fd924a8fd7066c0b881d08fc70dfc8d6409580464be412180110b92190ca0580948f9f037c72747c59c3619aa3bec77d0f891f361e48eb88f7b422430c47bb9a624dbc28188648f73389474185311cfd085610882148f6335f41188d768f5337446c647a3828604f46a5479d89a20f9a3cac64d0ba211ba3c8c48123051e3e2fd913688b311647c14771938e0cec56e424d86ae4d8c12647698c9a193c53f4745a40a233a396c3dd211d0dae1b5938085170a2c1ae913482970d8c0a5472387e61e422d7c5af1aad1c5638a816302be35c238ac00302ba34322d7cd0102ce057467644f184d626e2275c07b0005119e033806d19f10e962758423074911965a0829f185d0de6035806700da345a1b6cb3b0ff90d0632382c988ce119401942b3980a0ccc5c142958fc650342b740ff8e9e03fa094c64d239d03062ab80c11372090c7ad84f0818326e44e7824320da1c8c4e683410ca60a5444485cf0cfa1f1438a80c128160b24159812913b23f344ce42b393720a541bc40c193720a5444482b30e461cfc0088243100e200c1b680c106520cb416a82d302b20f949fd808304120652159c5f109e10a5639189b90486190c194940b0e5a0db474e82950566172497c85af0c551cfe008842511111c8e4dc8243059a0ca419f906d0aae222439185cf1f0e441a396c61509e3155c4dc8379802226e44e782431d3a155c37585cf133a0a9430d879706f23e142fd906d22be273416692a50cca463c8cf84f11f050de64e78e9d13721cbc4ce82a50dd610942e7855700ea200c4ec872d07ca0de4883864d08dd1cbe1708195034a036c828472d8dd6155c1218209040e4d849c28033231e43a408093bc86f326e4396863f0592191419b83330e46273444485cf0022090c397832d067e371414a8379270e3d6c4ec8e9d0caa267410882a505ca186c34d87168e772224362801086f30de4398c4ad095d1cbe19b833313aa0b5431f864507b2051c1918739225a38e4836915f0f861d6c25491850996275a396c72311120044121918f0652502c14a836d09d2195c7c186468e470044121931f0cb60b3495284f11f06463a2f5d0e3066617aa38dc0bd07cd1c26220862a8e0b120408b469981d61a6403146ff80e634ca37ec0a91b591a063408fa48df3117c25446f7814e23dc08689368deb1a1c6df868880c700e4066813f00c51bce1608ee28de304cc0ce8e4284df01ac137904a83bf0e9c0ef46ef819a031468446eb84863d8a33fc6510a0a19fa373c6e7098212ec5be46e7926212cc49646db84ea176c80845cd8cbe0e5c2e683c68dab10dc31046d3896a3f9a367c5fb22891b36326866c8d97154c83846c5884a0f9a361c4b914451b067f094151446041c5c346bb804e044a359c4fb022d046e017801f02351a4e09781028d033ba49574631818a4862313c627276604240838b848c4f25cc47c810d1271183e0db892884c70b1413145f585e212aa2f5c33b13ed146e28d8c19146206d44c145e78bda4fba2e6c5250c61170e19984208b7b4d8c7ee438d8ca20e320b0c4ff02c10526168814884a3062412845bb8342446a2d7c0dd1fb5167629e94068b370ae4132459988322262075c15d01d5165e32f93dc8b2b019c929459381ba41422c5c3651c6916160748ed48b07108c5d4457f8ab24ce2182c0d920a10bfe0258ff0845b00bc01882ff026602ec1e1822c85ff0bfc18283a08af303249634575833219e491043ad875a0f3c6e14545917e3c72296c2910455146e28d81b7037e280228dd27f12ad143e1bb8ec48a1b1d4c2e7869b26dd13be922831a898f141482244a18ce6390a111cdb7095507ee11181fa892b44b419544778cc24ccc1668363226111be8e6866c885f10ac307442194de018449a4407897240c2201c4bb1b450fbe88c800d21210f8e314838887bf043423a43a7874e32e42ef8cbc874f174c2ec8cb483bf32ec66085d1197d010611781df04aa03240208692872b198c255438d8aa6177c2bc434f8b9617141478610869b475430c424f8a9a410211ec23d049e33921a1c55521190c3606f81d8861712ac0799372860708ac1488328823301342408fcb0231015618982cd06a20152180c30b061a0a4424a42f79c5a04ec6e342ef86662452126c357049a4d2a175c52126950ba63cd877720e10abe25984c112390a3609d818920f50a2e1ae93811c310a0e2c4923484ff197428d82778c0a1a12126c385070636fc343423d80ee093c6e082551b9908eea04823b02120434499423b92da041c5bf42398bda) (ReplayFast.packedGroup 6 0x3b5218ec5552805079618e81e509aa1bda177c33505dd13567ff864f0cd61ecc3bf850f21763c1427e8bf1087213544c44bf1930210dc4b1450f8c9e19ac3d9869b09fa242421c850e8def13f418e87e1120207940ad864f0cd61ed43ba87b30d36254c21c86210c320a6c15385d50a723f440c6902683cb0c740f29012863b13f418e8bf103ca2ffc327866b0f6a1dd403086f714d52ffe327866b0f6a1dd45cc93c116e92fc618e806114c50c761998c0509fe0794327866b0cd21ecc3bf87ad0e9e370c85d831d1802155433184cf08863ca46068d9702162ffc2198bf0981b452407a8e65236615ba600c4f91802305c2f08c0c9b872a1c27c8f26980b079427f83330c9e301427c8dc2939f0ccc82246f7837e487453241e58dee07944e78333208a2d6e199806116b127ee2e7909113c1273e327866b0f5a1d3c4fd89cf125213ec5ad8d7309ea2d724fdc4fb13f20cec79c8fe709ea27ea2f5cf3913f10796327866b0f6a1dd40f28333066e239419b85eb2782275a5afc33316b30cdc4ce41e58c9e19ac76a87b50eea3c5c4e78b5f125207945ac4f17867601844744a8591d20cec49446f789fa193c33587b50eea19a418e84ff0dee41642678a850b4220e42b68f16a0b31bdc334831d09fe193c33587b50eea16847318229099e3a047558231150b0ccc5428a8b278223fa37bc669063a13fc32786f709f2133c2d088390ada3c5c7938a869e2f3cbc31491de8def1684334831d09fe193c33587ad0e9e398c1148f1709f232cc37b8f27099e3a046cb8eab05ae2d861088b609e4f240453191d715111bde5438c010dee08447534f1789fe04148a48b19099e399427c8f271e2e1bdc7f393a8a08b0cdc4725043a4a21d4a81fc337066627325fec5d326a23ac49a390f30c311bde5f883dd17f9029e37b80a712e140f621c80129b8725648eb8c109843466c6104cdb8a4e336a697c339202131de05f8c769a0f15546e1436186c2341a0f4c1e91a5d16ee07085ba88cf01a4233427182fa11fc08b404184e2010210cc0cf043101762ef805ca07716849554c77816631da2c5c0bb0b15064e0699432800f064c0034053a6c6014a2cad28b0b292b8e19c8ae29c770cdc71d89d6a06b4e4419a902f897213144a7502d8b9e1f1223dc647073a11ec732501f897213144ba457980ce15e280ec4b9098a25c280dc4bf098a135280ac5d30f321f0c8a1861a96ff0d9c1b28b7e949f293c9b64a8594ca0ccc5424dc1a26a14941ae4afb9b822bec8ec501392b20ccc49b500f8cc60d5c13b93171995402e7f3853521ba48227ffc5d3277d3fc614393689fc3294c1518a8697af2f5c323421f86ae087a7efc33b1349346e19d8d1a9fbb0cf456c4fa586763e944db4fdb867623da4f8c33b13e139660db85389bf32e6425a8b829bb344cc19d8e5882071904321863b020635660d581a90d11340e29390ac975337642cd428b8b2e0a2c05481cb175133be6ac8cef1a0637e27ecc3672701266e19d833913353f367e18fc993360ce44ce4fc386763ef27e0c99d1f7b0cf45264fb3805e11849b94faf97c212d45e74fa7838e0e1c0d681a9094d15d620b8574943312f450c4fa586724b927cfc2b919a93e766ec82649c9b39347274f9181b2099a7c5c65d1ecb0c6c1264f538636462a669c65d06ae2ccc27a934b0d0e069c6694f3381ba1392741d073171d1dc63b88e83067a2772789c10d00053c4633493549dab298c767c33b13413b1600b89b89bbb48146ee411581ea0452695ccb71a553ace12492ec9d3b0b348924e938066331c59d45f988c6302a1b4c3690bf2499a6f3c3b51bcd3a0e19c87709cf30b348cd4e4f95b20cf403c89d89c9b0ce419d80791385391e25c8c75098625c271acb7508420f745c74e2b8cde1eb43a7870d224e0b621cdc39b256d388e05d80a9058537766ee82269c4329c419d89ae9c33431c18f4de78aaa0edc6be4de5863e0c3a6f1c55727290266902809895172a2c1998a6a9bbb0a141324c0b8cce302a58ccb191eb9075e07681d693570cec4d54dd989ca099a6e8c3b71b9b2fac9244dc59b2e04fc7224dc38ab21a026e0c33323b1023600d808c9b7f115c2574dad8cd2133a6d5c0a9015a14a205bc2cd06a201e405b4da5859a0d4405bd0c722da44b405b4d8d93660cec53a44599f9201e422c4d7d88b633226bbc46d13f10d7e1af83611a89355e53a83331521355609d8dd69a9b192c2828fd09a97491421588849a6707ac8b64d27859a0d4489890c69a470d441c24495892a0c42303c42b1995181630386051a89347e5f586469a1b0cec2104d098aba500a2ffc5fd0bfe3512683c2cd034e0caa680c2cd09fe0ca419584f7240a33e689683108f830e843e04ced86ae1984922888526b245b2674c65f0a421a22672d1870d0d3386281821e99bf02b405e81d099bb053c65b4cdb8a4a351237ac37f0de90fde66d83f707e60fc469143f79e260fdc6934cdb9a523c941fa8f1484ef197c29282768a1f143c3104cd9835212ba66bc26504d2036c1624cd586ae4d8c99e828b8b2e0a2a669cdb702b20b549a64cd181b6023a37fc0791371008e01186fe8683008c1a042c980460b22126c02304990db6011836c8b4b008c2d242ff80460bfa37ac0230de9333e0118dd887df008c1f740f7804603da092c0230249)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6421a9231102e173c3758297084209ac0098077172a10043b4c3ab20751b6e36d9133097e1b6c8a2882f0b421da433687b50eea43e427b86db226629e44d38433265235342818cfd136529e619d86da905f3b9436d9133049613ec87c836f097e3ff433891370f661ed453c882f133e2a0434d877527724ca49b78621036206e420b8b9ea26f1b6c772913321f2092c1b79137228b0cec4d151378c9e19b43da87750f661a6c19d8801135e10dc38c87c50c4248742ed827501a60634808513389f6346619d89a88db713ec772824b21f20dbc68c8a6b105226745308a650ce2193c21987b51fa21dd428193b9035e06c40dc86db14e2166c27b88cd14d20c946a68fc514e91b6e33887b50eea10cc40b86db0f89432e2f68f629dcb3f3403088e2966f0d5c0ee4ad797322b5c5b78435166d34461008d109d033a0411a8ee4824b073c09245138aae44bc9fb85ed240e1c24868835d0a26432a6efc3050392073c1be856f1bbe381a898c8e3097a346e68d92f2a25712e45c15127897e2e62890c4c511c7448419d833911c5448648a833d11c9446e25f8b6ea2230cf419d8ad695a30cf419d8ad085d7197c1754a2da0e628b2887c43518a9440647d89e110f2288a87fc4331421147628e8d44a1f307940d289b921ef4fd40248194a1eb198c66243dfa0e60f7c53450f3934e41cc4d250db8bda436a878ca9320e62a52871c78926de335e1ec90e2844348141108cd6a1d3161c256918ca1c7173c8c64c7b98fe16d45e48c7b20e22a92575d20515d5437604793cd0ff1436e8c690d10c561edc93450d18c463e4c8c650cfa6ae0dec19450c5897241ca861d2ed06c6198485b84992699430631183ac8683331c1a044998cc2470424c831084c701cc03780a50162098a85fd3f70c0142f67998266a17325f41ee8966a16f060c1928686a16b21a493785c8a1633e0c89684a8a157107c20e868a94bb26c454e807b14b924f67e3893ca13b0a8412c4f5ba65641647c1480384863d6c401460397f230a41ee8c128c03180c3008d449983336c6604c738ede1e643dd4bb598e610dc61c435b86b62ed250cc8f10986286284dc5d107ba10dc2d9477b87ba48fc3bd90baa12f37f496090ba8ff333443fc862a9b9b37341c347fd8ffa4872585c4390a662c2c30f509588be4a126b3c439086a282a3e5ccf51ace000a020c0410f953d6e31d8f5a8933118c24c90170d1103de01980f701e612a2849d07318753ffe1f393371ffd423e09285c6a08b10ac1a74a03a08a280c0df8a34a11b4f34384505fa0e62c1a619cc351a9a30ca501c95b208a280a82cc0bb0492502a453cdbb114e06a4195504790d243642e24f3f9e7e23e2642c565106e32140398e76a07f40fc71e4e3188c24bea63fcc7f208e38c2606c64518193eae05580ad0c21321618c88370b7e02c47d54c7f991231fc6424f7f9efe32b2826d3f304c941160db81b518393cfe4c381bb12b53cf679f83cd1e7940fe1e48e3e9fff18043454cd98c7e19140d68cd89f57158c73b8fab0c213c7e5f2866c92bf257c0308a949e13375c78482df1d513aee7ff84a89d3f3a7c75d4ef39e3e3502778cef307a60f547785029834e129a51bc5190a2a28da02ec6550422017279bcc051589339e79f83d11e6d16062c08ce6a04f405c2534d6b842223ca02ec3dd00b935766af83c919ea000c6b5815f1ab94096434926f23193e869498da1079236a26cfd41323a2367a6b5cd6b079235b210bcfa1042e111a809d391163a12ec4914fff817a408a7fecffd086610e454d4ffd95723e0621a8a969e0346d46f84efb9e020f3477d479f81da1e7a677c55b0add16be2d7823119dd3ce62e98a9e9e3f0f541e68d3692c33c7c4c2843512c13c9e92182831ec53c7e219843912c93c5e755813d1b8d3ae696b8f1e9d3f0f541e98eb89d1b3a941e68ea8800b00142e34e778b8e172403a88369cdb39b411882331ced39b674f82351cd9372e74883cd1d191ea66e582330f51372e6c381371b953c162a5909e9de73bcc7804ebb9d760f447644bff97fe390a76fc56d0a893b5606390249af30f3c6bc4ec39d860f347644ec19dc20f2476f4e8b89ce191a73fcebb07923b0a6e6c0ab0176074a2d6c25b0b59370e20d91f88f9b1f341e883cd1d691f363e68ec0981f038c895434d8ba60d322a2c545117e4a32606c6430751301654e83dd1565300e2198c60980317448264bff87a238f25f8c2890c192ece0b58400976339fc1188ea885d30ba49b74697998e37321c9c3930d2d113625f93b9089a3e025adc4b90f892d4621484a695f310dc9b7921d1a6218842ed8275031a40a2542c5530bbe41c2500d0fd14fe3a2c6a2493da2d21a2a26ac5d32461002600a800883cb24f454281e509aa24f427e833312af12fc498493d898a079226ac1e509fe40ba0f2c1e516a2079426a85c312ad135649e84d503ca3434500493d83ca170a26ac1e508420ccc0f284210c9e13fc60191d709f2303a0f2c1e509aa24f4199892695c72be45718b4489ab2d6c26a81e5207d2d6e26a81e51e6a2d1226ac1e509aa2d6c1998b4696b7135427e86710f6a1dd40f2833327822d3226ac1e509fe2d145d8867102161eb407f8ffd09f22eca0f2c4d503ca2a164e78a8489ab13540f28b5a8def0ccc4ce450f88722cda26ac1e500c2) (ReplayFast.packedGroup 6 0x108433490dd00f62a147ee407b96f22b845d2807b04220c6c68a41b1843206c4327816d0b42398c11490f906de12e433587ad0f6a1d0c3a787750676175c4d189a9076210cc43c847527724ca42008339021e4c722ebc36f10020ce419d89c113760ec42eb4801857239c47d48e6c8a27155c2f685130b8a0ae439284f50b1b0d5c7ff41b1897243e410c816d0c9e19ac3d6833b0e9e168473182290cd213d40d882b914f2268c1d890f283630ce44df83b1137505b60b689f1043205b40d890e1170506c6327821902da06c45ba912b0cd60ec43d6874f014e11d20d8c16d03620cec4ee82cb0c9e19b43d6874f09ea28a422887a50aa215bc1d584b908d906c632781b1067605b45cc8b9516e906c6327816d133643e41b78a41146627744d7866d096a0b2c3d987ab06721dfc38981b1147608443658a8505ca173c52481b3867e44d20d8c9dd142228cc2aa856f075644ca0b6c99b043205b40d881b310020cec5a38421067613d45a5845107ba16346878b4e900327bc4f284f513d211441ee858d1a1e27b22c6c5550ade0eac25c8e9b0ed506c60b68219036206ce56b8b48836306c40b6833b169a446c5a384b50ce21eb43a18437150106c60b6866913ca27ac25a84370ce2446c40b87ad052e1d0c59f416d82da0cec10c81b10c9e06ca0d8c16d0c9e19b43d6833b03621ecc3bf874f133616344d18a0f217628342aa84f50ade28241d590c48b1b05b4327833b0362266c2c684f5144e1ef68eb88f48f77174c2eac31b229516360b6864f0cda0ce419d81b10f661a6c87c85d5265a13544e541b18c9e05b40d8833b043206ce50385d51c6506c60b6864f0cda0cec3d9869b0efe266c0d889a31416283c25a90bb141a110c38c922f1cd6140c2e785d30b1a1a1450a41b182da193c336833b0f6a1dd43d9869b21f20dbc0d888010db612d49b786d5243a34c457c841704ea034c0d98d2e836305b4327833b0432266c87c836f0cd20ce40d883ab0baa27049e585d7867244ca2eac66d03731eb43a191268363193c336833b0f6a1dd43d9869b0efe43e495481b1146228e425a84370ade265431d87bb148906c685d8a2f096a4dbc2b78d310b9e300431d83570a061a320b6c64f0cda1ecc34d899b21f20dbc2108e270f7a06c484b816d13a2275c4ec843726de4edc25a8fd10b9e234c4f0416d9336108487c836f0c9e19b471387bd0362425c3368219067a19a49c68ad90aaa05b41d5856e82db1ed43ba87ad0e9e1d0c23a816902da06e45b784390a7106e621a8400836310843da87750f661a6c414899d0db6299419e84b526de1b5490e85d50bae06e40d890108f7b1ef433492aa8f7b43e4713899b0842193c33687b30d361eb43a183ab0f7a425c66989d1086a12e43e284d507f2451e2e789e127de2752669c3ab0cda266c10c833d0f5a1d3c56c8cd3097213d48a64cd38cda0cf43d687b30d361d0c87c91270842334c26a8ae095b319b43d6874316e2449c56c47bd8c9e19b43d58f850f661a6c1b78829133a0cf49968a7511662e9c59a85d3068a0d1c3de4e278432193c33687ad0e862dac8938d1a93e327c45a94ad78676279a4dfcd1b06760ce427a89be93372b5c10c86691c4e0b9c8a389f115ae389c10c866905ce069487b899aa28f110c7938a61169a39ac5a94e279c4e069456b90f71f49389e0d286690b52201c7139146900f09fc2fd865d0d9e201c9344ad7834a43dc56b439388260e4a56bc7710432453c898899b84323c9c56b844313360cec19c8e6b13812b5e334938d0ee2110c7e08e6b15ad453e0d290f7043244c48a7864f0cda1eb410c81a507560ce427a874f1a360cec4dfd073137d453e32781a5228f43dc8a3514d96d641cc5b65147843206941d5866d0f5a44c43a784f51a3641cc89bcad5067a27521efc4f507bd446e7d2882fa5ca2b3236dcd1914d5086633490f91dca08642cd92430db61b6615c8a788433086427d86d9105e12fc19d89ea905f1b6410c84fb223612fc417511b8db23b9410c84fb097e446a5cfc437173d446e327866d0f5a1d0c88d9127886a2e7e3348b9e8db31b64772866925560edc826924309f6110c10c86db224e39ac19d8a109cd710e440b8235046639aa893c2190db213ec417c33b14151b6633887ad0e863b9487c866925560eac10c86db09f60dbc893882f0ce21ed43ba87ad0e86092c36c482f8cd22f7421a882ea24f19a477292ab0756086436d90f904960dbc89391338ce21ed43ba87ad0e861b662268433265210040c6805b00c20cec36c512789f63b9410c86710f5a446c3278743224e0a5c21a8f0ea24f19a459f843522370cec519421989f608645a389cd169a11340db8926950319a45a9882f905e205a10cc4fb0db643e477286690c9e19b43d6874304322a0488d8669224e10d45cfcf0f105f0a5c59f42198db643e47728669150220bc327866d0f6a1dd43d9869b0db643e41b7821913ba2744402806115f10866772866925560edc8269243075613ec221882f0c9e19b43da87750db62e7c5ba886108721c6439b8539031a104c0db805b102e086411a8e6a973f20bc3278b958cd24aac1d5866d0f5a1d0c226843317652cfe1358077167e1002417c64f0cda13ec36d8ee521f219a44178a818b360ae49218a79863639c2417cb6f0f661a6c3d687430cd2)) (q (ReplayFast.packedGroup 6 0x475c57c421997962f9c5df8bdd17de4e9c5ea41ff80f601dc0f286690ed206ce289807780f600944ca807700f619a41ef8f270b5205b62ab90e90f1d01de00481a5075620bc334807b07be05b403b8009034a0eac41789950cd201ec1ef8f2702da192c833866905ce16a410c90e9067207fa0b6cb5306722bba03bcfaf17c22f0c0d98670801301ec27f807b02da09dc0f2864f08a600241ab83b3052e01da1d9c3b304d501de23785cf226900262298009105e05b413b86150c9e19a495586150cda1ecc34d87ad0e860eac22a80771ffa18642008f391531115630a866d0f661a6c13582971ffa1882229c64f00f600240b6827703ca265433687ad0eb6114c7cf8aa715862a6c55884512681114e03d8009105e09dc4ca8669002e2a9c5618ac915362ac49d38ab8876705fc947427780f600940b6c82f00f605b403c4219a71a094a0b6c16d043106e619c81b884a71eb43a78d99229a06cc469416d932a193c334807b02da20bc33681a50756002427f825322f60ce45388a65036629aa129c7ad0e9e43c41298a5b067206cc52b42538f5a1d3c6cc81b314e108660048a4e83ff155c3c781ff03662c1c58984391a9907fe3318b09205a167a0dccb2f161e2c942198d4d1681002603d84ff00f623d432781b90cda13f43d68743001216340ff9127097e30d20ffc4b9001106e62c6800900f613f47234009937e07942c681b90ade190c31d855522c223d40dc856f0aaa1544129864f0cd61ecc3bf87ad0f0a26fc2c6800918f631fc11b883108dd0026327866b0f5a086416581b90ade15443d28555132a26fc03d825309fa114444b8009188a425c621400988aa114c32782cb0cd61ed43ba87b30d361eb43a787430e1a19a413b83b308d60b640ff921d0daa4dbc6989165031a176c0044897991e425c646427788ea0b5c18d8e7a8373094c03d89bf03ca23d4327866b09fa1eb43a1858d037209dc8938c39186a425c1ab871919c230da13bc07b137e07940dc83ab04a6265447a8c950c9e19ac3d6874f20e6266c62288970cbe425c621835b04ee33024cdc64f0cd61eb412988f50e86163489341b984a6265403d89bf11ea193c27e858d0cd61eb43a181b9224e30fc61a8439186506e61d5866b0f5a1e143a7846d20e618cc0dc8c4518964d449c790ae837306e4335425380f626fc0f288f50432265427e858d0c9e19ac3d682cb04a60eac2b785510c8618ec2aa87a522c2193c33587b30efe266c2288c89138230ea4cdcca119362a1464b42538c9e19ac3d687850eb61d3c1b7824b02b6275c4cd835713ca320463583dd04a5279643c907312f5275e8498c469337193c33587ad0e9e266c3da87750e86270443c847520e6043c64881db265211344e8caf10801270663a90d518d526fe03d802511e9266e65090731911265627c807a91eb01ec743807b0b1a13f40d283ab0432265427c88f4932b0ce48bd48f58c9e19ac19c87ad0e9e23d44ca81b320be2c124cacb1b20e62c9247ad3d3162d163603d86690b1a00940f2876985721b6666a80168b1b01ec3348e8707bf06940b6801709f2436a10cc07b09fe086421086d900f6193c2c684fd09f24e2c33587ad0e9e0f7c3348b7516d62db484b90730ed22dc21efc66b0f5a1d3c3a1866925560f7c1d58b9f11a73a0c5c1482f89fa01ea400cb8301022e1a36cc07b04320794334858d1e86175e00b817f0361163610c85139d0e01ea1efcb7d16de0ec46cc421987be0864334807b004a3c9c1608a7887bf19a42ab807b002e17b40d285c50732483a10cc1a50756193c03d866909fa08640b684ff17062dac5be81b30cd9086603d84fd0cd211a49c6866900f611a40b684fd034a0eac327866b0f5a1d3c83984f9171e45345c481b38f661a6c3d6874321c505b62ab81a5002e13e42f690d10b8a45ac392858c80f705b410c807b1cc6144c0d985a121f20f7c4d241b3867606ca1efc2b907bd144e10c807b1a3506ce0b6821900f6398c87c8a670a26346a03dc1b3043201ec0b685a11cc608a487c86690bae0ae419d8a79133d175e0d9807b1f4906ce03d816d14c2086473190f90a2620ba0d8c357119901ee10c81b10c9e05b42d0807b271619ac3d687b30f561ed43a7877f0e261dd40d981a5075643dc23a846d20e618cc31b91370bae275c4ec89d1133a4ca410890710bce0b9433c89e08baf44445688169089906ce327821902da16840d8807b271619ac3d9877f084206cc4eb89d913a226742a98a8520e24ddc8a341b38c9e43e410c816d0b42398c0d8807b271619ac3d6874303663d0c03b851314ca2afc5354513857216841efc2290cd229e20d9cfbd08423f741ef864f0cd61eac38987b30efe1eb43a782110aa641c42e785d70b9e11b431b81b305c90f7e210864f0cd61ecc3bf833d1c9e2a14570407b843206c40b690f900f61b640d283ab0a2643dc4f0913107be419a36cc99d0b422764108864f084212e433587b30efe1b2c1c689fa80f708640d8864f00f606941d590f7226219ac1efc7ad0e9e41cc27a913680f706c432784b90cd61eb43a7807b14ca0ec41ef407b82da06c410c84b90c9e19ac3d6874f0f661dfc21085a100f61b6498986ca8db32dc41d8823b08e9175e1d5856f0c76455203dd0f902da06c410c8e630972168411486690db2193c33587b30efe) (ReplayFast.packedGroup 6 0x135e92288850cc20d649f2916d059a431c11f8db7230e135c12984948ed3145c3fb4745848633cc95845f78b363d0c1ab823f119a4e7453785f7215645aa347c6690bb7197c7b245d7863625da2cfcc1f02aa0cb22c6c33b1365146e1708195192a01bc0438513183e1cfc321883702a2463a289c243107e0cb476b842519b911de19d8a1488d70ce419d89ca87bf176491843b3897e4ca21b0c33914a50a4618d838284c708ac1488382849300b40ac40418012010403b83b30aaa15bc2d0826304923a141da8beb0aaa4922124c0770aaa0ecc2b780090cca168402082cd233e449423d8049032a09a4135823f052e1f3c16280a904924ccc4ff8363059a467c3328f83216e162424c4249889e1994166912504920eac1ef84f9182a13f40a3836087bf19c43d6874f1aed0ece03b8009024201dc1d9866900820c7c1ef92e300110f7e2d081a5100e133c2218d5b05820c7c7948e811ff90ece02080770b4211ac1ef83b3001111ae020903508d50ece1d98adb273e2bfc9858a4f26a23ac41d8939b06e22bca235c00900ee01040d283ab076719c43d6874f0766113c0f9439b8d360e6a22acc27184230ba03bc00900ee01043348341863e0d02229c12f0601052e330814a844308846ee43df92de40bc80e901f13c64e421d9c46d273d01de03b83a58cd2005c2d4439ba4621dac173c5cf1e990b3e1b192671ebe339203bc00900ee0b3c33083631a010b3e167804120d90b3e00482cf00820b9a1a0c66106c61d1497642e785ce419a03bc077008212e44fc407780120d0403b850103c3148496a407780820d040ea8e6300ee0b3c6ee8669063e045c0048667119e0cfc26781e11b2e3914804823b0bbe146a1a0c66900820c7c00484f508ee002416780410ce20b9e3d687ab0f0a3e14404906d1cf23762167c1a521ee01da13bc5c5074a1a3203bc9b9008319a403b8341001201ec6a5888500ee010433483df04ee356c1d98bf10aaa0b3c15b856f20a20e6a167cd4b110a0b3c5f8427787be002433482e70b4209dc7a143df801202e403dc0770cd201ec1a0c4fd09fe356a03dc07b00ee12c4004866905ce0ae415b92ab20a209a403983411ab60e6c0ff434189f601dc03d82e705720a5c0208249a03a25bc59a901e83ff115c1da8c0b03670edc1da869680f701ec27f807b0082002433482e704ca0924039855503fe40ea03dc0770cd201ec1a08077001219a46ad826b06a20e0c6ef838680f713f46ad4077801201dc1ef807b0cd206cc15b8d4b0cc2431c0a78cc304990f7e03d84ff0cd201ec00b8009008201dc95584fd07560a5c16690c727d2051c2d4919f089e0d8633887ad0e9e1d6c2368361102e2ed421a9351187d0d866408c3b1f1a31aa0d9c07b008201e427e807b80ee002403d855505ce0adc2b7905104d201cc1cd81b3110a49141b0882c873709a403985550ade07fe74283de836701ec2aa856f00ee0eac00486650b4201047e582cd0c8e113c0ff829703660e0433887ad0e9e11b41cd8453067644049a88a1c88a72004210439b954e01844b842e780f6155402082e7001101ee03b866907360104229800900f60b341a890550c76492203dc45300f60022229c0770cd20d041cdc2b90b510d0603b8041001245b4731935680ef002403b855507660d04135856f010e13fc1cd434180820d041d9c00900ee15541d9826504d615bc912804907360f7e1da82411af90e6e1cd83b8876700240208077059f155417341fb859e07ea173c2cd13fe369203bc07709fe0b9a1a0c009257a01e2124c4fb04d6092431d856f0b2641449ea85a885cf00240dc800900ee01ee33382cd06a2431c57584f719f101de334807b00ee09ac2eb85a880ef01dc020807900f509de1a882490c7615bc18288cd0b5101ee03b8041001219a403d42538a42491203dc66700f609ac124d16d048205248818351059a377424a83110682012404192ab0ec6233203dc6670292431c8b6910306a20b343478311022e44b422f89ff268a331c12480ab011e159c028407780ee4af4004407780f600242b7864306a213d403b838284330b344ff407b80f619a42d4407795d601da03dc041001219a405c8017211a41447a18567008219a400480b9002e13d433393b1059a3d6c323404180124fdc0d2855700820ed46e840418cd201ec6ad804083730d441c14041808200943978041801201042d081a500f60eac10c84f906a2431c0ba8387052e4d6c934918d0d9e173c33887b304a61a6c30d81b8843319942ab81ff8a020b3474590c6808301ec33485a907be140404880090aae06949d88099208e133c16d8351218e13a48c686250c4639b47618efb1b963cf40208ef280f713ec03d41b3a18e348c0e4937080f713d4004807b09fa19a41668351218e44b42ab81a50b523f2c8cf93af26e2162405e93790b8901ee2d085571cc6026400484fd09ea01de1668351218e44b4944400980f613fc03d807703fe06cc00481e5192a19a41ab83b326c60ac410c8cdb2695086632e85a880130024417866905ce002403b882f03fe01ec0f284f904320dbc0ad86710f5a1ecc3d587b50e9e1e1434d8f850eea09dc2298b35268e3ac42e98273033245f430c834901ae102438e80a288a72f845e78b57178621fc5ec85e115f109de2108bc910ee2ef49828bd317b6))) (q (q (ReplayFast.packedGroup 6 0x13f427d87d1079613f41d8833b14250f2e10d84fd09f61f4419d88f9022e189c2b68402871f1a4433a8659005e1184254819d225204ca10dc5a709f6398c2d093c309fa153c312821b060a39cc86c826b071e29cc73683cf0c110e3e1c78aa913622974789438f89be39b430482011af20f2c4e4822f1b15086e2b785590d220eb203fc38f07ea086c914807e8e3700749a446cf80d6442a1a7cd791d85091e11c8078848b045c56586c11b2d08e61228239059a431c1a880550aae005c12385c50c4a0e1c0cd89ff272a0562123c245218e13a49f2872522da091c1a8871b059a3e0c8cf8ad908f909169f2824527d21e9486384e902ae139c1a882cd0aae467c8c6834f1f564d6c57e424586a2431c9f2916d048a091c02a881702f213f427f817702ea0e1c161935b23f21b3c020900704160f9c027918d17b226647d54bd9a2da091c9f282cd0bf62b6486146cf8aae0b34367900704160f9c027899915b2430c1a74999a1d2133c1d646cf834a49a42d489e51ab6133c3678e5f1b6236ac09f8f75130e48e44cc4817a18e4f941a88bd902b2006c1668c6f1f0600bc40b80550b512f667118ef48fbf39543ef4bd5a0ce1eb43c2875b0a0a0f749649241230a0cfc319814723ce0cb2397c0250e5d2f4e32b814d0b462f3e1ab8ba90d0e4d2c5e48bf101560a3c1c3826702fe3e625e4cba919c92f1632b831304992ef60fe8040975300943a24ba583ca4cc409447398cca379c74e44df9b960f5426f4715964a0a7c558447d82561c948f083e7017a07742d380170b4221a493d912d1f06465a095c1dd0b4221a423e87390ada15a438a9007167a08748f083e7017a0cac322863f0a8a0eb409584ae8e2b169c18d87150e7207742d3801700ae07945d284e51769096e312825b1ec52e9638a805703ca169c0ee8017015602a405683e7005e1f3612191048e2b1ce42b685a110d2169c38a80ad07ce0fac392831b0a8a188c76b47158e7215a42b681dd08fa169c00b85a110d201d42728ba5200e08741f683e7017e02f4212908f20fe012c2a2862b23ee1c543e689f3147a08444d84ba58e7215b42d088690b4e2e9418b854503ba169c00b84e50c524be496f4ba583ba169c00b92f70f9e0ae446685c11dda18ac2a5904095df0c6c52e8aee8e7332cc0d281dd24d202f41cc933708fa16844348b9700360cac322863f25e111f62d380170b4221a48968739196606949349337017a05647e5847d094d1ce62b48ba5175200bc0ac80a909ca2ed439c8f5c976b1bac121862504cd2ea639d83ec974b401c59e932507cd2e7e104820700652e6e18a865b063d1bde37b89a083bb07747ae84e10ef12e5654088cc971303642724b7d8b4221a217cc2930b120be25b8c06d081a412a5b7c5690c8d06d60698255219206d41544b419b76060a275c5a709fa01e427580170ad217b41ab85c509f2401c10e83e70f6e481a275c4fd00f2169c27585ed002d13ae27c85a709fa01e400b918d09d61a2a289c3570a261d1224ed18f0c8600421cdc7470735125e24b84c3097a2a8a24bc905096a2422173c49d092e07ba137c7ad0f561d6c7c282e6819303241374b3f81ea46ca48ccb3f168224625a7c1431d2a04f46a44b4d99c6354a5a0c2a5053e248259fc2a1053e2562597c0bf21512c6e72983c91cb52c5e43a82830c55239e6b588e696270c3405d80df05892c3e82c815926552c1e055910895e714b491a8fe495e335c409b8dbc8e2b1c541e68d5e95df34941e68d2895c3364c1e48d908f4f1e9c1c444139d4a104c75646138b82184a480c0a70d82176411d48fd921e23f4151890083f709040fd47158e2a381438a8cfb1ac12b6e9028227246e02ac7ce4ad9a40a3c2c194405180a215ba307c5d9066e1ff419d860e88a7199c5f5845300652b5e10483b725552b467658e611e061e4c6f94ac38ab6081c2b7445b8c823a1422d4abf816a49ca540cf911f3929e62828feb1fcd2846508853494b7186c8b9937494233fa47f346938cce284223cc6610ace11e20f4c1e9044d13ae39291e085a30b44349408f9246259c08b8627011e13ac47c4a4180f211aa51dc557000928c6027803291831414299c533118241d2028c051198d11e61db8479076a347a517ca8f066e26c24e4cb1d021a272250ac8e1067623fa17ec48b05f928461688bc4941f110c6d84a0da4b60fb2505c4bb10f10b3e16689e3059d27ee9808b9a93e3308c1998ba293db39bc60349eb985a0ccc5d548cf8cc2233a4f2cf7b180632ba4f1c2cd06c6458a4abc4c512ad275e73b85cb084a0032349c4630d25270605d80bd0c25233e1b188ce937f0544197499ba08a17124cace2b02162462303c35726364c5c9a586070d0d144e28992f892ef180476b496f8f6a1dd43d9869b0f5a1d0c8b28af891eb36ec09982d5065522667f987ab1f0a192c4598ed926a1225e21c8e5890cb0d5c3a248378b9e3d62418c31b00ad0b9e94182e724811b4e89b833b1eae44da0aec6d32412057429a45ef863617ba092c1c9024917be911916b00ae4a842f781cf0019030619b80c0905f007c39d482d8bda424240bc55d1991201e26884ac88d711ac997480189724e622fcc3571131158601785f883f715840fd44598c8a11623fbc0a51a5515d614085748f9f0ae45d447a599da431a3c7c32110c9) (ReplayFast.packedGroup 6 0xc343f5815b0a86382c75680f1000e3a9c1cc8b96823b06d471683d11d4603740b88dc7026e35fc3f18481009a063c8c5811c831f03740da8e2d02e2371c06481371afe1f8c8b881d282e306d4716819d031e408c0b8418f831e05c66bf842d028605c4755418f8d2606d471680dd07a23a8c68a804d061e063c03980751d2e3a9c8728037085a46c41cf430f885a0e5c746418f809a1f8c18740dd81ce10b406e8dc702e3124c74640dd81ba0f4475181b51c5a04dc6bf81711c16063c68a842d1d1a3a6403381270ada3abc7338e71244d03761e88ea31d3210b406e8617073f3abc0938e8c871703cc3c840dd87a23a8c06e8eab1e2e050c7dd8d7e81bb0f447518511036a38b406490cd1d5a10241e88ea31d3234542168e8d024e3abc13a838b0af203720dac1af03690e2e0cb84931b8d0bde1e88ea285cf0f347524257893e371a0f7c49109121f02071c4931d5503260648ea901c6039e1ea8eaa81c7038c06480ad01ce161c3f940e781c6032475480c3015a039c75681ef1d463e541cb85710b02124c6e3819704ae3a6406d80df1a2a38b417b8531071635fc02682e68717059c815821285cf02945ce4257814a095c68a80491739095e0648ea91d5e185c13a8ead0816030c056806724ba15d43b38ea10bca16ac19083e9247507be064819387a23aa2073c48d01c7032474640dd8ada399a064c0e31d3207bc064812d1cce03742b6923c81bb039c75780e31d32037468a81ef019218c431186b71e5e0384716839f025a399c05680ab0d72049c2c386911d5a3a8c249849110d218342d4838b0746371c75385ab09920fd42078b3f07c235fc977873c8193039c75780e11c5a037468a80e31d3202b405586a30d4a1a9c39386af073e1adc75582571afe1fbc75680c903263a8c31185870d2221a4306838b1d4e16ac1fa840f07c1064e24083971cc90326033923d0826064c0648ea11d2e15b473382e721911fbe35b8eab0a82188c22146b98d6e123475546b787a60f3c75181271d490e7e0c681890fde3ab46e38eab079e127c75242e782be0c9470542578d4a1abc12b8dd283df038471681b5828a3aac17b813f1afe124c07987912479039e173923d11aa3aac073848d1d59039e46a8eab05ce038c74c827501ba345401b806701c238b40618417031a1ae435b86af0dbe48f44bb900d01ce35fc0b38dd3053e0702073c0e11c5a063406e8d1500ce105c06180e31d3209d446a8eab05ce3a8c91e8977036a029402584931b8e1224248811103de039c019839f1d4e4504125900692ef038424982f691ab0b9c40bc3d31d4510561928e9685cf0b9c75284150e070f3c75541b580ce1adc38186b90d5e00dc74c8e711cce06d4806441581c238b420a87ef831a0624756848f1b8d10561738ea5082a038c74c827501ba345401b806701c238b406180a91c3a1a9c40b900d00c60bdc3f78d7f025e1e4240bc0e30a2315b473842e781c63a6413a80dd1a2a00dc03380e11c5a030c05680a5072e3ed4173848d092612247568dc705ee105c0c6900d022239c407381ef14610b9e05683971f6a3e5c0718e9904ea037468a803700ce03847168eab028a205c24f8dc705ce10447538f930a22168422142e783120e5c06180a5201a044473880e705ce28c240bc0e11c5a3aac0a280e31d3209d406e8d1500ce030c0548ead0a5e105c0c690eb25d2056c0af84d12162382a3f9cea91d1a0f447ca8ea28fdf38b417b813f204635fa3e8ce3f031237522e4d3b11585160e4d28a67020e2412187cbeb061d13c62d3801685bb0b747ce44318fde160c2e4417393e22e8c852817308620d5c00b443189e205cc218883082e72e8c0b990a4874f090c76b883f19e61fcc2128fab05bf3e6c7ce4173874e13c416f823f05620cb43e8817304cd1f461d384f105be0ac41c342df874e32e427887d1017a053c19584fd065a18fc65386fd048610e4306868709e20e9c0a7832d048610c47be84fd194e2f8c65d81df1d9a3d0416f8df5035613e47bc850519311f461d384f1102e1f4465a91630486190c00247d1902e1f4446a8cbb1972329c6f584f9193123561d384311ea5205e1d384f111aa332c05689770cbe33923e8c3a709e20f6441f84f9196a32641ee8c588c13194c28293a2874f32e4278843117c60cfc1a983571976194c3048cb5074e22cc3e3869b0fa228f427e922f194d1f4619d8ba28c13090c51d44318cce10c226fc07902ea2332218cba3214a13c42188cb9047232d416688d527d2181c27e8c991976329c9a18c5888630d4430a8ba30862233426f44319746137c166835122da32e490290c70cce052418881a3047205d421881591e0a02b412981f122d513c65d184df86722ce2201c0cd21d50fbe281840f1ee10e3e2a7838f09fa38e47d1837d075a3e8c6e783050ada13c21e5c4a5094e118c86b421b8b120a4c8fd400d843601042b684fb0a9e086c334800d039e4204092c801066640ba006c54f09fa086c02084fb079643043488031003e100c2c384290c4a19a41f7800d024a0e0c4fc4403a182161c21480410cd212e420183ef23be0496312820b15021af4092831e8807073c84043cb803200ac1dc86912181086e10d83cb0a9e15b41c790c08797086c27e83cb13be0cf456f820714e618942b685a115b63bc41198e9e8797)) (q (ReplayFast.packedGroup 6 0x10cc5d993b88317155c008820704124fe41f28032830b117c8cf417188a209ba0b5c4fb17322dd425f84ff02e219c43d68743089a10cc4ee816b07fa0f6427b8e35048641720b8c4ff0ee105a619b89dc82bf174c99f412d8422001a08ec07911c503ae15288fe818b4d6c06240e7a6f20472071c08704cd03467fe8f76819f2a8c030896a8193176c0f240c585860d7488e407d867229ca027cdc1215900e61fb8a9d04222f02003c04f007238b40658ea700da01f46bf80070192031475180d11d5a103c1e983d11d563aa4249841b0a9a371c22580e9032e038c3149037019e3a62068c0c51d46013c246824e818b01f46bf804f007238b40658ea700da001c06481271d5e10440628ea901a2039c24684931d5a371c0e180e9032e1b1c81c91af0bc61b3c357826d04ea3a8474b8e9906fe0afc125825d0e463452073c1d9018b013c064841b025a111a027c0391c5a013c746923d1d4a0f3c755854d02fe34540ad84430c5215b40da404f9d1a00e4716854b007238b4027819d0192074a04bd1bf02b1018e21586831e0d013e91e8dc705ce3aa4752804f1a2a1c0c062807d1afe03a40658ea7081a00e4716806d000e03242a68443278a3ab40cb80e3206d013e1738ea9007238b40bf8592807305c401c8ea9009e34540318ea30192025c82880cb1d4e0e5c27f815e812f061401c8ea90a6203540658ea7081e0634036807d1afe001c04b816921d5025e01c804f1a2a018c751804900de025c6e3817101d63abc13a80e71d3105c601c8e8c81d70e5c86c86630b22126c2d2409784da00e40c28ea90a6203540c680070192025c74c80eb0c2a05c481c86e3204207120b8c07d042635fa073c039009e34540318ea3009209ec07340eb80fa35fc01c81851d5214c406a80cb1d4e103c075409780fa35fc0c280391d5214c406a80cb1d4e103c04b80eb887a1d2c81c8212812f01f46bf80e9030a00e4754853101aa0634003829d038a1b8c81c81e680c7064c01cc039247a025c03180cb1d4e0614207818d00da070c7d880cd0145025e01c820280c700e40318dc70406124c91e406380fa35fc1098fb10d5240e4371809704da01f46bf8039030a063400380c900c648f420d80e3089614ac12b81c481c718a43118170807306140c6807d1afe001c0c580391b8e084c81c8fb10dc61aa4071826d012e07041b7818f00c5038e0c280391b8e01f46bf80e901963a9c207818d00da001c06690368073062c0658ea7030a103c0c6806d00fa35fc0038039019a03ac70580710346038c75584931d4a0e4414c900d08062dc4295872b078215c4078817b8b4e110a071c0cb1d4e0614207818d00da001c064852f02f6038c201429980e203241368d45083e3abc140827b082a3a82075c0cd00fa35fc0c580cb1d4e0614207818d00da001c269869901d61b5c36880a30dbe09b40e0825786de063e14c90991d31062e03e8d7f02b6059c2c98d14830b032c75381850316104475786b71d55062e0c28eab03161adc757418b80fa35fc1558d15018e063c7508281031606147558ead01963a9c03683cf20963a942c2825685570aac75181851d5603241ea83cf1d523a942c984fd21dd0aae0c2824f87a63aaa0c7cead035a03240c7841d17263a5c0c28eab01963a9c036807d1afe001c06683cf0d6e3a94757849f04f64f5c6e3418f83b20616756848d1d1a3ab40648f7281cf47ac74b404f80fa35fc0b3804e8197063c0c28e2d0196032407384ad09ea43ba0c2c0cb030a063e75482f7031e032e1ec8eab1d4e032c7558817025a03249f34203902e3aaa0bdc41b02f504b62b68e67000e032430a86290c463a647388eaf019e09d409686ab0d2a413c1558d15049647fa027c04f03b33aac065c3d51d51013e75483d11d46032c746804f091a3a9c75691b90d6240e40e1c07d1afe001c24982031b8d06d673380071d3239c49b2418f809e0b9c754841901ce093c716404f90d20e6406484ad09ea13dc87783b91d52013c2d180410b4227920c2c419049d039e03e8d7f019a039c35486e5030a056c0b38d150b2648f20c2c41901921114003852b0a82070c0c68eac81cf01f46bf84190192018c91e80e7088d057e1f983b90092345203ec1850d6601f203fc15f00fd061627e807c82f70f3c75241719d5e09d474c411d895a1292071c26d1a8903762158d4480fb0374751819301ba032403e40dd81c603748c140f18b52039e314851081c73f2c06ec0dd1d52039c06e8ea909020bda06ec0c9090601f6877923c800f03240da8e2d000e3aa403e8eab1e2e050c0ce8d7f21be199c06e81d91fea356c22b8c77208103760da8e2d000e152c754407d836a38b406480071d52153403e80ed03a501f60da8e2d000e3aa42a6844302b6037468a8037018a019c0038ea9036a38b430a82790c523abc74c827501c601f435686b50d2a0ab41b790570b760614a078eac81c7092c12a84eb1ccd03760da8e2d02fe001c75481b51c5a032406e81d30a9a3aac78b814301c635fa06ec1b51c5a06746e3813701e1001e1738007036a38b406e80f182f635fa071c0452105037609b814301c6371a003c3d11d4605c46e38007017a3c5c09b8d7f05ce0e5c7da83c70aaa03d43c8400782e23c5c1e88ea301ba05c46e38d15036a38b406481371afe01343f1811d03a2) (q (ReplayFast.packedGroup 6 0x13f44d88061049d01662d385a102e6154c27d805906762e445c283dd08a20ec4848846d0b9e410a02cc027001212c42a78623212100f61fc9073085a12c42a7400d89f613f408b8009004e00f403786290a9e169c249849100b213f427d85a1013a21a4047800d00363f2c9f880df22d6071403f864320f20c6a06fc31f0d26037a006c5a7007a01bc31484fd00b213ec006911527e23344020804922d6189c18f91dc801b13ec2d38009004e00f403786290a9e124c24880590b42027427e808f001a45ac03f831b06f64a1a03fcd6911c50036434831f1ad20394376807126e202a405e800d1f2a037a037c0590b4213ec2d380270012023c31587090382448c8488569003e005c045854708c2046c0378b3b0c8e0c6c41c84a3071235a400381e5129205cc108891080df046c8e58197225a08b4376806f1b8a3cbc470406f836a13143eb40598b4221a427d85a7004e002404786250c46436402c86910a9e13f42488493003e0e8c2308647022a01bc0cb8389039204ec03f41c99ad2072416681e4832f0c6c1769084827709140cb825b02760f4475b425b87a23bba0cbc3d11bc104ee0cb8d6f0275091672e8eff1d8e37b40c48d51027708cc3ec92d080df01bc6f7807f0812397477f8ec71e4a3cc43c9407f9eda0f447a8406f880a103c5688f311e5501662d0821b1cc64f0a01ec4fb0b4e009c004808f0a5601bc2a792df0c4618a427e8245008215b47998059007a3d841e98f44807b44fc01e87d71c920f4c896911719ea367201ec06d0dde3d2469b8f671cb63da401e83f5031a0fbc13a900d0d920a7c76a405984da1bbc262805916363d2469b8f6700fe04ec70f912d1bd1091612d824504db395c0a28f6084b725cc4b381c912220ec477b82351e8a15b4744406f8b4e13ec03786670cbe0c6c00b825b1e3a22fc2b68705008209b212dc0090b4e01bc333831b1c7e096c6ea813b0fa2009c79085a1011e4b7c3148f1b1dc201b420781c925a2010441c800680df151c27d85a704b6009c25792db011e283400484fd022e01bc02086271b4e35b46a7813b039101be2d3856d0a8a118c2308a0d06360c7c922806f173e34cc7ad425b83a213ec2d384fd0a8e44b412d804104da386418d426d8c4e364a12dc56d0ad23c342a282f1063509663238beb2091095e4a683331255093e47c833b127109161228061180909160308ac484170cec5c8420389de0c7a0f4ca4314560f7450941d189fa1aca0e4d0b9132106d647c84bb1441037e0f2803982e600e4003407b8ada30345cf402b859a1252013c0270b4200ac51b8009011e14f41c380630c5500ae28b80270056169c762402b8a2e145428c808f14fe00ac2d0908c8057145428c8a7f09fa35147ce828f0a7a18aa013c0290032009c01584fb0a7a14ec1dc85a124e20eb2037c017014a01cc3e7806f003200a4105807b1176227c46d884310de20946888856813b0a140f4400d859a06d2004c1c90b4e0c7c04785a7001215b427e84f509f6152c2a48b890a7e003431585a1246e072406f8cdf03a2045c3f183eb033a0fdc04e830703ca259a0e4c54b0a9214fc006862b001213ec2b4808f039245ac15a837f038a4dc42de40098b4e00220e0d1231f2e0e8c2b7400f8ab215ba004c20320fa002431482028013080c0e087e301be002427e81d103421a2c0ce84fb0a92010408b8627048a02746c7937d12e50026004854b039a13ec2a480411ce6189c6cb83d51b290026101837f0a9613d415c81cd01be1684047856f246e18ec2ac8625001e13ec7cc868d07da1fe400481170c4e367c6c78c648407152c0e0862a83b3401c83f883282570c7c2a240e590ba2392047c12b14f613d409580e509fa169c2ab93f7095a076405680bd087e1cfc28a908f0b422c5c23e87b709f60dfc190837b038a153c78682951ad2023c76f804083b3155c1f392690e4a096c2b7412b89fa155c89781d9025613d41f3801f0e4a022c5da412b8b4207642ab912f01ca169c4168441162e13d409583e726ba17bc39241d9a31a188c0ec41e786aa0e1a0ecc4fd0aae004404885a101ca172c7be912f0b4e0c6c0ec856d200e0f1c2a241d9808215bc8238e7115dd071600d802f167a17ca072c4fd0b4e155c9fb8239059a199c3238b3b13fe1cec2d08091038a4de42e5918d240a188c3128fd706be070407241c58f6e44ba0e0c5490a7e00320dac35f1fad064e2ff8f58820f04240838b4882d72d4c1088a7082d3148471c40cb863604b204cc193171e05ac5c181690842070401289dd01322eb432581b4813307040b484210e5e29c41038557002219a440889e3174202645a9821101960c5c0e1c357175107060b4842102d62e0c0c98b8f08a219a456e8771038213f46fc86710f5a1c043a7875b11a60eac0d281fd16ea2bfc11c83571ff60f641fa905d046e0a4414b825883831dc40b48421175a13f42ab8193171e05ac5c18b991bf205c47f9416982d605a46fc85ab0ce21eb43ad81c117322e0c0c98b8f08a22dd471a93a71ff62eb20e0c16b02d237e42d586710f5a1d6c0f282cd1732064c5c78b830d3a2eb45ba8b2b266505a60e08b6509fa05a20e0c4fd13ba064c9968bad0c9605ac5c18b8f036b3c6449b4193832613d45cc419389f205ac5c184b50ce21ed43ba87ad0e862dd44ee818f8762) (ReplayFast.packedGroup 6 0x196448585330a061414483845f0df2129443484f927fa23846dd867512060c4c3074015802a09b6006833b09fe238200ac9111212125c481826d03922444006833b06660052136c9111206125c48285a1001a242c19d864d11c219bc3d6874f09f240c448342638676298a0e4c1c909fe38820e4caa703922ae42598a71121e042c13181b7135e09b456484f915623ff453c426384c63884136caa714e2072455c8333151a33f427c850315362bb455842639592072455c8aa7096629c4487810b14222ac427c8e2084b74a3c9c08cb6848b193c1ed4115a7ee0452116c2392065085e04c8baa841b31bc807420b8c7a09da101c0e1042d07a62ae8c8483c702a43fb40b7847202da0e4c4fd1c4107163248bde836306c42d3818f067628d47cf84f0838315b48288f42836319a4911818f063616840d885a10676491c14584f0836b154c3f441b180ae14b4003418f94d6058e030800c8277173c375412b86ae1974343821f0bf6148405b411b86a200aa08ac18b0e5d04362328ac881fb0a841518a9081f3153472840ef923223f2075cd950ce636c2073c211000e039643a826281bf3f5430d40cb8216293204ec60113ed023e19d88f880ff0ce449140598672003201ec33b0019009e4c985d113190036495800d004e24dc00485a1126224cc2d389390082193403f84331fa2140c01e92451072016201ec0091262169c49c800d0b4224cc326843300fe3f44281844d035e24a471d803d001a432c12184ea80bb195c96a8363059a123c1884027801a009c49c86571256168c47f8933011e38e47f285030b9e02741068211124e0b3403788cf062215442ab8e070ce606ac24f80f90fce01740ac409d801a168c0478fe50b9e38e42819003086a24cc47f86570c2a02745e28bcf124e245432a82a10c3e1e6c3d087770eea15f41e791191a6224c204ec00d0b46023c47f861512520a9404e80cb240a4bb2065c2cd1fca38e480185a30cae01bc00383110aae159c339849f17e244fa04ec31515e6001a047c93311fe00341ab8363124e0c54579812c80df4c7c1b182cd0931016647f80cb124d009e02c800d0a2e009c32792d5124d009e00690910b9e11bc075932d12510036013800d127213ec0378059126d009e0138801001a24e2013c027001b00342d18932801b24ac0378937001a24ea013c9391276192c495806f126e10d401387c502be238c2e7803480df169c037893b002e0394472406f925601bc49d809d011e192c7dc93290a0a037a072c939001224b403f89311fe624ac3d687b50e861dd40c740df89ee24ba04ec07f011f169c49c407f897e01be004893080bb0d8c1668421140a0cac4978147249e24aa006c4350ca20f7c99d87990f421d0c3a7877500ba13d449784cb09fa13ec49683b1001a0bea02ec9310a0a24bc27c84f711ca24b4373818e80b324c4495805926de1e6c25f930880b324ac2e78027097e19c43d987b50d361dd41d98503215a24ec47184d5006b1bac2104027806a1ecc34d8026806b19c440084fb12ad009e49584350c4203ac494815b06de13f44ab8931002b25bc338400d8012029c49585a3076210d49158659002a145c8489119001a0e3a00ac23b1256029c49788e50d822404328809d1fa60cf42108503122a155c39f80e700210036006901701fa00bc34884a4801b129c8e585871069002627a8009011e168427d800d00b2010427e801513b620240d8842113b6202419d88cd1946289c5228a39143a0cfc4f784511f0e12e42b99210802b13f402c80410ad2168401a8027002a0cec33887ad0f561e147c2805d059a440c037820704120db2037d2dd233611aa02ec5a100b213f401a8027002a0cf419d86710f661dfc037805d159901be04780590b4e079400492a280bb4b747e68f3b0d95009e27e8059008200340138009011e12c42a7843f088218a425883bb00de01741c381e5059a0cac89684a680df00a400c8e0080bb307c1af81e4807b4b540f2928f06ae18943454015802a00d601a808f00b24cb40f240358b4e0164020856d001a009c33086850c4649141dd812a802b016427d85a10b4e005c00a8a071436285c3968a22802b169c00b8059008215a42b6800d09f616840138009002a1d543da9067147e1b0c7fc4015879200d401e8015218a282201ec6c3145900d68628a24802b0eec29585530bbe00f440a8813134e12e41df83bd1ff211d423690090d421eb43d9844f01de06643c2877f0a1636242da8a85071a1d941ec81e313d200545f98667006a169201ec3dd007a46246c4405989f616842d380270012023c0b980590cee005c02e8a431426288451581e9076236243c3878b0ea21d2401e405d811e169c02c85a109f605cc037807f1a1a037c6368aa900ba2f3206fc3b1041602762ef855307ba36247f180df0f16058c1ff407f80de016427d85a70b4205cc047807f15522acc56283b11222042406f407f811e169c2d084fb00b219dc00b809d00fd037e1ee82fb2392362204ec667059a431c1a88d2715d633e203fc07f00c2264203fc173066e180c6098c071b121e1c4ad8751097635ca037c5a7153a01844b34059801a0eec27d85a7004e016461e8c65212201bc5bb862302b6043408b820325c1016604780591a1a01ba02cc0590b4e005c525833b175d016602c806f8b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fd40ec8ff50cb202346dd8073005a006c01780fb2656155c662408d8cea3fd40468dbb01690316231883d232102d619789c7065902360828659009a26d4593823d02720162026c457200a4642023c6751fea0c0a010c6751fea0c0c32c801d1fea02340238021009a02d49b9816b095502d682984630ada3fd433a81d91fea196409384a70b3a3e82026c0211fea19d432c812705ba0dec02693730c8a02d42538db7065502d616e867506f63fd4062404d80364fc2010cff50cea196409380b5009a0dec1c085a700420adc10093730556117c22b80bd088e06ac2d7912d205106ae4738b4d0356153c923827b1b69080673a80fb018b36ec19540218b4e3fd433a8659024e02d4026837b26c60e049ad8e230556118c10084a50ace155c06282af09ea00841d642af8a5214f41d642aba6e604cc22f8f83169a16bc473404d9fea19d41bd9363070219640938fb30b4e15b42b4820126e62e7c22f8e2302663e0c026420188c62f5a05acff50cb2049c16e80b5050a0aac25384a50c8a0802155c6591fea049c2b682ab167a4dcc8898db700990aae32c85690ada3fd47d992251586082466242858cb23fd47cc83ca809b2d3402688e6840319647fa867516de118c0ecd0d7202e0e1a05ac12705ba02a405a813308c605ae07d8b6e816b02a416e84ab08be3e0c2b681d911ce3e840708d5c808f196400e8ff5008e014e05a8117078e3ba422b8eba808f00740238659232205ac24d849f1fea19d41428259042a36ec43484f3040200b401780fb0c8e15a402942018cea3fd409990d7202e02f4466844704010a1612c82151b7621a4142813321ae405c05d80bd078e0e8c1c385bd221a1712142c02d005e2cf4029c2dd06f6014a12cc0a9015a434c09942158036007c9e781328403153c28040d9a1ae036489c416b811a19d40b58b4d0702076611982ec82d700740468ff5001a050e19d88e6809b1f2c1e98638808f196433a8ff51f2a0e5c05980bd084e01340a181330952472c37c8f830ada011c16e414388c612a407d883c809b1c6c02680f6811b196400e808d02863e5c1cb81d902d64c3a0eccd8707aa36120a1c6591fea049c6c383cf1b05023600e808d060d049e1558116811b3a7c89180b51b020f4c6c3401d8b4e168c00e404786f60caa013cb4f1cd9007600e802700c2262a013c01d09fe13f4013804709f201844b68963131a2bd44bc40478cb213fc27c806112da258c08e8978804f01844c0401d8b4e00742b88ff50cb213fc09382150402011c01391490616076477490230951009e27c84fd1fea15c432c904909fe096401384ab09523ba41cb9007034a01e2013c6751fea36ec0c18027011a0e1c80b8b3d05ba050c0a08e6c811b388c06d808c84b319d47fa837d038e23d40e581c70cea0df432c8b29226a42fc03c40478b4e049c0238e8683b302f471183c71f4d011e2b8865908be118c32286411fea13fc79384fd050a0abc12c8047224a009c0d28b4d24ee076212cc45f08c2190432c8ff5038e072c1e591e10b8a42fc4cd4047808e15bc60a8259004d011e023802716822d32157c659167e11ec2b741279fea19642b884ff09f2172411484fd00c2009e2218961004e08444a38941127e250c4a28af5023a252a013c571069e3a7c43481270b9a3b348c6898f0bb2009a10acff50ae213fc0308921123a245c10884fd123e10e4157891b08863b243ee93b1045107d619f8214811b36ec8118133011a060a00ec5a7003905ae079868101e900762b8801d1fea05ac0fa40c586f603140558ce482d713f40c7865909fe13e422186e7062605ac1878b74862710e47648211168e2d2c08e8b4883eb15c400e8ff503ea0c4c27e818f088610e427c8ec904222d5c4608b4a862715c400e8ff509fa2dd40b5818f061f110c2198ec884b336ec5a641f589fa0034260818e803b19647fa8af3045214b41158875003a00a4016803103ea02ec05f838720ca435c12c845f0a520f1c25343039efa210418143079cfe0f4c1e78eb485f749cc242864508ba31bc5cf8b0f08b207aca0541b9857206e217bcc711a8a1a1c143862a85db1e8c3d442e78b7e183216ec7b1046a08cc6ba42c3846a39f215fcb7f06510ad61088bba8557115c18541439c52050c6b242a3934610cc4d4429f8672063a14ec5570b8e28ec7d582dc84a7163c41c41698cce05a41298fd68533194421c933a823b114457683b10966140c236850d0d09043e006829d053e043c19d885c821f419c3da8775008207f414c811d0e86192c334852b06de13dc19d88eb11da23c4715810f265210cc22683b113a10a7e006833b11d62f54477429d8cd20a7433b8016853b0a742e98b62853b0a744bd84f91fb6003214ec50520ce1eac7c2934717aa259214cc64b214d04762d5824b0a56047214ac33b11d905360a68bce85170a9459a42858aae38c4812427b898212ec06742778b060424085899c84df37c409b80ea84db2cdc03c4015801a005419d84fd11c1005650a890904da241400a890d09f2241c9bb8902802b0054137826d096224142ab8903076213e4483907307361d4a00ac277002909be00a826f04ef169c0e4426f942a005413789130b463e8c13689051212185427c89071206110c57687dd0a0617347e590271c7109be484801504da241425985a30872) (ReplayFast.packedGroup 6 0x19c0a684f9025e05ac0db810902de1b743a8921506760ec4430416b80da019c402880d021605a621983b108ea4ab41fd412f825e063a0a6c4f710c60cec27c880e829709dc00a4149827213e4411413d80da019c035919322b904e619d886c826316249e1412f86762062011c2b90c56008c3e7412786a6373200cc0190d7501d619b880480e701cc03a80b1016637da08fc653069904766a88af081b7036c08e84ff10c9047627f80db09ee04740fb80db06461d1208ec01b01b613dc08e82430cbe463c24e832d095a1e3c6df411d848644b48c7832d05aa0d9c09940db8036032426480da820f32941088bdc81b7007477540c981b6006c06440dd9bae04f479440db89fe006c18d910701b3197c12640b585722a04950408d8b2e29fc1354077908604b443e4039862e00e2028c2b9172900ae333812f05a20c94188401b859a115c1a1924900a2006c2ad802b0cce13fc27b831f1bba046a028c2cd2492006c2ac8457068600ac18f805122062e7a028c6670291006e16692490ab2156c22b83430056006c3338301025e13ec27f84f7030e036422981b3173e2b5c6ee8051008a06e405a4051859a49242ad8457068600ac2ac8667060204bc27d80d908a62b5c5cf81b309fe04c48c880770926014404181d32542023481f40d98032029405990fd0afe11142b58544805700ac26482cd08ae49241a1856b21fa07fa015c4c9059a115c27f919109ee4004924871b0ad22afc33383431bba1a04843802a81a3065c1c440c597fe40fc583879e814f171c36285ca80370b349248d090aca158c27d8c6f231e278c1218edd281642d400d8033014e3d1a00dc01b09ee13fc0ac40b58082075418f808d000e38f47128e411a0a08c41fa8a9c814f090c27b8430812b2a3c4d881bb157502365018f3e80b3078402c93ff0b420dac1b485970ada0234500850108f207fa046d3ff00b215b404683690ace4e540d98e631d6502362cb85e724d23b6a02cc14b00b20d8c0ee80a725a614849ff8369011a02541b58569272a05645cf8ebd25fd02362d393ff06d21684046866102960b341b18e870c0e3f5a053c55917e502561b485a1011a15bc2d386430cc20d8c0b483111fae381c89685f7048d023611391fb19dd022675e866104d62b0c10482cd06c64b547498311091e158202cc5a10b2e19841e382cd0741011e0d080dc804f490c43a82648043130444b401d803a008401380590a56196400a8ff50b46169c22181c9098210e4046808900a646442e6804680a7014c093408d802a045c13b8db0811307244d5858d0532141419d84f7134d016602c8d1909f63f7a02cc469022e00540858ff50b4e07248a284bb08d210d41d88db11b464b2c7e5813304062d32026c3b11415009e010801d004e169c27e804d09fe005455b8a9700b213e49bd8aad07ba110c13d8ffd1ed5016600a804d156e072427f8abd0ba6168c221831904f60342026c4fd0672009452b402f89fa033a013c52b0042007400a84c1004e169c27f84f908863ff45498aa1005e0ce45298025075a4acc9c18aa4805f13042b68fcb1d22460c16b8db0804f00740108027002a042c260852b0cb2168c2d384f91ffa2a5453c8339153e05345284027802a042c23484c10a5619647fa8433076221e43a9873507ae0eec7d980271cca169c50740278a5605ec3ee4021803a169c7fa865900422994013818f14c2072421b85a314da00bc53a84f914d2047427f8a66805f194c2ec8fd30a0a13e4534402789fa008632c8ff50042049c2d180528043267400a8ff50042009c5338277097603ac53284350b4e3882013c65909f629940c78433036e13041378e5f0112435a010c0270b26267432c80151fea00bc010804714ce12ec31c80e10509011e22b9373011212aa017c5a31f2d009e00a919114ce09dc25d8c791b4500762d1801c804336ec11184a6803b00747fa8659004204140238027009a15b48c8823b0faa00bc1088e9f060e106c4349123200e02542d3906b014e111c5e785d11f563b441e98ebe809b009c2b68027008e04147fa9191047600bc1088f331d3d00be9f6810713ce042c4e64027820a196433a802f00b2009c14b837b01b60ae4158804d0476029c828856f034a41ac67285d10d82186c3cc87970f0a3e14321919a809b41448c84027805e041432c8ff5004e01348c89051015204cc044c0fb018901360138047005e39b47fa823b009a4fb425d810713cd013608f86590cea3fd4108865501b20e1c19f901705c6118c07d87170c8e1dfc2a8857b0ace0eec18340278cb200bc02381051fea0134013823b001a4fac10882cb0caa02243c0869f05ca341c19f856f060a0e1a044c659020a013411d8ff5005e011c013800d27d608442d38d07014e15bc85d859320d6411c1a74059805e011c0828ff519a239b405a89b5011a022402c819e816b43ec8c8405980b226d2044c0890036435a02cc14100b100be0828675005e0e0405a8139169a238a09cc0b50cea00bc1bd86591fea36ec196832b0c8a190c07d82d326e621a412c910d23b502d633a802f06f619647fa8269016a36ec120832b0c8a190c07d93730ade08548d040b58cea19647a18269046e0ac41bd8297020a013411d80a7032a2f24835890114b500be1358047020a00bc01388e2811b009c02c402f8cea)) (q (ReplayFast.packedGroup 6 0x24604d8001014e0244327864b05d621fa053c00100061b34166818510350246001866d0001000e04d80030f5a1d0c0008669027a05ac04882b902de029c2eb816f022a0004020818709ca3ccc2d08ee6830f04540cb818708cd065e2708f5c830f0ae413380010cd20c94418416f80020ae433486d8814f1eb43ad8009012206c4053806900da219c26c85050a0633f443840a78e8601b4033833b11a22032048c1870aae0004334816f00d2019c0358091032e1c940cf80a709d233c20cfc197000219a40b780910b82490c2d08b7d033e0c94274847c833f01a40338cf70b2a33fa0cbc0010cd205bc04885570b8a417423383250c4a0a420c3c187000219a40b78009032e067c0208fc70b5a459c1c380bf051e4104315419f80da019c0358d170b4243720cbc7251631061e000866902de0d5c59b8b33000201045f481dd167a0de419381eb127a138c587416f801209b400b416b90d601b4033833b103e13f444e88d1118904f603282cd22da0d4409e886b06722154120814104120cec40f8c670ab22cea09ec351218e08e400080650012137c044804122da049e2d6812722cd022600490c704720d4426f916d059a0ae411f88cd03363edc7828a6f0c563d0c2d0821b0ada02240f8409d80d201b40b540038f5a026c04e813d030e000c0e1803d8eb61d0c0368067007a22d427a816e807b01a4036915101b622a2001c7ad0e86000c01e88608007000c09e87ad030e1d0c0368067032e13f4012816f82de230a0cbc5cf0f661a6c19d8619086a20320cac319006b090c14e4003800604f43d68187032a00d2001c7ad030e1ecc3bf85510aae155443b881b000641c441d4195832a13f40cb41958f5a1d0c0368067032a45740cf41978676065a0cfc8891135065e375881c832b1bac46141878f0a01b403585b70b724dd48be86331036173c45288710eb601a403684db117a0cec27c8826827b04f40c3884f109601b403487ad0eb64544426874322ca13ec42841878f5a1d0c425916509ea214209ec3390f5a20a43808001177a04f20b5c86322a2219a04ec09b0f5a05ac3d6875b0472061c46184f50139061e11c874300da019c0b7d15d113505ae3c2875b00020194034806d00d604a409c917d1036173c442887106722164166916d06a209048cf845b115a0cec8a88827257e22f209ec06700d6427204dc85f1092026c09e4139800201b40358e4b20cd026e0b58139111a0004036806b02de1eb43d587851f0a061c44885b711163b7419f8f871cd2026a0c3c16f0f5a1d6c0b58139111a0004032806900da0b344f192ed140a222c5d282411106206c8a8888108b6467a0b7c00102d619c427e801b110e12d4440416b90be212400081e5004a0cec4054139801204e20a0c041000104e644381410f5a1d6c09c880b00d201b427f888122a213e444141418fc200042618670813b01a403688b522a213ec454403d80da019c8ba4001800200f404e813d901604e619d885e813b00041998074813720dc40d4001800221b401e80010666223a000c03d09fa0002049c8470672216a005c10b019d0006000800b066a2124422400b8002212442f40038bb2174446e400189f2000c000802526f5000600084f90006002c0128c2a801701a4033806b0ef211c41218cf080070004033800b000613e4036806b1a2e119c19282431a5a0274049926b1a1604e409e8d3d01360dcc3f0413d80da019c33c8d3f083e34e42988373110d024e000806700da119c0358d17064a34b40a7824309f2019429480931a7a29fc09c81751a3a342c1ba88830a0a221a04ec46700d201b4033806b1c723f9428185cf02ea342c04d87ed0fca44ec3fa409b80da019c09a814119d6123c69d409380ce01b40358d171c5e14a469f8d3d0cf205ac46f400b801600040bb8466801713e400580bd08460094990400b804a0faa000c13d02f20214043824b0126002c000809b00ca01a4036806b2666027427c937b1c1e097c12e817f1c12168c70a8e031efa383411782050dd21c1c1bb82a8813b463c12182d5065a0d9c04e413d8b4e04f20b4c33310cd04f60bc84f902d204f40b5c06900da232c45e88a122ca13fc3a08ef9115904f60bc84f902d20214043813d110e0ccc0c7413d80ca01a4035813d231e1274121864305aa166473b8e11065a275c52c8dfb0a62384a09ec06d027a22546f5889a82d301a403688c5111a237c45b91850a0a1d843e48dc910f649ec19f867f0b46206a09ec06900da019c8ae813d0e821c8445a414d83d200420a4c33310d504e6448812f866621c201ec03d09fa00f4097801d096204e40a4800d100a042427a8fef10cd052600e84b109ea05243e992910fd905260858fef0676204a09cc03d025e0074266929510c504be0978139104504be27e803d807a04bc0a487fb007a04bc0a488b910da05a40a688aa82d3042c25b8fee829b04bc01e814910da0cec27f8822829305240a6806d00d205a426c91850a0600742648659269622b20b4c01d00da019c3af874709922344449414d829a218400e84b100da01a49d6414d80da01a48a8875d0ea200742588f550bc20ec43f24149803a12c443387ed0992228c085889500da019c0b4412f807a2324458801d096213240c780cf0fe2042c7f7403d829204bc01e84f90fa504be00e84b100d2) (q (ReplayFast.packedGroup 6 0x28478f4057836e298a01cc039012901263d58f850f5a1e146ec906d23362022019c5a70066015c02c80168067169c0118317006500e60b981c504222edc0dd89f2806700242d08033050608ac43a8b7a806700cc02085a70b42008c0048039000e071403188430092005c13582bb0696340c0464049801201042d385a10066001c0e2804900c7001c0b9821101e22f042199296809301042d38023145d00e601980410b4e16840118009000e071401c84ff002e02147e5915902fe060427c8edb01fa444c0248597088901263dc823127b63cdc7924039809241442c9830527e202b47388f95012a4ae2019c5a70046010488380390b42169c0208173158608a4011856f0ab20c5c03b863b0012005c042808702f20604019810318e21a149e2852505ed00e656181a504d618a42b785590b4208a402085a700462c6401c40578082169c88380238112008a028c4bf096631b2011c023027213c4028916b0b4e002415c850100ae0384951405786361e9a028c5a706360ae409c80510b42018c31184f100ae0c94190849d03e24f3421481c10a89018e1478eed0c25014609c85a709e202d2011c4f902720ae401182670f9e07dc2d081151dcd008e27c805101864a842d0806300463d0c32083050add022691180888187488c04481fa80c701449118209040e0b242d080238272008c19282b900c613cc77685c11e0d018e08a806280a3169c58a800922d603b427c8f04804713e4004805100460a3c583916a804713e402888cd02720ae400485a103fe18ac01189c10a46066c2e093fc80470ae400484f709f2015c46681ff0c5601442d092051f52169c09c836f0c2a092c100851f09c6008c35e8a6f018620c42ab8f430ada0b6c6ad811713fe0bc474f8ce71de23c0413e82ad0e0e40e492b925f01d2358a100c2b9001213dc27c8057119a07fc3158fa90b4204e49118201022a4f32100c76316a235120ffc0ed213d07ee2d3831a8273488c2d38357027107de15c90bd0b3502d618d80b483d3002472641e1866607620cfc1a10aaa0b34881819f06d9052606b84090291070e0e181e483bb1e147c28e7883b32a1c030894e83874e7c0dcc02513f106de5b08b4483671b94051400f876a003a0d8c1e5007102760d881ab013906c6004809703573b6c39285ed241d03e60d0845a807719a401d80f88343081c0fd41878bf6155416683630416467a090c4fd0da502e61528b688143028427d80b90242028205cc0b90ce219b43269067030d02e6338866d0c9a12fc262901b1301028633880a11e2245e405c419f8412010205cd067014219c405c84bd24c102e68338b8720ce470c050c0b90cda193433890670cd23094050835927164e0419c93cb06762864166820c8173419c05c901f0ce1061e65484c31319061625f8536812f197c67e8b3306ae0bac03c858b0a4e056497e809682df061c0b78184830f169c5e941858bee16a20b7c2cd0b463e2a000c00117f905ae0008af882d300041c9416780024222088c0010221028e00080a28293000435f414180024042086c3af1e2903f66b4806481f30104332822d05820b34184833f245a467c2aa856d09363e24760810d01fa2c0c1528a5e8077199411682cd0b1e0b0407c803b028103e602081488077163c332822d059a2cf490d906100762b842a28eb901de04fc07c903e8283486c0a041498cca08b49884141967a00ec760413d88724bd2013c839004d04e60448830825f4e840b9412b97160cec51241298e2a3042053d1a50841027600486fe813749645c74093821638aa048c2910cc20b34303408f846e2a02034c35700d220441d3407fa2f2091c3d240759702295457b406d956a01844bf403f827e06340b3860b007e0cd483d406b948e290c2e98a4a80cb0034032833b09fe23e2032c973049e01944c3806b132213e46a1897c80cb0194006406b801a023c006802500fd01a61ab851304864ac476b8085065a069c3004065867613f447c403d86fa0752001c01713c100060018335000201943d6866d0c9a206c3389067007a01a442c876910a2130c3ed406980d600f44f1800100ca1eb4034800280d701ac00080650f5a37f4833887e80d7000403287ad0d9a206c01e88111bfa024a034d067025d01960538065000613fc03a4067822a07da032c09b0282000c199875b007a01940c5809c807b00f42e18002807b00f4000806900da019c03587870f161ebc3a4876120ce19b4317864d103622842d08f8d11be22f48ae84f5119501ae01e800300d604e4097406b80d6206c2d08149000501ae036806b1a6900f6095881b01221eb43c28001000601ac09e8335025200f4429413d827a01b40358d3511b104f6000800306de079402cc00900b104ae04887ad0002000c1b781e502564ccc000800306de0794166919f089e1d6c034806d027a140c27684dd02d104f6000800306de4b4c0f2412b8002000c1b7836303c9029e19980028137000c19a833310890246000800306de079433686710c9a206c04882cd00020c746a340918002000c1b7917903c9000e00080030cda0004326881b0c96193c3178091013601a4036806b014e21cc43f821f06ae140c89a84dd0b9e17ec3168876814f0004326881b0c96000c04d8671059a029c3ff84bd063a22b2053c0010cd202e4095801b1ab5) (ReplayFast.packedGroup 6 0x26e0f28009006619a404e8017008213dc97b856d167a401c90d856917d20cb4873835524aa026c17d862906fe029c060c31b0a89029e22b849309220bfc18d8d690dda0fdc475409b8066029c334809d002e00240e986690066027400b8041167a026c0f240a783ca00cc04e85a10cd2005c05580a9057a4f3431580e100822cf48b3809b89ee03444fe406d8c96193c5dc405b9a62487406b818d0281014604d8051003a1324088895f00b60ec40308aa080b7030402d8051003a132432c811112be12c42d180a7154207245348aaf10f21d4c3a7869b18e60f7c03640a780c2044202dc10f00a20074264811112be12c4053812b17a2063c06782cb02160ec423a87530eae0ce434d871116420b640fe851b191e016c087895f00a210d400985a31919044609a8111002904d605389428223014400e867300a2029c07385a312f1043e0b680508183169c02840a780a2015404dc09b151201844a8409b86664c1a03ac5d30841016e648803316410146095805100b60304036405b8cee016c00b812a80b7016c08780a70222016c03a809a8223014402b806c80eb01d4028812b00820824103805b2802043c0f280a10f563e143d9869b0f5a1e1416d864b166a4d1c45993b5067e044414582cd2336319c2af8aae822309cc0cc83490e3e052203ac1350222043c02d818100da01d4028805b03ca061419c917916410606087811100a206c40c08b348363016c591418180b601d209ac05b2619044602d8b72821f04ac012805b1e960cd48ad805b8256016c27e810f00a203140368017030206c45908b2504722ba45de80e98c9619b43d58f850a0e1ed43ba87130f661a6c3d6870d087212fc8f7922f1e1e1c6429c85dd0cf209140748135022106c6087812b09fa01440628017067206060288957031e29a456a850f171d016e02d810f80a2031403681b120ce1ecc34d810f025613f40c0818f08424edc5b6418180a2031403681b120ce1ecc34d810f004606046208c4503b64ed20c0c051018a01b40d890670f661a6c087818109aa323a0c0c1b1021e0144062806d20ce1ecc34d93b70f6a1dd4095804103fa192c1b7815b09fe31a469081811c5506c6012812a821f04ac012805100462e3c095804103fa0314036864b193613f464884ff18d612d4715810b021d048683387ab1f0a1ecc34d864b11662cd49da8ba7068e0d140b340d38c96419c3d58f850a0e1ed43ba84bf08722d8c38c8f0f0a72177428480d30281016e095812100f10146919812b004a00cc64f8c9d0362174c62491a709fa324c21b836f04962acc9da87990f421d0c3a7877509fe31b402883b100c21ff4698840108ea142402d86e0836348cc09591a709fa324c0198c9f00da13fc1ab80470cbe01441c3868726960a5c2e78503161504be2e785d9025d04a60f58b3d161d01d603a8128825706c419d833716ba1b4c0118b8f036e2e44062806d0c9619b43d9869b0256108437585cf24622db2095c1b106761b4c19b8b5d036e2e44062806d00462e3c09587ba836f015400e85a3169629a45c58027042219cc00341b193aa41bc0d881b7145600744f489a70b46289433980e68377169c5e985a3032d06de0d889e90da6193c0198a29036e289c37585cf1412386c33641b78da606c40198a2913aa41bc062806d13d2193c33687b30d36135450441b193aa41bc11c8055144e28ac062806d02571b4c05087ab1f0a1eb43c282cd2336067c09540d781ae06f429c41ab932e042c64441a588863cb2073c57101cd065e012803482db132c00e408f827a063a040cb350ba602047c78297011d024614a800c80b30cdc131405780ae031404886ff0cbe024402c80f102da0b3a02cc05901e10246334809102da16a20c3c0c5137105b606080c502da17ec37589b882db015c06280f1033e1bfa060c4f9018a03040c38669062e03c4793800702da2b8c57d8211149d061e01280f08303042c0b540c181824bb402b90a1059a0d8c06286690082061c8fd8de48183015c06286ff018a19a40cf834080af13f406289b922f2031407888111e4e060406280f110223c9c3348317000e030402b4181866619a418b8f350676376409689a081e303140f24097808e4a3a048c5ed0dd606aa023c35726c6024427a81cd039e197c9a586870b16011a048c0f10122036c04b409186ae33a428080f106ae4d8c32f86f5012e024409cc01d0cae19cc1264103802a258407ed3271dc503c62fc93f701e200743398cce81e32cdc2d440c58d1e0314011866106b20b3498b819f179103b621081e90d962b32062c65f049a01fc83b40c38cbe02d69a78688812b09fc1ad8357043e4d8c0f1851c81130ccc4aa407780da32b465481b518a900ce0198569011200e403b819719d24254191921280ef169c044803900b200cc2d0883900460c5c0f2817300ee00242b68569040e082406d8fd90cbe165c2808a7f198a4c641f58b8d199a021413381b10642188c3434039806615a41038209012a169c0198089004607942d0856d040e13c456d8317000e002401c80c304c22e2405a8e368187169c18b85a10012030c0eb81b110d21512061c5a703ca16840b98317000e01dc0048039016a031471b40b5846628ba04ad103011b0b341b640898066008c01281150dd62ed49fc88030be2139405487cc80c7)))) (q (q (ReplayFast.packedGroup 6 0x2427e84f500a213ec040864b014e0cec8eb88f7001213f402484f500a213ec040864b014e475c19d80010cd21bec2e9914b0636067c47940a7801213f402484f500a213ec040864b000219a410b86fb0ba6452c18d800d033e3c644ec4081a0ce1eb43c286691042029c19d821701022daa053d0670f5a1e1450f8081140d01260f284fd20ce015c166819f0091024e00487710002024c9cd89da8127419c3d9869b138a13544dd405b93fe014202ccdff2412174c068400180b2016c00092b480b700040628a4e80030004012805900ae3632000c0590002015c563400180b6006405087b30d36026c01981c900b2000481e80571581016e01981c9049601640008057012629d425a833b0ce21ecc3da8a9f06661a6c3ba805b12dd024e02c8057155501660008059014e045401981c9012612fc21c815f154a006c00c40a780b2192c00080510a0a00cc38c81c88127016400084b51fe6024c2ab8115014d024e06a804103fa000425a8ff30f6a1dd43d9869b00b2192c01981c901ae108454c8093066605aa06bc64b000212d47f987ab1f0a016401981c90a0e1ecc34d824b268e4ed44598b350a1210ec1b88273028103560208001096a3fcc3d9869b00b20cec06a882b14ca01440c5803308424edc0e440d5896a3fcc3da87750f5a1d6c3a7815c80b3000402c84b51fe61eb43d587b50e9e1d6c7c2877501ae0144282900b24123bf46a692830a6a1efc36b819108220a0406a80a281af3f0c27c8fc880b33f0c06b899d09f2016402840d79f86016402884f706c1016600084bf1fe61ed43ba852b0a0a353499482a309fe2a4a000c0e10002002436d40018002016407086f68003072406b823922da08dc07480ed018a0dbc06b80a10f563e143d9869b067a0cec53a842114ce005425e800081db03140e480e101ae02843d9869b0f5a1e143a789b3135a269485793b50b6e18cc4d183f1029611ca074c237018a072407080d701421eb43c280e9136626b427b85b700a20f744d140e989f60cec0c740e189fa2a2c06b80a10f563e143d9869b06de031455e864b01c22adc074824b004607249a388b3166a4ed40cc827302cd03a612380d681c308e406bc0d701d2063c07084fd1f99038653280090392298432780c514ea0dbc125801914ce0384090842081d30cec19c80e91f9a13f452b40e981ae03141b78023039203a427e802514fa2af40908ab681d3035c01181c9018a0dbc4d9899f0c9600644d189a501c204844d640e18aae22242e78b5a81af079452780d714c60cec01289a081af293c0f2802516bd034e27c805080ef3dfc03b40d181a2006c159801b059a015464380a1033e03143d687ab18fa235c64440c1859a0302068c01b19010306103824126be45b4110409ba2060b3407c919e81230ec42d38c6280b734c49b786d5082e09d402d406d896e042c53c404d8cce17d4323402f8cd2000c0208019009a0c6c04d802f01220184036856d0b5215c406084cf23be3ae46e182531e5d030619d805709fa23dc47d86710c961eb43a1874f11320304475409182c60132017c04d02c60064001804d008207f4030805712e225d44a080e9005e024204dc019098a12e46a384fd0121013602684c50029013603680190082000c04d81c900ae07f433887ad0e1a0134068864b002a024c54940d1978630fc8f98968809b07f433887ad0e1a1ecc34d874f0e86015c026801501a22a0c8f98aaa81a348c42e7864b09aa0f7c06086eb1549013633887b30d361eb43a787430e1a013432584d507be030419c8ae706de47bc4da80d3005d030621a83b1080e02743948736809b19c43d6874f00ae0ce458f804d1249029e0b880508137000c00c806d0cd2085c33887ab1f0a015c18d8a6114ea299c327809b0842450c59a409b8ce21ecc34d87ad0e86026c2e7918d07b2299404ec3b10ed5026e9188a6480db006402b804103fa0794036809d0ce2026c3d580151f0a029c5308a7514c604ec8af40a78ce21eb40e1810b01fe38aa04ec0190249026e04d806d03ca19c43d9869b00c21bac2e7923104ad026e020806d0cd2000c00c805703ca07f410b936b203a026c04981b881370ccc4ac406d8032015c04d804103fa029c0ec806d01820ce404e800c8183265456740a785de02760308a4e813719a400c902f066a404a00cc4fb0082026c103820900320104334831b0006110c2ab93f70ada16a42a283c321e9026e27f8ee4803313ec0208019200e486c0018b3d0cd20c6c27f8443224215b42d4809b23be1514331849308ae0bfc04f88e2803319a418d80f109fe010400184fb088615b42d485450032161c27b8051063a191424284b102c2026c6a68493013e3cb44c185d31309006610380191f7e116c7d6409b8006023c19d8d6721fe28ca01cca4113b6466c72640038b4219a401c80330136015c00b80091a8e2f9433587b30efe027421081e91f82000c19e8f3b01d9000e00b8003150a273204ecfcd1a8e015c5f2866b0f661dfc19c91e90676272c4e18a85136d00e6020856d0082026c02b80390cd2002426785a1200e409418d8eb8813719a401985a10136010480390250ada401c27b80c10c4608748c6409b801219a4019809d002e07940208127006619a404e80170b42010427b8b3d200e026c8968159034e02f4a0583c725b5) (ReplayFast.packedGroup 6 0x1344294415789a20faa028c4f300a105560aa805082a70f94028413b89d20142091c4e700a103860ab805081af054c02840c989ee0142060c4f500a1027622f8050813708e4743409583420302040c28f05cd016e791819280af198c091402f8012135a00ccc6f0c0d004601781730022016c0c74011804200bc0b980190b9e046c00880c9004219748aa80e1002200d406b833700ae13e49bb8050803300bc0b980210012085c00c87850f32016c917818e80b7008427e809502810066010802f02e600640c784fd012a069200cc021005e05cc32e813b0032011c9a5835b251e0adc66d40198042002410b811b086e14ac0178173002200d40ac861d0f321d0c0a084f900a23e3c1fc823707564bb418b80190886161c2a2402f82360124010865f0012085c00880350ba2154c01780df0ef60ba402884f5031d00be2b88009059d0086049811b0066085c0408555002200d4017802101be0b3404d80d700b60f7491888c7013900863298011006a085c08d843524621e643cb87a10e863e143ba8165031e06c402b802100c9059627a84fb00a2035c1d883f8810305cc08d80930c2a17640cb8035009202040c784f509f601440b280d6810305cc2a980930bb20ba404080df0f3207743cb41658aa619440da83dd08a21e1c7f1908b2031005e004801680d3004401a9343023500460088033042d004609d8615004a050411c806901be024c0248011022b18540b981f5074d00461218615027600940a08069012604bc11c80df0ca604547ac855d0bfa00441ec81650f8619ec33e8503067e0cb43319379225a1cc20b2c615027605940498069004a05020b2c75b022a01440b284ff01ae3f3c27e818e82cb1d6c3a1811500a2015c0db818f230a05948ae811a836f1d0c27d80d7013a046a0d8c67b0a0a034a015c24305c21cfc28d802b105e413205cd0af233222ca004c5a7006600241b781488013169c00480e100660ce405c400983620024011826c836300cc4dc8033166e0d5c59980d9008e4a3c31286870d16138c31f81a70492433a0d2c057066e03820c3c18701a1067e16a89be80fb01f408841998666028a0c8c33b00e901f6199811a8003000403e412f800204ba0c5c0012725061e000920c80d700040354065800201920c2c001038905ce0008172830300044f54171800227b20b5c00113f5059e00087de82c300044f2415f8002189a0aec00103bd056600093ba8293000498841418002441a09dc00110dd04d600088248257000460e4129800230b2093c001187904960008bc082430004588411b80022dda088c00117f1043e0008c6081ff000462940f9800226c2078c001142503b60008a3481d3000452340e180022d9a06fc00116a9035e0008b8481ab00045db40d180022c72062c001166102e60008b00816f00045a140a7800232ba051c001186102860008c6481330004645409380022eba03bc00117d901d60008a4a80c7000454e40578002277a024c00114e5010600089f28077000451040398002321a01ac00118ba0104028803b09fa32ac01a8cbf0842019401c8cbd086e01b427f8c82807300cc01c404189f200ee0008d0d148500e600090ec806b000421090b309fa000401c8035015a236c05f8cda8073000403c842111b60ccc614804706ae096a01ac00108420ccc67e8c28805f00045d78075042d006600089e50349000602b80008007490c114852d272d000600080190749000600c80010006015c0198034800726e4000802f0472000a017c771030e00bc235801900c61ecc34d83390676270c1ef89ba805f11ac00c89b9000219a496e85d904721752015c2b70b3e32da00cc0010aba19a49fb85a1005e378c0158769008200e459d8b9f003200ea01cc2cd005d00ae000802f0aba0864020856d000200bc2d0855d21d236e42218dad0759006611c831e800300ac27f802b09ee0064015801b00320004166916d0252010200cc019005700bc024800100560b342aa819f13fe02da015c00122da0b3463780770092015c9028041022e02843d58f850f5a1e140f58039041200ac7494077809201dc0004081a6de4edc8ab407780f20b348b690c718de09040a8804104123a4a000c001009200cc37f400180ae01240008081013201dc0f2819f20da202437d8dd880ef13fc27c805103ca02843d9869b00ee063c2108b2d033e0b3434e80b901bd01de27c81e501420ccc0ec805102b6067c16680770d3a028c60c407783b201440f280a10f6a1dd43d9869b0f5a1e143a7866900ee024c60485e102d5028e3d58f850f5a1e1434e919b182d0266040805703ca02843d58f850f5a1e1404c8333033e0b3422a40818dfe012627a80490012015c3348051010213f427d80a3018a085c5ab8421014e2e1a062c04900ae002427e833b149229144fa8a23014f0f746fe87ad0e860272051c47716f1024e05087ad0f0a317c6318c5b0f2a4dd4152823722da2fea040c0410102081c02484fd0cce015c83682cd033e2b6408d40819d0e012402b846a8093020402484fd137102061b7804909fa419c3d58f850f661a6c3258009000219a43b8808108422cd44599347276a0a5c153829b067e066420480a307061c7418d82db0691020627e80490676024a024c4fd0c96002402484f500a213ec04080a708420cec3de40a78092)) (q (ReplayFast.packedGroup 6 0x1666f5850508a216c45d3877d00d100fe00c8075008204d401f87850f3248ba01fc5b726ea42bc1ec81730aa2198c21c8609001e027404182090b4a0b5401f404d8032015c0118075006a0b34863916d028e08dc026870f0e161e0c3ac805926ea020c0b9404da2da08dc00b803b00ca057c25b82d90c6a18dc85190ae8043015c01a8023003201c407081230276003c5cf82090022064402683bb078605cc2a985770eee1e6c010404d8ab215b41d4400f8182004402b80670c8600ac0398035004616a432181610ade0eac1668011003215c4007804d276a0cec3cc879b0f2e1e84076804101e200ec3a1874f0e663e143ba8ba7023e1004259846d243a14241a280c702d20f5a007c00f15ae2e72033c0570046004400c804d002201f4033807b010702741a1407b806a174c00c81730aa6194403d833b245e03b203ec01100e700640c8401f84863b5c41f8425065a01cc03e808302aa022c00f879c8107090c76b883f084a016c16f407d84860ca416a832d107e02a4041933502a62e7203dc7990f2e1e147c280b880af00640a04049914e03ec09940398066019403080488067021c0b3402180420cec0a680f101da03a4035936e805b066c99a401b9b2a027c786813f01f61bc200bc039005a13ec00b81610886006c019856d2322019418d809f09264a72019c057007213fc019816680af00e406484ff09f6005c0b0801b01e2010407480ed25560eac2b3805700ea036c0b34057834a141432980351fa6173c44481668067036c19d8020802f00cc01c801702cd014e21a81a4809b0cec074402d803613fc241847f005a15bc31d855500a500b6016804b01e649d2016c02d007211fc683807b090615bc27d845701b616a4331839500ae12a407a82ff078a02bc026402d88fe341c27f80c9090600b42b7407b890615bc06484ff006600b63c6802d05a607b40f5940b266901360ac80c88073132400e801b062a400200dc0390992168c2b0801b0b4e115c02684fb09fe2afc8c884430192044c1d6900124aa3ba481283c70c86341c4de80bf05ea4cd475e8330809b00e426485a30ac2115c1db83b50ace1a5c0149271009a400201cc4ff0036059a000c0850002005c04281b5010a00e419c811a807300e4046807b09fa034c27f807d08a2021404a87990f2e1d6c7c283390126037c0c792410ca6335c0d84095810a0a8427e86d5053d023600c8e86810f0ce4042c4fd0032031404284330241021600c8121003201ec05b80d309fe034406293cb0a0a0ec4572407d8032061a03dc0190292197c1268039063501de00c81488073006404d8148804b090c0cf86190daa173c14b80e313ed006601280330022006401c80d300ee13fc0cc8011037a00d40b883dd02c20ec404281a50a0a029a03bc0d3003200cc01c8025006a00440de81650666028c21a81a509f60ec40b8403f878601ea01cc0d3006613f40b084fd003213fc0128035002200e41ee80ff024e02840368064807313f400c803f09fe00940d08503006600e48b690c7059a440c04a8667047e053c0a8842f02b23a4c20e82091ede01dc0ae4039806a01f4042809900724d0c06740858762447c8b783f880fb0584042403f89fe00fa03bd103059a00cc0b084430aaa00640088025006a4aa439c847b010e01dc03e826a808f15c42d4403f807e13f4019844302c2011a042c10f01fe049430480a080ef0f74193839d20c601dc6d7407d821e06dc050407787ba0b5c74740478636356c2678f28807f13f401990c702f205dc0ba8065088605846ad84cf1cbe35047ba8db100c200fa00cc04701a6197c00c934a808f034c00c92d5062e023401980d30032011c27e8011004a00d403e80ad017a2cbc132808502e63df403b40858c0a492a03ec08d010a01f4135408581a600640468097004a055c019804709fa02142248d45029e05840c98f2480fb00cc069802502ae13f4008803523f201f419983dd025224d4095409789fa02ac850836504ca0afc144863f0d19023606984fd0066009401a8011011a02fc8508ff702ae02c2046c209040e00cc0698019008e13f40088025006a025c0568157014a155404680b1862e0ccc088812b07ba04a421b84431e49029610380d3003200440b9822725aa0c5c0c5812d0666035204bc2070066034c00c804709fa009401a8011012e05cc11392d500ef0c5c0c58077025a049204bc4fd012e0b3489e931b0c09025e162831703160894221816101f901de18b800702e606142a9812d213601da023c071014a02c49128fc50589006601981b900320eac28184fd0022009401a84ff037a0f740c08171223e1d7c0b587470f1100660128357012e011c32f9363016a32dc00c81a702dd06e6019802503720d5c04b80470cbe4d8c05a9135196e2fc40d392a8837306e405980bf015a336a0dcc025006a07041ee81a109fa00cc0dc8085089205847a783b109fe05c20dcc1c1004a068427e8033063e06e20e0c011037b0ccc08841b988860fda0dbc297046e174c33b861b0f321e5c3c28f850b6e0b1c1ec8503004206dc07f833b0a0a034c07841b78f0a08dc7c7809d06860c9c02841a786aa069c0f385ad065906d619c8216834b0fe446393b482db13ec27e816d02bd06862118156832f008c0b341939e56134c70b4165842e0cec27e80e882b3) (q (ReplayFast.packedGroup 6 0x140b18a628057001418a80208017002c4e94027800a08840134021800219d40028001005e008491581d480430004002802f005600d42d385a3004a00840fc8b131586089c08140358002001401780370ada169c0bf84fd162609aa017c005002e00bc6ca802b001a00d44e785ea806b00d40008017005615b401b93b10b4600546ee8bb0806f000401585a7004100d60ad8e43005e3654015800d253a03342498dd70312084c81c86e31da500be0008005005e00ac00a8017161a006401980bf015a169c2f482c501f900ce1e38017229100be08c8544805700ac721802f013e09c406e402f8002005c915802f04f63ca2017c001000a124c94e838b1b2a0eac0158e43033a48ac0fc926b14de34a41868ee3002e01842d3810d0ada072412a826b01963f82015c145027e35547948d95071600aa012d22b0001008600280ef0de500760028d568027001418a400b800a0cdc0ec4005800200ec0058001000a0064009806100aa03940a180068017001400c80131356002c00dc0410391002e00280170296045c00c80d90026185419d8fcd136606542ec8d9a800b000409c8001000a06bc009801d096200cc0698025001610e429a85050ede00bc3a7801b00da00842d189628037000400281c70396005c019801d01a600940058505096200bc0d785350ee61a6c009833908724ed43b68f8500aa006c36a829707060cfc7f685a3178d006e5828c3700b630e2005c0010066009400281cd002e007406980550082004c25880cf006a41cc00d87570e9e258421a87110672002c5dd91ef1612194c0fe90150a36313a01ac001000a073400b80cf00aa0ec45dd85a3189a039c54b401b800200140e68017019e00cc012801d01a6004c25890730ea61a6c19c93b50036247c0dd89828037000400281cd0036005c01a801c804b00040198005039a006c00b801d004a033c9d28989221e00d60058f1502323652012c001000a005c00e80d3006606bc0208013096210e429c876f0ee61d3c34d8339006a30fc4578b1f0ffa00942d18c7e806b178401089688067000400b80410066322402a8bcb0ca600140e68c3b019e006c00e84b10866034c28284c71e560cfc24783831e12509c8344033800a07340d78041006e034c01a8033130900de0008005039a005c00d8041002600742588cb1012206ac631843301d6046478a40358002004c00e84b10a6a28443b7810b0e9e00844b2401b800a07340084005808213f422184fd0712001488a804102b60dbc00d81c90046390c6948037051a375c000801d0ada00aa00dc0010712001488a8385050e056c00e836f0036390c030805f0ada034c2a2848d0926201c93685a31e56375c1fb8f25000e258c0c6840f04a2083c0d9401b8082010a002c001070a010400b801d000a13f4221803527623f2c2b381190b463774003801b252e25846b481a905fa04ca00dc001003a110c0e48015004635a417e801a806b000427e801d071201042218385050e1514249803f006a17a402381c9002a008c01c4047800e110c94b804380c2258201fc001003a110c2a284931ad2258400a85a3246e2ec2002c00100820e141c48ff1050e00742d1803f023213f40c1832501b201e42b38004807f15bc000801d071201049ad8c0f0c8607bc2a2402b89261512009c0010b4e000400e84cb031e04f400080550002058c00985a314d9004e0008043084200740b185a7039200ac6dd801714ce123c24584b10ba2154c00985b30f320f643a78051007e41ca021c00102c6169c00e802b091e124c24584cb0cb2155c2d1864701f604cc05d80bd1ab2336437e861114ea19cc9d540418b4e0002015c00d00c200aa01ac017161900ae000800d003a132c01a80390ce600aa01fc0171a2500e600084a10ce6355201ac03502fa00e201ac001105600e4006801d0996063c32c803f1ad2027c0e58279006a013c20d841d14ea12bc6ed8505013900fe000803b8ce6007201ac001006a007201cc001001a00743398017022e35a40008017022e00742658fb72082027a01ac4cb208100ce03081c8805f10e4299400b8016063a015c3e30885008e21c8f80803f03d48c140198b460002008c17b0001003e27e84428003005c01c80110002021c0af4001804600bc019800f010e0cec020802b01da04d40008615003201d4121812f006a0adc07c81151eb217fc1aa801f065a09a40a3815503fa37fc38591ee806b00cc000802b0032021c03a8243025e00bc00780410ca6185413382e1003e07f419f8c508057008c01f802f0066000430a85a902da021c19d803b026a01d402082cb01e2030401580350762014a015c555000200bc121802b025e07f416c8435008500fe017800f00650006000802f032e085c19d8339010a03a2017c077028100b60d681588047008c0a4807f0bb5008e02b800f0bb500861d884b320e5003e02a803f004201541258085005e440c00790c7008e4cd400b81170346008c01680652596047403081c9086a018a023c03f218e04040f9403f80aa008c02381728043015c8b6824122060b34104855506d9006602b8023003204d403a806b01da00848638147002e00ec0328011009a07f4007874d0bc1008600c80750082194c0768057004601ac01a8017007600fc11b805900ce19f419f80210659019e3e3869b245d) (ReplayFast.packedGroup 5 0x100320014020806100050006008800f00820024020800f001600440038001002613f400680d300c200f4460803e8027005c02784bb096613f401f400b80160cec007801100c2011a008c3330015003e02080028017058c00586150035002e0b18003800600445308001002e007401784fd001e023c00540118026007400080108027004c27e802e8027005c2218ffd0056007c085801480230ccc028400d801a013421a803480130184021400380060b6c00940018022002416683630002030c89a864120b602049764011800600441799135052604c40149177005a336a008c00300ba0bcc008848722ed004600182f305f244d2003c0130007009400c8041002200cc02a800300a6001c24484930045001e01083cd0a8a15b473e8031046200dc0138006806701040088ffd0041008e1668300801b10e42198048800700640128041088600840068003000d00360068033004610e415a8c4c8067072462b8211177d00362198435020e0722002c005001900c61618ee08047008c2218020805b005c02080ad006200641e393b1075a110c27e93b115863b9200fc019007600b401c801f008200841d6801700b600cc8a48b0d0166109c02c902501ee012c022826b00ad007e016802100b6005c00f403b83a200b200fc567003d00be0178b59007500160028088800301bc000405d80ba000202dc005173501660028b2e80af001437f40558cea0002029c65b000101460028a76809f00140ec404d800a2fd2024c00517ed011e00288e8808700144ac403f800a254a01ec00512b900ee0028a62806f00141604035800a306a017c00506663b3a016c00101d600b41e78da8805b0014000802f003200b42b68d7b006a08d46c585a7165d00d6000802f0032005c2e680eb003a00ac25d8014805f000407583d31b4100b600080eb07a60f3c6d08f951b5100ae00281e1001700d400684c1000a00d4016802b005e00dc00681d9037e002c29586771cbe49ac166832b029e035c28281591ee900de00281d9001612c419a8ad3059a0cac76e8b6b028e035c210850526fd00be01a802b005a00e4002800d096e14ac01781bf2302397c3b781d50eb60b341958147006d00e60008673004100b60028021005a19dc17a81a9009100de90480d6805b00b401b80350a56008401e811d001900b601b80350a56003401d80d30a5619dc282802d007100ee002926b023900e66d981371be500de0068037006a130408b810514f2034a01bc06114cd00d60c78163001a299c25d803509fa267201ac00102b6042408b80ea805f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35069 : (runProg 6 (evenMask 217) (s35069,get4 s35069 0) p35069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h36 h64 h76 h84 h90 h93 h100 h102 h107 h114 h116 h118 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s35069 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4051 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,Z4987,Z875,Z875⟩,⟨(R (R Z1950 u46 46) u54 54),Z5612,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2865,Z7300,Z2865,Z2865⟩⟩,⟨⟨Z270,Z4431,Z270,Z270⟩,⟨(R u7 Z1149 7),(R Z5099 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z5783,Z2177,Z2177⟩,⟨Z3255,(R Z7527 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4755 u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6932,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3528,Z7723,Z3528,Z3528⟩⟩,⟨⟨(R u110 Z696 110),(R Z4884 u76 76),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1649,(R Z5378 u90 90),Z1649,Z1649⟩,⟨(R u116 Z2642 116),Z7099,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,Z5019,Z954,Z954⟩,⟨(R u71 Z2016 71),Z5644,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7398,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4551 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1195,(R Z5149 u84 84),Z1195,Z1195⟩,⟨(R u107 Z2234 107),Z5836,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3341,(R Z7588 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z499,(R Z4781 u76 76),Z499,Z499⟩,⟨(R u93 Z1484 93),Z5285,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2439 107),(R Z6992 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3612,(R Z7751 u28 28),Z3612,Z3612⟩⟩,⟨⟨(R u71 Z740 71),(R Z4908 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5409 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u114 Z2693 114) 116),Z7147,(R u116 (R u114 Z2693 114) 116),(R u116 (R u114 Z2693 114) 116)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4182 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),Z5051,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2076,(R Z5725 u102 102),Z2076,Z2076⟩,⟨(R u121 Z2961 121),(R Z7447 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4655,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R Z5186 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u36 Z2260 36),Z5872,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3390,Z7613,Z3390,Z3390⟩⟩,⟨⟨Z559,(R Z4803 u76 76),Z559,Z559⟩,⟨Z1560,Z5311,Z1560,Z1560⟩,⟨Z2485,Z7027,Z2485,Z2485⟩,⟨Z3671,Z7790,Z3671,Z3671⟩⟩,⟨⟨Z779,Z4930,Z779,Z779⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5462 u102 102),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2761,Z7203,Z2761,Z2761⟩,Z3881⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),(R (R Z4271 u90 90) u102 102),(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨Z1114,(R (R Z5073 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5750 u102 102),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3057 121),Z7480,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4733 u76 76) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1361,(R Z5207 u90 90),Z1361,Z1361⟩,⟨(R u110 Z2323 110),Z6900,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3470,(R Z7690 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4852 u76 76) u102 102),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u93 Z1591 93),(R Z5347 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2548 121),Z7063,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3739,Z7819,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z817 1),(R Z4951 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z5493,Z1894,Z1894⟩,⟨Z2840,Z7266,Z2840,Z2840⟩,(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4070,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z909 114),(R Z5004 u102 102),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1986 7),Z5616,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2872,Z7314,Z2872,Z2872⟩⟩,⟨⟨Z294,Z4451,Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5119 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2217 107),Z5787,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7546,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z453,(R (R Z4761 u76 76) u84 84),Z453,Z453⟩,⟨Z1389,(R Z5261 u102 102),Z1389,Z1389⟩,⟨Z2411,Z6939,Z2411,Z2411⟩,⟨Z3550,(R Z7736 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),(R Z4888 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5390 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2646 116),Z7121,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4127 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z5033,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),Z5648,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2923 116),Z7407,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4575,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z5155 u84 84),Z1203,Z1203⟩,⟨(R u107 Z2238 107),Z5846,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3355,(R Z7592 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R Z4786 u76 76) u90 90),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5291,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2451,(R Z6996 u28 28),Z2451,Z2451⟩,⟨Z3644,(R Z7759 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z748 71),(R Z4914 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5414 u90 90),Z1706,Z1706⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7153,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,Z5055,Z1072,Z1072⟩,⟨(R Z2080 u102 102),(R Z5730 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3018,(R Z7452 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4667,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5191 u84 84),Z1235,Z1235⟩,⟨(R u107 Z2271 107),Z6887,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3425,Z7623,Z3425,Z3425⟩⟩,⟨⟨(R Z620 u29 29),(R Z4811 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1574 u29 29),(R Z5317 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u110 Z2493 110),Z7040,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3677,Z7799,Z3677,Z3677⟩⟩,⟨⟨Z794,Z4935,Z794,Z794⟩,⟨(R u36 (R u4 Z1822 4) 36),Z5469,(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7220,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5080 u84 84) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2136,Z5764,Z2136,Z2136⟩,⟨Z3071,Z7494,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R Z4738 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z5214,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u110 Z2330 110),Z6910,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3491,(R Z7696 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4858 u76 76) u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1597,(R Z5351 u90 90),Z1597,Z1597⟩,⟨(R u116 (R u114 Z2590 114) 116),(R Z7072 u28 28),(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,⟨Z3756,Z7829,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),Z4958,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u102 102),Z5504,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2850,Z7274,Z2850,Z2850⟩,(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4084,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R Z5009 u102 102),Z926,Z926⟩,⟨(R u7 Z1993 7),Z5629,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2876,Z7338,Z2876,Z2876⟩⟩,⟨⟨(R Z298 u102 102),Z4467,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1172 71),(R Z5126 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2223 107),Z5820,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3319,Z7557,Z3319,Z3319⟩⟩,⟨⟨Z462,(R (R Z4766 u76 76) u84 84),Z462,Z462⟩,⟨Z1393,(R Z5266 u102 102),Z1393,Z1393⟩,⟨(R u107 Z2428 107),Z6953,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3570,(R Z7741 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),(R Z4899 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5395 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z7129 u28 28),Z2651,Z2651⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4146 u84 84) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),Z5038,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u36 Z2036 36),Z5652,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2941 57),Z7416,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4623,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5169 u84 84),Z1210,Z1210⟩,⟨Z2242,Z5851,Z2242,Z2242⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4792 u76 76) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5296,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2463,Z7009,Z2463,Z2463⟩,⟨Z3651,(R Z7765 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z762,(R Z4919 u84 84),Z762,Z762⟩,⟨(R u36 Z1723 36),Z5433,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2738,Z7163,Z2738,Z2738⟩,Z3861⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4227,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1082,(R (R Z5062 u84 84) u102 102),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z5735 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z7463,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4699,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5197 u90 90) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z6891 u28 28),Z2295,Z2295⟩,⟨Z3441,Z7629,Z3441,Z3441⟩⟩,⟨⟨(R u93 Z631 93),(R Z4830 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1580 93),(R Z5323 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2507,Z7048,Z2507,Z2507⟩,⟨Z3710,Z7805,Z3710,Z3710⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4941 u90 90) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 (R u4 Z1831 4) 36),Z5481,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨Z2826,Z7244,Z2826,Z2826⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5085 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2160 u58 58),Z5769,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7512 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4744 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5221,Z1370,Z1370⟩,⟨Z2339,Z6920,Z2339,Z2339⟩,⟨Z3503,Z7707,Z3503,Z3503⟩⟩,⟨⟨Z679,(R Z4865 u76 76),Z679,Z679⟩,⟨(R u30 Z1608 30),(R (R Z5368 u90 90) u102 102),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2613,Z7077,Z2613,Z2613⟩,⟨Z3760,Z7837,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z849 65),Z4963,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R Z5598 u102 102),Z1925,Z1925⟩,⟨Z2855,Z7283,Z2855,Z2855⟩,(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4095,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u3 3),Z5014,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2007 71),Z5634,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7358 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4535 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1187,(R (R Z5144 u84 84) u102 102),Z1187,Z1187⟩,⟨(R u107 Z2228 107),Z5830,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3333,(R Z7578 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4771 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5273,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2434 107),Z6978,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3579,(R Z7747 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z4903 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5400 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R Z7134 u28 28),Z2657,Z2657⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4174 u84 84),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1044 u29 29),Z5047,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u36 Z2047 36),(R Z5713 u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7436,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4643,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,(R Z5175 u84 84),Z1223,Z1223⟩,⟨(R u36 Z2256 36),Z5866,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3384,Z7607,Z3384,Z3384⟩⟩,⟨⟨Z550,(R (R Z4797 u76 76) u90 90),Z550,Z550⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5305,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7022,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3661,Z7773,Z3661,Z3661⟩⟩,⟨⟨Z773,Z4924,Z773,Z773⟩,⟨(R (R Z1760 u100 100) u102 102),Z5442,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7192 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u36 (R u4 Z156 4) 36),Z4251,(R u36 (R u4 Z156 4) 36),(R u36 (R u4 Z156 4) 36)⟩,⟨(R Z1099 u54 54),(R Z5069 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2115 121),(R Z5745 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7469,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4711,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5203 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6895,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,(R Z7647 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z647,(R Z4835 u76 76),Z647,Z647⟩,⟨Z1586,(R (R Z5341 u90 90) u102 102),Z1586,Z1586⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7055,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3733,Z7812,Z3733,Z3733⟩⟩,⟨⟨(R Z809 u76 76),(R Z4947 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,Z5487,Z1871,Z1871⟩,⟨Z2830,(R Z7253 u28 28),Z2830,Z2830⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨Z263,Z4358,Z263,Z263⟩,⟨(R u7 Z1143 7),(R (R Z5091 u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z5773,Z2164,Z2164⟩,⟨Z3231,(R Z7522 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),(R Z4749 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5240,Z1376,Z1376⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6926,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3519,Z7713,Z3519,Z3519⟩⟩,⟨⟨(R u110 Z687 110),(R Z4878 u76 76),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5372 u90 90) u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2635 u52 52),Z7088,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3784,Z7847,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z856 65),Z4981,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5606 u102 102),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2860,Z7294,Z2860,Z2860⟩,(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4058 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z4989,Z885,Z885⟩,⟨Z1977,Z5613,Z1977,Z1977⟩,⟨Z2866,Z7301,Z2866,Z2866⟩⟩,⟨⟨Z285,Z4439,Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5101 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z2180 110),Z5784,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3257,(R Z7528 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z436,(R (R (R Z4757 u76 76) u84 84) u102 102),Z436,Z436⟩,⟨Z1386,Z5246,Z1386,Z1386⟩,⟨Z2401,Z6933,Z2401,Z2401⟩,⟨Z3545,Z7724,Z3545,Z3545⟩⟩,⟨⟨(R Z699 u94 94),(R Z4885 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5379 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2643 116),Z7100,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z5020,Z958,Z958⟩,⟨(R u71 Z2018 71),Z5645,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2910 116),Z7400,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4559,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1197,(R Z5150 u84 84),Z1197,Z1197⟩,⟨(R u107 Z2235 107),Z5837,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3351,(R Z7589 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z514 u3 3),(R Z4782 u76 76),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u93 Z1485 93),Z5288,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2440 107),(R Z6993 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3613,(R Z7753 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4910 u84 84) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5410 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u114 Z2694 114) 116),Z7148,(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1058 93),Z5052,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5727 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z2962 121),(R Z7448 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,Z4659,Z334,Z334⟩,⟨(R Z1231 u84 84),(R Z5187 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2261,Z6884,Z2261,Z2261⟩,⟨Z3413,Z7614,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z561 4),(R Z4805 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1563,Z5312,Z1563,Z1563⟩,⟨Z2487,Z7031,Z2487,Z2487⟩,⟨Z3672,Z7791,Z3672,Z3672⟩⟩,⟨⟨Z780,Z4932,Z780,Z780⟩,⟨(R u107 Z1805 107),(R Z5463 u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2764,Z7204,Z2764,Z2764⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4275 u90 90),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1123 u94 94),(R (R Z5075 u84 84) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5751 u102 102),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7483,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4734 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1362 u28 28),Z5209,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u110 Z2325 110),Z6903,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3471,(R Z7692 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z657,(R (R Z4854 u76 76) u102 102),Z657,Z657⟩,⟨(R u93 Z1592 93),(R Z5348 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2550 121),Z7064,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3750,Z7823,Z3750,Z3750⟩⟩,⟨⟨(R u1 Z823 1),Z4953,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z5501,Z1897,Z1897⟩,⟨Z2842,Z7267,Z2842,Z2842⟩,(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4071,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5005 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5625,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2873,(R Z7322 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R Z295 u102 102),Z4455,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5120 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2219 107),Z5788,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7547,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z456,(R (R Z4763 u76 76) u84 84),Z456,Z456⟩,⟨Z1390,(R Z5263 u102 102),Z1390,Z1390⟩,⟨(R Z2423 u43 43),Z6940,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,(R Z7737 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),(R Z4895 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5392 u90 90),Z1659,Z1659⟩,⟨(R u116 Z2647 116),Z7123,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4128 u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),Z5034,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),Z5649,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7412,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4583,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1205,(R Z5156 u84 84),Z1205,Z1205⟩,⟨(R u107 Z2239 107),Z5848,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3357,(R Z7593 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R (R Z4788 u76 76) u90 90) u102 102),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5293,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2454,(R Z6997 u28 28),Z2454,Z2454⟩,⟨Z3645,(R Z7760 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z749 71),(R Z4916 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5415 u90 90),Z1712,Z1712⟩,⟨Z2719,Z7154,Z2719,Z2719⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4211 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5056,Z1076,Z1076⟩,⟨(R Z2081 u100 100),(R Z5731 u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3019 57),Z7454,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4671,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z5192 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2274 107),Z6888,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3427,Z7624,Z3427,Z3427⟩⟩,⟨⟨Z621,(R Z4812 u76 76),Z621,Z621⟩,⟨(R Z1577 u29 29),(R Z5319 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u110 Z2495 110),Z7042,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3691,Z7800,Z3691,Z3691⟩⟩,⟨⟨Z798,Z4936,Z798,Z798⟩,⟨(R u36 Z1823 36),Z5470,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7223,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4303 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5081 u84 84) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2145,Z5765,Z2145,Z2145⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7496,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4740 u76 76) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1366 u28 28),Z5215,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2332,Z6911,Z2332,Z2332⟩,⟨Z3498,Z7698,Z3498,Z3498⟩⟩,⟨⟨(R u30 Z666 30),(R Z4861 u76 76),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1598,(R (R Z5363 u90 90) u102 102),Z1598,Z1598⟩,⟨(R u114 Z2596 114),Z7074,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3757,Z7833,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z843 65),Z4959,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u102 102),Z5505,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2852,Z7275,Z2852,Z2852⟩,(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4091,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,(R Z5010 u102 102),Z928,Z928⟩,⟨(R u7 Z1995 7),Z5630,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2877,Z7340,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z302 7),(R Z4515 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R (R Z5138 u84 84) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2224 107),Z5821,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3321,Z7561,Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4767 u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1427,(R Z5267 u102 102),Z1427,Z1427⟩,⟨Z2430,Z6955,Z2430,Z2430⟩,⟨Z3572,(R Z7742 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R Z4900 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R Z5396 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2652,(R Z7130 u28 28),Z2652,Z2652⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4158 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),Z5039,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u36 Z2041 36),(R Z5709 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2945 57),Z7419,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4631,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R Z5170 u84 84),Z1212,Z1212⟩,⟨(R u36 Z2253 36),Z5852,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3376,Z7601,Z3376,Z3376⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4794 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5297,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7011,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3654,Z7769,Z3654,Z3654⟩⟩,⟨⟨Z765,(R Z4920 u84 84),Z765,Z765⟩,⟨Z1730,Z5435,Z1730,Z1730⟩,⟨(R (R Z2740 u54 54) u61 61),Z7164,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4239,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1084 30),(R Z5063 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2091 57),(R Z5736 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3031 57),Z7464,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4702,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5198 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2310,Z6892,Z2310,Z2310⟩,⟨Z3443,Z7636,Z3443,Z3443⟩⟩,⟨⟨(R u93 Z635 93),(R Z4831 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1581 93),(R Z5324 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2518 57),Z7049,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,Z7808,Z3712,Z3712⟩⟩,⟨⟨(R Z806 u76 76),(R Z4942 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 (R u4 Z1833 4) 36),Z5484,(R u36 (R u4 Z1833 4) 36),(R u36 (R u4 Z1833 4) 36)⟩,⟨Z2827,(R Z7249 u28 28),Z2827,Z2827⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4339,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5770,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z7515,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4746 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R Z5236 u102 102),Z1372,Z1372⟩,⟨(R Z2347 u125 125),(R Z6922 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3505,Z7708,Z3505,Z3505⟩⟩,⟨⟨Z680,(R Z4866 u76 76),Z680,Z680⟩,⟨(R u30 Z1609 30),(R (R Z5369 u90 90) u102 102),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2625,Z7078,Z2625,Z2625⟩,⟨Z3761,Z7839,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z851 65),Z4964,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R Z5600 u102 102),Z1928,Z1928⟩,⟨Z2856,Z7284,Z2856,Z2856⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u3 3),Z5016,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2010 71),Z5635,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7370,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4539 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1189,(R (R Z5145 u84 84) u102 102),Z1189,Z1189⟩,⟨(R u107 Z2230 107),Z5832,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3335,Z7581,Z3335,Z3335⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4773 u76 76) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5274,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2435,Z6984,Z2435,Z2435⟩,⟨Z3609,(R Z7748 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z733 71),(R Z4904 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z5401 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z7136 u28 28),Z2658,Z2658⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4175 u84 84),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1046,Z5048,Z1046,Z1046⟩,⟨Z2050,(R Z5714 u102 102),Z2050,Z2050⟩,⟨(R u121 Z2955 121),Z7437,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,(R Z5176 u84 84),Z1224,Z1224⟩,⟨(R u36 Z2257 36),Z5868,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3385,Z7608,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4798 u76 76) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5307,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u110 Z2481 110),Z7023,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3663,Z7777,Z3663,Z3663⟩⟩,⟨⟨Z774,(R Z4926 u102 102),Z774,Z774⟩,⟨Z1765,(R Z5457 u102 102),Z1765,Z1765⟩,⟨(R Z2745 u61 61),Z7195,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u36 (R u4 Z157 4) 36),(R Z4255 u90 90),(R u36 (R u4 Z157 4) 36),(R u36 (R u4 Z157 4) 36)⟩,⟨Z1103,(R Z5070 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z5746 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7470,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4716,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5204 u90 90),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6896,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3449,(R Z7648 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z652,(R Z4836 u76 76),Z652,Z652⟩,⟨Z1588,(R Z5342 u90 90),Z1588,Z1588⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7058 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3735,Z7814,Z3735,Z3735⟩⟩,⟨⟨(R Z810 u76 76),(R Z4948 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1874,Z5490,Z1874,Z1874⟩,⟨Z2833,(R Z7254 u28 28),Z2833,Z2833⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z267,Z4359,Z267,Z267⟩,⟨(R u7 Z1145 7),(R Z5094 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z5779,Z2171,Z2171⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7523 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4750 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,Z5242,Z1377,Z1377⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6927,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3521,Z7714,Z3521,Z3521⟩⟩,⟨⟨Z689,(R Z4880 u76 76),Z689,Z689⟩,⟨Z1637,(R Z5374 u90 90),Z1637,Z1637⟩,⟨(R Z2637 u52 52),Z7090,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3786⟩,⟨⟨Z859,Z4983,Z859,Z859⟩,⟨(R Z1946 u46 46),(R Z5607 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2862,Z7295,Z2862,Z2862⟩,(R Z4043 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4059 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u50 50),Z4990,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u7 Z1981 7),Z5614,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2868,Z7302,Z2868,Z2868⟩⟩,⟨⟨Z287,Z4442,Z287,Z287⟩,⟨(R u71 Z1161 71),(R (R Z5116 u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),Z5785,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7532,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4758 u76 76) u84 84),Z440,Z440⟩,⟨Z1387,(R Z5258 u102 102),Z1387,Z1387⟩,⟨Z2404,(R Z6936 u28 28),Z2404,Z2404⟩,⟨Z3546,Z7726,Z3546,Z3546⟩⟩,⟨⟨Z705,(R Z4886 u76 76),Z705,Z705⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5380 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2644 116),Z7102,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z5031,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),Z5646,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2911 116),(R Z7401 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4562,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1200,(R Z5153 u84 84),Z1200,Z1200⟩,⟨(R u107 Z2236 107),Z5844,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z4783 u76 76),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u93 Z1487 93),Z5289,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2444 107),(R Z6994 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3616,(R Z7754 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z745 71),(R Z4911 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5411 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2697 116),Z7149,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4191 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1064 93),Z5053,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5728 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2963 121),(R Z7449 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4663,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1233 u84 84),(R Z5188 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u36 Z2262 36),Z6885,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3422,Z7615,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z564 4),(R Z4806 u76 76),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1571,(R Z5314 u90 90),Z1571,Z1571⟩,⟨Z2489,Z7033,Z2489,Z2489⟩,⟨Z3674,Z7797,Z3674,Z3674⟩⟩,⟨⟨Z783,Z4933,Z783,Z783⟩,⟨(R u107 Z1808 107),Z5466,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7208,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3883⟩⟩,⟨⟨⟨Z194,(R Z4276 u90 90),Z194,Z194⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5077 u84 84) u90 90) u102 102),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),(R Z5752 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7485,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4735 u76 76) u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1363 u28 28),(R Z5211 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u110 Z2326 110),Z6905,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3472,(R Z7693 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4856 u76 76) u102 102),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u93 Z1594 93),(R Z5349 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2551 121),Z7068,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3753,Z7826,Z3753,Z3753⟩⟩,⟨⟨(R u1 Z825 1),(R Z4955 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1914,Z5502,Z1914,Z1914⟩,⟨Z2848,Z7268,Z2848,Z2848⟩,(R (R Z4007 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4079 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5007 u102 102),Z917,Z917⟩,⟨(R u7 Z1990 7),Z5627,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2874,Z7326,Z2874,Z2874⟩⟩,⟨⟨(R Z296 u102 102),Z4459,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5124 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2220 107),Z5818,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3263 u125 125),Z7548,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z459,(R (R Z4764 u76 76) u84 84),Z459,Z459⟩,⟨Z1391,(R Z5264 u102 102),Z1391,Z1391⟩,⟨(R Z2424 u43 43),Z6941,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3564,(R Z7738 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),(R Z4897 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5393 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2648 116),Z7124,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4130 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5035,Z969,Z969⟩,⟨Z2030,Z5650,Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R Z7413 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4587,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1206,(R Z5165 u84 84),Z1206,Z1206⟩,⟨(R u107 Z2240 107),Z5849,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3372,(R Z7594 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z531,(R (R Z4789 u76 76) u90 90),Z531,Z531⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5294,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2459,Z7003,Z2459,Z2459⟩,⟨Z3647,(R Z7762 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z751 71),(R Z4917 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1713 36),(R Z5416 u90 90),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2731,Z7155,Z2731,Z2731⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4215,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5057 u84 84) u90 90),Z1077,Z1077⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5733 u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3020 57),Z7457,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4695,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5193 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2280,Z6889,Z2280,Z2280⟩,⟨Z3428,Z7626,Z3428,Z3428⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4827 u76 76) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1578,(R Z5320 u90 90),Z1578,Z1578⟩,⟨Z2498,(R Z7043 u28 28),Z2498,Z2498⟩,⟨Z3707,Z7802,Z3707,Z3707⟩⟩,⟨⟨Z800,(R Z4937 u90 90),Z800,Z800⟩,⟨(R u36 (R u4 Z1825 4) 36),Z5471,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨(R Z2771 u125 125),Z7227,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5083 u84 84) u90 90),Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),Z5766,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7497,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4741 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1368,Z5218,Z1368,Z1368⟩,⟨Z2334,Z6918,Z2334,Z2334⟩,⟨Z3500,Z7705,Z3500,Z3500⟩⟩,⟨⟨(R u30 Z669 30),(R Z4863 u76 76),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1604,(R (R Z5365 u90 90) u102 102),Z1604,Z1604⟩,⟨(R u116 (R u114 Z2602 114) 116),Z7075,(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,⟨Z3758,Z7834,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z845 65),Z4961,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u102 102),Z5506,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2853,Z7278,Z2853,Z2853⟩,(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4092,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z930,(R Z5011 u102 102),Z930,Z930⟩,⟨(R u7 Z1996 7),Z5631,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z7347,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z304 7),(R Z4523 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R Z5140 u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2225 107),Z5822,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3326,Z7563,Z3326,Z3326⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4768 u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5269,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2432 107),(R Z6961 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3575,(R Z7743 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R Z4901 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R Z5398 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2655,(R Z7132 u28 28),Z2655,Z2655⟩,Z3825⟩⟩,⟨⟨⟨Z35,(R Z4162 u84 84),Z35,Z35⟩,⟨(R u4 Z982 4),Z5040,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u36 Z2042 36),(R Z5710 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2946 57),Z7427,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4635,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R Z5171 u84 84),Z1217,Z1217⟩,⟨Z2254,Z5864,Z2254,Z2254⟩,⟨Z3378,Z7605,Z3378,Z3378⟩⟩,⟨⟨Z547,(R (R Z4795 u76 76) u90 90),Z547,Z547⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5303,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7017,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3656,Z7771,Z3656,Z3656⟩⟩,⟨⟨Z770,(R Z4921 u90 90),Z770,Z770⟩,⟨(R u114 Z1746 114),Z5439,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7167,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4243,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z5065 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2093 57),(R Z5737 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),Z7465,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4704,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5200 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6893,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z7639,Z3445,Z3445⟩⟩,⟨⟨(R u93 Z641 93),(R Z4833 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1582 93),(R Z5325 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7050,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3713,Z7809,Z3713,Z3713⟩⟩,⟨⟨(R Z807 u76 76),(R Z4944 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 (R u4 Z1836 4) 36),Z5485,(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩,⟨Z2828,(R Z7250 u28 28),Z2828,Z2828⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4342,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5771,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7517,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4747 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5237,Z1373,Z1373⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6924,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3506,Z7709,Z3506,Z3506⟩⟩,⟨⟨(R u110 Z682 110),(R Z4867 u76 76),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1614,(R (R Z5370 u90 90) u102 102),Z1614,Z1614⟩,⟨Z2632,Z7082,Z2632,Z2632⟩,⟨Z3762,Z7843,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z853 65),Z4965,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z5601 u102 102),Z1931,Z1931⟩,⟨Z2858,Z7286,Z2858,Z2858⟩,(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4107,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u3 3),Z5017,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2012 71),Z5636,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7378,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4543 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1191,(R (R Z5146 u84 84) u102 102),Z1191,Z1191⟩,⟨(R u107 Z2232 107),Z5833,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3337,Z7583,Z3337,Z3337⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4774 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5275,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2437,Z6986,Z2437,Z2437⟩,⟨Z3610,(R Z7749 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4905 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z5402 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z7145,Z2659,Z2659⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4176 u84 84),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1049 u29 29),Z5049,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2054,(R Z5715 u102 102),Z2054,Z2054⟩,⟨(R u121 Z2956 121),(R Z7445 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4647,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R Z5177 u84 84),Z1228,Z1228⟩,⟨Z2258,Z5869,Z2258,Z2258⟩,⟨Z3386,Z7609,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z555 4),(R Z4800 u76 76),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5308,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u110 Z2482 110),Z7024,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3665,Z7778,Z3665,Z3665⟩⟩,⟨⟨Z776,Z4927,Z776,Z776⟩,⟨(R u36 Z1768 36),(R Z5460 u102 102),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2757,Z7197,Z2757,Z2757⟩,Z3875⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),(R Z4262 u90 90),(R u36 (R u4 Z159 4) 36),(R u36 (R u4 Z159 4) 36)⟩,⟨Z1105,(R Z5071 u84 84),Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R Z5748 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z7474,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4719,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1355,(R Z5205 u90 90),Z1355,Z1355⟩,⟨(R Z2321 u61 61),Z6897,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,Z7668,Z3454,Z3454⟩⟩,⟨⟨Z653,(R Z4837 u76 76),Z653,Z653⟩,⟨Z1589,(R Z5344 u90 90),Z1589,Z1589⟩,⟨(R u121 Z2544 121),Z7060,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3737,Z7816,Z3737,Z3737⟩⟩,⟨⟨Z811,(R Z4949 u90 90),Z811,Z811⟩,⟨Z1879,Z5491,Z1879,Z1879⟩,⟨Z2834,Z7258,Z2834,Z2834⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨Z268,Z4364,Z268,Z268⟩,⟨(R u7 Z1146 7),(R Z5095 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u110 Z2173 110),Z5780,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7524 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4751 u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5243,Z1379,Z1379⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6928,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3524,Z7715,Z3524,Z3524⟩⟩,⟨⟨(R u110 Z691 110),(R Z4881 u76 76),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1638,(R Z5375 u90 90),Z1638,Z1638⟩,⟨(R Z2638 u52 52),Z7096,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3787⟩,⟨⟨Z864,Z4984,Z864,Z864⟩,⟨(R (R Z1948 u46 46) u54 54),Z5609,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2863,(R Z7297 u28 28),Z2863,Z2863⟩,(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4060 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z897 114),(R Z5002 u102 102),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1984 7),Z5615,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2869,Z7303,Z2869,Z2869⟩⟩,⟨⟨Z290,Z4443,Z290,Z290⟩,⟨(R u71 Z1163 71),(R Z5117 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2216 107),Z5786,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7535,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z452,(R (R Z4760 u76 76) u84 84),Z452,Z452⟩,⟨Z1388,(R Z5260 u102 102),Z1388,Z1388⟩,⟨Z2409,Z6938,Z2409,Z2409⟩,⟨Z3547,(R Z7734 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),(R Z4887 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5381 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2645 116),Z7103,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4119,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z5032,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),Z5647,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2914,Z7404,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z319 71),Z4571,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1201,(R Z5154 u84 84),Z1201,Z1201⟩,⟨(R u107 Z2237 107),Z5845,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z4784 u76 76) u90 90),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R u93 Z1490 93),Z5290,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2446 107),(R Z6995 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3620,(R Z7755 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),(R Z4913 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5413 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u114 Z2703 114) 116),Z7152,(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4195,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1067 93),Z5054,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5729 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7450 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R Z5189 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2269 107),Z6886,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3424,Z7618,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4810 u76 76),Z599,Z599⟩,⟨Z1572,(R (R Z5316 u90 90) u102 102),Z1572,Z1572⟩,⟨(R u110 Z2491 110),Z7038,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3675,Z7798,Z3675,Z3675⟩⟩,⟨⟨Z787,Z4934,Z787,Z787⟩,⟨(R Z1814 u100 100),Z5468,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7217 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5078 u84 84) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7491 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z387,(R Z4736 u76 76),Z387,Z387⟩,⟨(R Z1364 u28 28),Z5212,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2328 110),Z6906,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3489,(R Z7694 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z663,(R (R Z4857 u76 76) u102 102),Z663,Z663⟩,⟨(R u93 Z1595 93),(R Z5350 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 (R u114 Z2589 114) 116),Z7069,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,⟨Z3754,Z7827,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z827 1),Z4956,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1919 u102 102),Z5503,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2849,Z7273,Z2849,Z2849⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4083,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R Z5008 u102 102),Z924,Z924⟩,⟨(R u7 Z1992 7),Z5628,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2875,Z7337,Z2875,Z2875⟩⟩,⟨⟨(R Z297 u102 102),Z4463,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1171 71),(R Z5125 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2222 107),Z5819,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3317,Z7552,Z3317,Z3317⟩⟩,⟨⟨Z460,(R (R Z4765 u76 76) u84 84),Z460,Z460⟩,⟨Z1392,(R Z5265 u102 102),Z1392,Z1392⟩,⟨(R Z2426 u43 43),Z6942,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3568,(R Z7740 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),(R Z4898 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5394 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2649 116),(R Z7128 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z5037,Z971,Z971⟩,⟨(R u36 Z2031 36),Z5651,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z2940 57),Z7415,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4588,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1207,(R Z5167 u84 84),Z1207,Z1207⟩,⟨(R u107 Z2241 107),Z5850,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4791 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5295,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2461,Z7005,Z2461,Z2461⟩,⟨Z3649,(R Z7763 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z758,(R Z4918 u84 84),Z758,Z758⟩,⟨(R u36 Z1714 36),(R Z5417 u90 90),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2735,Z7158,Z2735,Z2735⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4223,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5060 u84 84),Z1079,Z1079⟩,⟨Z2083,(R Z5734 u102 102),Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7461,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4698,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u121 Z1276 121),(R Z5195 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6890,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3430,Z7627,Z3430,Z3430⟩⟩,⟨⟨(R u93 Z628 93),(R Z4828 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1579 u29 29),(R Z5322 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2505 u128 128),Z7046,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3708,Z7803,Z3708,Z3708⟩⟩,⟨⟨Z804,(R Z4939 u90 90),Z804,Z804⟩,⟨(R u36 (R u4 Z1827 4) 36),Z5472,(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩,⟨Z2825,Z7241,Z2825,Z2825⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5084 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5767,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7508,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4743 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1369,Z5219,Z1369,Z1369⟩,⟨Z2336,Z6919,Z2336,Z2336⟩,⟨Z3501,Z7706,Z3501,Z3501⟩⟩,⟨⟨(R Z674 u46 46),(R Z4864 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1606,(R (R Z5366 u90 90) u102 102),Z1606,Z1606⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7076,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3759,Z7836,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z847 65),Z4962,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,Z5507,Z1923,Z1923⟩,⟨Z2854,Z7280,Z2854,Z2854⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z5013,Z935,Z935⟩,⟨(R u7 Z1997 7),Z5633,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,(R Z7357 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),(R Z4524 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R (R Z5141 u84 84) u102 102),Z1182,Z1182⟩,⟨(R u107 Z2226 107),Z5829,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3328,(R Z7568 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4769 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5270,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2433 107),Z6976,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3577,(R Z7744 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z723 7),(R Z4902 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5399 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z7133 u28 28),Z2656,Z2656⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4172 u84 84),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z5041,Z1023,Z1023⟩,⟨Z2044,(R Z5712 u102 102),Z2044,Z2044⟩,⟨(R u57 Z2947 57),(R Z7434 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4639,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5174 u84 84),Z1222,Z1222⟩,⟨Z2255,Z5865,Z2255,Z2255⟩,⟨Z3382,Z7606,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4796 u76 76) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5304,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7018,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3658,Z7772,Z3658,Z3658⟩⟩,⟨⟨Z771,Z4922,Z771,Z771⟩,⟨(R u114 Z1758 114),Z5441,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7181,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4248,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1090 30),(R Z5066 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5744 u102 102),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3045 121),Z7468,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4707,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 Z1305 30),(R Z5201 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6894,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,(R Z7644 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u93 Z644 93),(R Z4834 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1583 93),(R Z5326 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7054,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3715,Z7811,Z3715,Z3715⟩⟩,⟨⟨Z808,(R Z4945 u90 90),Z808,Z808⟩,⟨(R (R u36 Z1839 36) u52 52),Z5486,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2829,(R Z7252 u28 28),Z2829,Z2829⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z247,Z4355,Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5089 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u110 Z2163 110),Z5772,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3211,Z7518,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),(R Z4748 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5239,Z1375,Z1375⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6925,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3517,Z7712,Z3517,Z3517⟩⟩,⟨⟨(R u110 Z685 110),(R Z4876 u76 76),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u30 Z1620 30),(R (R Z5371 u90 90) u102 102),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2634 u52 52),Z7084,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,Z7845,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R Z4980 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R Z5605 u102 102),Z1937,Z1937⟩,⟨Z2859,Z7293,Z2859,Z2859⟩,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4111,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u3 3),Z5018,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2013 71),Z5637,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7379,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4548 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R (R Z5147 u84 84) u102 102),Z1193,Z1193⟩,⟨(R u107 Z2233 107),Z5835,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3339,Z7584,Z3339,Z3339⟩⟩,⟨⟨Z493,(R Z4777 u76 76),Z493,Z493⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5276,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2438 107),Z6988,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3611,(R Z7750 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z739 71),(R Z4906 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5408 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z7146,Z2665,Z2665⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4178 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1051 93),Z5050,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2064,(R Z5716 u102 102),Z2064,Z2064⟩,⟨(R u121 Z2957 121),(R Z7446 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4654,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5185 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u36 Z2259 36),Z5871,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3388,Z7611,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4802 u76 76) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,Z5309,Z1553,Z1553⟩,⟨(R u110 Z2484 110),Z7026,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3670,Z7787,Z3670,Z3670⟩⟩,⟨⟨Z777,Z4929,Z777,Z777⟩,⟨(R u36 Z1771 36),(R Z5461 u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2758,Z7198,Z2758,Z2758⟩,Z3880⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),(R Z4263 u90 90),(R u36 (R u4 Z160 4) 36),(R u36 (R u4 Z160 4) 36)⟩,⟨Z1108,(R Z5072 u84 84),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5749 u102 102),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7479,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4727,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R Z5206 u90 90),Z1358,Z1358⟩,⟨(R u110 Z2322 110),Z6898,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3469,(R Z7689 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z654,(R (R Z4851 u76 76) u102 102),Z654,Z654⟩,⟨(R u93 Z1590 93),(R Z5345 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2547 121),Z7061,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3738,Z7818,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z814 1),(R Z4950 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5492,Z1893,Z1893⟩,⟨Z2836,Z7265,Z2836,Z2836⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z269,Z4367,Z269,Z269⟩,⟨(R u7 Z1148 7),(R Z5097 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u110 Z2175 110),Z5782,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7526 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z5244,Z1381,Z1381⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6931,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3525,Z7718,Z3525,Z3525⟩⟩,⟨⟨(R u110 Z693 110),(R Z4882 u76 76),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1640,(R Z5377 u90 90),Z1640,Z1640⟩,⟨(R u116 Z2640 116),(R Z7097 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3789⟩,⟨⟨Z866,Z4986,Z866,Z866⟩,⟨(R (R Z1949 u46 46) u54 54),Z5610,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2864,Z7299,Z2864,Z2864⟩,(R Z4047 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35069 ok35069)
