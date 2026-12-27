import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s36912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 57349) (lf 57349)) (node (lf 6644097059) (lf 1117024657037197323) (lf 6644097059) (lf 6644097059)) (node (lf 5570650179) (lf 1117002670965456950) (lf 5570650179) (lf 5570650179)) (node (lf 131407411765419) (lf 7305586267904576503816) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 13490004101) (lf 13421969419) (lf 13490004101) (lf 13490004101)) (node (lf 101166882259080) (lf 128657491050520) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906463941) (lf 125358956937316) (lf 15906463941) (lf 15906463941)) (node (lf 974947) (lf 6051207673089068548108) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1116987273641295883) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1035945572509204566) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 9372063008604333998182) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783983) (lf 8191246163922941165590) (lf 17114783983) (lf 17114783983))) (node (node (lf 10330573011789929414664) (lf 126457260073062) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526455) (lf 9150620983040286703660) (lf 12953526455) (lf 12953526455)) (node (lf 17181638816) (lf 1103478676735262756) (lf 17181638816) (lf 17181638816)) (lf 3162407))) (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 136349911810072) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369576645) (lf 8855464076158700388406) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 7305649318299359805448) (lf 1957999) (lf 1957999))) (node (node (lf 1206988890464952330) (lf 139647037456408) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 26941055131661) (lf 1144046255204073496) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1117021363871088746) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 5903633724897170210836) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1053941277911760948) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1080990364876013670) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 1103492968507588616) (lf 8120901719) (lf 8120901719)) (node (lf 3227907) (lf 1071944679627030560) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 1035945571368353878) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581245) (lf 9371765743541136310324) (lf 1581245) (lf 1581245)) (node (lf 1876069) (lf 1103489672657010736) (lf 1876069) (lf 1876069)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1053941275965161496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486189767) (lf 1117002671636545600) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203907735787) (lf 8781415865796572561416) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 385055) (lf 125354795655268) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 1035926880811532340) (lf 130303739076749) (lf 130303739076749)) (node (lf 712787) (lf 9371981935014948159574) (lf 712787) (lf 712787)) (node (lf 17114800375) (lf 828755799856988180) (lf 17114800375) (lf 17114800375))) (node (node (lf 98966046916740) (lf 1026920777309929483) (lf 98966046916740) (lf 98966046916740)) (node (lf 169328347856916) (lf 900819992575393836) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489179290) (lf 1103478675661520916) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195149) (lf 972878685722574886) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 131956025982987) (lf 6375612447) (lf 6375612447)) (node (lf 17114341559) (lf 8855401024664405458996) (lf 17114341559) (lf 17114341559)) (node (lf 61029808365607) (lf 134703462613062) (lf 61029808365607) (lf 61029808365607)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1116998268757737496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972888033719779464) (lf 9150611986836148224064) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9372026984762366017710) (lf 5534689831825006821388) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1695903) (lf 864785690750451723) (lf 1695903) (lf 1695903)) (node (lf 1450159) (lf 119859653607488) (lf 1450159) (lf 1450159)) (node (lf 565269) (lf 1144042962843320426) (lf 565269) (lf 565269)) (node (lf 9445854497302812229816) (lf 6493992586751244533782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 819742003734659206) (lf 1035933476472012864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1396180759362289702) (lf 1117002670294368300) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 17114587343) (lf 1103500666028621846) (lf 17114587343) (lf 17114587343)) (node (lf 3326231) (lf 1071964475802632260) (lf 3326231) (lf 3326231))) (node (node (lf 35736342700049) (lf 1144039658134208523) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559201) (lf 9371981916323250487348) (lf 12953559201) (lf 12953559201)) (node (lf 8121016421) (lf 7305541231908302716936) (lf 8121016421) (lf 8121016421)) (lf 3244363)))) (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 1144050653854679160) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 8486466144289054965814) (lf 15235326147) (lf 15235326147)) (node (lf 1062978719843958954) (lf 8781325793804024987656) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 106507) (lf 125351036649483) (lf 106507) (lf 106507)) (node (lf 10994736874783047434250) (lf 1035953265466703896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15839346884) (lf 136354073215096) (lf 15839346884) (lf 15839346884)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059))) (node (node (lf 792721505079361672) (lf 864790093561856052) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607919) (lf 125358956576868) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631447) (lf 9372063014101892137072) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249067257) (lf 747682205907861530) (lf 17249067257) (lf 17249067257))) (node (node (lf 155032951603210) (lf 131954818023435) (lf 155032951603210) (lf 155032951603210)) (node (lf 136902151184565) (lf 9371999926323713490988) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181492323) (lf 1103500666968145956) (lf 7181492323) (lf 7181492323)) (lf 3309863))) (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 119858310512664) (lf 12148056227) (lf 12148056227)) (node (lf 1026930679425286276) (lf 9150620988537844842550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856897071) (lf 6272640657369000624136) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11611021453) (lf 98966516588596) (lf 11611021453) (lf 11611021453)) (node (lf 1351106279510458380) (lf 864785696924631084) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13893198023) (lf 1144050658216755320) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 7305586274501646270484) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 1116991672695062580) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 1117021360918298730) (lf 3691405347) (lf 3691405347)) (node (lf 1549304248486510616) (lf 1103512759717183496) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3350935) (lf 828759099465662500) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 1117010364392734806) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559221) (lf 8633941016587685855284) (lf 12953559221) (lf 12953559221)) (node (lf 125909316706469) (lf 1103500667773452336) (lf 125909316706469) (lf 125909316706469)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 109963377033240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7896134315035445444742) (lf 8855401031261475225664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192058063) (lf 8781442887394336833544) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187979) (lf 126454307315814) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 1144013271868620852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 9372026971011221946454) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 909828289731313684) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650343447) (lf 1035927979182309430) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740181) (lf 8855256905078282829868) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364418639) (lf 134700107169812) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 8781559997477323096102) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 136354072715384) (lf 10805829787) (lf 10805829787)) (node (lf 2089135) (lf 1053962171652587572) (lf 2089135) (lf 2089135)) (node (lf 127008828350631) (lf 134703731048522) (lf 127008828350631) (lf 127008828350631)) (lf 3547567))) (node (node (node (lf 319495) (lf 126452897726475) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 125357748158488) (lf 12416589991) (lf 12416589991)) (node (lf 1486230763019452426) (lf 8855491103254022799424) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 9372022478413690945710) (lf 6124985642184786214924) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1140957193) (lf 963864887317676076) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1080969474155085888) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 8855473108646722584676) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105581) (lf 747680006884605974) (lf 2105581) (lf 2105581))) (node (node (lf 7896026205551422750854) (lf 1080969473014235200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639143) (lf 8855401020266358947884) (lf 12416639143) (lf 12416639143)) (node (lf 122610245099679) (lf 134702523695130) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162395) (lf 130854232637520) (lf 3162395) (lf 3162395))) (node (node (lf 10805829789) (lf 1080990361923141643) (lf 10805829789) (lf 10805829789)) (node (lf 17248559281) (lf 9150666023434607001652) (lf 17248559281) (lf 17248559281)) (node (lf 197919610028132) (lf 5534689829625983565832) (lf 197919610028132) (lf 197919610028132)) (lf 3244369)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 100066027552792) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1026940574022533174) (lf 14161633475) (lf 14161633475)) (node (lf 1941739) (lf 6493947543058389352456) (lf 1941739) (lf 1941739))) (node (node (lf 1155211) (lf 126453166161944) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 1144039658134208536) (lf 11611234467) (lf 11611234467)) (node (lf 15839297676) (lf 1080989268317175908) (lf 15839297676) (lf 15839297676)) (node (lf 2007267) (lf 828752500785184780) (lf 2007267) (lf 2007267))) (node (node (lf 3422724115) (lf 109963242799115) (lf 3422724115) (lf 3422724115)) (node (lf 106114751766673) (lf 136354072854648) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068439) (lf 1103469878763061256) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105593) (lf 792721500716531744) (lf 2105593) (lf 2105593))) (node (node (lf 120407194837147) (lf 139651399606398) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548459) (lf 7084369478396991160372) (lf 1548459) (lf 1548459)) (node (lf 15369789635) (lf 1103492970520854566) (lf 15369789635) (lf 15369789635)) (lf 3260715))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 1116987273641295896) (lf 11611185285) (lf 11611185285)) (node (lf 12027664488512300269574) (lf 9150666024534118629430) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 69826438324303) (lf 7453232278088559411208) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11611119757) (lf 100066027552779) (lf 11611119757) (lf 11611119757)) (node (lf 97318390292621) (lf 1053936881274535980) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1117012568717590614) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 6125039689778361270292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677893651) (lf 1144013269854748683) (lf 1677893651) (lf 1677893651)) (node (lf 12148170899) (lf 1144050655263965304) (lf 12148170899) (lf 12148170899)) (node (lf 16711885001) (lf 1103475376589717516) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 1071957877390688292) (lf 3383707) (lf 3383707))) (node (node (lf 720662262378037388) (lf 125358956118027) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12685058205) (lf 1026930678283665460) (lf 12685058205) (lf 12685058205)) (node (lf 1099004218327990436) (lf 134703731900490) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1035927976698888216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 1035947773948379200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773485287) (lf 101164197216264) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695889) (lf 131951865233419) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1026920781068402742) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1117018066544164964) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 1071957876316946452) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 1116992772206690358) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 8633941012189639344172) (lf 101716973625493) (lf 101716973625493)) (node (lf 12913288357382309134366) (lf 1103469879702585366) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260687) (lf 891813893100847152) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 1035953265466703883) (lf 10671579287) (lf 10671579287)) (node (lf 1144019870683611294) (lf 8486529193584326639668) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 135805189808295) (lf 1103512765085892696) (lf 135805189808295) (lf 135805189808295)) (lf 3162439))) (node (node (node (lf 1368199) (lf 10470121496) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 136352864600088) (lf 11879620745) (lf 11879620745)) (node (lf 14698537163) (lf 9372062987713613070400) (lf 14698537163) (lf 14698537163)) (node (lf 62129856716849) (lf 7231790286609372577804) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 119858310512651) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 125357748617316) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 9150639028225121796196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1941693) (lf 882806692101259286) (lf 1941693) (lf 1941693))) (node (node (lf 18143619768329) (lf 1144019867529101376) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388631) (lf 1053962171115716652) (lf 12282388631) (lf 12282388631)) (node (lf 17248805081) (lf 134702523744288) (lf 17248805081) (lf 17248805081)) (node (lf 3326235) (lf 8781623065464292442182) (lf 3326235) (lf 3326235))) (node (node (lf 12953329821) (lf 1144040758250029158) (lf 12953329821) (lf 12953329821)) (node (lf 106115288670369) (lf 8412580088802280210486) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076604459) (lf 7305577260705321746440) (lf 61030076604459) (lf 61030076604459)) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 125354795368472) (lf 55528894275619) (lf 55528894275619)) (node (lf 1459221259480481796) (lf 1117012566570106934) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177901) (lf 7969714090555602108424) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 131950455947288) (lf 1155085) (lf 1155085)) (node (lf 15771984035) (lf 1144040757645852696) (lf 15771984035) (lf 15771984035)) (node (lf 6376005711) (lf 1080990367828803686) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635))) (node (node (lf 5570224147) (lf 1026919677798285319) (lf 5570224147) (lf 5570224147)) (node (lf 16174817457) (lf 1080989265364385892) (lf 16174817457) (lf 16174817457)) (node (lf 9076770979996205891734) (lf 1103478674856214536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105537) (lf 101165807829024) (lf 2105537) (lf 2105537))) (node (node (lf 14698143899) (lf 1026938372113596502) (lf 14698143899) (lf 14698143899)) (node (lf 1466523) (lf 8486322028001467220020) (lf 1466523) (lf 1466523)) (node (lf 15504007331) (lf 1103478677137915946) (lf 15504007331) (lf 15504007331)) (lf 3440941))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 963869282075574296) (lf 15369281669) (lf 15369281669)) (node (lf 113812943986883) (lf 1026930679088971840) (lf 113812943986883) (lf 113812943986883)) (node (lf 110620845065368920025317422) (lf 828755799051681800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385041) (lf 13423050759) (lf 385041) (lf 385041)) (node (lf 130303739125901) (lf 864790094971142196) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513271052884099088) (lf 9150611998930776129622) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8523800631) (lf 7453205263087864905748) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339626117) (lf 109963377729590) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466531) (lf 8412526040109193527340) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 1103464382010146836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 882806693175001126) (lf 3260681) (lf 3260681))) (node (node (lf 846764701413179532) (lf 126458468065382) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581215) (lf 1117002670831239220) (lf 1581215) (lf 1581215)) (node (lf 7449927751) (lf 134706147819630) (lf 7449927751) (lf 7449927751)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 963875879145439256) (lf 12282355879) (lf 12282355879)) (node (lf 119310502109321) (lf 1144034165005467712) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773485231) (lf 7453376393276635529224) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302663) (lf 810742494416699403) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 1116992773615976502) (lf 7449468971) (lf 7449468971)) (node (lf 679957) (lf 1117019166055792742) (lf 679957) (lf 679957)) (node (lf 8121147481) (lf 7305631311597431685142) (lf 8121147481) (lf 8121147481))) (node (node (lf 84023517546408279781031942) (lf 963875882433953856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 119860190609452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070879) (lf 134702523662358) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 8781623053369664536624) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 1117018060974129252) (lf 14966579351) (lf 14966579351)) (node (lf 175926222913568) (lf 9371972909123995729972) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108012517094375590) (lf 6051162634893771505672) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293511))) (node (node (node (lf 9739988966106397196292) (lf 100064618266648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882275492) (lf 1080981565829988376) (lf 101166882275492) (lf 101166882275492)) (node (lf 15772377291) (lf 1053959973971509334) (lf 15772377291) (lf 15772377291)) (node (lf 1153054011731837104) (lf 7969660049559096819724) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5436088337) (lf 1035922479140667403) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 136352864895096) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 9372063007504822370404) (lf 119311441748167) (lf 119311441748167)) (node (lf 210015244697710) (lf 972878684648833046) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 48930482233365) (lf 14631370887) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076626847213796245654) (lf 8486529189186280128556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17181688024) (lf 1103500666699710496) (lf 17181688024) (lf 17181688024)) (node (lf 3277089) (lf 8781650096957661364312) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 1117021359509012586) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 119860190691382) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 6124994647185017716744) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408215))))) (node (node (node (node (node (lf 90117) (lf 3162463) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 1117024658312331376) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1144024268729729078) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458690250) (lf 7453160220494521352200) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 13490069641) (lf 117656804573208) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 131956025983000) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 126458468565094) (lf 13624713357) (lf 13624713357)) (node (lf 974931) (lf 6272568601973985820684) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 1116987274916986924) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 1080981568782991446) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415303) (lf 9150666053121420951658) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783967) (lf 8781623039076013375510) (lf 17114783967) (lf 17114783967))) (node (node (lf 10330573015638421454856) (lf 126457260105830) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 136902151184567) (lf 9371981911925203976236) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 134702523777060) (lf 1859683) (lf 1859683)) (lf 3211559))) (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 139648446742552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495621) (lf 9150611981338590085174) (lf 13490495621) (lf 13490495621)) (node (lf 62129856929895) (lf 7453223270889304653832) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940485) (lf 94568470077484) (lf 9731940485) (lf 9731940485)) (node (lf 24741897609229) (lf 1144050653250650136) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1144042961635360874) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 6124994653782087483412) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 1053941275965161483) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1117019161895043174) (lf 3691421747) (lf 3691421747)) (node (lf 5973401625) (lf 134699301863432) (lf 5973401625) (lf 5973401625)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638235) (lf 1080981565829988359) (lf 103914654638235) (lf 103914654638235)) (node (lf 1548469) (lf 900825490670485556) (lf 1548469) (lf 1548469)) (node (lf 6778806309) (lf 1103490772168654896) (lf 6778806309) (lf 6778806309)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1080962874132037656) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1144024269400817728) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192090831) (lf 7305703361494888349704) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647199) (lf 125354795368459) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 1053941279321047092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 680003) (lf 8855491115348650704982) (lf 680003) (lf 680003)) (node (lf 16712130791) (lf 828759098391920660) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733704834072708) (lf 1026920779927552054) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387137825643986964) (lf 981884785868062764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410617757850) (lf 134702523645972) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244301) (lf 999900283486847014) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 131956026204272) (lf 2080595991) (lf 2080595991)) (node (lf 1499311) (lf 9150548929844295155764) (lf 1499311) (lf 1499311)) (node (lf 61029808136231) (lf 1103500669249847366) (lf 61029808136231) (lf 61029808136231)) (lf 3440961))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 11879637157) (lf 1144019866924613656) (lf 11879637157) (lf 11879637157)) (node (lf 118760746303624) (lf 9371972915721065496640) (lf 118760746303624) (lf 118760746303624)) (node (lf 8855513644349823500462) (lf 5682263784414951669772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695919) (lf 864785695783780396) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1026926278626541632) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257321074708) (lf 1117024663613931632) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1121531563521802424) (lf 7305649325995941199894) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 963857191810515078) (lf 1035933474257109003) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1396180759362289686) (lf 1144024268058640428) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 17114587295) (lf 1103512760656707606) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 1071965575314260038) (lf 3408153) (lf 3408153))) (node (node (lf 1297054836638023696) (lf 1053968763756265483) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12953526449) (lf 8855491096656953032756) (lf 12953526449) (lf 12953526449)) (node (lf 8121098343) (lf 7453115184498247565320) (lf 8121098343) (lf 8121098343)) (lf 3342667)))) (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 1144050653250650123) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8855401025763917086774) (lf 13624729795) (lf 13624729795)) (node (lf 1071985919098699946) (lf 6051225685288554807304) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 221195) (lf 125353654517784) (lf 221195) (lf 221195)) (node (lf 96218878664867) (lf 1053967664244621336) (lf 96218878664867) (lf 96218878664867)) (node (lf 13557596300) (lf 139652608098430) (lf 13557596300) (lf 13557596300)) (node (lf 679987) (lf 7305604284502109274124) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 864790088797028363) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 126458468204646) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 1103458883646619656) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067249) (lf 972878684917268506) (lf 17249067249) (lf 17249067249))) (node (node (lf 1270031589404983306) (lf 131954818244720) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16711622837) (lf 9150666019036560490540) (lf 16711622837) (lf 16711622837)) (node (lf 6913024035) (lf 1103512761596231716) (lf 6913024035) (lf 6913024035)) (lf 3326247))) (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 1026915279751708696) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 9371981917422762115126) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 6494001586253917896712) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95118293049477) (lf 98966515908619) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 109962706780204) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972619) (lf 1026940576170016854) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7453160227091591118868) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1116991671687872523) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1144042958682570858) (lf 12282405043) (lf 12282405043)) (node (lf 14564384969) (lf 1103463281961631756) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 7453277329477995986980) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638229) (lf 1117010364661170262) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559213) (lf 9150449850652492824628) (lf 12953559213) (lf 12953559213)) (node (lf 130307497435301) (lf 1103512762401538096) (lf 130307497435301) (lf 130307497435301)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 963870381587218456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 9150548936441364922432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058031) (lf 882806691161735176) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187975) (lf 128653330300939) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 864791194482769974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 1035953273251348580) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 101165002522644) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836387863) (lf 1080963975187660854) (lf 47830836387863) (lf 47830836387863)) (node (lf 99517816152213) (lf 9150404810258172526636) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364418591) (lf 1103500665894404116) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162383) (lf 8781623047872106397734) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 139652607565950) (lf 10805829783) (lf 10805829783)) (node (lf 2089119) (lf 1080983769416859700) (lf 2089119) (lf 2089119)) (node (lf 135805726941383) (lf 134704670638160) (lf 135805726941383) (lf 135805726941383)) (lf 3178821))) (node (node (node (lf 581639) (lf 136348502523915) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 126457259802648) (lf 11879637129) (lf 11879637129)) (node (lf 12175328513094792527882) (lf 9150639008433912496192) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 6272559594774731063308) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 963864887586111532) (lf 2214731789) (lf 2214731789)) (node (lf 1433767) (lf 1116998271174115392) (lf 1433767) (lf 1433767)) (node (lf 48934106488855) (lf 9150621013826612281444) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105533) (lf 6494019608349008805910) (lf 2105533) (lf 2105533))) (node (node (lf 18143619768341) (lf 1116998269764829248) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639127) (lf 9150548925446248644652) (lf 12416639127) (lf 12416639127)) (node (lf 140202699612367) (lf 1103472079396962336) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195163) (lf 8781560015069509140550) (lf 3195163) (lf 3195163))) (node (node (lf 12953329823) (lf 1117019160485757030) (lf 12953329823) (lf 12953329823)) (node (lf 17248559265) (lf 9372026952319524274228) (lf 17248559265) (lf 17248559265)) (node (lf 197920146980966) (lf 5903624711100845686792) (lf 197920146980966) (lf 197920146980966)) (lf 3260753)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 105563585773592) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1035947773277290550) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 7305604282303086018568) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269899) (lf 128651921014808) (lf 1269899) (lf 1269899)) (node (lf 15772000427) (lf 1053968763756265496) (lf 15772000427) (lf 15772000427)) (node (lf 1695823) (lf 1117018065336205412) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 7453223273088327909388) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 963869285364187188) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607917) (lf 139652607737982) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571270) (lf 1103472077786349576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018049) (lf 8781442900588476366880) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361555) (lf 119861129830486) (lf 10537361555) (lf 10537361555)) (node (lf 1548443) (lf 900819993112264756) (lf 1548443) (lf 1548443)) (node (lf 15369789603) (lf 134701315129382) (lf 15369789603) (lf 15369789603)) (lf 3309867))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 819754091852234776) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106338197510) (lf 9372026953419035902006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324271) (lf 8191102041038283653128) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6346382602072256233604) (lf 100066028249142) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 1080958479038808108) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 1144034166481862742) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 6272613642368306118676) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677893637) (lf 864791188308672523) (lf 1677893637) (lf 1677893637)) (node (lf 1499315) (lf 6715425585324827770924) (lf 1499315) (lf 1499315)) (node (lf 136354006221000) (lf 1103478675124649996) (lf 136354006221000) (lf 136354006221000)) (node (lf 3178761) (lf 828755801064947750) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228692) (lf 125358956437604) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12684992669) (lf 1035937877538422836) (lf 12684992669) (lf 12684992669)) (node (lf 9003074083391570215076) (lf 16443179088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 1080963973643681816) (lf 11745419427) (lf 11745419427)) (node (lf 119310502125765) (lf 1053962172457893952) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411994831) (lf 972878683709308936) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302667) (lf 136349911933048) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 1035927980323160118) (lf 3288719399) (lf 3288719399)) (node (lf 981902380672499858) (lf 1144039664308437092) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 6125012669280108625942) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517438318590189256710) (lf 1116992771199516683) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 8855301941074556616748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070935) (lf 1103472078725873686) (lf 14967070935) (lf 14967070935)) (node (lf 3293455) (lf 101166881570864) (lf 3293455) (lf 3293455))) (node (node (lf 1302683) (lf 1053967664244621323) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 8634103146174271488052) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 5460866824533992112136) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211591))) (node (node (node (lf 1630343) (lf 94567328481304) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 139651399532568) (lf 12416491657) (lf 12416491657)) (node (lf 15772278987) (lf 119861130362966) (lf 15772278987) (lf 15772278987)) (node (lf 7583965233) (lf 7305577262904345001996) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473609) (lf 1026915282100977708) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 126457260245094) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511405016791359471638) (lf 9371999957110039068772) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753864851644) (lf 891813891356016662) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 48930482233367) (lf 117661166649351) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282290327) (lf 1080983768879988780) (lf 12282290327) (lf 12282290327)) (node (lf 14967054497) (lf 1103489671583268896) (lf 14967054497) (lf 14967054497)) (node (lf 3178785) (lf 8781650087062056714310) (lf 3178785) (lf 3178785))) (node (node (lf 12953329809) (lf 1144040757645852683) (lf 12953329809) (lf 12953329809)) (node (lf 141300197695665) (lf 8855301946572114755638) (lf 141300197695665) (lf 141300197695665)) (node (lf 1630363545429098570) (lf 7969660047360073564168) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 126454307012632) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490495683) (lf 1144034164334379062) (lf 13490495683) (lf 13490495683)) (node (lf 1941733) (lf 6125057697579801018376) (lf 1941733) (lf 1941733))) (node (node (lf 9887652990688889487364) (lf 131950724382744) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 1080992560946429976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 1117019164847833190) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 8781442889593360089100) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 1026919680147488820) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1117018062383415396) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 134702523547656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 972878685319921696) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 1035945568885194759) (lf 14698111123) (lf 14698111123)) (node (lf 1400987) (lf 8633895980591412068404) (lf 1400987) (lf 1400987)) (node (lf 15772442819) (lf 134701583564842) (lf 15772442819) (lf 15772442819)) (lf 3457325))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 119858847449112) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497987) (lf 1035937878343729216) (lf 118210990497987) (lf 118210990497987)) (node (lf 110621361578709332299202606) (lf 7305676339897124077576) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647185) (lf 13423050887) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 109963243651124) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271052884099088) (lf 9371972927815693402198) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733704834072708) (lf 963870384875814966) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466515) (lf 8486313016404165951532) (lf 1466515) (lf 1466515)) (node (lf 120410684874907) (lf 1103469879568367636) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 891813892429758502) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 128657491050507) (lf 1302559) (lf 1302559)) (node (lf 2089153) (lf 1144024268595511348) (lf 2089153) (lf 2089153)) (node (lf 7449927719) (lf 1103490773510832196) (lf 7449927719) (lf 7449927719)) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 1026926274868150296) (lf 15503581351) (lf 15503581351)) (node (lf 118760746303684) (lf 8486529200181396406336) (lf 118760746303684) (lf 118760746303684)) (node (lf 140203773452495) (lf 8781541966586139164680) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433735) (lf 819749699241558060) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 1144014371380248630) (lf 7449468967) (lf 7449468967)) (node (lf 729157) (lf 1144040763820064870) (lf 729157) (lf 729157)) (node (lf 206716307161176) (lf 7969714098252183502870) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118208171532435) (lf 119859653435456) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 1035937877001551916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038159) (lf 1103489670912180246) (lf 14967038159) (lf 14967038159)) (node (lf 3227927) (lf 891820490707484740) (lf 3227927) (lf 3227927))) (node (node (lf 1826975) (lf 1117018059967332363) (lf 1826975) (lf 1826975)) (node (lf 175926222913568) (lf 8634112153373526245428) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720617126) (lf 6124949611188743929864) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342663))) (node (node (node (lf 1188959098322862084) (lf 105562176487448) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96768164659336) (lf 1117010363385823256) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314800843) (lf 1080981571735781462) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731837104) (lf 8191020978444014092300) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5436219409) (lf 1035922481624170540) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 139651399778430) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311441748119) (lf 9150639029324633423974) (lf 119311441748119) (lf 119311441748119)) (node (lf 210015244697694) (lf 999900282413105174) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 48929945329673) (lf 14631370891) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719541) (lf 9150611975841031946284) (lf 106115288719541) (lf 106115288719541)) (node (lf 14899937440) (lf 1103512761327796256) (lf 14899937440) (lf 14899937440)) (lf 3326241)) (node (node (lf 2885984291) (lf 1117021358502264843) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 1026930678417883190) (lf 4765294659) (lf 4765294659)) (node (lf 130307900137643) (lf 6272568599774962565128) (lf 130307900137643) (lf 130307900137643)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 1144046255808168048) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 981902378725457974) (lf 13624713411) (lf 13624713411)) (node (lf 1071986469458690218) (lf 7969669054559328321544) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 900799099506311300) (lf 14630838296) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994466657705893576714) (lf 136354072559640) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15906463885) (lf 128657491820650) (lf 15906463885) (lf 15906463885)) (node (lf 974899) (lf 6493929530858903093260) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 1144008871808172043) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 1117010365802020950) (lf 12953460911) (lf 12953460911)) (node (lf 119311441649815) (lf 9372026982006338224234) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718431) (lf 6125039693076896153626) (lf 17114718431) (lf 17114718431))) (node (node (lf 10330573015638421438472) (lf 131954818023431) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16711622839) (lf 8855491092258906521644) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 1103490771363348516) (lf 6913040483) (lf 6913040483)) (lf 3227943))) (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 109962705862680) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907571875973) (lf 9371972910223507357750) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574827) (lf 8191093033839028895752) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95118293082253) (lf 94568469331979) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 810742501396086828) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1117024662405972080) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 6272568606372032331796) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 1053941278180196404) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 1144040759659315302) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882073) (lf 1103500665089097736) (lf 66526426882073) (lf 66526426882073)) (node (lf 3318163) (lf 828755800930730020) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1080981567373705302) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548461) (lf 8412580087702768582708) (lf 1548461) (lf 1548461)) (node (lf 6778560549) (lf 1103492971191943216) (lf 6778560549) (lf 6778560549)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 1116991671687872536) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023044291) (lf 8412679173491640680512) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192090799) (lf 7453277314084833198088) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647215) (lf 126454307283046) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 1080962877085319220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151171) (lf 9150639020528540401750) (lf 5839151171) (lf 5839151171)) (node (lf 16712130775) (lf 882806691967041556) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966516703364) (lf 1035927978913873974) (lf 98966516703364) (lf 98966516703364)) (node (lf 169328347742228) (lf 8412535047308448284716) (lf 169328347742228) (lf 169328347742228)) (node (lf 999919527894007962) (lf 1103489670777962516) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 1071957877524906022) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 136354072682616) (lf 6375596059) (lf 6375596059)) (node (lf 1499295) (lf 1026940573888315444) (lf 1499295) (lf 1499295)) (node (lf 131407143526599) (lf 1103503967784779846) (lf 131407143526599) (lf 131407143526599)) (lf 3473729))) (node (node (node (lf 73735) (lf 9059893259) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 117661166649368) (lf 12416508069) (lf 12416508069)) (node (lf 118760746287240) (lf 8855473088855513284672) (lf 118760746287240) (lf 118760746287240)) (node (lf 9372026984762365821102) (lf 5903624713299868942348) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7600842271574581133446) (lf 109962706608172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 1035933477881299008) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1144046261378203760) (lf 1761367) (lf 1761367)) (node (lf 1153058410180837560) (lf 828753600967917590) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 963870385950048390) (lf 1035933476740448320) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512780695877238806) (lf 981902378054369324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099727) (lf 1103469879971020826) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490073) (lf 1071967774337515594) (lf 3490073) (lf 3490073))) (node (node (lf 1297071879269629968) (lf 1053968765970890854) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12953526433) (lf 9150639001836842729524) (lf 12953526433) (lf 12953526433)) (node (lf 8121098341) (lf 630578719991365640) (lf 8121098341) (lf 8121098341)) (lf 3178833)))) (node (node (node (node (lf 548871) (lf 3342687) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 1144050654123114616) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 9150548930943806783542) (lf 14161600707) (lf 14161600707)) (node (lf 16175177963) (lf 6125012661583527231496) (lf 16175177963) (lf 16175177963))) (node (node (lf 352267) (lf 126452897726488) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 1080989262411497496) (lf 11745468587) (lf 11745468587)) (node (lf 15839346828) (lf 1035953272043389028) (lf 15839346828) (lf 15839346828)) (node (lf 1666396739890462770) (lf 7453178237092054122508) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675923) (lf 864790093830291508) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 128657491460202) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068487) (lf 1103463281693196296) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105599) (lf 828753601639006240) (lf 2105599) (lf 2105599))) (node (node (lf 87421711769747) (lf 136352864723064) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 9372026947921477763116) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 134702523793446) (lf 15504023779) (lf 15504023779)) (lf 3162411))) (node (node (node (lf 1204363) (lf 3539307) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 1053936877918584856) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 8855491097756464660534) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574767) (lf 828753600028393480) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537246853) (lf 98966516621364) (lf 10537246853) (lf 10537246853)) (node (lf 1351106279510409228) (lf 119858311430188) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714443) (lf 1035947775424774230) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 7969669061156398088212) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 1116991672963498036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 1117024659453182064) (lf 1482931) (lf 1482931)) (node (lf 16711885015) (lf 1103472078054785036) (lf 16711885015) (lf 16711885015)) (node (lf 3514795) (lf 8781442902787499622436) (lf 3514795) (lf 3514795))) (node (node (lf 103914654638221) (lf 1144031962157006934) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559197) (lf 963880283500363828) (lf 12953559197) (lf 12953559197)) (node (lf 1099008066820260036) (lf 134703329247300) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 119858981683224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 9371909865326282195008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203907735759) (lf 891813890416492552) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302673) (lf 131951865233415) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 109963377868854) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 1053967671760863332) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 972878684514615316) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447000599) (lf 1080963973643681803) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447589) (lf 900825490133614636) (lf 103916265447589) (lf 103916265447589)) (node (lf 1576312102153994270) (lf 1103512760522489876) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211535) (lf 8781442906086034505770) (lf 3211535) (lf 3211535))) (node (node (lf 1319071) (lf 139652607598718) (lf 1319071) (lf 1319071)) (node (lf 17114259631) (lf 1117012566435889204) (lf 17114259631) (lf 17114259631)) (node (lf 135805726941351) (lf 134706147213392) (lf 135805726941351) (lf 135805726941351)) (lf 3195205))) (node (node (node (lf 1122439) (lf 10470088728) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 128656283090968) (lf 12416508041) (lf 12416508041)) (node (lf 1486246156383641610) (lf 9371999937318829768768) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7584211025) (lf 6493920523659648335884) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288473613) (lf 119858310512647) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 117661167222870) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470487) (lf 9371981942711529554020) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007277) (lf 828755799991205910) (lf 2007277) (lf 2007277))) (node (node (lf 13745439023113) (lf 1116998268757737483) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 1026940573351444524) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202699579599) (lf 1103473178908606496) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244315) (lf 999907975236288582) (lf 3244315) (lf 3244315))) (node (node (lf 106113677893777) (lf 1117019159478976523) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171377) (lf 9372062981116543303732) (lf 106115557171377) (lf 106115557171377)) (node (lf 197920146980964) (lf 6124985639985762959368) (lf 197920146980964) (lf 197920146980964)) (lf 3293521)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 13423050776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1053962171786805302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 7453178234893030866952) (lf 16175177957) (lf 16175177957))) (node (node (lf 1400971) (lf 128649974185995) (lf 1400971) (lf 1400971)) (node (lf 11745452195) (lf 1080990361923141656) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 1144039663100477540) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 8781388846397831544844) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 119858848129076) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 1035953269090599012) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 1103473177297993736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105585) (lf 882806692772347936) (lf 2105585) (lf 2105585))) (node (node (lf 120407060603027) (lf 1026938371845161046) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684976283) (lf 981884786404933684) (lf 12684976283) (lf 12684976283)) (node (lf 15772475619) (lf 1103500667102363686) (lf 15772475619) (lf 15772475619)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 864790088797028376) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504854511622) (lf 963880284305670208) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826438291535) (lf 8781397851398063046664) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 139271) (lf 105563586355264) (lf 139271) (lf 139271)) (node (lf 95119232770189) (lf 1116987276057837612) (lf 95119232770189) (lf 95119232770189)) (node (lf 184723389923344) (lf 8486529212276024311894) (lf 184723389923344) (lf 184723389923344)) (node (lf 8523800679) (lf 828750302298767380) (lf 8523800679) (lf 8523800679))) (node (node (lf 3556974613) (lf 864791193341919286) (lf 3556974613) (lf 3556974613)) (node (lf 12282388643) (lf 900818893063749676) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 134702523580428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 828759099599880230) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413228684) (lf 126458468032614) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581239) (lf 1053952276047937588) (lf 1581239) (lf 1581239)) (node (lf 1099008066820014244) (lf 134704671424600) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 1116992771199516696) (lf 12282290339) (lf 12282290339)) (node (lf 110514274869385) (lf 1080983770222166080) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411994799) (lf 999900281473581064) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 136349911810059) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 1053942378832674870) (lf 7449485359) (lf 7449485359)) (node (lf 729171) (lf 1053968771272491110) (lf 729171) (lf 729171)) (node (lf 9372063017957162926262) (lf 6125039690877872898070) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 84023517546404981246148614) (lf 1116992772475125814) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 9150449846254446313516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070927) (lf 1103473178237517846) (lf 14967070927) (lf 14967070927)) (node (lf 3326223) (lf 1071957878195994672) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 1080989263955099748) (lf 14966579355) (lf 14966579355)) (node (lf 21475369008) (lf 8855464075059188760628) (lf 21475369008) (lf 21475369008)) (node (lf 1108016365720846502) (lf 5534653800828964536328) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227975))) (node (node (node (lf 1122313) (lf 98965106622488) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 1026938369496236056) (lf 12416589961) (lf 12416589961)) (node (lf 14698504387) (lf 1026938376207237206) (lf 14698504387) (lf 14698504387)) (node (lf 141303419363505) (lf 7453151215494289850380) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5435957257) (lf 1026915279751708683) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446959) (lf 128656283500650) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038389123694614) (lf 9150666049822886068324) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 909828289865531414) (lf 2089087) (lf 2089087))) (node (node (lf 48929945346057) (lf 117661167050838) (lf 48929945346057) (lf 48929945346057)) (node (lf 16577388711) (lf 1117012565899018284) (lf 16577388711) (lf 16577388711)) (node (lf 17248805025) (lf 1103490771094913056) (lf 17248805025) (lf 17248805025)) (node (lf 3211553) (lf 8781623067663315697738) (lf 3211553) (lf 3211553))) (node (node (lf 864779649745649808) (lf 1080992560946429963) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197630113) (lf 9150449851752004452406) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630363545429098538) (lf 5903633718300100444168) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 128653330300952) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 8486529194683838267446) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676909) (lf 6272631650169745866760) (lf 15906676909) (lf 15906676909))) (node (node (lf 1206973497100812292) (lf 136348502523928) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1417261) (lf 1117021358502264856) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1144040762612105318) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 891813890684928012) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1026919677798285323) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 1144039660147687524) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798001593970114710) (lf 1103489669972656136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 999900283084193824) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 1035945571099918422) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12013887643) (lf 8855256909476329340980) (lf 12013887643) (lf 12013887643)) (node (lf 15772442787) (lf 1103500667370799146) (lf 15772442787) (lf 15772442787)) (lf 3522861))) (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 1026919677798285336) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520195) (lf 1053952276853243968) (lf 127007083520195) (lf 127007083520195)) (node (lf 110621361574202983892762670) (lf 7453250292487068925960) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385035) (lf 117658214260822) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 119858848301108) (lf 130304007577741) (lf 130304007577741)) (node (lf 184725470322704) (lf 8855473100950141190230) (lf 184725470322704) (lf 184725470322704)) (node (lf 7986798647) (lf 828752501322055700) (lf 7986798647) (lf 7986798647))) (node (node (lf 85771907383428) (lf 119858982346806) (lf 85771907383428) (lf 85771907383428)) (node (lf 1482805) (lf 8633886968994110799916) (lf 1482805) (lf 1482805)) (node (lf 122060489244874) (lf 1103472078591655956) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326217) (lf 909828290939273254) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 131956025982983) (lf 2214846491) (lf 2214846491)) (node (lf 12953510063) (lf 8486466143189543338036) (lf 12953510063) (lf 12953510063)) (node (lf 6912794663) (lf 134703328395332) (lf 6912794663) (lf 6912794663)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 1035933474257109016) (lf 15503646887) (lf 15503646887)) (node (lf 972888033719779464) (lf 8634103152771341254720) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203773452463) (lf 909801896888844296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695879) (lf 819749693805658123) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 109964048957504) (lf 11879702699) (lf 11879702699)) (node (lf 729109) (lf 1080992568060018794) (lf 729109) (lf 729109)) (node (lf 1153058410315284696) (lf 6125057705276382412822) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 118209782145171) (lf 1026926277217255488) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 1053952275511066668) (lf 1499191) (lf 1499191)) (node (lf 17114587351) (lf 1103490770423824406) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 972885284000301124) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1117018061242564708) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 8855473082258443518004) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 6272523563778688778248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162443))) (node (node (node (lf 1188963496839159814) (lf 13421969415) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 101166211170440) (lf 125358956118040) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314768067) (lf 1117010368754810966) (lf 129207314768067) (lf 129207314768067)) (node (lf 140753663541424) (lf 8781316788803793485836) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 9731940489) (lf 1053936877918584843) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 119861130002518) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881991) (lf 9150666050922397696102) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249067247) (lf 1071957876451164182) (lf 17249067247) (lf 17249067247))) (node (node (lf 48930482233353) (lf 125357748445284) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416639157) (lf 9371972904725949218860) (lf 12416639157) (lf 12416639157)) (node (lf 140752388292768) (lf 1103473179177041956) (lf 140752388292768) (lf 140752388292768)) (lf 3195173)) (node (node (lf 2886000675) (lf 1117021359777448042) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1035937877672640566) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962059) (lf 6493929528659879837704) (lf 131407411962059) (lf 131407411962059)) (lf 3490135))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 1144046255204073483) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 8412679167994082541622) (lf 14161584323) (lf 14161584323)) (node (lf 1071986469458493610) (lf 8191029983444245594120) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1138699) (lf 125353386082328) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 139652607492120) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906414733) (lf 131956026703984) (lf 15906414733) (lf 15906414733)) (node (lf 811091) (lf 828744804203675660) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 819754097288069172) (lf 11879587985) (lf 11879587985)) (node (lf 16174686383) (lf 1144031963566293078) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631495) (lf 9372063010803357253738) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153061708850118878) (lf 828753601236353050) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1270031589404983306) (lf 131954818211952) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953526453) (lf 9150638997438796218412) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 134701180911652) (lf 7181475939) (lf 7181475939)) (lf 3260711))) (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 963864884028997656) (lf 11611185315) (lf 11611185315)) (node (lf 15369543813) (lf 8855473083357955145782) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574823) (lf 8781388844198808289288) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537279629) (lf 94568470110252) (lf 10537279629) (lf 10537279629)) (node (lf 11068262641749675245580) (lf 819749700650844204) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 1144046260170244208) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 828744804740546580) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 1080962874132037643) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 1080992563899269226) (lf 3557187603) (lf 3557187603)) (node (lf 8120901657) (lf 1103503963624030216) (lf 8120901657) (lf 8120901657)) (node (lf 3326211) (lf 7453250307880231714852) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186381) (lf 1080981567642140758) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548445) (lf 8486367063997741006900) (lf 1548445) (lf 1548445)) (node (lf 1603336999258325028) (lf 134701986218032) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3326257))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 1144013269854748696) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 8486466149786613104704) (lf 127008023109831) (lf 127008023109831)) (node (lf 140203907735783) (lf 792708306576998408) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81605370723245044590002182) (lf 126454307012619) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 1116991674104348724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151123) (lf 9150666042126304673878) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 891813891221798932) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1035927976698888203) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 8633895976193365557292) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826911) (lf 1103490770289606676) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 7453376409769309945894) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 136354072559627) (lf 6375596055) (lf 6375596055)) (node (lf 2089143) (lf 1035947773143072820) (lf 2089143) (lf 2089143)) (node (lf 131407143526567) (lf 1103512763877933126) (lf 131407143526567) (lf 131407143526567)) (lf 3522881))) (node (node (node (lf 188423) (lf 10470088715) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 14631370776) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 9150620994035402981440) (lf 1663051) (lf 1663051)) (node (lf 9372026984762097385646) (lf 6051198665889813790732) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187857) (lf 109962705862667) (lf 1187857) (lf 1187857)) (node (lf 1433771) (lf 1053947876390813760) (lf 1433771) (lf 1433771)) (node (lf 52232775721031) (lf 1144050659424714872) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105589) (lf 7305658333195195957270) (lf 2105589) (lf 2105589))) (node (node (lf 963870386419851398) (lf 1080969472745799744) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1396180759362191382) (lf 8634040091381441675308) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 140202699612375) (lf 1103478676064174106) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522841) (lf 118759604551760) (lf 3522841) (lf 3522841))) (node (node (lf 10625612834976808763408) (lf 1080990363466727526) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953460897) (lf 9371999930721760002100) (lf 12953460897) (lf 12953460897)) (node (lf 1621361844068073572) (lf 8781280757807751200776) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 94568469331992) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 9371909859828724056118) (lf 15235342531) (lf 15235342531)) (node (lf 15906726117) (lf 6272586614173472079880) (lf 15906726117) (lf 15906726117))) (node (node (lf 614411) (lf 126450682494987) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 1117018059967332376) (lf 129204361732267) (lf 129204361732267)) (node (lf 129755929673868) (lf 1053967670552903780) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023669) (lf 8191048000041778364428) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 109963243479092) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 131956026343536) (lf 16174686381) (lf 16174686381)) (node (lf 122609976533143) (lf 1103464381204840456) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249018097) (lf 747685504442744864) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671595675) (lf 136352864755832) (lf 10671595675) (lf 10671595675)) (node (lf 1116998273120780468) (lf 9372062976718496792620) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15772459235) (lf 1103490771497566246) (lf 15772459235) (lf 15772459235)) (lf 3195179))) (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 1080958476085461016) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 9150639002936354357302) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 7305658325498614562824) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11610988677) (lf 100066028216374) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292645) (lf 1026915283510263852) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1080983771698561110) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 828747003763834900) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1144013270459334708) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1144046257217454192) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043081) (lf 1103473177566429196) (lf 136903762043081) (lf 136903762043081)) (node (lf 3547567) (lf 891813892295540772) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 125358956404836) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 119860190674996) (lf 12685058221) (lf 12685058221)) (node (lf 1099008066820260004) (lf 134703463465030) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473717))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 1026920777309929496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486466157489772093574) (lf 1026940574693621824) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140203907735727) (lf 909828288926007304) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433745) (lf 131951865421936) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 119858982518838) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1080989269525135460) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 999900282278887444) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447049751) (lf 1080963975456096310) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447573) (lf 8412580083304722071596) (lf 103916265447573) (lf 103916265447573)) (node (lf 12913288357382309134366) (lf 1103466581167652886) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244303) (lf 891813892698193962) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 1035953267681312868) (lf 14966595743) (lf 14966595743)) (node (lf 17114259615) (lf 1144034164200161332) (lf 17114259615) (lf 17114259615)) (node (lf 131407143297191) (lf 1103503968992739416) (lf 131407143297191) (lf 131407143297191)) (lf 3227973))) (node (node (node (lf 1237127) (lf 10469179403) (lf 1237127) (lf 1237127)) (node (lf 12416589989) (lf 131954818023448) (lf 12416589989) (lf 12416589989)) (node (lf 13893198019) (lf 9150666030031676768320) (lf 13893198019) (lf 13893198019)) (node (lf 7584210993) (lf 828743704692031500) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957261) (lf 119858311258156) (lf 5435957261) (lf 5435957261)) (node (lf 1958063) (lf 14631370908) (lf 1958063) (lf 1958063)) (node (lf 52232641372183) (lf 8855491123045232099428) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007229) (lf 828759098526138390) (lf 2007229) (lf 2007229))) (node (node (lf 48929945346069) (lf 1116998270033264704) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282388647) (lf 1035947772606201900) (lf 12282388647) (lf 12282388647)) (node (lf 9371950412022486253726) (lf 1103478676466827296) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277083) (lf 1071965570347958342) (lf 3277083) (lf 3277083))) (node (node (lf 10805813393) (lf 1117019160754192486) (lf 10805813393) (lf 10805813393)) (node (lf 106115557105825) (lf 900825490804703286) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 828743704423596040) (lf 1925227) (lf 1925227)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 14631010328) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1080983769551077430) (lf 1613893) (lf 1613893)) (node (lf 1974509) (lf 828750301493461000) (lf 1974509) (lf 1974509))) (node (node (lf 1663115) (lf 131948911722503) (lf 1663115) (lf 1663115)) (node (lf 15772016811) (lf 1117019159478976536) (lf 15772016811) (lf 15772016811)) (node (lf 5436465223) (lf 1053968770064531558) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 828753600296828940) (lf 2023651) (lf 2023651))) (node (node (lf 3422740499) (lf 119858847449099) (lf 3422740499) (lf 3422740499)) (node (lf 12953460881) (lf 1053967667600113764) (lf 12953460881) (lf 12953460881)) (node (lf 9076798002144061571222) (lf 1103475376321282056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248952513) (lf 891813892027105312) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698127515) (lf 1026938369496236043) (lf 14698127515) (lf 14698127515)) (node (lf 1466539) (lf 8412535051706494795828) (lf 1466539) (lf 1466539)) (node (lf 15504007363) (lf 1103512761730449446) (lf 15504007363) (lf 15504007363)) (lf 3391789))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 109963242799128) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 119860190773312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438291503) (lf 6494019600652427411464) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253969) (lf 105563585773579) (lf 253969) (lf 253969)) (node (lf 130303739125925) (lf 819754098697355316) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513271052884099088) (lf 8855464093750886432854) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8523800663) (lf 7305631310497920057364) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626131) (lf 109963377696822) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 981883686356418604) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 134699570298892) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 8781442903887011250214) (lf 3227913) (lf 3227913))) (node (node (lf 846763051944411276) (lf 126458467762187) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581231) (lf 1080973873812209716) (lf 1581231) (lf 1581231)) (node (lf 1892455) (lf 134705074077790) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 109964048203800) (lf 15503515811) (lf 15503515811)) (node (lf 119310502125705) (lf 1117012567241195584) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203773485263) (lf 1071957875511640072) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695883) (lf 136349911965816) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 1080963976596946998) (lf 3154468903) (lf 3154468903)) (node (lf 680005) (lf 1080990369036763238) (lf 680005) (lf 680005)) (node (lf 2039929) (lf 828750302432985110) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 109964048785472) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002839869819446395028) (lf 963880282963492908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114587355) (lf 1103478675795738646) (lf 17114587355) (lf 17114587355)) (node (lf 3162391) (lf 8781541988576371720240) (lf 3162391) (lf 3162391))) (node (node (lf 1302679) (lf 1080989262411497483) (lf 1302679) (lf 1302679)) (node (lf 21475368992) (lf 9150611980239078457396) (lf 21475368992) (lf 21475368992)) (node (lf 1071983720075411622) (lf 5682227753418909384712) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3260743))) (node (node (node (lf 9739988966106397196292) (lf 98965375057944) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 828759099600830600) (lf 1035945568885194776) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15772246211) (lf 1035945575461994582) (lf 15772246211) (lf 15772246211)) (node (lf 140753663541484) (lf 666609716033650700) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3288604689) (lf 1026915282369413164) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605713) (lf 131954818383984) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110882003) (lf 9372026978707803340900) (lf 122610110882003) (lf 122610110882003)) (node (lf 1720444884563640414) (lf 101165136740374) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143619751945) (lf 117661166649355) (lf 18143619751945) (lf 18143619751945)) (node (lf 16577388695) (lf 1144034163663290412) (lf 16577388695) (lf 16577388695)) (node (lf 17248755873) (lf 134700912476192) (lf 17248755873) (lf 17248755873)) (node (lf 3244321) (lf 1071975465952673872) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 1117021358502264839) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 963880283634581558) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1630363545428901930) (lf 6051207670890045292552) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 131951865233432) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543875) (lf 8634103147273783115830) (lf 15369543875) (lf 15369543875)) (node (lf 1941677) (lf 6493992579054663139336) (lf 1941677) (lf 1941677))) (node (node (lf 9887652990688889487364) (lf 136347495104523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 1117024657037197336) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1080992566852059242) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 972878683977744396) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1035926877187244043) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 1053968767111741542) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1777753) (lf 1103490769484300296) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 1071957877122252832) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 1035945568885194763) (lf 88521223397525) (lf 88521223397525)) (node (lf 103366039781530) (lf 9150404814656219037748) (lf 103366039781530) (lf 103366039781530)) (node (lf 8634112179769926238370) (lf 134702523875376) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1035926877187244056) (lf 125905692565637) (lf 125905692565637)) (node (lf 118211393167559) (lf 1080973874617516096) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507192090855) (lf 8191120055436793167880) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385031) (lf 14631010315) (lf 385031) (lf 385031)) (node (lf 103915460010125) (lf 1026919681556774964) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 9150621006130030886998) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 828753600833699860) (lf 7986667575) (lf 7986667575))) (node (node (lf 98966516703378) (lf 119858982379574) (lf 98966516703378) (lf 98966516703378)) (node (lf 169328347856932) (lf 9150395803058917769260) (lf 169328347856932) (lf 169328347856932)) (node (lf 122060489244826) (lf 1103473178103300116) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178765) (lf 101166210482214) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 131956026171504) (lf 2214846487) (lf 2214846487)) (node (lf 12953510047) (lf 8634040095779488186420) (lf 12953510047) (lf 12953510047)) (node (lf 61029808365639) (lf 1103500669115629636) (lf 61029808365639) (lf 61029808365639)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 1080969471201902616) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514207752328) (lf 8855464081656258527296) (lf 110514207752328) (lf 110514207752328)) (node (lf 9372026984762366017742) (lf 8191264170624869285896) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1433759) (lf 819749699509993516) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 963875883843240000) (lf 11879702695) (lf 11879702695)) (node (lf 5973254165) (lf 1117021365079048298) (lf 5973254165) (lf 5973254165)) (node (lf 1153058410315284664) (lf 6272631657866327261206) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 118209782210711) (lf 1026926274868150283) (lf 118209782210711) (lf 118209782210711)) (node (lf 1396146124410372118) (lf 1080973873275338796) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14967038111) (lf 134700241387542) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 999906881764573252) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749209) (lf 1144039658738401380) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559217) (lf 9150620987438333214772) (lf 12953559217) (lf 12953559217)) (node (lf 7584145509) (lf 6493884492663606050824) (lf 7584145509) (lf 7584145509)) (lf 3195211))) (node (node (node (lf 9731907717) (lf 13422878744) (lf 9731907717) (lf 9731907717)) (node (lf 101166882275464) (lf 126458467762200) (lf 101166882275464) (lf 101166882275464)) (node (lf 8634058124478159274122) (lf 1144031966519083094) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663525040) (lf 5682272791614206427148) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10805715085) (lf 1080958476085461003) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 1026938373254447190) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804653084887) (lf 9372026979807314968678) (lf 135804653084887) (lf 135804653084887)) (node (lf 140204310388959) (lf 891795194960723990) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10330573015638421454868) (lf 125357748478052) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136901614297269) (lf 8855473077860397006892) (lf 136901614297269) (lf 136901614297269)) (node (lf 17181687968) (lf 1103475378200330276) (lf 17181687968) (lf 17181687968)) (lf 3227941)) (node (node (lf 3422871587) (lf 1117024658043895920) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 1080973873946427446) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962027) (lf 828744803935240200) (lf 131407411962027) (lf 131407411962027)) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p36912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c2d743578d520d5a1acc6a906b13e2e0388f8a84c301c4130429b812a0a6a225c07308950586037816082cf01bc0b3416980de05a2042c06d010902ce04880b282cb01bc0b2416380de058a2d6c6a70b5916d635385b48b631a9c2d845b38d4e16ca1aac6a906a90d6e354835a86a71aa41a946df8d4a1b7a371c6a50dc51b8635286e09f03024c7c0419d81260672226c0730899113e039844e889301cc22450c38d863fca7dbc6a91f6d3ece2058fb29f4f01547d34f7b80e23dea860c70d0de542fe30d86f2a17b05f40f150bb8236050285cc1cb204301bc81041878116043c0c350b78b3600e285ac2ab21671ebc3cdc8370f3542c638a867ea15f01bc0e58160a15b0ebc855c61f05891b7629786c50db942a630f848888a301cc22850a78992150a3f1c7bd0fc5429639f876990a21da2851c10d02d60542850c1cb01c9427e2018428a13b110c28c509b9826305c2ef8c10a12f1694674424b80d2092a3a8c06d212d031e3a880c6a13319cc25b50978a56021284ac30501c9424e18380e4a12315cc28c508f8fa21cca846c7c90f8e0f72845c76b0fa542260488097091940be81780c6a0230b5c80847df90a61f7a843c09505ba03923a5c065018e1d2c428873300f6001c8095085862a039281ac0c7206a054a23fc09708fd420e3f284b4a10301c416f80e4a0ff19c425b5079a0f211fa04fc03d013d41f624a806507fe10ca83dc065086541e601580e4a0ef040433f47558eaa031a83ac0c70e962144399807aa0e701940b88152a0e31cdc3f4472380ca1c8a837c74b018d404e809824a9077215441d868c80ef019403b506d8e6e1e8a835c17120d303c403ec06500f901de0208076a07705c407882d30f11407e032900a8f13019481d880b0f12092400a8007203d40ee032873b0ebe40ea817d02f049d419e3ad876ca04b006c06390250e3d1e4e4058792a0cb0b8c334506380de076428081628f9f210c3e747db8f7a1f6a3a6c74d018d3e6e0638f9b0969418606384bb1f373e6c3a5505f85c619da82ed05507b9416e39b8742850b023414250598eb61dda82bc7ef0f7a1d223a3c79310161d1a823c09102020aec82350558f86212642588488ea71d4c06348618ffa203c43047f390aa1fca829c16b06813ff67fe833ea05b03fc816485790b2215c800472981fa1ca2804c0cd01a64022828c06f03ae0dac0b0504f87ca040c0fa478d90a21e323c2c8430f091cde4218736a09b019c063903502b1412e2028490a06f0224152809e8f1f1e3c81b82fca09301447df474190a61d02806d00d05f9411e02c80b2a0831e0c819c8530f1d40be81987848fab07c41fb478180d24102394c091009e02ca392c7db018e1ca43aa471d8f021e2438e87250e661f64817474f8e9e031a391c0c70e961d3c38e87230e661f54817d02f00f5411642187d4a0871e2440587d8a08307f4125503f835207d281ec3ff09de10da81dc077000a054281cc09b05f61d0481bc8530f4140c681880c68eb7210c3ad50358eb640ce421874ea0631d447dc81508f4b1c943d2502f801210ca816c091035240223abc8510ead40ae033804101e205c4805c077018e402c399476f90621dba80dd01b0f0140a60e18150a04f21443c0476b90a61daa3e8c8510fa14096429874ca0471dcc0f15021823605823aec75d10621e1a80fc15100ee40763ab901b90a21cca7d8c0971f6140663928788a02f07c42bf501590b6209e42a8826a0271e2406387250ea540460fe8248a01f0bec806c0c70f3e402e428874aa013015c05950078a8e15fa3ddc4af0add1cbe39787baa00b083410786a29faf0eb47eb47318e62215a801c0a70921400635686fa9fff1b6c1a08ffd908e1eae42a87aa9fef1aa47fb472b90921cac7fdc7c307a91cc639888450db53fe61d886f29fef0cac1aa4ff58d4a1c3c36f4ff38d4a1c3c36e4ff18d5a1b6a7f7c20700713fb635c86fa9fd71efc3dac8590f691eb63d683d70e561f0a7f4c85710b21ea27f3c32306813f960a68362907b20f43464765825604a4351472d8e5a1d927f1c6a50db93f860f885809fbf1cac3dc83628fef21643fb431d90961eb2184c31d061203927eec033006a167a7edc0a703de06d27ecc21305d20a6a7ebc1ed014e06d27eac14d09e13f4e3488f9085cb0b9414d4fd18c2211e42444fcf8e121b7a7e6c6b906c13f2e1cf8095040a0b9c14d4f9d892e19cc7ce4fc9812e12a4205847e9f8f1aa41c383a906a51b9638886e49f8b0e941cf4fc387561bca7e0c07308961b3c2244fbf80da040c0424fbd80120014000849709d610c40a98fbb8fae3ee6418875c9f6f0e8c19683529f6b02541cf420981ae037401c4207840e08243514fb380e612a42244fb1895611fa7d7c6770cfe0b8c7d6c4b301c93eae09084d29f3b002400084311f3a12da7d4c7130dc912e624a84b89f4f040c03684590109200e42888029f4b046c09e4fa38a621b927d0c107063d3e7e25a8f9d8fa23e6e42887e48a370b8c33345158a361a6428a4f998d5208dc2da4f978e321bca7cac61f0d263e4e1d986f29f230eb4379481390aa204a7c7c6930c3e1bca7c6c0ad0dd61ba40f7849100be06e27c5c5cf1ef53e2637c8f87908a3e1642c88569f071ac429286da9f0304ac0ce4f7f8d661b6a7bec685067d3dee10582e504c1) (ReplayFast.packedGroup 6 0x46d64f185f78c4a17da8d9c58f0c0546c623c853ca35f11d429e51ad8b2600e28d5c3d91fe227ca8d4c71706320fda8d3c421092146963e687e6a347211c36d50858d4e42fa74cc58f01621bac37482930c120b2c7448477047e08b40c980389d173a2c1a04e8f8b26164401c4e8b8d0a1b6a1ecc70d07b139fe15488f886070c0c8424947874a1bca1ecc9b707b2251c8d186990e0e193432788690116023c044808d099e13242688451133e3a642bf81cd22fe3a3c74584ef02c639fa74cc6990e0e1934327853b03a60e6c2bf917f1d31468e4db88c7128e46860cb853ea33f193c326919da32a15fa8cdc6b123331b6c82ad05507ad46560f781e901c943e60ee857e87b3251c1ec90f9136d464e17c82a8a1f311e42a091950a79251e2ab89b687b3464c1ec86990a7a26da1ecc9e313d2023c04687070c4217dc414882d10921f1c2bf85790776077428f896307b20f1c17c894711f23dfc30f83a521f227b28c9c9e323261c1c25682ef0cc5464e34c868f0d561b2c360899f13da14844db86db0a7e211c4139192a32f1e7415551958d2618448c85193a312274430d919187261bca8c7c2930c094636102829aa317184430d89e313a24626047808d2305461e4248828a30b023c04686150c1a27444f191838b0e17e28c0c0690fb2411480c874f0022092a8bfc09101fe03928bec40308a61122825d04b08fd45ee3a087d2a2f30ffc8bbc43322eb423c03d4537839207bc29b517380ce13bc4218fbb02b145c6021916f81e601ea8b6c5950c0545ae8478078a2d3048c85751678aca132429e51658c3e123a29bc5371f01458e2ca8664a2c319b42dc8638a2bf1a8c10380390b220902884c4c90aa614f281fc60f22110a1e14f81fb050d0fbe08383ef207d457605881b4a2b7010403d51078cce441c33250b78b3a42da8acc035023e0484228911f8b8a172c35143ef87de0fc481681a900ae0aec88f5115838a44528abc2e1063d45562ae8578a2a707340fa440d881e10343515151827a453e1d88352a29b406c12543f587ea0fbc379514b8c9a1c1a8a4c1f900ee406c12451478d2e1b7a8a2c32b06a5450e22b8084a28312bc228513f8932203a89ec03d013944ee03781d701c90fb61f686f2a1ff00f487f51398e7a44de3f784baa26b07640b0513385c60c7c33ac6170cea1bca898c6110c1144be7f583d4a25b163c2d6512787a20e9c89350a180de4282895c5850b4d44a608a818aa24f0ccc1cf512587720392891c6170de544860ed8faca23f04f40a2811f06a54476333866522371654304511987f610c288bc64301c944562518858a22716dc2255111813a1d043ba510f880e10a2886c24b003210ca880c4b32201442e1bb83710d453eb61778faca213163c30451078b2a1762882c60d0c11440e83884b4a2031c1487950ffa05e01e287ec33f0f561f041ea42c18a8615ba15fc2c1057e1bca87dc009086143e635286f2a0b313a40f1905902a543de2778158a047203c81150f58ed6062a879c2ef0ccd43c60198240a1df04dc1148038a1db18242c7859d048143ae2018450a1d31ccc3b4818a858f0b1c0fa50e78ae63f8a872c7050add438e1038240a1c31cdc03d507b81e641ea86fc6a90d4a0e3a86ec7270f51436e1fd8432a1b3075c81050d785de1e3e25880e4858f0e9c0db42c3858e1bc4161428785a21e3c14350d58f0a1fa2869c05901fe0afc868c1ad0165433e30886f2a19b1c1417783d0a19716f421a50c9806604941aa82409fa7108430d8fd30b59431e3fe8838a18b184c16444098f8e0f5a203c409080e1a8a851c1c5101d40a603c901d205141ee338849b096d1bf617786fd07a141ce38686cb0aba1c1a837c361207b1ed43d44f9d81da011c1528f9ca0770d4481cc05d028140be39a902b8e820272809c17120513ed633984bc9f470d740fe90110f0640cc1444f9d811240e242cc06920252156034902e8e3b01ac38e4853837e40aa428c0f50969212e24c84ba9087127c81e484181f63e7241fc0931f6920f60df90a2906f06fc8394835837e40ea419c49720f5027e044809e90631a947d1407b80ca01ea03cc06500f109260348248850f0234143418b8116062a219c06b0865026e044809a88d7023c235443180d610c221bc06b086d10d60358434849b01a4126425180d20942127c069049d0566033815882a7019c0a9415580ce05520abc06702ad0546033815088d3023c234446d811e11b204ec0890139028604480a08513023414441898116062236ec6a50db920be425883c8ff7212c3fd47b990961ee240ac84b10291e5e42a87968e43210c390481f9086207a3bfc8430efd203e428906e8e37214438d47dd90a220ba3e4c8510fb91f1e3e487c68f671f243d9479d8f921e723b3c7c90ecd1ff640787fc8feb203c3fa482b906e20aa40bc837102d1c9e42c8726904b216441247bd8f7a20d2411c7bd104520363de880c8fdf1ef43f7480b901620ca410c80b104120264188808900320c4400477990621de238fc8530e3d1f3642987cc8efb214c3be468d90821a3241cc83f0d191c9e41c868c80371c9c00d47218e42006a38fc71f00351c6e38d801aa02301a48085029822a019c8144187837a061a827c1cd209d3f6604a8fd885cb02541724fcf8d4a3f3a372c6a50dc93ea63528fa88b5f)) (q (ReplayFast.packedGroup 6 0x1acc1e386af0aba2b5c90f9298a537196c8ce529985de1c3466b89bf1386196c8ce8b0ea52f1c3435786b10d661aac60589a5134e32f465785570e0e0f3432d919d16054a56825848ca52707cc2bf529188ce17ca947cabf026a2862946c13511514a2e0378163005a0392944ca510bc2293a943c3a10de54a1632392838d921c1a940c6d30d453f0e38c8fc28dc31b1c1c286e0a4ff132429e89f30a3949f60e691faa4f70e3493252798b1a16b293bc6e908e6123293ac6230b1217ca212c3b30c3e02c4164441d883a109401c511b812e025488d52739e663cf42f88f44a4e31b0c932514da29a01ea937c7f124db1fdc278526b81ae035404b80950d2e1b0c360860aa4d3025c0498540a4cf1b0c36f52658e261b7a920c52d2481498e04b80910c221232930c6150de5497e18c867e8c171824305860d0ccd497631086f8a4b708dc2d752598a4e04d47ff52578c2e422292ac84f0db5494e40b87aea4a308cc16152498756024404a8313249149360488093036d42761d680910126493231dc6cf21391286250863b10161d4a927c0970126155c2a0524d83e206d2925c871026a22b27f2c6bf1fc9492630c82c8a48f00f48bcc49d22f1491635992449fbf3f7c42e524586c61b6c397884ea38b1aa48e250a7812e024c85351f1807a47c403c4ff98d523fe2921c091012606d2920c6c50dc148fe417885c93c70eac4f1523d8c8219ea108c21104261a8a91dc6a304260e7a91cc08d05a21d4a91bc115206948d60a2847ea467023c24f880e844307e411052318d6a1be2917c107244707340725219820e47a60e780e48cfb014c042440fa40607340fa921923d2103c33e86cb23d519f60e6840f243e0e3c19683b107a2035406d82eb05c20b9c1cf819f03260d6411a8229046e00e4911867d245b1c5430b86788cfb19f49148c8d2457179464c52298bc61784648467d8cfa3362911c6cf0b2e175233ecc930bbe3292207c38f065a0ec435481cd03ba151c2a9855d0ae615d41e880d501b60b84173867d073e067c0c98359215e08d411480390996103c28c86ab0d9e488a42bc8571089488e64492230a4e29bc912c5e314d5488e36d8845109e3e143e386fb07ae3162207c4cb0a1a103c35151e9a4060e3c19681cd03ea0ec429592250aba0f4406a80db05ce0e7c0cf819306b247a411a82292446118a912c52b039a489407183d1244f1c342bc5225a4260ec40e6921b23f603541cf819f03260d64857823504521454911c43b0071484e0379212a43307340fa86fd219a487c90c92218a5615e290fc4c9234148660e69203071e0cb40fa81cd07620bbc1e892190c9a25e490d521d8b0e169a90cc1cd05de0f4436583b10d521bf437990cd243a18743078237063e48641ac921b033e412432d839f1ef609ea90ec1cd05de0f4436583b10d521bf437990cd0c22187c8999219243612b432d921d073e3f2c7bd8359209209ea90ec3b10d52067c0d0835909160184887521ba3f60394049839ea43301bc038807301ba1474331869d0bb1485e82a8f7ea4071b14901516ba2d610c290ace7902ea39828f4c27306b247a2909c0730a29484607f8e7686cf125c8ba843486bf0d7c3428366a41f0f941ae869b065a480c1c7520d853e0a12143c5f1050d1d1e150809b0e8e0a12905c5cf04c14826201848aa40f1dbc3a2809ca40b070c89452038a5a479a900c49b096947fe82d809aa3fb186c2d651fb812a0b9c07251f98c2218128fbc10d022a398a8fac33b007147ce38f8734a3e31cd43a0809ea06b019c81a51ef80c200e28f6c1fb05460a128f5c70d0e0d47a61c786c523cf1c447f151e58b2e478e36886a2a3c3034406787050cc9477e18883ab0c3e476605482c8a3af12942dc8432a36b07440918168a31713f47d4c4af089d27ce25491d893db0cac1d8835486ff1b1c1bf86e093d302c40dc49e386160fda4e8c38d1f51258e1178352918f1c4c3794145899214fa09fc145004204fa434c6250df10f66463886913da1a941d383d9123f1c4437948f985ce0f421ecd1df13d20f644f98089011a1ba448f89d10c3a46d430788f9105a20ac4f1879d10be189415483d913e621a44f682f912c60e3436f86ab0df1247e30f88f923161ba48ef89e9074e21a44f68089011a20b43ce82ab0552475c10e82f112c6247c0f8838907ed477e1d3886913da4776352870f2245476e30686f2a3b3102c22551bf8e1e1bca8c2c6890b4d26de30a867e933f3f8c34b85ae911f07742be486990d2278c4db888f1cfe14844cf4e7f88f24422447c3d913e6223c4238ff090d321a44e885e513d2185c8c4882d0f3a022404687150cfe0bc41878e7e911f26dc4478715104e461443489d1118e0e9c3798693237d3a66196839e911f27a443485e513a121a644788470f2e209c8da86a710d21bcc1d388c690d30f644f9808f011a1c6438a896313d217dc4f191d711f221a4043808b0112023474c88c6a3af02240469192a36b0f644f9808f011a185430791b513d147560588197036d474e369851ca3a31c5c8e7c3190cf1473638c8578a397041c2bc81cf1f5d472638a86f2a38f1c542c051ab86460d8a447d1ab0a4e223a8e2c3a90de50d5e1958356a3870ea41aa51c1904a1e528dfc8272312278c8dec197237711e42a151b98a8e40028dbc2931f89) (q (ReplayFast.packedGroup 6 0x11fa9f6c41308fd4fae38692828bbb1b242ee53e9882610142d651878d5e461c93a53e78d3a1a5c28953e5884249e29f1c58d0ba54f8694e847ea7bf16349ed53dd8d6a189c37b53db8d86174a9ecc31d06894f5e312862f19314f5609a8a22a7a70c3c33d45db8bb6211a9e8c03906764f3e26686a2a79b13340ae91d2a79703ec83051bf8d4a46fa9e4c7150afd4f1e34786f2a78b0b9c8ce48c78d4a231a9e1c1970a7e1c547ca485790ae1b6a9e0c30b05994d9e9b38c9ea77f14c42bc420184023dfa9dec5f7277718949dcc82b10be1be29dbc427047e16ca9dac42108bd0c5606580a9062a00e29d9c313272d4ec62bf81c903e94ebe0e480e4a75b109c2484315862a124403082cca75708cc2da53a995f2179457b53a7846616ba9d2c30d05994e8e1748664a55f03d495750ef846a43ba82cc1c120b1432608d90c8a74303d425d5235895a48d295cc0f525711d1e0768746a17b03c485e539f8932153a1b3c0f506cd45ce0e39172a2c312948b05159896245629b7c6b126dd3eb60488faca73b184c9a65037808e40da992c06926494e6e0e2818aa4571784915539981de0272917c2e1245d47561d391d4a72f185c33f539581de43fa425c0f91095210e0358842a6b712549ad533583aa4cd2075c04501d54e4e0e58162a56b048c95a520b85da482a866c1db219920f6033883c813f03a404f48318e2220c28d9c60f236549063889240a50b1c2c9424fd98bfe3f629c8c05904814e3e13a922ca71b170c38e538b832e15029c4c197270f14fc350839ea70b12cc17480e4a70712bc27e917ca6ff087415551978bee2782493c6df1fc617542e984af09fa45f413285b09247462410e91971059244648886e91246185c493861f11b20be4485937f1256186c2f2891ca6ff0e344184923811202349bf89270c32183430a88d9124624748c49381905a1e74154537fa6fe186c48e537f8dd2177c2f2891107b224ac361937d8a623f8a868c0ff21a1461e8c386daa2ef45dc126537b8d3e17629bcc58f0c1e16ba9bbc0f30e394dd63508378881f0f94207471da2ee1c729b9c56702894dc602e8142a6df148426084f2a6db1aec35886b71a014dae36986d108994da69b38c9d0c46328a9b3c6270c4a325a9b2d22514e14d8e1cf82af1f954d86369850f06f1326e2ef85e5193548a6649922919191eee28387ba9f5b01b407e8faca6bf166401c535d8e2e19ea9adc3fd08d14d661e883a1073d48d6300923485cb082c1725357809a169420c5355824641429a9c6110b3611dc301530787661c549835351804a4a749a7c32b0281198610182608cbf197c0718660a69b0a4c162534b9d8637bc1388ebca69319cc830534780b602ca9a2c0ef092e148c7cfcf9f22314d0e3f484b4a34b469425a5341811604540e19024a67f3f0c0fa52b18b864ac299ec1bd03154cee3a1877f04454ce6349868f0a394cde29f847e8e631cc437b53358a720672999c2850f2648e2998c4d30d454cbe0e38f9d89de054a110c2a503f20b4c7ce903707a61d0c3bf87850442092419e835d071d4cb617c83dca65709bc2d75329835a1bca993c53909194c9604681fd0e3d03ae075809ca647185c2d7532180e601c436785d8a63f01b4013801d0d520504686531d8a9a20343b0531b8fe6138a1f6c3f307d9068e0d181f4a63307e4124531780e601bc34e86970a394c563139230a62705c475b53118d421a6c28e530f8d621b6a986c0db01b21c6438683d0a61707f442c51ed85ae47b23c0c2d70f014c263be87a0a60f1864379530582e606fc0f348e9934a256417c88e8a607009c00e86a902814c06015801d0c3610a2100c8470f563f9a0ffc20103fe1c9a97fc7d7208a3ee43a7800f02a54bf62c685aea5f71a7434b85189ea31c5c94345db8f560d122ebc5db0d2e175a782c1bf1e093c5677881711e293d3e7a782a11ea14be635686f6a5ef11e430152f58c3e02c424852f383f24ada978c6170ced4b0636492c0a5df0ffc2345237838648da00dc01b0fb610da976c38525a549be35f84c124de138a8bbc019000e45da96dc06f00da4b6a975c7330fa210c28bdd17b01390e0e363838324c94ba630e86f2a5cf01dc3998247101d4b96039806d08c543f619190fca5c741b417e52e18d824b828b1c5d922c6176a970c7091fc54b7e72981731bfd4b6e96b92db1bde01bc03692dd82d637fa96dc06f25ae01b470b52d9804e007409e83b102814b5e96b817102ee3a9a96bceb502da3b5a96ac2510eba0562903d20703153c760b88f1ca5a701c403786c706660de2968cfed259f0f54966c7c710c54b2e00e80290c36187c12049e9876627a2964c3a7032e06ca6f8c5bd1be14b1e3d58340a58b0bc413d52c38b7a3aa2960c07300e2191c2ed52bf87461bca946d28d10d93c5e039806f00da3bcc72681711e2d3c66038806f06560de2728c06f00da3bdc72881711e314af60398071257716342ec4fcf8d823f3a95cc7390fae10c40048078a56f0b4c42c471d8e3a092a95ac1d10a0a058a959c1f925630b6c12552af896a438687087e8a55b013c07e8084a55712c4225514b8e16452a954c6530b2a174a953c0b3254b0e9c379474785a21d1a951c1c3022a0562950c067038e1d4a94fc0ff034202ca94ec4cb2533104c351516788e2459a94bd29720e6) (ReplayFast.packedGroup 6 0x8e42da54a18ace487aa4fd0b5067d527621085aca9373f2428953ad8c3602b49d6549986461acc1b0549780da01c413f54958052085414a80e4a92711242eb5491812600bca2a548f8d5a1acc3578c2aa91b064c7e5548b8b2616b2a44c4ab095a5102a43c5890c4617d2a42c5d90ba6096c3325483839a06caa40c3a723ea00e4a3fc19328a947d619c91f4a8fb340c17c8b86a8f70be41ea547985ba0a6aa3bc6ad1ffd51d635383390b261a8aa39c2650dbd48c63179230a8e31b4412e858d0ba94b3e96786f8a8df17642ea946d89621122a35c2f928594f9630d93e4a8d31a9c30d92a4a8cf4f643cc47c585f20e9c3cc87c3055a0264a2381b88f371e6c3e283d4a8cb1ca422f54638f561fe2a20c7092881518666e8c5316e2333460a91a385f2468aa2fc1610a3951764278f7ea8b72dd4a1a8c18a8b309ac2eb5455873e0b9c14d544f86463ffaa24c593045616baa14c6cf0d45494e929921ca83f095c2cc8214a83b03dc979540f8c5e50a480a9230a7df0c74a19525f8e2e497a9e2c1dd28394a9e8e98532a3b317cc80a92f8a347087487e519185e2511a18ac6170629434640587d8862b464438a8315279247649f7809708fe412c01280ff21a24a9c94f80b30d2a4f141cf5191861e42c28c2c3231076468a7bec31d1ef92c7e07f80b295eb147c2314ae78d1e1a442e94ab1a0be503a18ac61706292aa62778e7a914720843ec43938dd24efa18ac8a30e165084a0a8315012e2aa45738af515621c2c35386f323221884a1083c7250a119c58f8fcf072614fc34e85af04de19fa58fcacd06462c7c59185890d7a512258fc3230d6651242c48af295631c2ca108aba9553228c3859421078e4a1418a8aa915862ac458b8b1f15aa08742c294330f5e205c3cd85a7082e4612554d1910c421c2ca1083bb078e11c4233941f250a513c2c385f310522054a2a8aa915ca2b2c10e86bd0646487426b882ea8ab161c2f9882d0f8e4f24a28c1dd07ad513e58a8ad10b121af419194498be620a418e882f09b20d02a0fc8a90e16025c9e4922f0cfd506619186bd0e4d464638587070d321a3c8c8853ea7630c6c33f51ad8b6a16bc21391aca4a7494c1a2532b903e1d3a451c31511464ec404b941515ce1a9c7a887150af24f24a0c941f265614ca82fd05f0cfd50b696793f0a0cb419433f53b1874e50542388197271214fc34e86a11f9616cc1738483084e0a6c0da944d005249f2573c42115ce16b42da83a7032e1a7c7e5532b8e2a4ec433f853f0d321a7499586dea83f507c0a25419820e19faa04c6d106f147063628fe295cf108424885ad0e521a7c9da807315cd457e2c686d128312b9e3538421092216b42da869d0d2e01648af48a3862a228c38a942128a25024a24944f043a4704594942d15cd470638a84670b0e4702a28c71508ce5154a288b29277e2bd2a2bc0df03e9515638a8b1b277e2bc2a27cab5285a2aa2a24cac7285a2ae2a04d409074e50848df871718c15026571942d163546169cb849105e202641564b2b8b0e0c8c35c94330f5e1ea440b872709ae487248dc1351429228e18a891b11461c542bc94210a3e2cac5588b170d5a087436d884710261eac1a2833f09c24612846c21d118350247bf48a3923611c418a8097211a1c549e494211182161c38a809708ce228c10e91c1a89e4702451c7151146515455448c1a7921c5457188c128913ff61918ffd0db5514e18d80e4a11b119c38a85792792147c0ee942128a6161c8465453963a1ab436d884f0f8e0f74178867ea80f1b6c42388130f56487427083449237246ca298ac2923711c404b891b0e2a4f24a038715012e22a455c94558cfe07ac1845407a712501c48493c4923711c418a846712361c542bc93c90a3e0774a2a9421874e065ca105455a42e2adaa29c3a7032e14fc34991c89237246ca28c5870e2a4f240ee908d8cee19fc31082f1211947062c3921d082e124433b867f0132188417885f323820ab2a27c811104a17cc310867692370ccca0a8abf12360e9c0cb938905ce0f1414d921b004651360538141036d512e3879442a8934a4c0f583b701c9511e0ee83dca1270c6c84954458d9e110c28954438d8e0e1436f54418d821c1aa1fc5311fe5423684685f2a87b188433d543b85e248b2a1cc5d704d6117aa1bc62127e150d610e943386460cfa9c4c3a727114a662089298a8634bf42eb8263245950be10b92fca85b0e848df542b8742231aa14c5890c5e17caa13d25d0ced50960cc853ea84707749e454218a7e1a4c3795407832e4a1c349853ea78712b407251d9895a19da18ac471074a025c18a93870332065ca0391d8862b0c549d9c71727650c5604b83a5282a11d4148831527861c549e48f8f0a7e507e0cc81f4a83b147c90b541ba4a60d0aa0cc25d0bb14236846882ca82f12b433d541589a2066c29f54138d9e174aa08c45b00aa118aa07c4ad0cd150362048862a81708cc162540986463ff28ecc3a50e2a4f248ec80cb03e9476618191d905de19eaa03c717062619fa8ecc30323b20392a02c6cb0d454f061d593c08bb7176c36d54038bca2edaa00c0e107a14ffe1d588c6a7fb00d40128140a7f718bc66553f986460d0a9fbc42125e94fbe01593ee923f1a9448f53f5899600e282ed05d0db54fce38a8578a7e31ae437c53ef81ba)))) (q (q (ReplayFast.packedGroup 6 0x543c0d2929d080e122aa1fcc5719ce306467194278d72217a8e7c52d1fc533561c592408f3715743869221078e1e6ca508c8898e307bc0cf840f06a91e6e29692410afa07bc20742138a62471a103c6c7287d063e1038cd5031e07c42b582132792076c2b784b30e32185c8e74213831e15ac66f818f0ad6339c2b58ce30c4a15ac65884c10e320ed45428c19029a4df435b88610ded063e0c78c6b19be3d64a3e8b87074e065ca2a839f052a0a0c23781e9036a02643cd82a8831f0e9ca488c7104261c5430b8ff91eb2522438a86171ff2029c04c8715074e2dd44e28cb1179a1adca13818f03423ebc9e45427843a0e7c14182ab0f2a3e14a134f598c2e1c541d381971eb200a4a2a421398e2084ca6ecce319621adc5ba8c5710bf1894a67421398e20e9c0cb9455073e0a0c17282e7042611bc0708559078a19948d0938b0d32119ca0791831056217ca6b86f90c4a175467e54d78d6e1ae46064c71941231c438a86171eb2339aa44c617091a0c549c0c4ab20953d661d3819728420e7c7ed85550ab247ea638cb8f18e2342417c8ce7074e065c1cf828305ce11bc2ac81e9271606d423380992702460a66accd503e20ed42b58c15190a07c460a8c8b03e230541d391dd190e07c460a8711074e2fe46398b590d723d645d7821d29f13d66312838907ee0d4c178821729b933561d3891f28b64774a4494d7190a33747ac862729023352a6bd489074e247ca2d91dd1eea535c64354e9825e138aa6bc3a723ba3dd43128c3718e62d6435b94cf85f24b3a7bbd40d27e13dd67ac862f0c4a520466b4f598e224efc60a81cf0ade12bc25984ab092614c47ac8f751eee3dc407d83ff096a11a4a61c7df0fcd3d663888531277e30540e781ef0ade038c259831f1eb152261d3891f28b647746708c8b18b333945bb8c5905f21c4429893bf182a073c0f7856f01c612cc18f8f590c46336ca40c6c324dd516e209940787860f1423753ed83e20e9ca6194cca6fb151c80b526f8e224df260ac7110a6216022cfc0d10add15ae1db83b908df0e9ca48819728aa3f6c01480e508e215549c54413a8fe0e9c0cb94d711f207a4a6642078b3e1594103868f0d9253d42ef8cd8840f159465884c119be161c4e283cb28fe0e9ca4883c725362f343549407299e3054351846f0792104c2a3856129024fb4103856b06b2105c097926e8b3f1594a3f83a729221a9436094cf182a167c0368073291225e22cfc6a50d820f242cf86a2a4df32c460c926f150911be38683a7079215fc2bc819f232a14cc1ac950f083611bc2b5541ba33e158407280a725294a6e60c94e928b5167e0c786a50aca0e9ca488413253654842cf80230852506aa90c53125c1467e386919f0e0d547e0d0848ca537063c1d38599290202b494d8561232a4fb40dc805f0ad54a6e386929b0e0d104e20384130ad552262988462a83715aca44847e982b063c34c84d30056101c20883c90ad71c3424581a1014e15fc2b080e48acb0e9ca48819728aa0f2c1e480291fb615ac0724211874e065c26495130aca51541cf86d30d52084226dc4db09ba506a5b8cc15211a2dc2a0dc21d28364872a8ec6cf0d464d7e2cb935ea9631664a58551b843a494a2b2c5652a25546635b814d1fda218643084f090af1ab442b551796862d942609184aa2b185c92f544d908e21144138f852306400423385470a811596a3f83a7032e487ca2a85690aca0f0c0118029289a486aa89c3a7032e544c90f50dd843a0c8c86e4fd7874e52440cb8fcb28aa0e7c1728fd6a93f0c8ca4f55138ad223e2a88c6b10d663012a87c229046a00e2a86c6d104ba165c21e85d8aa173f2c0cf8354aa1311042ec550787a20bbc17585d69faf0e9c0cb839f04260ee490f85651fae5252a82c44308b55376a6e86f8aa07132c2cb9428a3cb132c8f25501874e065c7e58fc6a9ff415c25a54fd8e16191c33b54fb834a122aa7ad4f519c5501e09c823506b14cce1689332a30b1acc8c25253a80e136c26e9252a9f30c8c1a154f7863648b2a7ac70b29e7185c95251238e16448aa78c3230b0e53be26090dca9db1894a1654638682518c27854eb85e6204606388090a990d0e2c384c10e4e20443d4921d09c20d0aa3fc3a7006651faa6ec58710b6204c3cb8827243a0ab4a6e85f2a1bb1afc86e9432a9d31afc19190dca0f3025c83c526f829a49baa73c323026a0d029f7c21d27dd539619186bf105d538e1c49264a1e3017487854e1871a49c2a6fc6c50a5e3fca798c65f1e61537604c841708ce122a603c6b70d72301aa6dcfed1fd250caa4fc21d293d4ee69dc94d98b0e17d2a33c2f925a148ee10e94670555206691d94548f3b1e7440c54d7832e0e9c19688f903b607342a094d5890a06d22b5c56b08e215023c7c0730f1d534e1c58fcea99f51541cf8033299d53462068450a99f00dc2698210a9870cb41c494c2a99b06cc0da94cb80ae05027c4cf890db5249e2c68926a993049c0b2540589965012a63c2370b61531626586a2a9873f2c1a954c18c4a4fc2a5fc3850dc523e647c839ea97b1ad463b54bb85ee0bcc06354b98c4a1ae437b54b7850617d2a5ac64d0ced529e36794a6a967110c23154b184ae1762a57c58d0b6152b62219412a9571b44a5354a98c2a4bf2a53c4430bb1529602a827aa3c71a9c2c691e2a947) (ReplayFast.packedGroup 6 0x147ca0d93e1074e247ca2d8f75175d506e34d8fe2a7c31c441d3891f24de30549df869b03d2516c94a529b831e4a6c386851f22aa15e42ab90a499c35154670839e98e331c4536529b831e147c97052538d9e175266aca250a462d5a638c52318f115960c7851f0aca494c6388cd50af6151c94d8c2f18d6341ca3e92d0a5370844a1f8b7498e3494c19683a703d231c447c5253865a0e9c929857b03b623e40cb92958ade038c1e85253865a0e9c0f488f9032e06841e880e30ade15e437492948acb063c28f91550ac92dae5b58523146115960c7832d0aca147c97090a59962148c54250078a3244d42894ffb8d5a1ac46644f678d5a1acc6194e9f8bc217945ee4d05832e150a670c02923f533760f4819f11f11b8638886e098b31ad465f4c5388ce17e25d5c0cf019a0f425cacb8717ca30bc68191a318d52e2610b8276970b076c0f4857e96e32eac10e8b5496df1c342bc85810ac2465248ac403089923f62c385f28ad709fc33e827886875374673418f86861c642b5869529e60d0c38c83a70ad61a543798333065a1a840f8818f214a2dba477c4c1195d15ae1a19515068623bc2b5818f16e215ac1da8915211a23f2477c34303e20e9c4778b77870e46a2477c8ef0686063c1da891507761794359871919ca1b6c4228f8526fa1bea477d50106870d0c34a8c5906860ccc196818f11de2dbe47e8b6f16e317945b94b6f843a230448ac5e5182d23f62f28bca91df0d0c0c786a12a4a1b5c1088e9e868723f41a1818f11de3d6430b8c5319c21ab438a86db109219fc1788ffa91df23f41a183a72922063c7ac89150e2a2ddc47786ad0db621147c2861724622e145b74915831e0d0c47e8f5916ce0e9ca488b710d5a546c35686db122a185c38a88451f0a48c45e38b858cee417c310864925f246548034b71a9121c54a798bcf043a494c64586b127c232ca59bc4430a56118247ec343031e15945b383c711fa2dc45e448fd878e2d9c1e58565074e52442c38b85166e23bc47e9516970b2e145ca893d043a23f4a889252970b1c547bf88470f5650d448a94f30c2e1a3c1e4941a96cf1c5435494f28c574a14323862a91fb1574318c6cb233d18ae2b0922d0792514a1a1c18f068618c447e862b16e633745e5821d24a61ab467249bf8a56541247ec6310686063c315929716e63374a8d8bca8c630d0c0c783a7032e1594108839f29f20a0c04c862b0c623fc4423944d0f2e2f8c9bf8b848c632fac5c68d051992087435892528c5717940c74343831e0d0ca3f83a7292218ac47e85e519ca33744df89bd16e62704356858715061b6c4228f852462321c66b8631182e0df4a868b51aa1e0d4a318c6ad0db6213c3e388450fee1ed47c28847242e3fb49f883d503c2077c319863129761d4c40490190a9a13040a6883b26de0d7c19492b0968f179466e4a2d8a8e13047ea462b878e1c3447e85e5252e305c7bf88450fee2a0c64393d9195e13040a684f10a8e18aa47ec5e518a918ae87c92168687063c1d381971f960d64097839f05ce0a0ca2a81f70aca084423781bb0ab207a41e291a1271606d425f846701320d0c4238845109e1fcc4138f850f6a1f1c27191831ece2e245c28b5116ce23f45a38a2d27e24c54316862b07ae05340f0885906bd3d9e3cb85a505550d0e36d86b10d661794605418f831e1a541a18c598e2a53ca3cdc55d25090d0e0c78c5906863d9c108879aa1cf14ac2c04f6786860844199832d1e172f3462b8b751832468c67147fd85f243f21a1c333065a1a5419086a1074e3c2c0f887190de61ff47b390a519be339ca6b8b75196208741a150a5874e065ca6a85429ecf549466f858716ea32c460c821d29dd20e6196833b074e065ca6647fd8e322f945e18b9f0b0e130435f88390ffa405c52285471fa93c2e199832d06421a8494d93ed1d3e439c2c38cde9d3f0ccc196833b0d420e9c0cb91a10a86156404b847502d20f4406d91f5071e533401d80ad0ae63a7c7b38ef91e164e648529204a7db2f945f48bc3173e2fb42c3862509821adca91529baa4a337c8e7cbcd0b0e439e65884c12535321600f814124993166388869b239e0cec9f68c59190a1a5438894f3066653948739460a9cb0ccc19686a1177e2f9c5cd8bc9098246842a395191481321634d86a12a4a49bc6424c59867631649f6c39927d9316634a871129e60ccc19694f121ce161ca938c591eea2d945a18b7316ee1304a724f75843a322c5958bf898b33dd462c5527979e3dd45d754f186660cb435095252a422d645d7821d17f253c463955258aae4682a72d4e50c4a21749f85523a47e4fc2873c711074e247c34d86a1032e46842a1848521ce06d2a7ac52b238d4f66386855d2441455638691548423154c90f418f831e480c1084fd7971608745f4421184223f5c3cdc71903e216042958c8884231e6c1088cdf0f3608449ec87150c2e53cc7fc948916ea2f3410e8c8927c30e9c29591c71b1206847e553d98f3608445ba879b042253d43e2cc570422339c5e68ce3043a2cac60c86d319120be45e6821d0a561f1404c82ad0f3220542ef921d19b2105ca8247c5979a53e49f0819f150a1f1409a93d8a7c315ec2c0855b0dd21b9c9f0848ca9f351fc1d39455036e008c0a054f596ea50fc94ec6d30d5251fc1d39491138a0df41aa83531f96)) (q (ReplayFast.packedGroup 6 0x1841205147871608dcace83530de21bac8a385aeab3b1a6c34f86df0dd216baacdc3a306b1566611b858d06a61bc42d7523f8b2e11142ec4b6ba47e1bea2b2c56516d5565e2a6818b0ed62012463c611118d56562ca85d4ab170ea4ac55593875208dcac5559188fa14f2ac7c25d04f156361bd8ff6ab170dec8a2549b9f62526a9bbc0611c093a4e14182a31d2540f635c903ca0ff0b4c9bb4fdf8d723f7c7f640bf87ea07d205ec0fb20fd006e06280bf017a006aac4c1a5033941d60329074ab0f03ec17e84b70fde1e9aac2c03f021e03c4a85c18b2a1601e2ac1c1c709d23862ac0c49d07fe10c299ac12326690fae0e1815287c30fac1f086f2a1ef071c87b53a38c024e8aabfc58f0c094b16320860497130bc45c44ffd8d664b147fe557d848209eaabdc73900f155e63e78418aaef16548c755758d321c0c8d052c5842e09ea263c10d098e13c278ed2c507a9395677d8f1d1ca955ce24281b6aae31a648d0556f8c421cc2ab6c83b0f6e0d92ab5c42d085e40922b3c6cb00e601bc2648566aad30ec41ac55658da655922b3c5670a39559e368956586fa3c62ab1c07300e23cec2778f42a93b163c307949caac301c4037955f8d3e1a5c1bc555d80824abaaadc0f301e20f6aaacc497255d47ce8f9807aa76b01cc03693b4aaaf1b4478c555580e601c42eb518f8c26463aaa9cf5121994ae624b92b8aa9f05acaa75165816245925bbc3a916ed405e38c9016a76f187c9db4fad83b63eb29cec3a5273940de0769036aa931c24aa44ebb87463aeaaa8c11b272508860748220a5cf01a497344a1811e1282818c06720614bfe03392fe924f1b0c493554f837e3862aa6c04300f145ae0b892b91f7220dc00b800522d548de0459236aa97014c7f755398e1a54e2aa4c6c105de1c1aaa3c0510109258e1d78962aa8b096c2ea45ad8b5a512420e5543875e1bcaaa0c33106a954fe2b1857eaa7b187c4a3553b85c64862a9cc5570afd41968328676a4b7163492d4e539d9a394c0b68ef8aa6f037c0708664aa6b18543538f2aaa67024c04b8542aa63057497d552f82ba1464a2d8516aa5b05741bc552b893e4bbaa94cf8927c1504e22386492825549e183864b2459548e30a84272945547e18386452459545e049809501a6035489355118da20974a3751a9875a07c48d4524781d2491aa85c76b0e6931663568c58aa03173435154f9875a07c40dc54f18a8e15f2a77c6d10bb153960dc81b5023a40e2a62c05f02814db636994c49eb34db47ac529ba53619ea9e7c1cd11f14b762a98144a5af4b5c70b92dd1bdd3cae1d391c89e4f1b3c9e74e939d263cac1508f269c0b025c70254dd8dd619e2a6bc5d724a63eca83cc19520f1524e9299492a9ab0b741718604a97f07440b1549180c216b29ccc04927313aee19683549d5b074409181609c0b101401c4df39c0a3aec6f981711d593b6e0a9800f101d386608681529c0b386470281771db538660b5816d1c3152261bc947f83ae058a3d6c7ad067d167e066859e98b34db462c547d82be0de2a30c2ef0cd1516e257844a831b06340d981cb025946ae35c91aaa8a713bc91b528186564a02a26c475091140f6a19903d235506460c8853ea87f1b447c486a2a8370de49f6c1270d454f8636993cea77f16bc34f8352a74f16bc34f85910b260d649c0c13700714a76197833100713e2619a8f88a537033c06886689f130cdc01c4b958d5a3e22398c6ad0e61104e2098b94a52b1b4c26683370d45474e058848ca39f057c8e951c18f722172892c11f02421a8a852c58f0c264e9a83cc4d10a7d3dd62af815f0a393d663578cc099ab184c14983b301622d1e11982ca967f1c043514a59876e4492513c6131f850c461d980a506220b223e2c3a72a160d4a209c5210a4e29621a1c18f0686147c1bfc7191fc10d0e0c7851f074e104c1999491167e0d0c38a86170b0215e40f781e9171e0684a2a80291f5d0d0e0c7851f08260dfc59f8b47031e147c2098b3f06861b4c1bf8cdf19aa063a1bfc413031e0dfc293851f167e289a1bfc4130686063c28f8b3f06fe2dd43698cd486ff063c209837f06861b4c28f83c7167e0ccc3e28cd58a3e52fa1a1c18f0a3e104c59f834319aa337c29085e519850d0e0c784db06853c2e25784628687104c0c78cd50a3e0f1c59f834299ab063c28f86e108250dfe28f8b3f06fe335466f4ce194e2148c63e4cd58a3e335459f837f06664a7266ac51f167e0f1c1bf834298e32a7c2918cc6972b312c2918a60967f0ccc63883c308dd0dfe388837e8827063c28f83a708261c5430b94f30b0215e434a81e91eb22cfc47c81a1171f4e042464b3f8e2a53cc34a8f5903d207bc30b83a70792158483c951f19c1104e209818f09b608442938a278bca2a0a41cc02d190915962908527144d136e29085270bca29e2209c18f0aca4a6c2098b950b0e136c5c78b8b167e2d2c19186b910d2216c26a883a89b7136c1088f0a89b7147c66a883909b533568e78b9490730e9c0cb8c7111f21a848d08575107131c60ed81e90af5136e28f857903b642945ca83a7032e23e419084db27d9104e638818f25361c4428f91c1082633543888c15277e07a494a4413874e247c209869b24de3352638c711031e147c8e0929b0aca063c7ba8c71074e247c937869b28b651845e44f758e22) (q (ReplayFast.packedGroup 6 0x237c00d838510e6099413482c302c223dc38293db0d3a1a7c40c83a703ea253c7078e371c82577c16a84a0929f07ec7058e271c3e577c16c84a18cde128247bc015012623dc0fd8e0b1c4a210c6fb48f7812a024c7078dfb1c7e210e421908b2735237e439826901db02440768ddf01f63792076c0ed01de391a439c6c911ed006e3a383ff093a01ac0698091005a025404988731c1e37744a7801b0e0a175c72082651c3a09a402381611c6e37ec16a9340803702543a388730126383c4a780911bba0ffc24e86c90b6e01ac069802d250a38fc46f82651c3a011c0b08dfb022a13bc00d934091bf237c2ec494f8b6e0d741b4836b0bae37ec382811522e638fa439c74707fe1274970851f11161b242db887311ef175c2ec864711bf1a7c06a80c9003e0254017809307163f1418f957c90e701ac0698091005a0254049836904ca09a40b082c311ee38446ef8e1f1bfa011c1518115268221cc46f814d003523de04888f705420a7c6ec48f781a600b40b080c910e6238c46f88f72666063c0ef814903ea37d23a3c097012202546f18e3d129e262c1328e2304d2011c0fd87471c89262e04a80971c7a024c70a85b7010e38c42eb82d703fa1c1488a8e5e929f025c0488de301de3972475c88b13fa23ac4a1c705129d23ae04880950bae099413482c3120623ac4a185f112ff377470e82a51c6d250e6f38e49054a389a475c097012202546f18e931c79222e36485952be114be297888b1c9a253c47586c90e0a250a475c94f12fe54cc06b80d30ade1b3c048809511d61a7c19685d904ca09a471082c32b8d23ae68f809501261a8c1cf85950de223ac4fe497f81aa034c04a80930d321a7435089430bb21c141b49358929f024c04b965c9287025471d80971cb2396c2e985f10b2a27f2475c0951c76025c72c85f11cb6035c06a92572239222e361888b2cb5226e820878091171b0c04a8e3b01220e2c44d826904ca222c72182c31c420a7c439489b8b6e024c04a8e3b003e00bc71785d90f021a7c3c19033113638847e282409137025471d809123da3782445c0d3005a0e140b08e01012a38ec048826904ca390c1618e21053e237c0a6920311d514be297966124ae49ac06a80d3005a00bc44d897f071a0e14445816104c2250c7008e2f029a16ecb318998913749ac06a80d3005a00bc2ef898b071a0e140b0889b04c2253c7008e2f029a16ec4d396639cb61bf436e566193ba177c92b8a02acbf185c246565d8a822722935cfcf24d6596e38886dea4d7035c06a802f24d61b1c33482612cb3396c2dd8e2e8a5f27bc29786e50a5e4b8406a80d3071a0e141e8452f9306034c016852f1122058c4d08e01029a25241c28e4ca35b186c8d6565793e61232b2ac3a505620b841cf81d301c9594e23885550a79594604a8097207d593e1d7822f05891e762398488855b0ab43ce85a6ac9b12b4879564b88ce23f2b00c6a50d5258045f45649820619f2b23c5530af1591637386ed0cfd590e2f08a94ac8340740aa563f8d4e1aa45e8ce9f17a2178c5ea563d8d4e1aa45d885e1176558ee08681c702a558e61f290ccac6f03d40798da6ac6b42042ea563383f20932b0dc4ab0966180ab0bd6172c3607bcb0c563183e215f2a1ed43d0ded5866373961901c958be0fc962d85a6092ab15d0371a6d58a624b84b4ac4f1f443e5562589324abaa0cc5852831588e077917ba2f65602b04c0f52a994dde10293768a271b9c376867720be582434786931f5e03942588512ac431784579561f80aa427ab0ec0e10dce1bb47d7561b8d1e1a4c0e781cb0a2d58662ad9220ac2f1b9c2c056158a3e1a9c29391cb2c1e2a24b09c5e3151958465108135158d583e2f285e10a4e2a52b06c08308c5582e34a86ef107d5826347869300de01cc28c56079646177c59651cb8dce1bb48e55605aa7619da8e5d0b12396471ab01c52714e9580609a8a9eabff184cafec5950c0957ee35492beabf30be479455f789fa3eca208c4110a6a11faaf9c6510b2a57caafac2f104f157ce36485d4abe319442e955ef846657b630e85ae924f1c244939440aa5354a401c553b896654eaaf5c479271557a630a8676abcf0e3c13c55e5896612ac8b655e3890e4ca2af0c0652bc10c961928340abc3019c0358e00abbf070c0de8df4abbb1bc40da55db8bca2c52430c6b710c21beaaecc6250be9575e25992deabab126c05e55d38c3616d2ae8c11d024214faae7c37d2289573631f916c997f1bbc0d94a97997e148c54b55cb85a657262de95aea087410c3c0558f8d9e52c491f8038a71b12949c64f6b81d201ea7a4c3812b1d3d1e7b58f470b723d227b5c5bd0b763daaae3c9dd12060874496533b808e0a9499d9036a5bf0bbc3324ef9a5be05f40b88ef8ab8b04540a9506d875a06d217dd06d05f5570e2de871cab830ffc24e8432ab7f00f403c55bd8d661ac45fb55bb83b2059a744c08d01163a228f0c6170c224782adcc16b1cdd403e04682d1053e403aadbc0f903c552fe09194beab6b01440a055b38952102c22855b18b764acc3c588230bd156be8c084332b5b004c00c8858aaff183cabf55ab80ce01a41b255a98de219fa390c75b0e42131470c55a78aae14faad2c11b02c9568e0eb8166ab4304d496352e381e64b8c03d45a3898246142d188c0a5f34be48e08364ab3f) (ReplayFast.packedGroup 6 0x38a470d88a78546229a305c01b01da16c406a802f04c23f3c4f78e2d0b7a39321efc01b01da16c404a809307be0eec305839e8f23006c04a80930f2116c604a80930b621e46af7869f1f8916c6138827501aa03242d8831f0c2a1a9c06a80d31e560f447e788d68b63025404983df073e1a7c4cc40ed803603540698095012625fc07685b107764d64350869b24f623da2d8c63d0942035406980c9003e025404983d10f221c249708fcf129209cc04286f108b20e7c34f85b08f2303540178261012202544aa892d120627bc35e83232bce085c13994330f521ed41b085bd1e9e3a72076c01b0c7a25fc47180d5005e0984b2880d3012e021c016809501260584076890d11f624d43c88e431c8a38dc7088e2b1bfa127416b81fd038621623c8d5e10036168404b8087012a024c17982a105f21e447078e3d1bf6179c0e1849d265524d604b8091010e02540498ddd1bc637846eb8ddf1bb637540fe849d03864ada486c091126a24344b2cde10b7a376a49ace430b7a38aa486d5e101ae035404b8087012a024c3c885b90b7a38a47188e0d1bf238d415082d1093a070c331866b20191e4604a80931c76384c7178e0105ae07f415081c3022a0a143c8876f0315238e06a802f12fe098400d8091012a12844c583bb126a24344b283230d7a18f413d88e3042e0cfc3d487b506c216f471d8de10542390a4c5c97f01aa034c04a809307a24d64305c60b0d3649ec4f7497f8036594435380d701aa034c04a80930b1a262c4d0863d133e25fc1e893590d3652144d3c6151ea125fe1dd896f11c63f3c132897e93430354069809501264aec47586c926b1267e2c6965101ae0254049826704da16bca5486f1073e1a6cace9485077625ba4c5c01b0b1a035406983d307a21b242ec898b04ce266630d85ae9317006c06a80d307a60f442c686c90ba6191c31e86fd0942266430d898a92ff024404a897f133e376414f8dde933f0a841518e1e9333024404a8955125a280c48182f91c6e377c15190fc8c17035400d965101ae19a401782612cb216f4305498b8b1a1b0c2ec947325f9260e30d92fc9293032400f8948929f09b42ec494984e602144cf84590b6918f6048809524a1154679b85bd1ead006e06a802f0036154431e89dd129227bc13085df129e280c048801f012a00bc2508983048218641d282c89307128413c95e707ca0e8492188d6929f18f44ee894913de177c50180d5005e0984138830f04ea1284ae38f2f0b7a3c8a4a4c63d01aa034c0488095012625249ac88eb094209b413582670586240cae38f251e520a8474849498192035404a80931292253c13588eb07763f1418f494f9292280c4a788eb0776007c04a802f012612847e282412bcd253e048809504da099c161890309420eecae395f912dd252638586470bae09ac9cb49438de20e7a47bd533139123ae34d937a91bf208c3c5463d8192025c048801f0c7a4b8404284590915224614f8e6c90e7399c2d28e708c7b034c31e80d50126025434d93588c7b0354069863c900b1c44a2147178e2e47122a8c09701220ccc41f86f1091914be38494428037006c04a809309420ed4199883f1f8a1bac00d944324ae21ca00dc01b0a5e035406988eb0aa2182c2de89ef0c7b49ec1e8460b81aa035c0698095012618f4334860b0d3e4d6231ec0d5005e098404b8e31012a1d1c71a85b913ca1844303455181aa00bc1308097012a1bd42a888051c5238c43a38e35093a0ffc2dc82d90c79201637a80d3012e00b404a85bd13de2524384880509ca05a4448814d1bf6380c70482d7093a0ffc2f8863d8c7a43448eb48058b7a237a2a8c5510b7a27bc384880511bf268436e8982900b16f44a480d3012e00b404a84e502d222440a68dfb1c0612741ff90430865154606a802f04c2034c016855102c237e22a8c0d5005e098437a85510e0a38ca2a8c0931c1a070c04b8e3107fe1274277855111be2012475c0d5005e0984069802d11d61b0436589ef02d226ac2de85b91bf238d427786ff1c6523ae34d80d501a6025404993588c17035c06a8097012a182a3a3ce290be238d200dc0d501a60254049801b0e8e1a6c36893588e8f006c06a80d3012a024c4c589a70e8e174c34f88f68e8f006c4c589a7128623ac3a381470a5e035c06a80d3012e007c04a802f223a4b7c309894f0d420dbc28e89992a0d253e06a80d3012a253a4d3c0d701aa458a4c5c9430036035406980950126262c34f9359289627224c5c94311d61d1c0a3801b0a5e034c00f802f0bb2262c350836f0a3a541c924899989425384ae38241135613bc712498b812a176400d80d501a6253e04988f69287006c06a80d3012e025404985430d321a7435085d911ef09749ac47478036025c049874711d6150c34c869d0ba6495c93195d691d7006c06b80d30ade23ac47b852b131d23de231898e8e8f23dc069802d0e8e058404b836b1c9d1d1e29785b707fe12743a348f78b6e14bc04b8e071c06128c1ff874788d21d1c3f048eb81ae034c901856e91bf1f7c234487392de280c06a80c9003e00bc18f89030482571c17c8e1e8e8f4114219401b9116006c7e789fd012e025471c8e4f0e8e17c472b474780363f3c4a144a1812a024c1d18e98803714bc47583bb0e8e1a9444586c90dea16dc03580d30192024401680950126))))) (q (q (q (ReplayFast.packedGroup 6 0x7047308e6322d23992750c2eb1a5600cc0948ea10d464f8436782609d4300cc17585c71c4a098274ec7d11c4a3e2c7bd8e730b6e10d274dc49920c10b060ed87050c020b0274cce6f04ca399a749ce0d1ccd3a4600b801902a61d741254e858fd21f943ad8eda9d0316f48bb4e5f80da041407243e18176030c24b84950932126c7398e751cf639f404b95b32a760f847364e5da036093a72dc0bb018648440838497092a126424d8e6d1ce639d473d8e7d07c256ca72cc40723dd393e737836d1cc1392e0ec81629c9307e4169849701f612cc2568e7b1cea023c7248e65038216f495b4e49811e125c0358e490fb2411480c874f0492071c0e2835d1cc245a47314e4987fe39162de84329c87040c9088dd31c83010471d4e3f808245e271ec49b1cf92aa68908aa89c7703d403d4e299c5210ca71cc01b020601b471d83ff1cea38f471c84ad1c7e16f473482ed244538fe081806d092e10d427391211cf538ee71d8e3d9cfa02f471b4e3b8206125c71c8433086216f427284eb09ce39a47308e7b05da072c259928a9c7341143f484971c6638de7368e3584ea39ba719c0fb213138c62de824a9c5f0a7c17e4e2b86da39ba714c8a30bd1389e25584109c4b0da47374e23811a4c2a710c0192561387e29c8fc89c3b02dc7014e1b893639da70bc66f0b76384470ac08d0116384e735839b1cc53846169806910b21d4c80681f703fa202c14e8e6b0c720e441cd85ef072e51524bdc5bb0f7625ea706c2731cdd380e73b80bd1ce619bc2dd80c303760b4c7068e63038607147308e7b0a1e059c1ae824f1c061e2a706c5bb01860e6c7358781226e1e2a3ddc003002245321f0c5b7039e12bc03985cf1cd20b4c00d87bb01ca39dc0818dd31c1e39d41f08e0c9c1f023c24a874a87c3040c2b983e108c9383625781cf00e6006c3dd80e50206374c2e78e6905a634acafb8fb30a1e141c7309215223e1e249078e6e8f77173c73485b705d239ac3c0878b0fde3ed473b43e18b8a172c6958481039e0bbc38283e107a20ccc35185350f751f7622a8084817b16e424b87dd0866411405e47dd892e1f7405ec7e901791f7600c80090ce20b5407d8e0d05fa0a742dc84970e6e1e1403d824b1ba639a41338e67053e39ac17285ef22c21f743f280bc9c1b125c70187a69c0f39b416a80fb271a39a47038e0b84ca39ba703ce6d092e03ec733804100f61cf4701c7ef017937de24b8e769bcf06ec6f38e65215e048c0b38e63038a39ec1f2840f0aba2eaa6f3c1bd1d5a398a6f2c66d1ced378e848851c9bc34a8c83392049bbf0d4c7fb805d0279377630c830f2c9d140e28184f90d451436283850d2009376e0bc81731d4d376633082809baf3c6c70b81751dad37560ba817b02fa3a82642cc8505460a7c7424c859d020a847704b4782be1b4c28b4aa5941e04d45524a0d9e2a392a501c0f521c212e24f7c17102ad27961fd91d69373125c25d49ab8ac2452a4d0c4b1245d267e282816d1ab1262e07491f092ff12e42f887e70fbe11aa0a1c05f028525ee16d874a806300c4165496f838625963bc81e292ab41c403c4949929216ec2de8dc69293365c2dc8d8e9287415c25b4405880a10a249ac63f2b2924b681a92ff121b005c218490383a63f1247dca1b026a2b0247bd3d51591238e34f85ff26b1235e35b94bc9193017c85d48ad9e5607d23a3c25d04fd006e3a3801a914f025c04a91048e8f025c048848d0126025c2a186a1012a250a00dd25700361d1c4e185e312f64f944dc48718c36496a3c8c23729511d1e00d89c30bca26ca018c01f005e00c2305d40d1fd916c64248f8280630c3c120401b8036035c01885b124061124a4084508b63182c1da80d501a6025404985b1224e235a31ec61f1f25182e4e480d501a60254049924f2a661a849ac45b1a49e27222a8c03d211e3daa00dc4a100350f7e34d869f0ba503b688e86068037006c07683df11ad03b607683df805a0e9c64240ed87be034c06481f501d90f7e06a80d3012a024c1c1927b0d361b049ac40eda496007c016813b115a0f7c076944287bf21c4069802d02c222cc1ef832306821ea43da80970aa216c4078817106be3aac75482d7093a1c722d8c09701223adc73292471d71154635e836106c616f498943df812a3acc752817110e103b637583de803703b4402801a87bf0ccc41f401b803616c431e89030c1625bc3c883df13de006cb2889fd0b6203b406b809501260ccc1e39461073e2834378862f0e8e154417c8a028f23182c4b7801b0b6218f448183df13de59444fe80d701aa024404a87910cc6280c31182f91e9a3a6c72482a304ce3cb23c8c01b0b6259441ef80ed0c2a1d1e06b809501260ccc1e3946129ba0e7a305c3b501d916c607683b50c16006c07685b107be27bcb2889fd01ae025c04a826304e20f1ca308a0d1e8e18bc3a385bd1cb5182e00d80ed0b621e4430a860a8f2316c406a80c9063e1874119860b8b6a10844c745b181aa032404880952886512c37486eb168e0c7a1efc0ed22be006a076c01b01da0f7c2c695ef0b620354064831f2952098c4d045b18b1a594406b80d501a6025404983bb26b21a6c18c948487bf006c35380c901aa1e4407683df063e185479585b1005e098406983d10c1609bc4648091012a259447185bd1c76229c71048e3812a) (ReplayFast.packedGroup 6 0x39ac046829f2019228e97f843087d70fac205920887d712bc01d8e6528b61124272850f1cc20fac73485cf1cfa006c4518e7710b3126c42c48a380ee0b3c16a88a290b306fc03382d90cda3a1425d43eb87d639dc257803b1cca01dc00d8859059e0b4c451ce5f1cd92166a2d85b7095e1124272850f1cc206fc16c8e23246e384a1f5ce77095e1124283945b00da34ac24d84951cfa39d488f8097224201fc8fa40779cee01dc24c8f2880ef39dc16c83eb039a39944518dd303ae074c0ed8e6123ee39ec796807720b239e203bc8a31ba638d473984571cee0b641f58f1500ee39a40dd80e1019a19f40428e67004a01540fc84491ce2216416d8e7d1c923872796cf151cee0b6471a8e7300ee39a40dd80cd02e656e473c84570cfa09d473392f31cd93c6e012808492df05cc73c48a3839a399473b82d903ae074c78d8e611cc601f44b7873885b303d407c82d887d716dc71a8e7300ee39a41f58dd31146115473885bb1cfa3c5471a8e731cee01dc734806903763874ad98f9b1c9338d4739840b00ee39a416b8e6b03a6076c91a4e1d9cee01dc73480690376037c73a83fd096a1fa43f387e50f9e1f7c407935708d60b5c1698e670bde39ac7368205055e0a6a451ce351ce6038422589f324110fae2db8e351ce606ec07088a307d6112c4f984031cea39c40478e48914701dc73482471e363c9445143eb9e5a39e470e83ea9e5b38d473981bb08a639c40218f1520e9392602190749c6b392471a84ef1e53076c73d4e359cee073473280f9092e01dc73480690376074c731808b1e5238d43a79045086938d603b8e6905a639b473b81cd1cca125c07c916b1c693ca603b85bd1cd138d671a8dd29e4b407403e4f1b839a075c73281711cc10fae0ed8e7b00fa1ccc3ab81d703a6398473184e923ee0faa78ac08b03a6398a4bdc2db12f501de03b81cd1cc901de554807702e239260eb8e609c1703dc07982d99cca00ec6e940779cde09b472487571c1606ec0eb81d31e2a39848fb8e7305b2054c73e807724153c560dd81d703a6076c73091f71f3a39ea724c7331c922aa2439c2d510e5392641b8e3981e601f2705ce0b1cce20dc0268dd300820d7407980790e661d5c451c1cd03ae074c73288a31cc138be3b087db0869387673c921502fa072c7324e0d89de10d216cc1cd1cca0b646f2c171155301346e94837912239b216cc04d03b639ec25381d31cc6022c0dd80e11ba603c416c88369147404c731489184d239ba439c66f05fd20dea2988911ce50b6607080cd01be03646e980b905b20b547358e6d041649f40eb81d303b639947308e6323ee39ec0b882631cce010403c90290e661cec1ae87571042098441b932f0b6e13942748e731cf245f44398de50bd122460459237203e139427480431cf245f4738401180e6006c07291fb05d60b847358e691cda02340fe801101e6387495b41e789264e8473b4077841639ac1018e67005e00a403b85cf03ce2aa47394077841639ac1018e6709ca00dc01780290b9a39cc27784eb1cf639e4890807710a715cc08445cd896211422a7c10721410dbe24a83fd08d5083613580bd1cd900ee01d804d84da39ba01dc1031cd2153c0268e791f4e0834739845706de3efc33e8e6b004a00ec733887303fa214a106ce690b7a013473c8fa71ce20fec2b98e7b094610cc3ec90190f0239ac2a78e6f04e609d40e68e67041a39b2026ce770b9a153c00d810300da38e473984b106de39ac911854f1cd20b8c73680fb0ce638340fe82d71ce2399c439804d053e38bc984822290a74aac2db87810f061df4737822304ea22422a7c54f0b9b3e9c73c80550206021422a8e771c7239ca2a7ce691cfa1734706854e8b9b19bc71b454f9cce21ccad84503914617aa1bac3fd26ad0dbe258810300da49f2106c2e9012a040c0368e771c920392008c01b0b7a16ec73990d71cf9003e007801125a907ee33893ca83cf173c73980e701a2033406780c903ce374c72f8e771cda19cc168829f05fa1e9c3f789b883cf039c020807b0e661cec0f387a51cda0b4414f82fd0ce639da0f3ce7703ce125c24d8e730b9e39f20f3c1071cca39dc07380cd0eae1f4402085b7011a34ac0fd8e7306ce20cc71d84e5002e1ce43bc820d01820b6473e85c70b9a0dbc730817109de054473d835d219a0f4c0f3436f86e605a4107c12527d908360328853101e39840de8e6306e646d20fdce77008238ec2db87330e7a409c3f781fb1cd2173c73e866d274107ee0fd82d70495055e80d807a80ef04146e98041020e399473b80e7019e06fc0b88f151cd201dc24a84971e3639d473982612b660d742728079203a27ba03bc0e7020a374c73b81071cca3c547348171037e010406880cf1a5601dc739820d04c20d7403c87330eae055c1b7837509ca534203bc1071cca04146e98171037e02340328e7701ce45ac27780771cf61ccc39e880f0fde0b6473e91010cd612ea106c0e7020a374c73b81071cca3c54734820d041e00dc0b881bf01a234ac228850309ca143473c80771cf61ccc39c875710061de40ab854f260a0d7437a83d317553c6e6958495092e126473a8e731cf61434ad94f15811a05c416b914910a60d7424c849b1cde39ec73e8ee187c6433276dc1711d7305847304eb3893207042a74eab85a24832752c1c7038a)) (q (ReplayFast.packedGroup 6 0x3e8c736846d006a34ac22885b7223e093c73e878b0ce244da749c0b705d63a4a0acc2c11cc211b40858035004e00b40ac815109ca25bc2288dd30b6e48540b8917d1cca39bc7388e77245e010c16c83e11cda40143398e6920ea173c1b4922d129940163dd885492df00ec22b896f1cc93e8e17082c11cc211b40858027005a01dc0728e5f01ce041c6e98e6502e206fc0a890311e8f3ee4001957a9d2700b4013807701ca0b04730810b006a34ac0e381bf038639ec7328e63007614dc0948dd30eda114427284fd242a590403e4e21912239a2421c4951cfa39d42e78f931085380e0838e6502e21e2229ac26108a20d7427292a285830b0429a82ef1cf914d6160853505c239b229ac2c10a6a0bac73448e39c16170c9798e928a6b386c29a8e0b1c2d14d616080e3019e048c731846d004e00b405b80c3038a06f473d8e65224200ec1758e7d1ba639a429a938d1ce514d603b80108583009c01680770a6a39a471080e501ce0b0473e88e31cca153c7368e03005a009c03b8e2101ca238c7329211058239f42a78e6d0ce2126c07385351cd2048c731808b1e8e3842471c2c11cfa386c4714f47858239f429a85bb1cd1238e0918e63037a14d473480690246398c045846d005a009c03b8e2101ca039c2ffc0c70ede042c0c5430980764e346e942c180ee14d47348123024e04942368d2b200a406c2f782c10d4617fc4718fa31cd50b068028e212026199c33580770246049480d802d004e03940738e6308da042c1bb8f4707a20f4c1848e6d05fe1e843b5939b1cf6144416050139a5601dc0918125024e406c80e8e750b6e447c8098e72a03b17f43008f470d45406e802802d004e01dc71080e501ce14d47348127024a048c23680351a56518433285b7223e19ac73990131cea4cdc30b95531cee0d7424b84b721aa093a809c02d004e01dc71080e501ce14d473481231cc611b424e95af037a399401d871d1ba54016016802700ee388407280e70a6a39a403481231cc6022c093812508da042c01a8d2b0e021c143518e7b038a401473a849f018e1dbc9cd50058bfa4cda7a3c70106ee4d62710cf4d1c42379c7374e21892614d473480690246398c045846d018e1d4c3a7876f203241147a38e7d200a12a473985c31c42124c21950058246398c045846d092614d47348069018e1dbc7a38e7d0e9e41140858e75273639ec2578e730b860ffc2194fbf87fe11aa7a3c10b09663d1a7cecdf71ce538ae24c8e768a6b38ac29a4f57894a083471fcdd30b721c8a29ac127024a00cc69582610a6a39cc3b6c5c90ba21a8a29acd2b024e049401982611e5e39f40918e6308da10ac29a804d1ba63d343b681c51cf612ac73a8e771c7e381a7a6c2d91ced1db66958f2f009a374c73e84a50b6e022c39145359a56049c092803304c23cbc73e85351ba6083473b4535805a009c03b80e501ce34ac0938125006609847978e7d094a16dc0918e63011611b4391802d004e01dc07281c5037a39ec73292112432381a236c0331a560b3c2368f4d1cfa3e7413085351cc204940938f2e8a6b00b4167802700ee1db47a68e7d006611b47ce82610ca6039431f85b71eae39cc06280c1021614d46f28fbf1ba640140a68171086a39bc73287db04ca1cf47218e66a00b4cbc0a98e7b09d639e42b9889102113efe01d826d04d6020c7328e6d1cee56e43398a6e9bcb43dc0a881591cf613ac73c85731bca399229ac2cf00ee1db47a68e7d006611b47ce82610ca619442db8f571ce603143b087db0866383421a83ff1cf6139473a856f0a6a14e48dd4f9d9c4a11b271fce7304c2098c2db94591cce38fc6e94f578eda11b46958f571cea3e4c7a68e7c9f2700d4019920b0b9e17f419b8f929e9b3d342364f5788da38947ab4f93a7c217327abc4670eda11b4167803304c2482c7a7c61122d91db6236876d1cfa3d3616a88369e8f4e6c73d4f379e9a05623b6c46d059e042c019876d096212cc2568e731cf639d479b826106ba3d1c73084ef21ee3d367dd95809e8f00cc23682cf1e6e0dcc1304f378eda12c473984ad1cea0ffc2598e7b08da031408580350042009c0168d2b0b6e10cc3e9876b23ea4e6c797812b1cc5210e18d86628edb00b4167802708da00d401080331a5647d4421876d1e5f171ca804843806a11b4167810b006601dc09384d102561334730847f1cc639d43b685b70b9e39cc42190e51cf51db613083c70cd111b616780350042009c01680771cd20b4c16b8e6d1cd639dc3b68e5f1ba647d41cd839108da4d8c7338041018a4aba236ce6905ae39ac1cd8035005a009c01091f50eda0b6c73e803300ee34ac2ff846d1cf60b0426693d10a2204b2160c705058213442b7446d9cd20b5c73582db1cfa180473a85ef0736398c062810b27361dc43f1846c8edb39a416d8e7d095a39d42588e7307fe12cc73d82d71cd60314085839b1cc64e6c3b690451c89379e1b58de69e5b070474d41e78b760b6c125878b0fde079a794c5c308653c5616c8fb49d0b12c403b82e30036397a724c2d30076399407b84b1037e01a422b87870b6e112c4f9918b07f2100c73a8e7b1ce248cc3e593568f0f0b4c07b81bf03f2092c3c1878720321f344048e491cf61264950808f1cea3ecc272854c9c9312c427e9383089239c41fc93569c6b03c40be80789c3b) (q (ReplayFast.packedGroup 6 0x13f473895b3008639d44488e6d061319cc50142c1858239b473787330f1a033c1328e6706d209847bd81f71d5639aa160ce9900820946073807a82b3003c03b84e509d639841b9816882ab409c3e892b10032475a095c2d31c16003c03b87370f0a01f4802921506ba0582094c07700e2006c17580e481770704919400f801e39cc6fb8f4d017604ac734800f1ce60b04730846d025239940df83ea8253003c739812b1cd200b401381551cfa04a473d953b1cda00ec6e985bd20fd05560078e73025639a42e18f4d01760b04730846d04a206fc1848e6481773d340078e73058239842758e79025239ec0aa812b1cd2003c73985bd025639a405d8e6308da388c0ac412b85d604aa106c573242904ae0948e7b0176398c0958027005a01dc1068e7d096603943828ea10336167a106ce77041a374c0078e731122381a106c00f041a39ca0aac1bf02a904a621b8e690252382c41b41298176398c2ff835d006610dc73482eb04c234ac09581291e5e0e6c735808d1cfa0b0473081c7001e39cc2368f571ced17fe1608e61038e003c73984ef0176398c236810b1e9a41340468158886f3d341608e61038e003c73984ef08da0fae2de8251a30256b421b40bb801e39cc6fb80bb1cda382c1608e610386022c033846d0bfd02ee05d8e7d058239840e1808b001e39cc236810b004e00b403b82e31e9a09440728e5f020e374c7328e7702e2125c7379453206239ec1ae8ee084a302ec73e82c11cc2070c045800f1ce6019c2368493095a12cc3aa8e751cf61f6c1ff84ef086102ee7a6800f1ce6129405d8e690b860b0473081c30116019c23687530eaa40643ed825107d639b447192b11ba600640038437029a402a1f5c2c11cc202ec7348e6f001e39cc25281c308da022c03387532032170c13792b31ccd09460078e73094a0b0473081c308da022c05d8e690b86215205dcf4d04a20b0473081c30116003c739846d017639f4737826d1c7d02ee04582c11cc2070c2368067017609440638fb9001e39cc085803305da09841ae8de484a3003c7ce41558ae6399205dc00f1ce637dc7a685b7058239840e1808b001e39cc2368e6f04da1c8c6e9400f8582398403380bb1a5605540078e6904a2398c0e1846d01163d342ff4251825204ac3b6400f84a2374c0aa85b7001e0b0473083eb016e070c0a48e63073639ac3c090270e971ccc03e43eb88da05542db80bb04a2374c73b82d91c460fac73544118f761d2a1f5c39b1cc6022c3a54251809a055405d82c11cc200ec73281bf1cee0b642db8d2b1cde09d41398e6d1cce4bcc70b808b1cfa398c2e585c50ec902ee12880ba809b013473440bb8176374c2498027005a01dc1f580e505de10421f5c08307d639dc24c8e7a84a302ec6e9803b1cca05542db82c11cc225bc0b995b91cf209d413682731c3639b47348e671cee1e1c73e40bb892605541608e61006a0084013802d006601dc69580bb02e2386c7328e7d0b96171417780e527a2396a05dc251017601f2208ce1b1cf9094603a80c30926003c1ae82c11cc2042c01387330eae409c0a984e51cee125424d849907c239d473e8e7b082239a41288e6f1dc20422128c1550b6e009c03b878123f639aa0aac1551ced0046890801082ab00d40aa845105823984013802d04a239ec27e875f1ba6485442180c3037e39949178e3d1cd93a1616c84b69c7b374c16c807d10b319cc89c4843806a055422882511cf613f4160875f1ba6485416c84e51cc2042c3b0cf2502a51d7e01a815508a2112c27282c11cc211b4085803b12de39940df885902a639f43b08e850fde3c54736425185b200d40aa844b058239842a381c7093209446e9803b08ae15ea128c03502aa114427282c11cc211b4085825102a63d1c81a4251806a05542258451099a003c1608e6108da48540b884531cde3994738804320ea483c046812d02b30e6c7354155801e0d741608e6108da042c01a80210066038c0688493095e12a425882611cf639d473b8e7d1cd2071c04782d91cde055481a8159089a02142078dd302e239920acce6112de25ec6e941559cee0b641608e6100ce124c2578e7b038e11b42548e75011e203c399800f006a13940a684e9089a39e422984571ce255346e9400f801e12bc73d82c11cc2124c0e38e7705b211b42548e75011e019c3aa87ef096239f433684ba801f39dc01a8159089616dc22482c11cc211b416c800f1cf613f473c8e931ba638f40aa92151cda1d7c7dc884320321ce47348079000e0942749c03b07d605cc7324e3d806a0564224800f1cf613f416081551f72485439c8f92801f0b6401a8159089616dc22484cd09ca0b04730846d021634ac0e38499209a022c0078e631cd204a43b64159858205647dc87391c7a374c7498e69108639b47c9921508a645c47384f939c1601f2208c2c1006634ac24d84991cfa39ec9058f93066e387c208812c908700b403b8d2b1f460b7c8408e1b108639da749ce3d1ba605647dc87390ebe406423690051d2639b405d8fa29c7b05643b087ef1cee3c547368fa31d0a38f2749c46d1d2601ea802d16f1d27001c12441598582398401a80771a56056405b80c3038e06fc0e18e7b1cca398c01d81290256374c7498e6902aa1144802911f242200460088e7c82ab0b04730810b09ca13f490a8154a00b) (ReplayFast.packedGroup 6 0x126473d8df71ce6030c29a8e610022039c065803b1ba604241f0878909fa485200ace771bee39cc01d8dd30932126c73d8e7d0b9e0b02007c00f1cd214d4730801101ce00ec6e9806502aa05c47378e6506d209941f29211020e399c5d58e6d002a02f473d814b071e04a4a208e731c8613bc33987331d3a38720a5c32d2b3504a605e800f1cd2055400a80110a6a398401d8dd302e239940838e6d1cde0da41f28bab04ca399c90880e700ca0e3ca208f8b0ce6387205ec1550a6a398401d8dd302e2083473240158076374c29a8e611cde0da400881711cca0f9408392110386071c7318e7b0732433400a81291cf9005600892110a6a39840e38e7b0386398c01d8dd31a560b0429b876c801f00ec6e9800f1cce07e400880e7002a1ccc8138249017a1e340b48e6d1d5639ac12585351cc238541cd92e70386398a05ec00f1cce07e400a8733204e092400880e70076374c03282871c2a203a00ac00f1cce00ec6e980410179003e29a8e610022032c01d8dd3001e05540b88e652422094439984511ce200543c5878520321f6c0a5808d011e39ac9bb8e74829700ec6e980110a6a39840b88e6524221144738921501ce01943a792a1029639ec9c18e7321f638ea00ac0110a6a398401d8dd302aa05c4732921104a21ccc2288e7105121f940838e6d242a039c12582490b6e0a1c0a680151ce6385c33985ff08a64aac73e42898076374c0038e3a84a300ec6e985351cc2055400880e700ca409c70a880f050e070c8088e1282ab05a47368e1502aa094439e87ef002214d473081bf1cca48443398e8484a30044073803b00fa374a0aac155002105a670a85351cc200440838e65037e0556073803b1ba60194407874a825715cc73d40bd84a2004203bc7ef2131005600880e707d5004616c8e73002a004425781691cf5004616c8e730076374c00a80bd1cc210dc03b81c31cc6024c03981c7002239ea05ec0bd001e01dc0b140bd802a10dc16c8e7300e600ec6e98077017a39840e181c71cc639ec0498010817b39dc21b82d91ce602f473481551c1600ec6e9850502564d0a00ac43705b239cc0398155017a39a4169803b1ba6382c03b82891cd60054738804320ea023c73a84a923f500561448e6b012a10dc16c8e7300e6055405e8e6905a600ec6e98e0b00ca01dc20180150e9e023c73a84a901ca0ba473e85f10b6e1eea2f8c0bd1cd216ec1ec4015851239ac16c8e7300e601dc8fd871d0f0a39dc21b82d91ce6055405e8e691c1612c42548e7d1cea19c40478015089a16dc70840158076374c03281551c1610dc05e8e6905a60b6473984a91cea023c3a6876b095e39ec919879f1cee12c473e867105fe0f4c07182891cd601dc2f886f507a20d741cd82491cc600540c545f189ca055405e8e6905a6382c01d8dd300ca10dc16c8e73095239d40478755101a39dc257939f1cf50a2673b843705b239cc0aa80bd1cd20b4c01d8dd31c16019404681fd1c4648e43a785b70f261cdc2288e7108061c744f992ab1cea39f42f882888e3b00ec6e98155017a39a473b873708a239c416c8e7308a604aa228c0431c7510de73b8e2b1cf60b6473980730936125473e8e75012e4482143c35d001e01dc0a48eb88297003c03b84e502960a1a16cc2d91ced0c2697d932085b3055405e8e6905a600ec6e98e0b092e570a143c1631cc104a67038e72817b02f40718128817b02f473b41698e3a39ba05ec07102aa0bc401d8dd300ee006c0728169050e39cc05e8e7d08a212cc25682611cf639d41ae84371c9e13bc79b9581000a1f6c39e8e3a82d300ec6e98155001e01dc3918e730b9e12bc25484471cfa39ec73a825d02d20b6418447238b6e124c01d8dd302aa02f473e84ad1cea41f482287e91c651c766f382d9838e39820aace6d1c42055400d80770b7616f473e8e7303cf0b8c3c741558076374c0f3806f00e201cc7308f4d1cd239cc16c8e6f04de399c0fc804100f61ccc3e8902702aa092c73e80c51dc2383473d42d983ce00ec6e980711cd23d341ae82d91cce09bc73742d9ac66055e020815683cf388416c8e7d003601dc0f382e101c9079e16d803b1ba6124c7a6871d1ce612bc2548e771cf639d43368e0f03ce07140fe8e1285b3006c01d8dd300ee0b8c73b80e505b2124c25884ad1ce639d483e87d90fb6406439e91790082399c1318e690f021c8c735865707220e6c1cb93628e4700ec6e9800f00ee3a0403e835d1db60f441f38e648bff102c25c8e74809b0b543a7403b9c6e39dc026803b1cc214d600790511cdd143616984970b7a38cc3f490450f0a443201dc2d31c1600ec73281bf0a1a39cc24b95c88a1b00ec73281bf1c16143473c84570a6a39bc70b82731cfa39247334535892a126473a95f71cf5143670a803b1cca06fc16980690ce6382c00d806d1d3639ec74980830a1a126c8908e7c8a1b0b4c034934888db125c86d44519cfa12cc73d81f700d60b6424982030416399c735829f266610dc75242879cda19cc70584b1095239f473a84510406082c73382871cd511462548e75095e39ec2588e7d04c210dc1848aa8886f071c727430980ca023c16a849303f50b064488437095e01c403b8d2b1cda0c24228850f0a1a398490a8f930e661d5c17585351cc6024c16080e48613100c738804308160c2473a4437a706)))) (q (q (ReplayFast.packedGroup 6 0x12cc332428b976a1c043888be503460a2c561834317a64f9438e43438b420d0a145cba90e021ba449089250846106c5618bc923a641e42388039298a27a48ca828b060210925d4d2f515852cf621093aa8e03068c5f187011ce5223ea7282cc8e031c0428f86a515864a94a34861f031e2f4a380c701175258c4561470194821c045f381a317c6223c59e8be51fc61b1c3618b9b17b6189c7bb4b3d97c61ab438e85e517a6092459e82f90a4e4172739cbe51ce32ed438e85e527ca2f4a734c6a725d11c062bc870117ca14c45da47018af21c045cd83c1175239a45df8a411f06213c3e38e6da1f20f5a380c5790e022efc734c52b17691c062bc851f14823dfc42287f7029a4dbc2bc8e69148205340d18be30a3e3dfc42287b508561c042f2871d06be2f4c12192ba9cd34a0c0d1871c8fff13cc0c187670ffd068e30b8e690e2a248449290b10cee417c7368bc90afe041c07284ad0a8214f434983f503461bca737c2ed04fd39b67348ac303d24f22734c7150c2e19dc7368be50a8e1884734851f1cde155c5e44e6f8e622f9a734c6170e2a24844928e689cdb1c5435294f3158539ae0808b8e9cd3396c2c04e678c3a0eac185940a9ccb399467e862f1a053996312862719f5398e6808d090c46341a2b4cf1f1dfa05c472b41918ad20642304c6090c060ba43334e618e324712532c5270a42299272dd6050cfd34ae02f8428990b34ac6428e829ca70df409f4e4f8a32046c8034e49848657d2721c14d06c938fe1218fcc9c7b0a6410a4e37874e065ca2a4e2b8d8e596a712cf0d1dca05c47164e2385d60982710c1d307a138761d4838906a61a6ca714e1b9fd60d82705c61125491a062c1868124ba1812703c2870d3a46ea392c06b0e49374e85b910486131404a5f425f9c361bb41848e070e0a382c12f83ad0372387435386e70dda1aa48738dd309213876993859e9c370c24703825f23c22aa270bc5e51951385618b83f68613382c12f83ad03721c140ed84b30612480c70b4309875a4c0c708870503b60bbc25985470612385470bc1970add385603980710d9e53d4883430980e601bc4c6899110fe215c28f8525061225d212fc1db0e0a382c25990cd074e065c0c981b90ade097c00e95650281384638284b322022244a30425f8e0a382c25983a70372064c12f910128c21c548ed860d0d52383ea62849084bf381c8f081db0e0a382c0cb90cd096615bc1d381b90736064c1998e0f0b2a18fc304849100be381412f821520763842709c1bf03c5384636983330e0a0bbc2599361220d383e3828e0b074e381c25981b903264b7c8e486a92b6a0c6c0844e0b874e06d2703c70503b60bbc259912123f6024c83691269c0705dcac24df78a0256ea6f3c70f27a502fe08380be9bcb1b242b0865b8cb61c1a6ebc4212ba5374e02f93fd085134ae04c8c851dbe0a947754cdb881a1122666c023006604f2659c0cf28ad326e0198037235a10a2639c139026e4d7a602d5dd09212aa638c928694071894a6c49cd9c76125c97549cb836a015c0d9405980ba01640db49afa2ea56024b7c12127e9067608e819c91c7103422648918e2a476a42ac60909060b2a421c60d0c260c7a41bc5590321203630892f68b3b1674143472593ca129439247e38c260a4c1d282ca8f77185c8e445ad99a64fec666423b827208ea20ec5ad28923a3c20e94a28f3f50cc7f493f08f2718fcabb46458c8a445a3b8c3af253a0d62327c7710c9e41cc35886b3078e30123c7c3b303651e36221878b84ba175a3c4c597088a174a327c64f0ee31ab44e686af19b61acc60d86b11966272c355825d247e322c221852b29621764a08953100711dbe1d282c48a6f187c29b4765875e08bcae7423b8476052a327c6b10d5e1acc00d876f252e191c327870b0c9a304c4da8cad0aba0f3c3b280e48edf1ac4357876f0d5617943b892bd135d1dc632d865d0bca006c35887050ee11e1e295960c8ee31c348ce877119564f9463947718e1a4884577476f995a4f6464147658afe07bc585475f826a2b123a9c09700e20bb49e1474d812e12ac8f4474b9ca61d2c753817b1bfd1d2e0ba816f1bdd1c8e2cd936c8e3b2f6c2f18be28bff0b5c71145f19df2375a153c2a721660cfa29bc6a92a8514d607b900c88d30d8c2748fec886f07840ef84a729d50fae7f8884f172a1f1c310943b07a90f8623a843d08290b662c3918485830c8cad088471f050a2630982930c110a1e23c913084a31ba4244424b8c3e474a124c61d04664bf2106c2ef244505a608e9588809b03dc026415980a2450a0aac61b123d04ae24c80ef03161dc43b787e30e8a11a4004809c825303e489f40bd8752563201dd2292456326c65240158cbe199c2568608802311cc7a7400f801e39a4448803b002204a2007ce6f001e39dc01d8dd3018a0054aae8e66802b003c169826f1cd900460078011020e39b41688e6b05aa39f41698e69018a14d473080151ce602f43998e9d02b213bc0958e78817b00440838e6d001e0b4c7348e431d31005600782d11cd60b5473e82d31cd238947c5400f8022003c00a80bd2422126424d8e7b1cfa58e473740bd807602f4094c109002102f600a800f1c3639dc73e84991cf63b847374015801e030c29a8e610022039c01d8dd306ba00547348e03001e0d7400a8e691cee) (q (ReplayFast.packedGroup 6 0x256c2f1896110f619ac37a80dd01b601cc03895552ae2441a4accf7109de3c0a37bd3dd12b21bda792c66b0dea255c06e80db00e601c4a40853112c2199c3138f710b7a3d2a4acc6212aaa2582484c51f20391b7638886dc90f7259c45a901f12d61ab479289591212149443d49099e4a256480f896b0db6211c3f9895700e601b443d84c116ce242409a903188be40a620b84e29e4b255c036852b1e49407e4ab806d0a623c9280ec06d1e49406e3508ddb20330a641cf50118c2646dc34a869f0666076c37986fd231d0e761ce86a29f7f1ac4359893a81e7078482e80f303093cbe7d991b29e5310848fe4f05842e375a769c6210f3d3b360a6903c9d931a9ca3a93d09d8b00d401389ed21de573a75ec6ed0dce19da75ac093275d3a363738578925b1b9c37783f6914701241fd846d2c4e1062009c92d0026228a717c089011e3a32252ce2f02a510d62528434981f1ac46074eaf892a12d482b809a9c8f18648584e45a6da54a2718c6a31bb7134426780389753187c24849a18b02073c2bc497b9e5e18220a1d371028616ca3ecc289095a463a3b0c66d0cde391a3adc75b037a070c76a475b9e0a3b4a29dc1750ec10fa67bd860485770e9414990c4855f066c268812c817702549c240b981763b3c76580b9055e0aec07d8ec300361154762807500e64d2c2d2875b0cda56c215dc2af093212d43f487cf0f0a1f9422a8ec500d20fa476182d30ce6561c14e854f1d5e14ec04482bb001d14ee03484990a9e3abc29d839b1d81153e04590a287d3006c039849900d20fa42a78eaf038a203c16d875b93423b422a7c3e9020601cc24c81c90a763b0413890871d7a12a41ba8ec88a7701a416b9011101e0d740e391691d4d0fa6046808901163b040078eaf05620aee027929e855f0abc76181071bde03d424c80691a8612d4aae87e90fca3af439b853b255e114475080031d8a003c40784870576434c82382db26523b441f491328a7706ec0e381c51d4e3abc17080930246153c21f8162855f37bc07a849900d20b4c15787e90fca1cdc3c2916f00fa114480280031d8a0d744078453038a3abc756874a855f126484c40b99d96126476380b91bde03d41578ec305a6570a157c0f5093212d403487e90fce1f9482287df219613942778ea7272600b40918eaf0116071440782cf05b6153c76884ad2a563b2205ccec71d96126415787d9208a40643f484b5017203ec7618ec704e23af40fc8e30855f12644bd40bb9d9e3b2c24c8eb501f212d43f487e7208a1cdc3ad87df0e8202ec16782d705a60b6c7608ec31da214ec76382af1d7a55746f7897b92f63b142de846c92f7116476684e721950abe10282af05362e6c2f78fbf1d9114ee16d8ed105a63b0c16b8ec1059e3ad4258853b1bde0b5c760809505a63b0c167897b2276040489e800e92f737bc96b807c8a7701cc04a8457020a3b345d4913b1d5e3a9c6ed84e9177d02ee7658ecf09323ad407c84b50fca200c3f49045038201a405d880f1d920234044808b00263b040078eaf0a763b447948ec700e612a44bd8def01fa2ea229dc08b1d5e023476080131d9e3ad40e08ecb0932350c29d8e451d8d14ee3008fc90a76153427295b3073a447a05dc49501f202ec8414f879efe3e1c9f84c0d8992145a23dc47b1fd11d7e3af8a1e9497303452a85211495303629185271819404e268813c83f7126c0fd500b9a0234242ef8cf89fdf47d447c4feb97022e2c2ef8b7a9fd315542a04fa3883651327cec03f01e205dc03c4f93811a0b443a74e639cca398a7c5c7150cfe12340808f569eeb0a4cabf49ed86fa27b27b5d40d26293d6634d869f0ba93d5e24693470911386e70d83d68d0b1a149634f478af216042a38f469e9b0c3c4db4f4783ba182a5a3c55f168d37a60b98de89e6f1bacad44f2f8caa45b2792c07308c6255a118c227046200e2790c1dd29e13a2e1eb87c10f861eac4248e8a9e27500c5dc4f119e263c443378f209e2719cc3368f129e3f188417886789e2b04940b24ef98ca247e2607c6b30d5a303a701c1bd1c0538362518e0c93df06fc4f74eeb81f226e2770c61524bd3b7e30d91a6831f16840c74edb893a4bba471c69111c52cf630f8b3c9d73125c88c47898d9e1e22382c7052bad3aae30b84889d4b03a4adf4ea1807a3daa74ec6cf247d3a6e25693a29d3305bcac14e938c1a4b1262cc6f518b1376636b8dd89bcb1c346f24e898c1e44b2742c60d2b993a0e0448e889d031b4c9a84e7d80da552a73dc3b1274d39e619c94949cef0cdca0d47c5865a1f1273ad4a12a2539ce01090c89ce31aa49404dd98d5a3d62670c6d31ee929965328ce097cf1c2ca5a4be58c2a50c25f1c71925252f6e98e8e1897a7376413f44f9895227cc7d984f90eda524a5e4c05d1fdd2efe0e195c4976b127c9ad94c310a11c8e0378095040a046c02e803905ce075c8c6839720421c8c0b14ba983a647ea5cdc2e90c024632561c69926e9238e34b869f11c5290630d8421091124960d3848c92430eb418b81ed07ed1fee35392608e3b1194875846289eb04bc8ea428b8d120d820d1cbb50516068c60a8be48517068c5f2828b0a8e290438e86ab0d8e1b0436286c317362f9c5df8bdb1fda053442e8fdf0f721fec345835f0b7a13d238ec28b0ae6068c8f38be48347068c7388be28e03) (ReplayFast.packedGroup 6 0x1b2495e88cf12fa14ac4ca48e980e201cc2eb862101ba036c88386d10d9e24ec7c389ac919f147c46785e50a562692467c96112ea2644990855d262d21962b3851f119e25844c892c10d92261c95e8864919f159c47492c10bba1b2495e83c70a3e1bdc987884f0f8e01c40368f1d00561b5c1c786f7045e233c4ea947b11e5233e01586d7071e08bc0c785e5119d23a603880730bae18842b3851f261e211c3f980db01b22e541e888a100e6147c015806d06fa24bc09a88db88be1304814456791b601cc036856712ae1b2495e88e908c621944c3495b8bca221a474c56711b6255c97088e892af01cc036895712b6118c4c6495b8056255c06d807300e2175c06e91070da20e3c367866512b6281444c89a50a4a25824adc6cf12b625ae29085271105256e4b085e513be252e11b93788acf159c4a548db8ace01cc03688db2582118c4c048db8ace256c46d856725ca263443f89810a4e258603880730bae25763108b9492b7430c4a5d2e51301236e97289908acf236c2b383850055159e46d92e10acd236e46d88e9a5ca2632472c06f00da37546fa816f1bd5236e2f088db0bc623a246dd2e50d5e236c42386db0a4e21fa46dc5e10f56236c472887f12fa18542da8f99042e243c09a834491b7236c972887e91b71abc37b85270db61c54972930112f24fcc2c085470aae077446d899091d301cc036898713aa108423048e580e601b423048db908a213c7c287c707ba0bc4a1e48b587660b12442c715136d21962f2897c8f8b178c4e745c38bbe27aa214c69d0d3201cc03885d887b70ecc05882778c3e0b3205cc3b30c3a247a015c0b912b6227405c802b0dee09dc45a88830a424c3c42787c7108a3e143e2886500e201bc031888507b622848008b950852152c2a4955b20460b6c2e148858a8e215c4508557110922d629592130aba151c45088b510ad09de05c802b0dee01cc03681dd0f8a09dc44147c58a42466a381c2b1063d170eab18ee4885301cc037806d1bfe13bc72641ab80e601bc97d833d00e601c4013801d02823b1c75f93210b7a223205cc02b12b61bdc039806f00da009c00e81ab02821d2c96b85730a5602e449489a9026a0ade7538ec709de3b3a05cc06f00da007401381410e9614ac96b857300e20adc09a80b91d7d0ade036806f003a009c0a092d703ba244c82a8f828357170c0d5806d00de10a472a82b70be200ac3818f190a56147c7df85570db6264c422893d0c5b13040a6926c8b8706ac036806f0852395415b92db25b217c428f8f1700e2389435480db01b2215c1e8955713e2170c7088568885306ac2a393c90afe4c342148547004e00740d592db027a3c5c037807100da389406e8ac32aae43cc8d085690b8626d2214c1ab0a8e0f6e386857e856f06ac96d8fb70696256c4358027003a04f496c806f00da17c4354802b01b6036429589a9138a1eec728953913fe282415b8e550ae21bcc31e861108dd0ade78b849700de01c40368e2500c613bc2a58dff1dae03c425a87e70fca1f7c4078edb0c5a0b5c77a85691d363bb20d5c95b01b2032c0fa8ebb033e06ac15b89a925ba271215bc95b0356036406581f51d7606a41d881dd0d521bdc15b814d12a23c64aab86cd13d628247b587bb13fd0ade039806f00da3bcc6ff8e87007a556477b41ab81b2032c0fa8ebb033e04bc1d881dd0d521bdc06d81ab0d6610a43e290c10a4e1b6c426884f065a3edc1cf872d0f8e0adc8c6817f07b618340a688e88f8b06ac1ae856781b2036c1e84429805601cc03682778a56118a0d5c0d9019607d41d886a9005606ac29592130aea1bcc31e86110f8906ae06c80cb03ea3aec0d4812f07620774354895b0dee06ac78c86ab0a4e46620d5cfbf1276292c36d84c1108e213c3f987c709c6105c5d487bb11b64cb44a5402b92b600ac4b3806f00da009c00e887f027a17c4299821112f100ae015895b131a1bdc06c80cb10fe07d40ee8527035624dc7bf8961109e243c3e386a9076209dc472932d0f76261a13bc41725e906aeab0807300e20f5c3e1884929de1b6c3578980805706ac4ad82770ace01bc0388ac3131a01cc015801d10fe10a4293895d1eb906ae4ad82770ace21fc0378071158601cc03681ab0e9625762b992a683570364065895b04ee159c0fa8027003a06ac0a082372289159e4b3956100de01c4561806d004e21fc2f88567298a39c4299456780de01b4506427780de01b44ae897d0ace09dc2f8887e84ef256c4c689370dee0774037806d10fe1d2c3598027003a0504293905d00e201b4178823704ed159e2b3895b01b2032c0fa85730a66487c4bc456792ce04bc4ad898d126e1acc28f86db108e1fcc06d80d909c625e426089750ace0f424b3c06f00da4b5c43f49618d661b6c42387ab00e201b4191833f171241724aec5a101b60364015801d08520f440378ef100e63d6c4bc856712ea155c2778f5e92b74b4c06d80d91f9e0f424abc0dd01b601cc03886c322c52426038806d04f922d6039806d15e91bde4ab86f712e222d44b392c112c224244ad85e112b9256e9da8956916b1bdc4b88957116a2426a90896a8bbb01cc03885950ca2177245ac5e312c21bdc4b886c900e601c42f292bb12b921ee406869d23611bde484887b1e4a25ac35686db108a3e1437b890910f63c944b588b50a8e))) (q (ReplayFast.packedGroup 6 0x27a21c8c02b00e201b41c3827e83f355840fc4365931a0d941bdc02b07020e1c43f8937121e0b044ba8979042222ea1b2c02b11760ca638c83ad0fa90ade44e88990bc622320ffc07300de4c420fcc02b00e201bc1bd8ac31ce1060e30b871682ff05c40b58d0c8267052477d81c102fd0366015806f00da009c00e81331d9e036472a4133894604ca06ec14d0646518a06cc1f10279032e4ba807300de01b4013801d0282243c4b3874b026a15cc15b40639baa37a4472402b8056159c28f80dd06ca018c36b80cb111a1abc36d88451f0a03641c783c711421784443949d2462224a06dc21726f1036606d812f01b1036e06580db1106018c2b3851f01ba223435786db108e1fcc1b2807300da236a06dc8cf06c903660ff83a701ba032c4468063065a17741ac40cb83fe0d942b3802b01b60364065852b03f207740b58171263e060c4c9832907620df40cb83d1036a155c86084850a810ca6013801d02824b220c1c0630982159c28f80dd06ca14ac0c188470fe6032c0fc816b085d091e039806d08bd07e637b85670a3e018c06e83650a5641540c141dfa04e1ccc8b741838db64c3c357899c8303125c21841338a9a201c82291190862130c2714131807a4aba065c07300e201bc0658ee70262125c774413180e201bc03680cb1bf200ac37b813303c2009c0bb8ea320763b74020807b0e7a1fbc03181311dd2178c25d413380c6159c28f81310d5e1b6c426872d00e201bc03680cb1bf201cc0c08ee6826301c4037806d019637e40398ee70ace147c0988133109a1cb40c0cee902fe125c01f92ae82630374038806f00da032c6fc806306ca159c28f802b004e00740bb8ea30a5605044ce837d261e251442287b506bd032e031836501ba159c28f8131019614ac4ce930f0d62130442287f726de128c278413381ba018c1b285670a3e04ca065c1310196060406e86f700c60d942b3851f0a56267498786b1108a1fdc9b7907f20b9060637b806306ca03742b3851f03c2077c208852b05a62674395930e819704c4031836501ba159c28f807300de01b470081830a56267498786b10982213c42287670fee0604278812f0946032a0c1c06306ca03742b3851f03061d9c42781338a564c3c4ce40cb80de01b468780731c0204c40ff86f701b6032c0ee81e103be56bc2ff82d305b637ec6fe8e09072219d438181b8826301cc037806d026216f470041318dee04c40f0802b00e601bc0138177026601042de8ea920763b8a099c07b0e6a1df4031802b00e601bc013801d0bc216f47548141067a40ec77181f9044904c603185670a3e1abc36d884d0e5a01cc037817f030600fc2de88651db1018e2b38365005603743c887f1113a10a40998131026a24a41be89510d7a21ac039807100de01b4031852b135213040a682471dce37e42168ee901ea47cc2c583292ad9091e015856701ba0d943c887f1113a10a409a892906fa254429589a9029a130437b81330262091c35e851f00e601bc3fc8ed90ffe21962b98eff2c4a3c023fcc56701ba0d942de8790848f21ac039807100de01b4031817702d607840ef8e011bf20914123852b2ad626a23f8c3650a62159a3c8c53113d510a61b285670a6210a41b28567005601cc038806d004e007444e852b13521e440b8814d12a20df40a08df11bd91e461b28567085214ac4d484c10d76077428f87910fe23e143fb84f10a8e4f242bf89ff0e1a4c54504479186ca159c29589a909821e42214c3650ace147c039806d0a5614c444e89a9098210a44a8814d02fe1d8c3f990308853159c2148573005615dc1b2853103fe009c00e837d028227141d38197284255cc9c5442986ca159c298852b13522274015807300e2009c00e842912a20df40a08eb10b7a3ada214c07300e201bc21441ff86ca159c29583650ace07fc29888d283ff21b445e80dd118a036406581f5005601cc038806f1f0621143fc928d03fe0df44578429829a10a23fcc8bd10da3e0c42387f30ace13041b287918a3e10be039806d206107fe43686f703be078426086bb10ce00ac039807100de01b4031813302624a340bb816b06fa38046fc88af085e10b40ff82472049177611b85e1110d10a676a85bd1db10d9645d83650d520ec43dd802b01ba26041b2838b131a178c4c3436581ba00ac4c0856706ca0e3c03785330da625e42a9927e86cb243c43f8027003a4bb449b81410646539c09a87a90f6a0d940a6920312e90d9635e807300de4b0c1b240dd805601cc03888650bae188406e898d25da1b0c1c585d9121e1a7449b86f710fe10a44c888bb2a4a25e2214c3230d724fc442d885d1eee1eac3dc905306c50376038807310ca159c06d80d901ba14c44fc85dd0b2a53bc1e840dd8ace14c4432802b0ff217bc03880730bae23ac06e80db13b210a495d91e30d920e3c3c886648ff323a446788650ace147c29889a90852234c3e085a10ff21bdc038806d004e0074014814107ae0f540ee82f113d255f23fcc4c1113a1fe4ab389510d7e0534278854723422712474c8cf00e201cc43288eb0ace147c03688130fe614c444e89a90982117c20b921d09c6085c0978135125255a446948cf8a56159a432c8650ace147c03980710bae188446792c111d24c8498b85470e6214ac4c848e980e201cc2eb8621172a26b2467c51f11d2) (q (ReplayFast.packedGroup 6 0x2ea4b8c01d1d6925be00e8e3092d700746ed4967803a39124b0c01d1d91256e00e8bc8846300741184957803a3fba4a8c01d1cb5251600e9092927b00746e94771803a1dc23a6c01d0e9924ee00e8c9a926f00744b7492f803a4672494c01d26bd244e00e951c921f00746394645803a1912484c01d1cb1083600e820c920f0074b2a48f3803a5862475c01d287d23a600e8e8e91cb0074b0b48db803a4f42469c01d2c39233e00e9094918b0074ac748bd803a472a45dc01d2c2922be00e953a883b007420e48a9803a39ea450c01d1c09227600e8a588c5700743154899803a4a72449c01d1f11223600e950e910f00748fa4883803a46b243fc01d24f921e600e921890eb00748fd486d803a486a435c01d245d0c0e00e830290cf00748bf4807803a46523fcc01d21dd1b9600e91208c6300747d740e5803a039201cc01d00710d96403886706ca18c437287f915761a943858aed0982185ca9e94fd15562bcc2c290dd078e2b32433c3650c621b9457847f98d8214b47f946e58d821a943fc86e50a3e3fca372c3a7260e22440c7463186ca18c43858aef01b3155c2bc9285078e0362318c3650c62201c1d38839003a219c1d387bb0dca1a3c348834307960f244d58e9301ca0e6c7ed4867803a155caba919e900f0d943c8c3a30d521eea318caf106ca18c4640436586ca30e43c8880715b9219630f90c0900f1c243ffc6a50f890d963ff8af70ffe1e4438486a5100e54f45558abb06ca0be41e390fd1599201ea6987908fff1e4435287090f8a1fe21bdc55706f51fe638486a51902155ca9295eb079654f4aa487f18d4211ba3c8c7f115ba1e442ae87f115f21c341e387ff0bca1fe45ff47ff8e1a2fec3fcd227278a15fa3f8c7912942320464385e519111e463c893a90f221c341d387c50d2a20fc1e485330fab00745b747c5aa7a382c1a1479195e21c341d38c810aae0f2caba81972a4a57ac9c387070d423e54174846e8efb512c5fb46318aae18c43a5c53327e518c600e924f0aae18c2346c4c10d7e1a32395c36b2b451c5e310964a8e071edc7f246f7816600947d846e58c2e1c2c058824b061e505c91e904a8ceb187c9ff45ff86160f6a2fec5e5190d0b2e30f80b1059517ee5ff85e51801177630c8de68b87151c80b458b874a40422b3c01d2376066c8d884790c1a0e6c6e986072242028e051848c8987300c8468b62885f1a84682442da9aa040418f4287850e0e6c8dd42878c2211e414386070b2a4402214d1b10d3a0fd623c8287073615021f9cfb327c50fb600e8ddb2b2200e21c8c5570d3a1a5c29e85fd03fd0dee9c594210bf64e221b2cabb043a2bc215bc01d216d091e2ab9226847713bc408420f8ca255da0ffc55723d507e611d8072835700745a84145803a08a4a87859b1c6104ce05282ba81b314cc36581451d5a49fa065c651250501ce00e938923420a446ed40718392067c0fa406f835204fa036c01d02724e02031c7150ced00ae08d81628053083c0b1401d805600a41c68063003a00a4920897480c700a42988062804f14c44e8401d804e0072031c02913a200aa013c0290a62018a00ec02b0052009c00e806d10fe01bc96d813d24e226048d49147130e177c4be406f805607c445d406d89ca032c43f40638dca00a600e806d06ca00a4031955500de009c039814080c700740158027005205040318365063210a4382901680df00740158027005205041c38908805301bc014813301b200ac03183ad06ca06e424383ec80df00a4015836506324b6c44e889912b601b606c842100dd00a6015836507e23aec06c806f084200ac1b283f1061601c4036801d005210b2099c01d0d520d94015830b00521a9c120807100da0f8c13e40d9848e01ba039c3910acd01be43f8063131a0dec01581f100de01b4013801d25b617c409781410a3e14cc0fc84e51e2e24dc7bf8847109a25e43f9872d0aa604cc06c40638056009c00e807300c60e1c0ff81ab113907fe015806303fe0d9418c8899056e08dc4ad42b78056018c1c383a9004e007409e835a83ff01cc013801d00c600ac1c381ab827a00ac037806d23861d2c96d857303fd018e031887f06ca00ac43a8073251a0adc0d583f307e2439a031c36500560074013813b00e601bc036928d056e1d2c21783f100c50ade29588ba80e7162c038801d004e130c09d807300da0fd413e40738b16234c26185c32ac200ac0388365063201cca7782b68b87220c35885c28b17234c261802b07023efc2c585c390f225ac43a8323251a3ffa2c5c8d300560e0426188af117a0b0445443f586ca00ac185801d005209bc12092cb25b61a9c1fa44c380560e1c261832d2385159e1b2802b063227fc2e189d88987009c00e813c885f00ac037806d0e960fc46f9442d848209f211ec23d0c3a4efa1c8c23700560c6421683910f8a10b62f085e513cd0e460158319046e27521b2c39106c910a601584118c2239821b2c41106ca00ac21694970702241c3598429108a1fdc972887500561c64359851f0a56244c260814d11524df4278442d885a00aca4b8381004e00740a0802b115e24f40f892c8885b0d94208807100da4b9428f8ffc885301cc0368af50db51046214841113b110a69da836488230d941c8802b00e601c40368027003a00a42d0845f04f6567c0a088d303e2) (ReplayFast.packedGroup 6 0x1cc42a386d70e950efe0798715077e192497843bf81e60cd405f84130c42006c325880701e61c5436b8533077e53c4398441384ba1b447ac85d50bae1a4466d43bf803629cc6e9832718fd02fe5c480bf077e14842938a38877f02fc07983350c8e2e2412e83bf159203cc368893503461c547f88847157e209c30b8716877f03cc368825d126a0cd45c48647017e27b40c78bd8817f03cc19286d7017e104c05f80f3064a0efc5718adf064e284a1dfc0bf01e60cd419289ed14c631341df8c62817f02fc07983350c8e09741b995270da224d400d89f907d614924fcc715125e151c42b818f1ba5191e1878e46817f03cc12e83730036549c28f8647117a1c5430b9397238e268405f4717a5e21c5c7c549ed84ba0dcca938715003624bc2a38731138b18843fcc61700c5191e40391c68a4b2c1c3588b1d27aa118228ac945272d0dce32484410bad0c9612e86d100360e0418c93b31e921d1c0298373064a59245bb824086e7014c1c0825d0da2543405e832504810cd612e801b0c8e4a141e783cd0bae12bca7b80e4864b00cc19a8c7306f106263d182fc81e71b5c0798325031200ec2f085e5164214ac2f285e10036455454a8cff0a4e1ab43c58e9f2c7e0cac1be83b113da453c76287f91d02442466b41898dae0c9407985e50312271453786ad0dae149c3c58f13190e4ea2192c0f30bc217941b98b2106e603cc28a8e9f06fa0cac2f285e1197a2a547c188470fe6149400d83b113da453c76281ab025e04e411484c119ae138c4b583248a2b03cc2f283730bc232f41df8a9486e70ed407985e506e62c0c53c85270a2920760ee940d0df114562f28a79190e2f0428a878b826a118228ad2971ff5118636d83c18bb63ffc42385a50d164c6a1b9c0f30bca0dcc1e08b8915890f062f28a1f077f1494193437384ba03cc2f28c8706e6290c7c188451f0a290c29286b10da20f1c5f586f910ae2f2c31085470baa1a748d0437381e614842f2837314be0c9e26081350d624c3c42387f3064d0ef683c94cc86e74c3c42787c7108e1fcc35885e509820c9c09781351506514496443278bb6169427140f3864e2c6419380f30422333a193c3270bc603cc58a821119950c9e079832715e20844640432781e606262958189088614ac2ae93e70a2a0dcca77418988861b4c00d825d2a1a2bd43c694b10b2a54c49f380390e020204171846100c209ea079c18901e62c620c4c3c7031109367d0858083130ed40c480f315fd06260798ae30a42303458e40f383120f040798cb718be333c1268a8c81e703cc2f18cb50312332c2f18c5b15120936a9c8f8303ba41520c4c0f3031232dc674801b199e2a342928f83108e1fcc1268bd506560ec44f68ec506fa06ac09784cf0982138c192c41708ea53ec2a1424d99ee3e0c4228f85108e1fcc29284c1026a138c91884171fa233ba0c4c01b0bc632d46768189075a1c640f8838107ee0ef41df831701ca405c2aa8cca8313178c64d8c5a81e70ed43c58cb718be2a346678f83109a1cb442387ab0a4a321c5ea825d0d6216dc1ae85e9103a206c40f876b204e1fa409a95a1064a03cc193824d032e12f40c48f088f170f1c36b801b14ea27e41c0837f065214cc1de83bf062e1e2c07249f98a4e321c6ea8ba5188a04d435884c11f06211c4228c4f0fe63e1427184171fa227e26eac527003630346e9ccd3032e0e9c7ed83c5078603942388fe894eb006c53a838106520b841df831701ca29a43c5c441202e1b943c54a7594b62a4453a8c9b8a423032643c6d107620cac00d89ed1d8a0df4ae7825d0ff20de474e947e97130df45c44c73877e058a606cff1109e1f1c5ca8bc98cde0f525c4cfb7046a1d941d186a90666006c368825d06f239cc0d58929081a53ba4fccc5d10d2318a05ec32b017a27e408d837896df39dca444af584ba52aa4fcc88d2b1510161ed824b25ea018420242c18bf627e457a85e515ee0b041088c8696a30e1c75d832d1f8e08a411a8a0d0d522b0c487859514b12bd650684110bca0d0c57b4ac3926e50a2265c4cb122507ce0f98e1494b30cb41d08fc7070e08d47e58ebb1497047409e49f993f22bc2506c32d070e258a4f8c7191c1517f638c87c48bf717ec9d48af08bf727c44fc89c50bf60d942fe85e514123fc4290821118f528264228f85108e209c3d581972a2e0e9c7f6854723424e249c586a10506119c47c9183039a26044e5812f003a3f9c0d149f193f20d94a8b83a7065a27c42fe89f9938a27e42fd4a058c4227fe10b879e93f33244640821118ea14847c388570c4a151caf58c8e93e3065c4f58e7511f229940ed95eb031d27ae0cb83a7065a07e44f3c1db11f1277e31f91d093b3154c60641e183c220424e7c1dd139d27561d9915c939f151c9e445fb8bf62fea4e2c365192a385c65349b58ca6195407249ad8ca64aa4254916c93530c0418680e4934b033c176808504f5267607a91788cb7034407081f48adb1b2c2b6865a932b2ee451b85251759037635f80dc932727a48c883da85970ecc165498d84fa263413c49918b9e09ea4c6c1050109261e1718e6e9303074ca41436587760d924becccd06b1233e18b88ce85833c4c2f28c7b17fe0b04537497995f2148457649758c2e25469f989510b0118ae94285630c55036638580d8803b007480d40bb803a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e2605e86d70f360b023aecff1108a1ed47c288470f56139419188c106824fc47f691ab1f9a071c70c875d25652bfe5718211189d2bd6568821118212ac608d8e4a954b16444ec40bd878e02f2549c3b31cd129fe9b28a6e94eb034418f4a5d85c609fa4ecc41f23f9224e892813c8ccb163495d840328dd0da6140836904f511862668460866b2edc2f18bb2817b02f419a8e8914fe224c332842114e919965498527017a0cd49bc823714fe19949f28bba912702f419a8e8926f208dc4498a7f08422eda332c0bd12ba51c219ac335017a29fc332837d065608dcacc8dd714e9199653f83350bc627645f08a930a4e19946068ba68ccb0cd42f18a7f13b202f45608a750b631c647e94335817a297405e8893066a29fc549866517822edc2108beb17ba068c3178c430b6220a2549ca9315fe2a942f180bd15263a242108a6a954b02f457a8a9393b202f453f8aa50bc628fc1be832b046e453c50d4a7f866a02f453f8ab126f2085c5498dd917112a4e05e8a93156329fc55885e3066a02f44ec8c38988747f45208583252130e64ba8dd90db621147c281350bb6085c6eb8dd926d21be464e4a7f956229fc57f80bd1d124de411c860f289210842f1801b19062bcc23c896b1a092bfe05e8a938b1e3a2419a86d104ba4aec20193e52a2129fe55885e313b22a6455889d9017a489421085e3017a006c549862514fe286c30d8a4123fa1074233858320f2151c8ec4ab1866a224c05e8ffb15624de410b8aff171304d45bbc5270bb52bfe55880bd15eb3a24210889314dd2ac64ec8aa5066a224c7fd80bd026a149c5588f050bb52ac64498ab1194d2a964ec833511262a8444980bd154a2bfc2908af518f52bfe5528893017a2ac457aca4108ce503c54d4ab19126327c44993d717292a964498a9493f31c647c849d9912602f4332c6d104ba51c495d84b125bd0cd605e8893066a19944fc89d914eb178c05e8a5d1765298e11b95ce94bb0df411b8fb693f302f4449866513b22edc57b837d065608dc8a7468b86160ca2332c9f90a4e27e433285e3017a224c19a868b13b23272345c1350d5a3fc4a3b85db108e1a2c10b87f314b927e605e8893066a199436b936513b314ac4ec46af8c3a3f0a332c0bd1126006c33285270d5d2766369801b0c36273c20e815d13b11abe5378a83143e186c2a990790839199644980bd066a199435789f9042e298c09a85da94c72a0c1088a1e93f302f444983350cca27e429386af0db6211c3f981351ffe1a2c52ec4e3082e574a4fccdd714dd199666b821116410cd636986a70036163412e947115ea4aec74e8447252a27e44d2860f066a19924d2c239045600e219ac2e3295e0cd44d249f9803627b697e9449047200e24e7c42114823a247e4845a93570484a62492d8a5652ca449c0bd0e2a3d3405e95350c2a1c5400d87f9272e3e2c18d84ad06e51456353858f25291186369952e81e7151cab740bd803603cc38a80bd0d9a26ac1e78514817b03cc05e84610e2a0ed400d87f90826185c310851f118a224c6e948c598c61cc42a39421189d02f623080f30c8e0ed405e892d118926562909602918b376438a87f908264e5c30b87871f16188428f82f108f2313c4e78b1c8f1722bc2bc446181e602f43c58461118a1c5430b89951ff2104c28f8dd90bc227b46608a99064e2f824f6c715272e0bc43fc8621139f41744e78730932b03cc209851f0c2e1c5405e878b08c223142f083b514ba311c1938ff9174d11860798647017a24b43c8846092eb149c2908a7688c337642f084130c2e1e1c7c5851f08f223ec2308bc6925b03cc3c588c58a56104a3c5c78b192a0ed461c80f311270fac3cdc51f08251e2e07986d70f161e3629984128f1702f42f08c9d0d5a006c3c6878b17660df419583b11d8a06ac641847522111e2e05e80f30826178428f878b14d51e3605e96208f0f1c543fc861715623e2a3a5cfdd25291d1e187939c8def487c5e240bf8e2a02fa0c8c4c90321192ea6295b508c918ae947821d1549142e30b86f71f150f36306863f0ced0f161e680e4877f0a44162437387860f1407243258c2e3e2a05fc6171cd64e5a05ec6d101e6006c12e80bf1d3a0c941c08319017a4ecc13c874700a6224c12083790b320dcc57a9649125a438a192c50b064a0efc07980bf17121e6c5dd86ad1fe221147c2925d0ff203ca285c51f01e6104e00d8412877f03cc00d83bf0a3e104e38a8974877f03cc00d862b01e61fe41df80f3017e0c9462186210e62151c61b864b0c921c5496e857f272e0c6c4b843bf864a0efc20983eb01e5104e05f825d0bae111c07987150036104c53980f3026a508c74543bf81e61c5405f83250c420efc7f88731109e151c3e3850b272d1c5e38a93968a170bc4a1183dc877f192438a801b077e104e2af8514877f192c3248715003624bc57d43738d3a142ca77433580c25292192c0f3017e097400d84430f1a0dcc32583250abe1e1c072432595ea1a7412e83730886006c9e691cf118a2514040827b00c2117a05fc0f30dae0c9405f83bf17122e8c4ca80f3066a0efc05f8b891776104c356871512ba48b4178857f03ba4172209c25d0a8e1cc431085d7095e104a292c53d186d0efe05f86d714ca02fc0798335064a09741df8afb0a4a18842eb8413095e196c9e4452581e6) (ReplayFast.packedGroup 6 0x4f941f080d9003606bc295847f0dd210744e785b1832a4b7223fc0d907c206bc353861b1dbe4ca487341af817a1a9c1f080d9003616c4590842123fa290430d93ad1dbe1a7434f859111d256cc22d81af0ae241e423f8b2781c650020d7c6f3265206ba590c0bd07c2036400d8b158e1a10848fe878d275a3b7c34e869f11d206b40d7c1a7035e15fcadd812c8b630f842d880d895d304740a043e187c2130c560c0d914b308dc6eb4a1b98be17846324929996e178465e48cdac862a321f0c3e10e32130c202c53714b10f8605e81e10eba286c56086db108e211440987f7080a130c19683a301b2078400d8b0f164e2c6447d8587119a085c11482351f96169c4b5819b082e223449483e0919b078405e8ad7143e130c19683a301b225f40a59455033604f4028805f125a117c581842b029a4dba202c4c30d520a741d7861f2182078405e8ad7164e23444668405165d2b062938a1e9437078457444c389862c5450d85e315812c5606c93e50986286c2f28abe9437130c0f08ac491f72c842f195da8ebf0a4410a44c381b202f4261875f0bc617945698b150d66375c10b88fb16ee286a3afc1e1017a1d7406c8b211bae085c3af8b77143d130e2618bdda7ca0362261c0bd098617949478bdd04022b425eec4c3099b17940f080d90036147c4ca9505125a1b3c221841b00aa020ca58803927b21334a22855b0abe039412d92df0bad130e0f080bd0eba130a5b3c4c90aa651125a8c5210a4e29e2590cb210bc22c625a4c0bd184217846134ad584022d22261c0bd09852b2674f8bd489872b5c2618a1e95331a6434e9484918b074c37e48998b4a56c23cdc1930071078632381e08f1306640ed8540847b0ebc11e4649862a15022b1c8210bd107860f086490ac519862f08975031d1926385861720be2d422b1c1e10e16006c30b8f8b272e1e445f38563062907860f086a70c92185479541e183c21e2433081e10f12142c32480bd291e1b6c42387ab031e2a44a73879117b11e263cd86490f12063c38a86170ff218841f588c48f131c5480b8fe10a8e147c42b46618cc217843c3c527152119862938a988c9307843c3450b817a30942f08c2a86771244ad99464855f0cec15742eb850209fc175866083c30784a93871500361fe49cb8649128a076c49743df87be08d4114850a83230644264907928bd0d661d8878906b204e449b8e4e8f131a84198900687bf0ec48a7835b027222621eec6cf088652c41ee85d704ca0ec400d878907be01b41ac450b876201b444c835487bb0ec400d878907be01b41aa41e181b24f940f080d9017a006c30b94fd0ff23e2c209852b2162188432484670a3e303c178831b128a1b6c42787c715920f740ee93c90ab2142c8254ac98db6211c4138b9518c623f46364ab9865a0e8c7db8aa79c423f2a4c8c05d0071078652c81e092fb0cbc4be41e181b24f940f0462b9322117a19ac7f90826188428f8f8683c3185ca7e95150f36078456483eb1571078605e81e111821acc315944e83c32b4456a8adb154e1ab4a8d40d983c2036419a86d7007608dc45480d903c22f72454c01b0c36574c21388a881b30cd40f08c3916ce036261cc0bd075e18646ee822f061e3dec16692ad04f52e2635886b318110cd60f080bd0dae0cd461c82c117121a9c30e823317ba0ecc1ed82f1061630ec2f18c9f187e430465393d7285930ee0f080bd0dae0b0430e8bdd07662e2435986a71932325c61d89792182327261cc647066929fe18786d984660f6a19ac33503c21b5c36c852714fd1b663cd833583c21b64b1e8335176617845d8861517c73cac55d46d983c21b645c486d7040204d453f46d983c202f406c83a7031e1c543fd8c8f17f632342c486d9040103660f086d715de03643c34bdd95e6178c57b4b89817a2ff42f18bfe96a31c5400d87f9272e193449785638ac625123aed2971ecd07860f082490eb92bd635389d98c362aa23c6c6a70c3643023aec78d03c208dc3ae497987aa4b34434478d83c22d4436b80bd15ea163400d8aef12f247f44ec842709921e3257acabb159a2bd44604b518b1a006c30d89d925fa26941d3819306763f2a57fc13f001d2bd610b898292331a9c30d89f88f1b1b3c4b0475d93060782319c7a90f6a3f322e3c533048d078605e86d703c20b02202cf87080a215a16cc4c105b107860f086d70f1914d6386853683c30d940f044058c6614d20f0c4050d5207841d280bd0dae006c1608619065a08bc1878ddd02960b341488057255a2b0c13d85c7245914d67bf884f0f8e3e1c253921707aa070429a4405880a2eec53980bd18061bde35984c386464962202cb8903c202f420286d705820c3c30c84c2880b02f436b82c1061e101236cc4d92309130e7c386210e2a19e2202c405159907860f0801b16a202f436b87910bf5078605e81e117761b6453981350986080461244c389861b6636c8c951946546c5b144c3817a130a0f0cb890b6e2f740f0875d176107865ee8ff1109e1f1c5ca8857094e139457f86f70346247448c8ba50c660f5c0e081e08ebb02f45ee8ff1108a1ed442b8547172a188400d8af52932090c2eb844717c6227237bc0bd0eba215c2a386f7157d1d763ae8af497bb02f47f888470f56063c55d8acd286a2aaa57fc0bd0d5a2bd41918fff15fe1d7490b816b2489)) (q (ReplayFast.packedGroup 6 0x2de606c8b2896ef00d4012813c96d31aa4250832d12dd2b8e1958ae296cf00fc01e800e962f4da458b4b3b9c4609fa0f9c71903e52c865fe85df17f52c7630f933e962f4f5c6534b15812e122a571c35306aa01747d24ac99ec616f47a24ac1a6ce328a557cefd1dee19c47774a998d860e2c36f4a978b3e15ea528c197074e34147f4896b145b201c4e54a1b86ca2eea504cde507920f2c07249f5882e2ea2018c619012a024401882c893cf0e8c3c6492d925a00e24e6c0f500f1053e0a783629347032406a831e93271c547a6497fab6611724abc55727d52546068871c877f00dc18782310c320e941df40bf817e18c24a7cae90369147688f851c92773ec418a492d832626044ab491ba5ea2284125491387f62732483d053235523be1d2861d0d4e4302472c91b1575234e6598866831b05940b381250319230605e928889e7493c27942c18dae0b02039d26900e522ee1d88ec48d0f00bc343488381f258a20f2c0f903c921b6552888281af034406b485f811638ba390c3711e2911a635b84688233046439044f9881613e2427c49512fd168e29085a2844300f411047f38656377a0fdc2d503f51dc604889068ebf0714acb4705805e39e2343c02312751986169900482530704094412b838a04aa316c52b11c917f64ba8a968bf3006c45d41e58382079206bc0d711a516c6ad281650662470a2a5c61f01524e92266c13d023a279cae84415882a1a642ec421584ae0852261c90307a110de40381b2883b185c92b8950880b165ca0243e1a14e1324489415d86561b441be825d06f21aa40ae91e511190f7628f858086b30f2c1e4886c864f253c22f41f9832e4b24a668033023e51520f0c2570ebd06468e0886881b303640c885e303c207e405e801b06b2130c1938b9914a204d42938c131bae186c10b841d0bb616c45c4435981b229640f0432797ba07860c880bd03f2179460f85e3183a006c19381e1098630442798c250c4a2e520f0c0bd01b206442f281f90bc6307419381e100362b442028bf1182213cc6068c24864f149c52741f987c207e426183590322178c2f281e101b202f44ca83dd064e17e21f0c1f903c206442f285e306b20f74261801b07c2152c54543e18d66064436d88450fee130c1ac85e501b2006c37b81a3086e0f845ec43dd97a21bdc54441f983f20f741ac84cd032117e62938a7c88ff149c50c43dd83f206441ac86b30bca078406c801b07ba101436d88450fee11fc62e8a8b086e3034679447f8bca006c23f854b94fa13cc1f08a9088ff03642f2801b0d661b6c42287f71f0a10dc43480d919a611fc65d84f18a562d9a23fc6b303c213040a6936f09e210ac2a391a1271611c454c4437a7b213cc5908a2d1955101638c838703e20f7c194857f087a106c382943887bb0d640c885e5162e0d640c886b30db6213c3e383c10bca0f7458e83e18c4a3e1a1eec5e515c62c2438695390a6e07749968aae87831c6420241f983220d642f185e503f2149c54441f983220d640f085e30bca23ec6658211196a2a2435986db109e1f1c42287f70bc6179400d814d098213c42a3901718b607e4a3d8b7886b303649f280d91582130c00d8421167a290430d91fd083a1a7434b859106b214ac2d8949a86b32b0426186a70c3603644fc8dd7042e1acc0c885e3017a006c58a89751182068c59d8ba710be2f8216cc6e90dd60b120d7ccf70bc233fa0c8c3e1035e078406c80bd05b20d6446686cf08860644541435986b203640f082d927b202f43ae81af0a4e0f745ce8c21186604d41e08ff087bb0d6400d80d903c20f8416c852b035e1bdc56486cf088626fca0894b108362f2c2d8803886b303640f083e105b24f6429580bd035e0dfc1ac88cd08860f74a9b950686b3078400d80d907c20b6429581af017a10dc1ac8b48886f006c06c83e105b214ac05e81af086e0d663678443137e24b4a58841b06b209cc1ef443783c2149c06c93d9086e17841088cd6886f33bc6748cf70c5e3e1a193c6cf088606462a9819085b306bc0f080bd16a210dc1938a5315362a3453c82d914850c9e21b81e116a202f40d783e1064e11fc7bf86f717aa2f2c4778a0917d511fe0f083e1035e10dc1938b51017a1d7480b85470dee1b6c5e0862d10890c9e5a880bd173a30841938c0a886f07845a880bd035e0f8400d8437151a233423f8a8309e627ac0c7443783c20f840d78b51017a10dc6108c0b098211fc5f98f83108e213c3f987c7031e08bc97a8993082e53a2279c557164111fe35485fc886f03640f08b5107c2006c7bf88470fe6209c21b822f25ea092c16584170846106c23382830ee204bc2718687098217e4661443783c20f840d78b5100363dfc4228f8508fe02f43ae884f0f8e211c41389f511de19842db84f316d2332462489a307ae0f5480084370df113ce0f08f7f108e209c4fa884f0f8e21143fb8f850982053427984f100d6128c0c78c5f0bd233dc40f83d50df2485c2a5804c8cc307845a88f7f108a3e143308cef03c233a49188cf691df3dfc42287f7017a1d7400d870d14362c842a3855711de3f546574b219bca1c349f5865d125d286e7bf884f0f8e21143fb80bd0eba286c49484c1029a13c42a38e6c93eb27d48c489d688ff11fc8dc901688ff0e1c194901705c20c5c0ed80e50aaa158467241af81b2) (q (ReplayFast.packedGroup 6 0x3f144818a4b135216b2197c07f07620d1c1a6826506a20d241f0838b03e612847e58ead154e1fcc2eb843d111a0abc0c9832e8b5b020413d43b183e601fc1c5834906b60f842d683b10a3e063a1adc0d906b633d45bd8c2319f251ac63043b183e60e8c196814b19ba0ec42fd80830c7e175c3f987010af518fe250814b121e10f4220806d0af6076c38245fb83e615a22d6c1f306920e8c19683b102960f846669455149602042b4c5fb04f50ec612d82e506f10d3e41b80e4869307cc1f08349069e0dfe1d884a1029608a411a874b12590d3e2b4834e86f30f441aac1d3073d0d3e354832d074607cc30890cf06aa23141a7435580fe1aa42ca832d0692052c11a84a104520dfc39582650baa47e49a98699111a0e6c096434f91f20e7c0668e9b1ead0d261a7807f06920d442ca83e10c22446c3a585ad00d90d3e03f83e1069e020409e802d04da020c1bc845908aa0d54231c1db209e15ea1bcc3e1069e0204041856901660fda1a7c63f00be15a4250807f069e0d241a8859507c207cc1c586a916ee33345ee8a4b15861a6435588f923760e1c1bc827b08c6090c28f8b110db621143da8acf1612285c1af85e5029a2c0a31fc3e10c7e117a26dc4db1329199e5a88c708c7f0f8421e8b370ad23f441bc45fb9756455a1bcc07f069e0d241a881f30d523eac3b6827b070e0de21f0c07f07160f8401d44cb8602130a222c4b30add0f8622281f300fe0f842b480d9071612844f58c8887c311142fd83e1076249340f980d900fe0e2c354832d029608a411a8fcb1c6e24b40c984cb14ca063c66843e1888a07cc2fd807f07160d2409b813907621aa406c8cdd07c215ec6528c41195230045b0854728cd0f8606c851f0a66063c1f08cd08bf7111403f838b03e60b046528c41195230045b082f925a232242a395ea8b5b095c71e4569865a12842ca822f273a463c149830d120626d2222c07f07162be40f9807f071617ea1adc35b19e910ee54e8a9f0c4a2a8a1bcc19d11f10d4e02a93b1010901fe1d1807e865f0364588407f8f2201fc354844509420cb47db8ebb07be258c197883106a61b5494c840706f253ec7e5437980fe12841ef874b065d0d4e03f832f09420f7c21d852b06f10cbe222832d1f6e08a475d807f21b207cc66e823712c61aa41a98ab91c6e033c197803b0e221f14534865f0b5a15a21a9c32d00fe12841ef896306a64d4a1f6c55307d917c65fa8a6116aa304c6254353888a07cc1a9444580fe07cc31f866709420cb47db8ebb07be258cacc95a519ba111406c8ab9019e096c3f985d7087a2994299867d031e17c454747f381c64b7a222c1f30c7e199c03f832d2b323aec66e84a107be11143a595a50a66302c2f88a97065d1d8604189b48e97106c30884770911199e3888a988c7f01fc35484a1065a3edc75d83df046a04dc2654445832e133c23e854286a710541978352887301044ce4415819e034433344118b2e10521e0c2e3063d0d4e4c3866714ea2f4a145c63f00c501fe0f9807f065a3edc75d90d912c608d409e8a4b07823f2c1cf81db282a1e4450b81f3065a258c1c388311f6e08d475d813d282a0734804828b0c220fdc246857b08b23a6c6718f11155e15a40b8876085173aec0e6832d12c640240f983870af63edc11a8ebb027a08dc10b851f0a56303ca0a86db159e2c24423884507ee204c3da841706a6169c121828a835f06bc80543f78c2212421d4c5df153d01fe1d4832f019a07cc03f83c1865a3aec52588f887530f04388832d1d763edc11a89630d5204f408e8fcb23b60cb40f98ebb1f6e08d41e0813d023a23e44b180df0e222a641d443c1865a3aec7db823503e60f0409e811d11f2076c0e6857a87830cb475d8fb7046a08a44b184a103e61aa409e8533023a3f2c47c85b11122037c1d4cbd3070f037c066831e86f3106c22d435b99f2189467841af835e178c2f28cec86ab26d42eb43318b360d520f9c3871d762fcc11483a9070e07cc0c184a107820ca40368271066222721aac47722610d4e22c827e86971ba4394845909210cc621c841b08bd060e0c183a9070e07cc197c67d010a01441ad4183865e1c645c2832f070e0ca41708183213a0ea40f980e50ab6405a197c32f2b260cbc0c186d3070e0cac198837907521aa412e87f308221d2a198c3a915c50cbe5f9822f17e61c641c38183075212841a983f703d630341a583550d421a6c198832f1bc60e1c0c1888d088a2cea1a5c35309422fcc02e83a9070e1c641fb81eb181a060c114893716761b3c1a5435386a60e1c75d435397e60f9c114835303050d2e1a58de2984f11dc81f434b8d520a0402e834b04520dfc2e4827e981b42e4aa081608b6316541bf43898c1a19fa1bfcf27099600e21a9c4110e32309c2a9857e83070ea40c1838706a60dfa0c1c37f07123aec1bf914706fe0e0c1e0837f07520e2470e834b0652231c0c181a526c5060e1e0818306fe1c4c1d483890b62231c0f8857f04be3f3c9388c0d158215a21bfc53306fe0f02613c32d075251541dc819c982705346424c0d94de29ac2ef8a68962f3ecc2454ac1962e2b020bacf4102ea3b92605c2c114e12ff65fe85bb0b7a3d8a5fecf3b0b723d125f9c3871f6d0f0620883c097d700543024bdd80be224a5c4cf231d2e0a8c7994353a4ca1a6c0f9867d06a5) (ReplayFast.packedGroup 6 0x20345a880f2845f0e843dd869324ae08ba146c28d01c90f1623c82890d3a08ba1dfc2930fb2477c44e43a3852655dc32a8378869f2c941a78b2e82431c341e786cd02421c1c2b083c487231654475438b8c1a01b45f080638c82018a1bec5e10bca2f445a4908d16fd0d6e05e8390869f18344ef434b971a4234619434997822e747ea8a42868f1c34a9f432f805e0efa0f0c59903c10ac601a84608517165477c411980ce0462143c0f91e5908d61fe884e83c30ce40f0422f8ace0a1c214422982021dc210ad09d2ca60d3a0f9c6130526463c48189b517d506ae0778eae833b095471e415d88f20a220a5c3a5052621520a2c479101a10547ab41398c1a0a2a09bc1c717b5048632c865701c901fe74480d880db048425083a3065a01b41be86d104ba50247fb95cf02360574a44406d80fe534c03f832d094204843548137080a04e42fd8145045e0ac4036814a828b1aa4090832d00fe04dc20284a1027217ec0a2814b121e01b410a82950aba3794386892e828b12841ef832d07460484446832f291904e603f813726e601fc09b86a9065a13240908ead0d9241cc2ae851c826f048403f86c9065a0e8c25086a9028a06744878139079604dc1a3896f079208a4158846e826f1aa4090807f0d920cb40a284a1033a243c351813708c6134c94c91650d520cb409086c9253200dc1d1834929f651520cec07f028a067409086c9199a2ddc25081ff0aae171ca0a8a0900722234041953900be041c315419d865a0e8c0a28ccd02421aa403f86c916ee3eac35185950a6a06720a2c12100fe1b2419683a309421aa475d814b0e5608a4117832f04ca3f2c0a285fb03262234484840d253210420a2c14b046a08a4250812116d2165c2664121824205141c58e2a828b04841c58fcf00fd04861ad86a909420e8c19681450eca298cae78229046a06ac4b3812111760adc0f941ab8f220e8c0a295cf046a08a41be8ff714c61d9419684a106b61aa409088bb07be0f1c0d581f3868638dc66841ab8c22382c15b935308ee1d2c30484b30a6649dc0d4857a82430e8c0a295cf06fa3fdc3b2832d024212847e5811d16ee06aa090c14506b60e8cae7823506fa3fdc09e8a4b024246ec588414587461aa403f9123028a19f431f807e828b01fc1d186a910ca0cb40a2807f079619f41ad834b068633441e4846e828b01fc1d186a910ca01fc0f9835b06960cb41d184a10daa43645bb8ccd0ad20514a2a819b1496223402f8057091654e423381dd196607d4083829b0be22c8c1eb87c1104e2ca493a8b2c8dab0d6c03f8ebb0e562c440a5823504521284266896b0aae46ba33ec9e700fd18fe9ec83648bf70d6c588435386a609ea2e9cf0b0e391746aa486628b93032404245ad895a1c1a2b4cccd033913360a582af1119132e01c89370236145a261d37901b1118e2039330887b1b4412e893487630ec445343f5807211f449e43ed8a4231ea1adc0bd06b50f86259860887631a74a9943af92fe12221c8cc210bc630721bfc6410ff10d6e1a580d8869b155c1c883f486971aa403f83a30c2243021a4c59b0d92194420685d2868f55d40cb801d0d450cbe13295f284ef05cc1eb42378b2a52b20ced455028a067203fc79100fd051606f829b06a90206306806280ff09dc040823702960cb41d1807f071607cc0a280d9065e31bc6848c311a06197c7318cfd27e2162442d8827069252dc1a34349a7e2218c3e3885b104e340c5c585f505060f541cf829f05422cb40d28e94865f0204197823711510cbe1978a5901010cbe03f838b028a03646548081046e052c19683a3028a01fc1c582770692017c06c8a4b073e0a0c197931510b6209ca438b28869309dc1d18081046e25f471183a3010208dc0a5832d028a07cc35494c71f321a7434b861d1032292c0288568865f0364591427790e202020a2c94b010302040f9814501b201fc1c58e63065e0d1c14182771a0633f467a8d090d6a4ee213bc07f071602040d781f300fe0e2c1f08081028a0cbc1a38291050608bc0a584a101b2398c1a4834b04ee1ad49dc8b28869730a467d86b927710d266788ceb18461624a6090152bb10d1e117832d03e6130c18090ac865f03641ad832f06862cb2197c35b01b20d0c2ef8b2284a7151c310887a828b0cbc0f983e104a60dfc0a24253865e051419683a309420f840f9807f06a204e409b82b704a61d2c036432f865a07cc117829309964e72129ce3d0532094c1bc414580fe02041c5832f028a23ec5884145829608d411481f300fe0e8c196834709420e2c35482af028a0fb436a43479d5a075c47c432f81020f846668e2300fe0d4419683a303e61aa419790cf149623e41cf80cd01c20e1c0ed887f04f60d2c2bd432f80be015c1fb4081865e08bc1f084a1065a052c158808104ef01b4058841b1751020603f832f045e052c19683af03e60d241c583e104ee02042eb826d01b2117c02f84cd16210206a9b88f91496020402f845e856316640f04277865e08bc0a5807f075e1aa415882690ba21724449805704ed0ac61f08441065e08bc0a5832d09420d1c1a6845708a609ec1588ba8869b0f84220807f065e08bc250832d02960d1c146834d0106118c072434d80fe0e2c1f08349065e08bc196814b09420d1c06c827b13520ac40ed8b111752108c8099424868f)))) (q (q (ReplayFast.packedGroup 6 0x512c2e3433f85ea31dc19f843d8bc231f219fc5a106ca31fc19f8c35087a1834a25870f17ee17245ab821d0f3e3c7c87e45c98e8e28142ee443d85ea171c63b433f85ea31dc19f8c7d087a171e2ef8c7a887b1a943068f50867f0bd42f08c7685eb172417a94e118690bd62e485f10b8e31ec21e836518fe31d419f86210b6e25dc4b982f50ba301b45d642f5a7e2218c3e3885d0f72216c3d5879f06463f9c8d583d507ae086410f8fcd20a606fcaa7810d05ea1d64748871e8b9310f42e38c7b18ea179463e45c78c8e10f41b28c7f18ea0cfc3108b5700da2eb410e85c70f3e2fda2e3c0bd100a31f221ec41104922d5c2008c7b087a31f4a708c3517ee16344cc82f900da2eb42d6c21721f910f65fb833f0c4201b44c18bad042e0364328879f18fd100630a86a71e562bb219fc401067e31ec7428fb317ca16b463e8c7500c60cfc63d843d08010cfe2d68c7d067e179463a433fa8e210042ca85ad18fa01b45d691b317ee0c8cade84c329ae085c121906f067d16b620085ad18ea1b0c2ca806d175a53849ed85d5186a3ecc12e916d1d0a2fdc3098c7b23462d5a200c40101b231f2200cc7900da2eb42db85c718fe174463a85870b9231ec31285fb043e20145fb83230d7253040c893b910b61e043d5882710761e0c7f388fd0802044c99245fb8b8e31fc0368bad0f3e17c64028bf68b93174463a94e100da2eb4a2585dd21862d5c28f821d0b9117462e38c7f0d8631e40368bad0b1a0924a3885d516ae2fdc12183231f9a06443db8c7b0f561744a1945c98b922bb22e8c217043a52a463a45c98b9218540c78c748b932fdc61a80d921fa31f4178870f0cf1064635c819106c1171e49383648b5b3cbc9ef423f803e1722116c23f045a00e22cdc2d326310cae19594c48b33568438141b9837206d408e95b482cb14140b24597817a018a2b4c87f0369159e95586768ac30814036824086232834188455d88522b620aec61102ba05121bdc70d06f510a623c91bd2bd61e2434e8428869f0e9c8604331874a1a9c1e2858f1eea0a4c9db8331110e0bbc8db8903069e3e0459f451d843a147229ac21d225514760368b9e8a17136ca61935a89b7125442844a38eae1f4427784a3121a4cba227c04300f258240788f0e889b113c22680d11e35134e36386e2899b04d45e144a186161b621f5c69907d511de0198021048111be79d84a31e85118e1d9888e88c31744a2043378da60cda216c28f25e90cee9f28a410c36108419d44158c1e27e2209c58f17d510462c68aa52a210d66368835882671834322867681570ccc1e391b7078602ac0f9830d026502ae2cd8193056e08c405587e2866f0cdca96440d8c2203442398f5687d71a743508b6e87172fa42ef8bde865f0cbc01c43578c2246c423c83e086570cac8a8835686fb017412040a78c2e029c5c74359a812046ca4442bb815e108c5d4428baa66594c072406381e6018c058828b01b20c3c15d40638516036430880f30b421c5492b85e108261fe4a8f8063079a147c3108643125e151c398850b170642341c54349a0e201f2147c0b1076627a41f581b48517105406c9263051603cc2d0828f03d207bc26d960f0b2a26d4a56428f81b2498c145851f0b4215ec26d855f2c1e1654a56876129650a2e079828b01620ecc03680d924c60a3ca7287e2851f07a41258473100e26a414784248517105406c861101e60a2c23c8fd1091a108c048834909e610449c5429784820814876428b81b203cc93183490b2a0a2c14b834b01b218442c0857b0e1a57940ed9507088615ba145c0d90692165493180f305160a5e0f481ef136a3d3c8fc8473052e201a145c0f3074e14ac1a4834b01b2498c079874b0dae01b41c786110b420a2c60786db108e1e5c1be8491013202b41ac888708ae541c4c08355025e0a0c2f28bcb26fe2b521bec06d0c22108c22c8359129e06e21acc59500da10b42068280851714ac308828b1bca222c1cb837d06b10d2603683488853184424686032262029c05d44158b420b02208c61108f215542ac848d014e03944bd869d056e06548dd43e187c2180a206c595085a4e4412b827e880b21ac15d437da2fa400a1a5c06d045d0d262d0837c845f03cc18880f3045e03cc38c81f10bca1684160875d21ce405c26d854706962f0436d84c1108a1fdc1a4434b81e6168416090170a8e1c640f890e709b617941dd885706950ff63a685ac8213020c08443eb823a53121dec1db03a60ef2084c0a7062e04221e7c11b29990cd60f880b120da187c99343118162187c0f883ad29ca4f02117c1f12792185c84e91d10dca029c12f41398622227200ec1972342272c00e40f380da168407980d9066a04e410788fa82730f3c09c80d901e60cd41a685e5045e57cc1218ab3286a1ea41efc7b529310cd607983350bca2c3a1e7c5e501e62b1219ac0f30bca006c06c8479078a04e45628b2f0bca0cd47a786210f3e087455943358b4223ea09cc0f30bca2b5a079c0d906fe036409c85e101e60f7c56983cf066a2f821efc5e115c90f3e209851f04020fac47b4389869a0362114c293273a1f8c1988091015e221c593822884a74fc41298fec869f0a4c1bc422f8bca178466b40f3877603642f085e5069e03642f280f3161e1c6406c8319071103ce3088aa90d221a4c1178e7f2362) (q (ReplayFast.packedGroup 6 0x10d607380cf0c0240dc791918d053a0282195cf3f093206060739343007a01d40ee8f3f019a03246c690450e6e3a9471a8e2502ee0f847a08ebf023600ac27286d309f63ae40c08f3907f2017c4ad832a88173d142058f35020a38b40838f0d00d63cfc066854f0c3a212c3f487e50e6e10d44018ea50c6e3acc712817709ca128230ec40b1e6a041c78681051c5a3cfc24c80e70c524d0c21ac0cd208a1cdc21a8e0d1d4a139477281770941153e78680891e7e1264073844b8252420a205c08900d63cfc24c80e705aa19c4aea82870fce1f9478687410a9e040c7838e2d007a18720d5c10101fa09fa006ce2d1c823c8a001cf3f1e861264001844b1e7a06ac74b80fd1c5a04c43f48737090600320d5cf431e7e12640d587490fde04c20d5cf430006112c79e840b019206ac716810502063cd478682d505a23d1479986011f9240dc0758f231d7e574410289908b8b1cdc75044519e1a00f403a80cd08a23a92225cf3f0932033409887e90fce1cdc3ef874108963cd40808107020a3a5c7868e2d01d600f47528ebf08a338d47128f410a0a00aa225cf3f1b1a0b541688f451e66114474b90371e4608149ad8f3900c23a84716810308961094786444b81a2032420184550072112c7e085c5224911467998f3f1b1a03f407f8e2d1e1a38e47208f9d1c4a3c8c75f82b50e4500362288f3880073cfc7a18499001a3a5c07e80ff026238b40328f0d1e7e126407387e50006153c0be8e251e0e4ad47a041319e7e039c25a400380ca1fa43f287370252000c03c400d9e7e3d0c24c80e7011200347728067038e3e6a006cf3f1e8612640068f0d020604c471646439c5a06ae01e96251e7d00360448f3f1e861264067864309ca19443e4812900ca00040068e2d020a3cd432b8f3d035611ac14e82a5054217bc791918d1e65195e0328e2d01063eca328cf3f01ce420a321cf430382022479f849901ce3e6c0ee80651c5a020c4b985050af5190671281770a022ac475f461d81360a841cd8f32894300ac75f442581d63afa1f0cf0d1c5a38940bb90211d7d0d5e23c861106ae0f843498541124a433a209c6bd0c4e4b3a158c1970526104a0cac19509a246ea124c62507b6109410b828314064ee47be8828845b085c2614209954a2694436412d928a3cda05cc65b196625c4850812c80e70ecc039915d012627a408e823310d901ce8528073006e00d4012891a80e70824058861d091a4eb48448073095212ac25693f70d4e0ecc8608a7f0942092485f80b9110e064c9e78577036e0ac408d8a6515820bd44ac8f78841302c430e848d275a4224039822d04120a44165407387661874353904b0de615d4039428999aa0a222c5c37b1645104e2c59388876f0a4414c834286f733641bd87150c8e10a4320437b876e319c67e841317020be41ea87bf1f0a0dec6808cd90852084467d8c5910d10dee386864106f63362209c3a708261c347c7952519b1104e6808cd9074e0edc6338429032e0844732915d18b220721dbc3b72766190a1dbccfd0c860ed461483b70776340435c865119d6104c67d886910b6209c32b82832bb2160caf746579cce190a209c61d0526104a328c3bb076e190c328861305262fac3488fc30c85194667e83bb1a020ed461486b90c860eac67d8e650b0e21a49dc885b0506204c41388fd08ce0c2c85582170b4e105c85443f583360fd2321cb230c861c6432044158d4e1052321c42919b11906a34834319d518fe94780632c2118ae88d89b48c13197c1768f7b17d5180e30c88b48bf71ee41af814d087917d65d985df17610e2e1c58bd68be3168405e85e106963a7c5a48c6506461acc70d45d18dae02f41a5838e8b933eb412f452f8dca024412f44018bde11aa117cc31045e30821f6c6111ead0efe1cd906c8747085c724439183b621d219fc401194a02f416080d926f2085c353860f17fe2bdc4c4898513f230fc19f851f07da149c8aa8ca700da08cc5db8b5f06461e7ca6d90fd0f5a129c16a81c105ee408a19fc401194a02f416080d926f2085c5ff86b30db6211c3d59433067d0a262c793b70d4e0e941e28293231e0a2461388872c9a46dc1df890307463e041c8440195ee1c4420087ff19211006537833f0e22100492082f50a5e510c5ff452f86461662200c385080210f690182f4880310f42008ca717fe01b45db8a6f029a46ac81e872f042e218c9bc8ac127e110f64c1920300da2edc5ff821728661ea43da832305ea3f945374401867e14bc5ff832314de539c3d492030f6a3f9417a433f80da2eda17ac5d1080230d419f8c750d4e269c57682f5080230d4389833f28d231d217acc7b18fa0bd42f18c7688030cfc63a8401087a31fc19f8c7505ea31dc63d85e318fa1c24a348aec887b0cfc63a82f518ee10f4313840118f510f617a88d70dea0cfc63a843d0f3e2fdc2e48c7b017a31f496782f916ae42941c282331e61172621e879f17ee172421e879f0ef910f617a88d7067e31d410b843d0df24b3c42d88270be231ec99193790b0617d463c45f185e20bd463b82f9290e2d5c63c861d074a4d322e4c0bd18f910f617a88d7067e31d49678283042e0bc414f8b570c3a1dba19fc33f18f20bd463b85a106ca31fc31788d70b0a10f45fb832327e2171e42d87ab107613647f3443d85ea31dc21e82f518ee) (ReplayFast.packedGroup 6 0x11bc06481771d7e3894078800303a23ab4a5f80fd019a3a5a07ec09302d2459c1b940cda97e139479d803d019a45ec79e40cda97e13ec75686d30126046c6c6929912b63edca5f84e50236531479c91190fa61d0425040c98666032474b807503ba05f47a0842502ee3afc712811b2b4a05942728f3b08de03341968f38819b0fec2a88430819301d40ee81771d7e38940eb80571c4a046c9a783e080531cdc83440038356000c7a180291e1a3cfc24c80e7011212d43f387e50fd61d043bc81e5013a0004023803d02523c8c71682711e6a0bcc05040c3a9fe0272014c0cd019e0344433802880ef05b475f40299d2e000c1958f42800b53fc9cc40038006039c061839d1e1a06040028f39005238b4228844f12ca1ce2014c0051e723cfc07e8e970006030c1ce8f0d03024e6439f87690e420e6477291291e0d001600180c3073a3c340c08f3f01ce04c4716810501fa3cd474b808900523d049c18f3b00d6125c03b80051d7e06c4022818b01361cfc40782d504be3d1203bc1311c5a00a47a084590186000c3908ee500ee2852014c029026238b400180c3073a3c340c08f3f2b6e1dec3f783970192100c4418f3a872f3cfc014839d1e1a000c06181812b6e1dd43a08131081638b20c0c1bf0e423b92064c0fd1d2e000c34d86a10192363402380451e463afc08f8e7c80530e7478680c300061a7c34d80cd1b1a05cc0148ee482630e74786807508a210d477281bf02620e5c7a04131800601d41ce8f0d27063cec0c081011e6a019421a8ee5037e3cfc24b80e708a241a439b8f93026111461ce80c300061a7c34d80cd1b1a00a4712439d81a2033c06688671d2e040c7168f3f272a03340818e2d0186000c34f869b1b1a00a42b981748317000c34f869b0d423634150839c81873cfc27280c31e72062c2288e2d2c121ccc3e887571d723cec28784b91dc911460c580c31e72039c07e810308a23a5c7868f3b0a1e3b9425087450ef2384a250d3991e7d062e0c581031e1a114479d84fd0a1e3d040b98ee488a3030c79c80fd1d2e012479f84e51d721f4c3a0840a831713940618f391e7e38b40c58f3b0086244a0c5c4fd0a1e05d2061c4e51e7e062c06280c3092e3cec9c1850f1e823b942508e2d02ea1142250c4030006032402a888688a3000c34f869b0d423cfc07380d1019a033c0648d8d1c5a1144786886710f23a5c79a803d0ce614ec971811505423c1c1cec39d1e651146716839786e21ce43bc90bc86e341a4716418b89ca000c79f818b1e8213f42808f3b1dca01dc1b88e2d25723ee4228437180ee3cec00180e7020a040c79a8f0d037e004c1688131872e3cca03bc00300ee040c0988f0c80ef000c716816d00ed0cb602f832d0281062e001851f094238b40c5817d02ea05ec786837121723afa250c51f00061a6c35080c900aa128428c8403110d1286001869b0d420dc4092850f200d062e0018e2d0942062c77244a189423c3425c8fb90e7241a225cc4e508a2000a250c4e50006034406680cf10ce3a5c75287330eae10d47728451977e0e6478344358006062e1b88125226904c60b580779d7e0016036811f2989000e0d580771c5a00147a080031e7e03340988f39031605d40bd93451d7e3cec287802a831704c479c80c901a2000c067818b1e1a21e479a80771c5a3cfc752898b0e661cf414e82a505421f243f78f231e6641ec8c68f450bde18041b78f3c826303240688003019e062c78688791e6a01dc7168f3f086a3a944c5873d053a0a9415087ef1e463ccc83d918d1e8a1804098844b892a3cf221ac0c901a2000c067818b1e1a21e403b8e2d000a3d0479f80cd1b1a05d40bd8ebf0056046c2888509080e256c228418b80ee38b401e80051e8238d40c5873480ef03f474b8f3f00ee3ce40828f3501ce4e643a487ef1f6901de21a8f3b020a3cd40018f3f01a23634201845528b61124283911f0ce601da21acf3f092e040c78680fd1d2e00147a080cd11061fa43f390450e8203ac75f840b001210c427284eb00563b92205c0fd08963a5a002cf3f01ce102c79d84351d2e12840828f35000a3ce4024867313721f9c0c5c741089501de916833e800b12840828f35086a3a5c79f840b1e76125c07380051e4640dc03b8748800b128422c81051e6a10d474b840b1e76000c79f8d8d097200141b285ab0ce60cfc385867e800b040c7868f3f092e039c2cf84b50fce1dac3ef874108963b6c07580051e7a3afc29c8ab11e0e1d6c0c544b988b2015427f84f70d4616a488744a1886a3a5c2058f3b1c5a3cfc24b80e722063a82228cf351e46003482d903683033a5c7168f3f092e0602225c0e7013910d600180fd01fe38b4786842520d23cfc2058f3b092e039c39e87ef096e040479a86731e7d109678686411c59102e20581ab83563a5a205cd8d01a2000c9c184fd1e7e039c2058f35020e0414716842524023d1421a95b329a23cf437f84b90cd6146a21ac0990006363488f84350915109678687e90fce1cdc3a08451084910d61fb8e268817000c79f80991b1a034427e82f10ce6102c22b885288173ea466d833f0b9648b2098cf3f01ce216475040039e86000c79d81ab1d2e04c4786832b8206190a098c08900d63cfc24c80e70896102c79f8499065638b40828f3505a23ccc09887e70fbe1d0421a952b1e79))) (q (ReplayFast.packedGroup 6 0x8402d816d096a3ce477287e907f6058c82284e5086101c66c6800301923c34002803503d6043c71680f50e320f4c00c8f3b092e01ac15f933f1e460ae415e8070821f2c74394409f895a3cf2038cf35201e3cca01ac00501923c340d48ebf006a38b401f80192ab23cea01ac00501923c340d48ebf03423c1c08780191e76125c03880351dca05bc7a085731e8613bc3af4071800a0324786801907ce3c341e9806d1e76125c79a80fb0ce601c47a28bfd245a175c43987a7104617a42f885ea80e306840d48f3501f63afc783810f1f5a3d0c0e28164806b032478681cb000a013c0d48ebf03423c1c08781ad00323cec24b80031b1a00d40b487510ae615dc79c81671e861bcc1fd80bd038a06c40388f3501f60592038c2bd226500d600292ad01923c34418806d03523afc0d08f41006a4b7409a8527179900d60648f0d0396059c00280c91e1a4ab40d48f41106201b475f80191e76363422d80bd2bc615d47a184e70999006600280c91e1a0064956845508ae01b479c8f4100de137c75f4019800a032478680191d7e40b430f81a9000636340e6933e803338b400c8f3901ea0324786816d02f63b947a08505272600d403895b30b9a3cf47a2935b29864802038c0c91e1a38b40b68ee502f63d0428280191e7201c40028091088201de435827e80e33ecc2858f3c803300140648f0d0006363420180191d7e05b40bd8ee51e82072c28284532706059ca5f83eb28da3ecc9b585451e8a02f43368c891fea0cfa00cc403035240b4243933f039605d42298d2b047a04fa002c0c91e1a073404f8019000a3ce40648f0d000601dc03882e107ce0f4411281f480e3001479c8019013e01dc77280c91e1a000c6c681691c5a05b475f82e107ce0f4403681f500e20e9ca6290c10066047c4218179073d01de77280c91e1a000c6c6955f05c20f9c03681f5040a1b3473b822502d2531403b8e2c844b006c3ea42058006032478683e706ba3b941028f4102ea05bc7168ebf209201c422a8f071e7613ac6f042058006032478683e703ea0e9c6c6806d05c205a42bb8e2d0de605b44218ebf00e25314893803302f30acca3c409f813e032478681cb02ce52fcaa88003076a0b1a04fc0c91e1a072c0028f390006027c0b0902100423afc0bc85051e8205ec0c5c7dd1c5905e674b80c91e1a072c04f90211d7e011400c84e51e7605e4b118f3c82f3032478680030396058401682e107ce21ac59386cb0e1a0ff204fc4e50032001479c8e9701923c343698337013e3afc0228179003602f44359241040a3cec0c594b12c460dec79e84ad17f90816920855b0a0a12c421f8f4527e619b4652418b8036000c79d96231e7a228402a8e2d06ce2ff417184ad214105e60648f0d0396000c1da81f4813f001479c806d1191006679a800304fe15ac00c8ee501923c340028f391f4e3d0422a8f3b09d6125c3398e971082014a00cce97000a3ce4036827f000615ac00c8ebf008a115479d84971e6a19cc029c0ef003f250c04e401980aa42ea002ce97082e001400c8b151c5a01240648f0d03164aba00cc0051c5a3cd474b85c50e861f843f4809f206e575414e82a11e463d14799820517360ba414d8f3d0bde0dba002ce970092001400f802100a601447918ebf0b4a05e41128f35206e4cec3a180192af108961128f3b08ae079626f8f4082f3169402480c91e1a000c2b5818b03ca1dfc3e7817926ad089602480c91e1a10ac1fd88a308322ff43e588af0fa23d0c75c84ef09ca03369c98ee4800b000c0428e9701de03341388f230b4a00147a2866d24021fa4822881f13ca17b479d852708ae3d02002c0c91e1a006c0018085019a062c74b82711e4600142d2806d0092363445781e50efe1f3c9ab837507f200641fd8f3d0446089479d8b89026a115c91a8ebf22b2192a0f2c0ef2685062e24d84991e8a22bc7a1400580360324786800303920014249849b1352251446783c11e890016077800482f3006409a8224819b3a5c79a867301de12f43f38741273103260668ee502d63afc0648e2d00a2000c0b98f411e7e056479d806d01f22ba47838115092e06fc0b280cd1dca05ac75f80c91c5a000c0b98f4102d23ce479f81591e760fec07c849704e23c8c8d2935682cb3cd433984b721ea1f9a066c165019238b4066818b1e7d03360b28123019238b47a08179019a3afa0c5c0f9297e139400192b502d20c2479d8f3908de3e7a0b2c0c91c5a000c0b28ebf02f23d040b48f39031600b4010808508ae3cfc79d83fb03ca1d440d541e5800637dc05e86e503633cec7a28bfd23ae19b428141ab8006062c010808508ae3cec0358f3f092e03e409381691e723c1c0de808b03ba36340028e972b46442c1da81ab1e6a09e433993cb05a20b547998f45056a3f620d5c0030042021403681691e723afc1388f230b4a06ac6eb928e83571e3c9e491568317000c0b48f3920c6062c22b8f3f08de03e40028e97009e1d44a3f418b9d7e0774956806d036223920b4c45900aa2634138856a82cb0324098ce2d01fb046c066c06d2b6903260ee807502ee05f47128ebf1e82046c2128f4301920334282816502c60d6407090eb2b663ce479e8bb51e7d033603a81dd02ee3afc71280cd01fa04a6036813e81fb01b408d81dd298a532c60240cd80ea07740be8f41084a) (q (ReplayFast.packedGroup 6 0xb3c07284b31e8a18a425b407780e200640b240719e7200640098f3d008a3cec24e80171d7e001479f80f9028612d471687e70e8203ac0a9404b808a3cec0098f3d002e3afc27285012b0202747724019802e3afc0388f390096004c79e80451e760ffc24e80050a623cfc07c84b50fd241143e7846d08323aac00c407180263cf40228f3b07fe127400b8ebf000a000c22c8f3f1c5a03e401f807900361ccc3e884330dca2ff2027c1d5030e3c1a022c4fd02b1004e04f8f3f01863ce402280050006004c09887332c1238b4027875080273cfc0388f0d00ee3d0c24c80131e7603e40228fb3096a115c0608e2c80ef004c79d80711e1a011400b8ebf2bee01dc22b8f071c0638b203bc4fd03aa04f2009c0711e1a3cfc00280131e0e022c0de816900ee03bc04b8003059e076c0724169892e01ac07c9022802701dc24280451b1a004c0d385710de5004e0778003012e01dc0ea80e5059e14e479f849700e23c3407c8005266a3b940df801309ca0f242b740779e7e01c478680f9000a01da077cf3f00e23c3407c8005095601de7a180770382078a04ecfbb2a9d01de0618f39008a00143bb87730e6e04c4b048e2d00ee3cec22b8fb280ef1dcc098800501863ce43bb87372c1238b48228f4300e23c3402280171d7205bc25181ab1dc901c604b8f3f00e2027479d84a900ed027600280c31e7201c471696090e7a1fbc39987d10e6e03d403280ef008a11b40b48ee500aa072c783808b02f2071404e4179892e025c001874f059e03942568f450c5226e20b4c04501de033400280c31e7201c471696090e661d5c997809c819b005c75f810b021a0332038c01f1d2e030c79c8045012e000c027808508ae3cec1fd849700e210cc5fe84ad041903260648f3881df030c79c800502621cccb0480ef1c5904c627280c31e7201143e887571d723cec27e81791e8503be272801f1d2e030c79c8045255a115c79d80c980e23ae2061c483013f007c74b409d8ae63d0a02ac1232725011600f8e971e82005c75f84830191007e00b8ebf008a001400f80e91c59007e79f809f013a007c02a80c308aa27cc19f8481213e4bf413886731e69030e79f8f3b092e03bc00b8ebf008a030a04ec0171d7e011479f8f3d01de02743a487ef092a12d204fcf3f1e7200149ca8e2d002e3afc022809909be3d0404f8f3b08ae04c458b409fa7321d0c3e7904502f60fec23685df0831007e00b8ebf003e3d0404f80c989be3ce204fc66b1e7e005c75f8045013e3cf424a8052813f19ac79f80171d7e011404f8f430932014a04fc18b1e7e000c04f8f0d019205a4716409f8316000c3a6809f1c5a1154a9389f2831719ac79f80171d7e01140c5401f8cd63cfc00b8ebf008a007c098818b9e7605ee24b8052826303bc00b8ebf008a13f47a1817920561d6200fc1310cd63cfc07780171d7e01140bd8f3b08ae3ecc79e8495003d05ee79f84970cd6005c75f804500a505e600b8ebf000a1394282963b1dc905d6387926682df139427794bf1dc9059602a800301090566001815902ca05a602a87dc82cb05642018f3f002e3afc0028e2d007e03d40b2844901c2124c4aa816882cb3cfc71680f5002e3afc01f80050006114c03c87330e721cf400d87570ef21fbc0b281690926126c0728a5d1e8905a600d8003097638cc3368f3503ce3d120b2cf41002e3afc0b28f430af63a640e58ee482cb00140ec81cf1dca384c78641599e72005c2708ebe82a74ab474b4143ac1241c426d413d895e56cc70f85392be615ba02fc0171d7e079479c405d827e04f402e8fb6802f04a400280171e723cfc02f8e9703523c340d28f07037a03e40f187770e6e5824716877b0fde050c2bd84b509363eb47a24143800a005c79c8f3f00be3a5c0d48f0d034a3c1c0de80f903c61ddc39b96091c5a1dec3f7800302b258a479d401780be3a5c0d48f0d034a3c1c0de80051e7e03e40f187770e6e0dc479f81431e76125c02f8e9703523c3400280f9000605a400b8f408287017c74b80570006062c02f8e9703523c340d28f07037a001479f80f90053078c0148776823f120c087c44b0969017e02f8130813f00f408f405f821e3ce4002800302d23d040a18f3f00be3c340cf90491e0e115479d801b092e03f477284eb038604540098fbd094a0b3cb118bfd013e201a02fcf3f021e3ce40a1800302d23d0404c800503ba160437581b500be3cec24b8017802e03f47724017837e384c27580170ee5017e22a805e821f043c0a1c0ef1e7d04c60028e2d272a3cfa087c10f1dca04c4024811f800a03a2087c049000a047c0cf810e823f012478381c3022a481a087cf0d2222384a074cea501d240ba00bc7d10eae10c400b8152819303e400290fe818303e40028348816f0c8c3198fe680bf017c84f8093023a23a4201861b016e06944f69656816f017c84f861b00da050a038c3fb0fa641143e687e926ae3c8c1388f3501f619cc4dc40358032584c54740198bc20ea2002c0051e7d00361da8166800b00d400c8f3b092e00140648f0d000636340b281f5021e01c471680b7023e000c01a80c91e1a05940fa8071016e030438c83d31b1a0014087829d267e0afc15e8f3505f600320b2c0c9039a3c32038c03500323cec24b800501923c340018d8d03d6043c71680f500e2047e8168b1f1d7e) (ReplayFast.packedGroup 6 0x512060d6510b1e0ccc353851512ce26940ce40bf813e02e605c8acd1802036449c8209032a2fe205ccacd01671c44a34409f813e01e4640409f80da2ec40598bfb06460b0404f8c92816702cc57887110d4a0e9c1998c81219e18f4a0340b3817a324a04fd20305ea2fec0368bb10b3229a2018d651002f335419840138026155c38680cb01b202cc018809f002e01b400989570cba155c6f2924f07960394a9c8867020658447678def1d962d9cb1240b3802e01b41dd83c7071d027e036813f006313cc0094017848e155c298924f282a08241b24013aa72493c2ab870d0062027c0f7819f2b4e150434c801307fa005a04fc1290061017e05e801f0b1604d401a4031878e1c3401880b30aae073405c80cf01a2039c0f7810301fe50540b0805f069a118202fc09f03fe1a64ad3839b20e6155c0ff86990a7a56ccaf083bb00da0e3c1c4805f2c2202247658ec11d863a9c7678ec71da2126c16881c7047502e60e683bb249e155c05c820d095a4e2c0fa40b9839a0f2405c40b38776493c0839157039a21ac17080b3017307fc34c828a81670e942ab870d095a3e3c29e40a98342234a04fc34d0cc5024e0498b4a812b01e449d402d805a290c04a809f015102be1ab815c815328dca408531147e02a451e861b1bae10841d78273106102a601685df1485027e04f852d0e22591c51d40a3874e247a04fc02d1486025604a8a44805b028c04f802d1489028e0428a3c813f28ec03c85e5009502761da834a812b178c2f28a37147e4f9451e4091a92216ba042c091012a54e41a393c924ae021430a8715017d0256a9a809d2952021430a8715013e02544c995230165027e04e80910e2a4f240428615295212342559064813b02449e480850c2a027403c8b8e813b185438a90470cfd025e132866481233b8444281070c2a1a9c0e688ac810b1c544db8085020e1c54b2881cd0265021638a965127922214af4831b0dc901e638a803180f200c430b84790762381c2ce860707ea06640518644806300c430b8079010a02441924085832e0214795409582024a6a049c51d1845024630b80792bf60c5429c80850de611c404b8559025902163778695073d01e603c84790c2e02141ca85390de61aa418a40858c2e01e423c8471012a02142ac89450e2d021629f83150d264afa03cc617091a00c430b8079254a3d5c30b80790de6040479b40798c2e12343498d050062185c83b8f568063185c1d28079010a1e2438a830f00620b3416280a9017619ea018c0850c2e0e9438a87fb0a6e01e401882b5091900c618783a50062185c16480a90dca19ea045c3a5059a0b6405782910071021603c8471012e076c181871680f349a403c941524d214f4267965f015e0cba03cc3c500da0c5203bc1970c4a280c47e828308ce10bc1cf4071ab4a53240c6406b875a0efc164405fac222bfa02dc04b1795015635386ae8097036423c804b14820cfa027c333280d012e2cb8bd4806f015c08e81a5027500b6016944b146500b630b87f90d4a21dc0168a472182193409681cd068d00b69018a390d7e1c5c17887f90c424b3c18c8a34804300dc0128240803f2f441c5401995ae189c5694017900e004e17781fe801b50d435c83230f521c9c3da879f21fa40f4a6d8fcd05b60bdc0e384ed094e2042002c0cf05c658d2001c005000638b400b8ebf007e3cfc07a80790e7a1fbc009810e8007000c006845502c9003602f800300323c3400984571f4e4ab4245400380063cec0098f3d002e3afc0028f3f2b021f6c39e800d1c5a00fc4e6400d80263cf40018f3b2b021f5c40087d30fbe0ffc24e8005001a3d04294840101b1003600c8f0d00063cec79f8fa70191000e00f84e500323c3402581cb002e000c9c9802d024e049400680b8803f139400c8f0d0096005c75f8005004238b401f801f019a015478385731e863cfc0e280f52a15007e7a084e500323c3402581cb003e059c2698a64803f3cec7a084e71e86008400c8f0d1b1a15d400f805b08b9008627280191e1a012c0e58013000636340b394bf02c60fac01080851062150c027405babc63a5a027c005017a2a12025cf3b00323c34772804f09de012a027cee500263cf479d9581002e3afc08680131e7a0ffc24e800500061f4c3eb87df1f7211ac9978bbf1e863c1c04986e5073649ca025cf4309d615cc7a040458eee078a00cc0191e7e004c79e849f0382001407c84b512ca1faa00cc0131e7a006424a8f3e803300647a080131e7a005c75f80051e7e007c07c8e97008a38b401f81431c6a3ce439e87ef023d011679f80031e86007c74b80910dca3d1407c80451e76004c79e83ff0cda475c82287e91dd5011600180910dca3d140ed80131e7a12bc02280e510ea0b3c1708f331e6a575433887ed046a202c79c86390806115488940458026000c7d681db10ea49ca00cc005002e3afc7a180771c5a00fc07880790e7a1fbc3998769008a3cec79f801f1d2e006477281bf009e022a00ccf4300e2007c74b805b01223cfc00c804b05ea011479d80131e7a12741ff8005002e3afc03b8e2d007e03c403c87330fa210cc35d873d0fde01ac28f808f000636340ec808b037a06047838123236a1b941bb8f45080e16fc01c81f70e36044408990c7098d022e04880131e7a12741ff87d1086601ac0478003101e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c00b8089011a23d48c989b100f2275a02ac0d900d5005e00b817500aa0272057c4c300d5023e044808d03190156035801702f20d2c04783a100aa04a44eb405580d601542f183d880ab01ac057801702f20d2c0478055010e062c1dd84c90d9e051c4c1858d04722a944b0414780d625044f086b306461b6c06c851f0b2a0b0431d9445046e529c0a385470c42090c97c418b80d6005c0bc834b00aa05d44cb8f83111105d600b83a1025301ac3538f970c1e0362057c017074201ac0bc834b00da247448886a71f2d023ea8a801680ab005c02a8af5011e01e404ec06b013a26c2047c06b013a275a02ac01702f20eec42380af011e01ac1a588451f0a01544a089d313c21acc14986f9262a1884aff83d880ab0154057408f875601ac1a58827011e02342fb83bb13c21c6473440af80d60d2c4238827011e023405785f702520eec4f04129904e0234a4383d90c364f940c1942f0f561e5c0ba812911b905d6044808d055502be05789bb00d6043c46540af80d602bc452810f11e104a6a1988d8815f01ac1a58129108e1e5c04680890556085c035834b015e10a446140af8cd6163c4c180ae82532bd44d840af8e32004c057401780d602f40ba893300d60224046801711c205544af81290f3208b4155401780d603640438187002e257a0c3c06300d505e605e806a82df01b446c415581120234a4f406b82aa01ac458880502dd01ae0aa806d115601ac45b8179114a022404681870316063685a943283170be4468821d010a230a0c3c15502f2229403688ab011202341548799063a539c437418180da24c20bdc087078905e61d2816f0c3e247a0b7c8d502ab05544e3816f0f2a20940aa808f011a004c5058079140217dc21489fa82df05540bc890100d625b4044808d2326280404289db26fe05ba0bcc155074a271c0588087032e3f6c4ea885f1d0607a4238828c82eb01b448541558d4a1c4431e806b074e247c38886a5011e022404681550c2e433c3e289d311ea257c4eb919313621e540098825232d01ae38c806b0d4a05e40bd87c502e905ee352863c82f301ac0bc8675114905e64e8853103061a940bc891113f222aa0bcc71902f621bc1d6891f0c22421444a8179111105ee14e8089011a04d491d817515ea230a0bac9d10a62060c1d681f1123e24644d8861103f101ae46a817500d627ec5138693138e0cd48d841398c260a4c09c406b82ea07c438c808f011a0eec1da8a0b12a61ae49de8a010c320c4c03580a50afe14bc9ae4175920205d44fd8089011a01b4495817b0f2a1ea415482f106520e0444f94e712a505ee0bc89db010a2804047808d104a17dc1dd8a0a82f30224046892282eb2404044808d082a276c03683b51256527c4a9416f80da24aa0b4cd491a8219c46a64165827e058e31f815d9a861bca0acc0b1027d054e5088135156d053e0a985e5029e2d220a9c15306b6053465a41538bc2178c1ad814f829a24a20a5c03500da04d400f4145ac0e2c6a01ac035152a2a240a1c5e50b15017608e819f00b904f61b5840f0e5504ee191906f1fcd02a605481a10cb504c68588831290214c413a85d327e504b6036838e82530c741169432823f047c093c6a50e2254f208fc7110d4a1f14507400d801a29b45338429142904462c18998801b0444006811f14e61c24a348a14823f01b4016811f14ae00342d086f5012a049c19f862529da1e7c17c8217144a57b42c18124824f049c00685a100da00b437a8095023e295c088870f0c2a04a4310862f0cf229ac13794a88253185435c83230f3e4fc4967821710ba0bc4ae987b91c7e0d4a093c00d0b4201b401686f5012a047c52b8111024e0cfc0ba8ff514d61a5c31789ff2645049e191862529da06441d1879e823f0444006806d005a1a942f7927b071a53841c189d10d361a5c36086c514d62924539862f06463b8419f865f023e2ff448a84f9089a3da47b08f650286395a08fc24303210036088809f001a047ca7093b3024629aa08fc09f0b0e0d94539806d005a044408f833f024a29241c281270d6e490417a4127942a01b4016836514e6027c52b811f067e189400692cf05e20922092d4c106461ae42e3411f823e085c1b28a73001a027c088944b061e177452486210d724ee414186031429047e006836514e601b40168111023e0cfca2585dd1da6292208fc36514e601b401681110c4a1e7c092400d813e161c1b28a7300da00b4088888110fa289410e811f14ae0034092c8051491047e04f811129c229ac08f81238bbe0cfa08fc11107424772088c10d14e102a60e480a8821f10a406c40e9807a03a2086c5ef01b104260f6810881f3089c0f040ef80b62fa2008c653002103ae309814a81cf1afc0a740cb81062542060c3a70f8a421404f4095817e027c4028095018202f457c40c18182109c20f833300e6030c115868681870e9c41f879b28a9025604f80bf01820cf430d80c30b22032ca9a95d3012a039c823848e81cf09444db40cb813e02fc061861b2916032c2da40cd8082077c2cd40cb8b1a030432f8ac10b2220141198239019603347aa801b017a098c01c858b066e238c56440cd870202f46548c410b161ad496740cb867e0ed405e80c998820be45b040c3a3fa027a060c805017a3a2404296510512183c2c7841f084e03042088c890852) (ReplayFast.packedGroup 6 0x18445ae8587032204945a041918dd204e20c1c6e900ee1a9410e87fd027203045664139a88601da064c21d1d9902263789515067e01dca7080890c36027c46385df192d02fe30d809e8173538403b40898172060c03b94e1071a545493d8fcf067e1aac044861b013e2c842fa8123193a2d6c9f7819081730e0c03bc07701b202e404f807700c602f403b40b980ee02f404280bf067e032417c807700da02e404384c3042e04e443190fd1776094c5d741398f8e51ea064c07700da02fc05c833f010e130c10b8233166a2d8c3cf866f21f902fe03b806d0b4202fc0648ba30dee0032064c60f0d4e2aa203bcaf9074e04e462081d5067e076465480c9013e077c64481970562275465081dd00ee102441641df8192027c57c834308523222064caf903b232a409c8c4103aa0cfc03980c91912084421482f519421adc4bc41d9874e1e341b2419190ba21a209ccaf903062ee40ea833f076a30041dd8ca90d72003409c8ca110d2216c3d594e68273060c5dc813916c20eec65483b51802105404f94350f523e142e18fec82730ed4600871903aa2a4c04f8123053a0eec65486b903aa060c5dc8323067e263c2c58139194218940c893b903fa0b5c44d8284827304e42ca87d883ab01e4644405980b209020e5c3392031021e009808683934f6401d41c580262bba0ded39106fa003a087c10f14ee0714623806d177a201460494e70f521eac7c287c103790716087838d038a1a2c58041c5821e01b41c6871316020eb40f88921065232b418288c7042a0ef43f8410f821e162a0dec99b195a004c6608fed07ae4fc425383d501ee070416a8194821f32b40878b0083630e9448f41ad8d2e3ca200bc017279506ae00b9022834f005ca0e419d802e1c92026c0170099065600b8810831b005c1434187802e07ea08cc0170231060600b902482f7005ca5d4179802e4a820bac0170ea9031e00b80c68253005c80640a7825236d2043c6f500ff05bc03f8087014e338ca90833e814f05bc1bf861702de01fc043808506ca54844e48be70e16417c5888807125e029c1a38630810f021c0ba837f01b105d62cb8cce810f1a9c30d8085069e2c3a03fc16f00fe23bc0b7807f010e17944d9870d00da0e9430f90c10d1e0f24584842d0496201c0f783fc810f05bc0ba807f010e429466885df041e162a043c16f02ea01fc0bc8cdf010e33440bd8587162202c40c09433078e30620c0c7af102e27d42d3417b82ea085c0bd8b110c3e01b41d983db0162152c16e870d175212349e3828f07fa412a0bdc175042e0b2c588408780e62c4203fc16f02ea05ec03f8c8918ae0604a4e93e519be162c311858b19be162404388270be6119c5204087810e2dd20c0c17516ea315c0bc8cd1078e468c60c407f82de05ec0bc8181030e0f1c2f280d900fe313c60882f90bc6332caf98243031744bca4c418782f20d9461b82f9017a130c2d68bf883032d642f2807f16d905ee1dd816e82f301b40ba8bcd175e01b42f285e3178a4f945e34175aa420d9430d891f074e2bba0b7c175191605bc4e78cd282eb05d46738531191501fe210807e82eb01b45438bcf0dee02f460d416f82de165c673416f8d4a2c4c38887c482ab055425384991edd05567b6849b1ee5051e0a382a3054a36620a3cd7f05423602094c4dd1a8502bea66813e813b40ec1a890f0811f584405e863e811b02347aa86731ed10236336866f1ea50226044808d070649c4185808f10624ab2047c08f1c46082c13382c2811f040c418856a811b1c4c4f14089870649c418582ea80d70b7c7bd837880b72cb45948625166100c6044805b14c201ac0188a210bfe0d0c547403180b62984046806d14420eac0f88030811b016c530808d2a2a2a7a046c089151e01ac54e821700da00b4335808d068a1ebc40b921d082e003401a87b30b0e016c53083b514aa0c8c4df868d14f502360368089151e01ac1a196108113016c57a8a6080d728842148a8480b72a1402d80131545016e510805b151e01e454f821114f61adc0358429153901ae1d393bb00ed016e03c8a21153e1bd40398429146210ec10882f914f6015635b92ce809704fc018c0b129c9005e03580bd00aa01ac01885e307b202240468017041e4f944734017802e02340448055214a241200bc06b002e016c025808d0986085c044803110b601549f886210cde3dd487e816e811b0224018806b00b6012c2f183d90bca216c02a88f5041e55dca1b89e0811300c400b804b010f1f04a3d405b8062012c3e08055002e061c4a090a528f62372018c031010e00c4042894c8063012c42d88470f8201ac00b8f7f0a3e00c47f6854707ae07742bd403180d6015404483d90bc2016c018837f13c100c600b805507a600c402a808f011a0dfc482408f80aa0dfc0c0408d80d60234261405b80d602241ec85e100aa01b44eb805b214a4de447f808d842e023a044c06b00961edc02a8089140e01b4af9805b04865262044c0550c1a1e4ca7e89050302055404289e0810f01ac03189408097012c0358089010e165c4d84089809601cc45f808782f60152025c04b015e04a404480170f2e02348c9822b04720154043809d138211e44b58d0511a10276a9a8079117d012e04e8797002e01ac044808d02524dfc8c9806d122e01e4025412991e2015421488a4813b)) (q (ReplayFast.packedGroup 6 0x24c083800d0d4e1a3c37786e701ca00944d68089029636dc6d9815d07de0174aa88d351ad2356408a812b08e636c2049c1070d221a5437386a50dda0fc40968095012e53540908092812f09a404a86910d1e07a404b80050bb2110440340978d4a0fc409683c70d4a025c2c58269012a07a41f8812d06ba09d413780d501a6034468a85bd0b76030469489450a35034e6be85bd0b7636140698d8a81a303d472087330e7a409c3f780d081ab364c2de85bb1b823734069c2e3096219a2068c4b50926031424d89450a364c646cb40978d4a0fc405e812c812b0fc408391528127201c01281f3063d022634886ed2c35009607080d10265003601283b5001901ae04a8d58804b0224006831704d2006c012806b1a36098c6c1804101260ee484040938b6e13942238daf06ce36ca044c0250d221a3c091800d0d2a1bbc044883f119d022600686e703d6157c2bf406b801a0c5c012869104d609d4a539547008e4ab4a7c40478d4e1bbc37386a50dda1aa40b2400d81a6437c012800d0dce011c1e680d8808f0094069800d061e0c6c00d83070d22504c37694fd00d6360c33585b709ca0bc435386a50d52024c0238bd70bce33e440d86b90eae409c89d886b01124acc6ac8d712a9e02da023c6a50d52011c5b8406b804a1a4413194a700ed011e02386ef0dce1a9437686a9006204d404b8076808f1a943548b9f17da1ae44e292ce801b00341c389a3004a16dc2728691000a0c7c082810100ee110ca53826904c636cc68d8d351b0636bc0238366800b1a443478004801b034c01286ef0dce1a9437686a92c1603540e681d303ae076c99c8443025a35c46ac800d02d6275403540d5860226a42b683d081a7035407080d30dce21ac0ed857e81bf1a9c35286a9011e34e206ac0250d221a3c06f80d5000b038c00240df804a1a4434786ef0d52037c083825d03ea20e40728123888e176206fc6e70b0215fc012825d0d221a3c27e85d881af197c05cce631b7101ae09f815c804b0094035830500360f8c35286a7029600ec37786e70dda1aa404bc15d0c5a04fa04acd1b02e235c2035c095004a006c35386a50d2600ec0d7852b00d62d1c04b830d060223ca04bc3c30dce0932035c52b00d6009400d86910d1e1a9437686a90d2604b40538e4f027e10fc316851b29aa39946dc4095804a1a9c35281c880d7006c06c86910dda535401286a70d4a00ec31688fa804b006c012806b128a035c0af933880d7009404b810500d61b9c3528275024636bc00185bd0b1604cc06c402581be025c082806b0d4e1bbc37386a50dda1aa413a80b9004a03f40ad809502c5009634786e70dda1a4c2af93390a2e1d4422b80250acd02fe079862d00ed02e6347869528f9025e18c806b0d4a025c00d858b006202e410b827d21be02fc68a8041024a04e44a2815f89623af209cc0e102be355443581711ad9049627286931b1e25246c980f5135e36442568ce1128902fe18c806b0d4a025c00d858b006202e410b827d21be0dac05f41238a0a144a060cd1f096234a205fc6a5012e162c2dd85bd0636006c05f8dc70dca4ce205fc6e70dda19dc03583190d4a025c00d858b006202e410b827d21be0c6c258837281730c3c05c90df04de344c6be85bd0b7636146c584b1128a057c6a98171039a35aa05cc6a70dde1b9c37686a904fa346c00184770b7a40e46d780a7133e057204bc06b06320c6c352830f0d4e1bbc37386ed0d523af400d80bd01b204b4322827d08ee40e40ae89810c7d022635386a518c24b3c67c406b86321a543778089010e01aa04ac6ef02c23ab40708436811309a4187826b0d4a346c1318d8300820c6c04484e504aa02f42c5809502be14146d785b91b721d4c6d98db101ea26ba04ac6a5017a00c400d86950dde1b9c37686a91ab205b40b8815d1ae204fc0e6819f02665152044c01b117901de036807701121a9404b89f9012a2bcc05c8097811201dc04b80a315b9025e03b800d087a025c05f80770e2204d406088b901ba510c56640e7826a037619183410f56027e3e0809f07ad025e05f812300ee1c4404480e70d86480c7f182f50a3e003404b8365180604d426080dd0a8e01fca108afa812f01dc36187110dbe480c04492fd012e49e2073c095193a004c64140bf811201dc0518aba813f1edc3e0885b1f9a3f9407383d51fda4fc416d80f70a9206aa04ac09f012a030457d409f83b2071204ac095011201dc04f80a31555027e04481b100ed025609280bf067e027c37a85df01290496036809f1726048e4028076817f027c0448077289646fc1d38acc813f049405f809f0246161403686b52a2a2e8ca1a83230f5e1ea4393881709ae14d2092c0bf013e01b404480770d4a177c19f812527e2216c3d5943517c5049603b80bf013e177c19f800d0e1e022431085bb0cf20bc41ea85fb0f8502fe35a8085067e189ca6780bf15ba030603b8089014502fe03b942b011301dc044833f0de24772044c06d0322030409280bf01822e4c04480c11746168450d94ed05f2187c59a41258c22068a060c0bf0b420d9409286e900ee1a940608afa824b02243748125030604e45f741838112049430b833f0c2230f431285870c3e2d3419186b9286a1ebc3d4882b1f0a1c9c2f994b9097e119c2a38524824b01dc378812523ba0cfa092c61f0306) (q (ReplayFast.packedGroup 6 0x17e02b846500ed017600a86731a45015e69180150ce6015c691801501f6007c685806100ba002468a82d305fa1e843a080a080bb1a9c14e82a10ac2345a02bc0571a46120c6908495002a002468a82d30ce6561a02bc483003e018435386ed0d520a7414b84771a46005435490391a1a19cc06c9600803f002402e4015800a3464b1b800900ee007c00a812f04f61a9401880870d5200b40028d9f0d4e1a4410b80350ba202f4a538c0f132a176a00ac0051a3258dc00f8015000a03a46994015800a3464b1b80051a82007c35386a50d52023c00280150e721de4399876900ae355c0028e131ade06849028d6680af00146cf9355000a367c02f8cbe803f005439a8741000a367c00f8d4102ee05b46b78d5726aa015c02fc0ff0279015e0028d410d4e1bbc35286a9036e023a00fc005003e44f4699401f8d5204fc00294cb0352046c6b781711aad005600286a70d52456c750807b1b0234cc01f8d411b3e056404e400d801200146918d931b4e361cb1b81572c5d002600480050d4e1a94354800d1b4e007c0498095012e026c10e829f19ea366c17c8f7b07023182006c00500e2002400a80950136003414e806b00be1a9c35286a9006a052c69e902d00ae05046b5811b02e2354a02fc0930d521a9c352801f043a33d433980bf06da017c05c8034817f001404986a50d4e1aa400f821d19ea19cc3368dab05da098401980050d4e1a94354814b2996350204dc015000a0024006809a817300146a08d571ca606a40b88d6e8137005400280090dde1bb416286a70d4a024c7f54095802a00141404059818a12da00ac009012a09940498203002a0f1c35286a70d521bbc1cd809b052601640a2409b8d4a035a00ac2650d4a024c12c86910dda0f1c5f580150171025610180091c4501c603882651a3501c600480930d4a1a9c0028d191a4619cc67a86a90dde1bb46898fd7058a00361b48f7a80130034002800904ca367a006c00d000a002468c8da70b6e3604720873b05022084068400d800a002468c8da700ee03d42db86ef0dda19b46d585cf1b46117c00682651b023904020873522f21d046d284831a660b34038806b013501c630082e4801b00146cf80098b6e01c4004866f0ce637342e78dc100ee117c0029637012e01048ad91790e6a37243a084832c55002603885b7012a0b54006826501a20014b1b85b71036208c3e8873d00f6456c00480971b1620cc2e78d84801b025416a85b700e2097412d8db3001a36e440d88230b9e1f4439e8daf1c76002441940958b6e01c4352825704ba096c35480ef000a58dc3538095012e02bc140800d103e208c3d1873d05fa38ec750829d007e06f2006c01b0b6e1a3c37386ed0bd217ac04380d9017e03cc4d68807125e00341ee854710ae2a82057c0052c6e1a9405780d18bd617a4060c6a90ba102be40f87a305fe0f4c09640979b0e09946d94095808245bc971873b043a158a038c07704ba1a943548d230ce603bc2db82430d4e025403880871ece025c61086db07be211204bc34b21be346a038cd251a4619cc00286a70dde1a9437686a90bd633d440d87d11a36099468980711fae114c1668d1f0906570469040958d4a147ca59866681271a443768087017a036430483e88113177c0a1407d8b4a35aa038cd130b4a3472035c005028e34cc696829f1a610176002827a809716f42c5402b9a8e16f469f402980960272012c2d31cba45ba002c0772c160012006c06b0055001600686a70d4a1aa402e800504ea0094014813f011e34ec68681710e56037a014c05d000a09d4012800d0dda1aa40388d11005252fc687807d02fd00a6002827504d201c468a805d004a0034348868f0dde1b9c3548cbf036a4ff401481011a1e15fc04486e50ba9022635386a50d52450468f85bd0b16043c05e85d1029a3072038c05d000a0094137800d00e235ac04480291aa2024c6b2809501ea35da04ac115038643a48ad40938d521bb403e40898dde34ec0d9816d297e3542038c05d000a009400686ef02e205dc03881b3297e34e2038c05d000a00940b880f104de003437686a90052354c8ad87330ed201c403ec11d034a383a038c6ef0d5253346a7810b267900a637786a9297e0f3a012c6a5006209a435386910d1e1bb405e80d921be0c6418b80350baa0ee4315400580ba35c400281bb004a346c078802900d7346c6b886ef0dce1bb4354806b02ee07440ae811b015d009635286a9001a1a9c348868f04d609c40018d83004a36bc2de85d90b16043c03888c1005a168c54440718d4e1bbc352858b021e25d405e8db5008e01c422c8d591b5a05342d28c1c804b1b9c22b83dd1b690016352805d001a001403e802b020a09ac00180250b1602540444025801a0174002807d00561a9c34886e70dda02f406c816729aa356472f8025029d01f635386e70d4a00c401a80d9063604ca002c05d0d4a35c400680051a3600ac078803100fa02f439c81670ef2384c6ac4005800a1a44347826b2a12397a015cd710dde1b9c3768d1b00d605dc015815c80bb1a44347810701260734044805d0b6e11046d785d915ce098c13584ad1b06346c6d984391b61017608380930d4a073402e80d90112124c2c580950006098c1358d831a3655746d940958b7a16ec6d784b11b71022617080e480bb1a4437694d50d4a) (ReplayFast.packedGroup 6 0x2b9c00a84590a5615cc01a8029006219bc00b80211ae500c600286a70d4a355c6d1814f005716e42c540178052001c00b8d591aba357c136850d1aa9005e35286a7006a053c00b858b0b7236ea014c003000e00146d58dcd1ac636e46bd8dc701f6125c0df826d2b96365a010c0071aee35d46b8849707f616e4139807d1c51005e033866f05aa03dc0df819d1b82126c00b401580062b9c00286ed0dce19e435386a50075003e00680070dda115c9c195f70911003600a8e8d0006001c348868f0dce00840079339001a1754223823f0afe097412d826d100e011a006c00d0dda27cc24440218006001400384571b46371c6ae8dc51b82055433782d500ce071c00b4015800610ac99c8ae7002a37446b08dcf09de16e40874015800e10ac99c800f08b21b9c2bf80150856000c57393390d1e1b9c38380070d4a09b44a4858b1bb21b6c426872d006d005600180051b7235646db8db31b5a367c16a81c701f60672007c6a50a65000e003800304e601dc0038015000a1b9c376867f08b2115c001800f0d4e1a4434786a5064e052a00ac00f002a000c00286a70d221a3c37386a50dda19fc01085d9029500861368006802b003c03b8015000e115400f84df000a1b9c376867f002a36846de86732c01007e00286e70dda19fc35386a51b5200a46c4400f80ee00540018007000a1a9c37386a50dda003c136801f1b52362401084550cfe00a66e58dbf0ce6169467a40219b2a1a4434786a51b861764025401f801e001c03b84590dda0084354813f003e00960d48490803f1b9c00f857e8043001c001826d00ee0054348868f0d4a352c22b8459064e00ac2c5400f8a3e01dc00380050dde1a9437686a900420b34007813f0372020c012856503d201ac05d8e8c804b01dc00386ef0d52020cada8033027e20e49fe80510a3e1a3c37284ca801f1bb400286ef00420b3403b80150006001c35386910d4a003c2b2826d2162529c7f540218d4a005401880050d4e1bb40108025005234f46a085a5216233d43398d488053147c37386a9027e01bc00f857c804b001c3548d4500de03f46b981731ab50086003800304da147c03b80150d221a3c37386a50d5211542ec858b0b0201bc015400f800a34f46a082a5001d0056001801503ba00840148087000e01d435386a9017a17440128a9117b2309409a81850ece5172014c02912b900de0038fa7000e077403a80050d4e1a4434786e70d4a1bb422b867f064e052c0c280348053008400180258a3e02f48e690de8043001c00a81030c421bb42a381cf00421cc406c862b0bf1008600180870d4e1aa401085d10f0d008600286ef0dda000c003801504e6040c0e780bb058a021c35386a9004236a46c48d9d053e17445be40218ae6005603b8015000e006c04186e4803f172400340158dce15fa006c0070d4e587a001c077000a367c6d980fb0012001c35386a50ce6003422b84591b5e36b424b850d0976000c3f48267208a360c23685a50b6e024c67a400d8036001c37385810af2040c3724007800e00260029644800f015c0038049002a002400686730d4e1b9c3528d7702ee19bc018808701820f745ca8a90801b002402b8007002a1a9c354801f0ce6352409f842d0139002602b8049002a002435286a9004a364c0068d49027e00a40d48d87044234da006c00d0d4e1a940a5400d801200946c98057009200542db800d005200846a44029800a58dc35386a9027e02740d4829d00a634da012c0070ce60052010c6a70d4a1aa401f802506ba04b40f8863e800f0014004827f00421a9435480ef000a0124b1b801500121a9c01b82d300520f4c1c082ff045e1e8c19187370f0a456c03d8007007e010cb1693f90d7a1ea43da836320d635ac69d8d73027e0a3c04e4029802a00240248021006e437c1ae80cd007a010435386ef0d5235ac05e9601005234ea020c35d05a6019403b818d106a02f435286e7006205f42c0852b198e338c260801310c2342201ec35d1aee20d41b58d5e806f0014b1b8d931ada00f401b807b0e661d5c35286a901de437c1ae836b1aaa06fc0b8883d13de00c40a885210d62045c7ff403d87a600dc03d873b0e7a1e943f7805905fd00de35386a9007e00f40208d3f1a5e35f409f803713aa0272010c05707ca0014004827b00ae0024353802100ba0a7486f809d017a580469f405d80ae00240108005009258dc35490df017a580469f813f035234bc029c03d23fe3a82010c057000a0124b1b801505a6008417e87a30e6e1e140298660804300541698057042e077435286a901de0124353829d004211dc02e8cf500be40ecb0083451a921ebc40b850d1a8e01842f588df049d018603b85b70b7614d46a684170b9a14ac232405f8d4a015c1ae812c80bb0b4c3538087017a02bc06085bb18be33dc7bb8c2080af0014004827e8093348c0248d2909360182024c05700ee119469180091a2a01a400a82d300ae347402e805f1a1a1aa409f80491a4e346c00286a70dda09ec04e857308c6029429740619a36017c686805d002a002468a82d31a4603ec3539587096e0a743f487ed013a1e143d28d1305fe166c1e9805386ba437a024c499031a34440d48d0b0092014a02fc6a50d520174077805f0a3e58040438061172a002435386910d1e1a9431080718baa052a030c1351541)))) (q (q (ReplayFast.packedGroup 6 0x4bc7f3834118461a24190839f050601641b9847b1fd2314c6784059874e065c7ed4057875a1c64020806d062207c41d681f919a1014e1cf8fdb0721014608f8a2a8097001c02580791891012e03b8051188a012ca4085df021d014656f80b300972b7c0088c4a8093520408740038006540a023c00313f1010e00187c48083000c867403f8006382a01ec003155100de00190c0806b000c46d4031800618f2014c0031031009e0018946804b000c37940178d7e390a008c0d9001f10a40034009894e06aa003c077000e1b740038025000e20c4003853113a25204388801100fe1bd400489a1001e0e4c098400f801e174a004c00918a2177c62a40118012001c0138c4e801301b4004800700222f1405980168023004400b80310685003e222938e8013001c388803d001e00a4004400f800e1c4401a803d006e01fc09a94e7016e1eac00d80690f8214b406e83d505f2003a01ec03700fe001c3888041008601dc298803f0dc200f2021c007290201da020c007008214c403b404180fe00dc0038711007e01dc1038213127e1fe43c59396807f006ca1a403d8b42426a004c009182100ee19187ac806f01fc0088009168623b401a80072406039c5b2403580fe004400b80350bde0d0c01a80111452002453e8a4d010a509c5414035950200c600380170c22028a015c0f70329009629889ce8023049c0034009900a001e001802500220364015801100da00840038c55199e26f45e5800916e6087405e8c1700fe423487e879f207a536c17982f7038e13a425381948013001c4e180170156001c0108ccf00c60042003c011004201b401580bd0bca178c6278c11178a01fc66586b3064616540038b6d05f251ec0c592cf0f861efc121862110921ee47c292530db611a46554007802202f4015807f0dea002410b802100da021c0b7803100221ab405e85e518222f14003943280630044010802b0bca313a015c01101b2000c4f88016805351a400b40118006004467180258c2e3cac00b40119392005c0088cd100e6186c01293ad0052107c4439449018500a60128017002233449d6807300521a7c2c88593018500a600891fd19a100960088cd10043527403b401180ee00d401086e9002e0e9c015879713920044801879d004a4bd45ba83f7013202b40148c5723261d2c141888706aa0dcc37e40298006008437489f9002d009600b8011004a4bd45ba4025806a008437480110f3a008437480170022400c01a802b0f2e272444e8c570bbe12442c580992bfa0a0c8c94011806a008400b83a71392108c20d85df110e162c008803b007a0edc1cd80250c423d3c24180290ad100960018025084600d42ef858b1392106c4438017006e2dd401d803d076e16c465886b700221be443187c70062042444e403d8b2a005c1d3839f2262064ca0f88a0807700ac4098035082e177c2c5803716ea004400b89c90846106c44380210dd20e9c2d08025042e15842d395fd06aa1a0432a80e510c604243e38030806f00442ca801713920e9c058806d01d61014a724035802e00ac413802519be0d0c2c386250be6119c125402b800600ac5ba87c1002e008437489f9006351ec62b402b8f82005c1d980b10c3e00ac16482f106160f5462b402b8c3e005c058807701121f040128283052603e466f85872bb220a440a84910c3e005c05889c9082e108c20d85a70072085c0c983db27822754178944718ad00a61d38f8d0f363f6a012c16f0e1a008600180170f8a51a4668401b8f521eac7c287c11fda3c841eb4017942e006c09a8021002e193c03b8b09010a29049f28527161e119c58585db230e085c9bc8b0c8043005c05e80f2802f0084588807f00ee01b455e8aad002e2c3c042820729be2c2456780c915f9005e03f807729022c2c35a801715c2189ca674021824e2c4200dc06d1579005e00b801b017a2c4200fc0032a79006e1c18017802e00545884017800627640798b08802b009c03b400f99560214657400d8f7a202c0ba817900d20d7a004c22901b1001e3d487ab1f0a1f045e486f8800b03dc0e081288007002428f8003001a1aa409f86e70dda00942c04003800e0034004851f0006001426e80a71a9a35140b4827304da34f444c8d3e801b001c03b800308aa2b9c004851f0d1e1a94349800d0a32137407e8d4d1a8e17e4015400d800e01dc001845515ce001437686e70cf2002435286670bfa2524136808c8013000c00286e70dda19e40048003000e1a9c348868f0d4a003400780fd1b6a352c1368070801f001c00a8273001d0056001800708ae2b9c35386ef0dce1a94376814b01fa0572007c003000e115c5738459000a1a9c352814b04da03f44a481691a7a425c6a2400d8012000c35386a5001a14cc2828ae70075003600180070d4e1a4434786a50029002600180070d4e1a4434786a5001e00340048015807617541368db4801b000c00286e70dda19e40078d61000a36a40018dd10d4e1a3c35286930cde00346e1851915ce16e42c5814f11990036006800f002a35e40e7800702061a9435480031ba200146d4866f01de006c03a86a708aa12bc0728017029600d46da818504e61d8c3b3801f0d0a495200bc0030d221a3caa240158006003c6e880051b52358403381bf030e372a007c00d0006001c00286a70dce1a94376800f0cf2) (q (ReplayFast.packedGroup 6 0xc8c00d807d00e61a5c7f28021021e47f4a0c8cba800318843fc8001002a189c3178c2d0b6e003c00c400180ee000403686270c4200843fc808b0d3200b45e0852309822b14a8c8547002100062dd8001064618dc0028fcd000e1edc3dc87ab0f8650cc01783d4800b00042c283230d6a0d843db883b0982002a000c0050002188431380650c5e0204037400b8042012a002c0010c4e18bc04280530c42183c00287a900461ed42c791b300d60c8c9f4809100b6002c02580750069002e2dd8016800b036ca1940018c5e189c000800506461ea418e87b500663f32002c0852866085c9bc94e71535000600083230c6a189c31b86b50c42001403485c1048a002c8d58033063a20bc7f3803b25a2539c27681368077000431086b50c6e189c31a800500660c74a19821b00d21704122800b23560c8c41784bf1fce0bc401d860b0a8e00449168b18807706fc8298119009900ce35a86370c6a000403485c1048a002c8d587c310ba0f5c1ea8fed05ee070419180331fce1ea439384ed032900ce0b581aa80170c8c3db872f0f721eac41d88630f8650cc7f381131fda0f5c1ea821b03820bdc0bd8181101213142a6400586463f343db87b90f561f0c1ea82f1245a539c54640018c5e189c3108001000a01940468046800b021402990a50079000619186270c6e1ad400280670002002c05a95ab207a1ee411187c30efe06241ea40058c4e0c8c31a86370d6a00142dd8fcc800b1cbc3dc88630f861bec1eb800507a9007e03d801e805f16140198219043e03dc017821d06461ae401d80692b5604ec3db84d9107500ee07b803303820c8c09480c7262a1de442d885d03c61eac3dc8906805f070419186b9094e4fc442d885d0f5620ec3dc8fe7235605ac01740338b0a0c8c35c94db1fda3f7c5b5860b0432087c42d81bf01ee1eac7f39053005f046402240098076536c81e879f21fa07040338008804700cc0178023056e0a64302400380a2000a009c01322a5023e08f8002811b1774001408ba4de000a044cc150005020ea40800280ff004c47c407d9fc6000a03dc711000501e6363800280eb1b1400140738d86000a038c013159501be0098c5c8097004c025406b802625a2032c01318bd017e0098a5a80bb004c509405b8026297a02cc013174d01560098ba480a7004c634404f80262e42024c01317e1011e0098b4e807b004c5a940398006480c024403780ee00a62988002804b000c3888f468043480c001401d800614c4a4080ca802b20140014013802a000a008c0270041001e19186b91c35000e00180070dd2018c308805e800f009c01b8007008e545a003c3a7007a001c0e5801d00221a84009839f00720b9c516401180b20172003c063074e001c34e869f0d2e00a2003c03d074e0044003805d0d42014a008c03d074e0094008802103b615d44e58055073e013c4434055874e3f6c43a4011807a018c1d386a1073e3f2ca2a8295076e201c00881b5090616ca01ec03d00b5007600e805500b900de1d3803680c701b4031405b80b6001e013800680c700c405883b3004e06dc4ea8575004226ac97a40078a82001a02ec543000d016e238800680b311e4003405588fa001a027c475000d00f62aa8006804f065c003401d899e001a009c4d1000d000e04b80130c3e422400183c50039000e02c801300aa03e430f802700ba00f404a8625012e4224008806310b6530402d80650d6e0ccc03592dd22ce000c0cd804e80c7187c41394d900ee0a0c7d182bb110e00e40cd8fc480b7017401e88690129015602c8011007a022404a403d8c8e004e02c80110142025c009805d00f2025401e83b500ea0be4031805b011201dc278805500d5018e0318059002200f4050809700f202541da807505f20874009861108f210347e883ed091a105c067809901da0ab41418689054d00f604b8079012a018c02c8011014208740378611013600f43fe807480df017404b8079012a0074312806300ba1e7c032406380da01ba02ec097002601ca02cc0970c3601dc210849100b2375c119833a809f066430f82311352022a00ecb7900ba01c4027808d0d72018c049801d00f6001c0cb8211068601e4008808f05f2104c96792d1013a18842a393e52342150434c83f2809f00740278006803b00740468063000e01b40d1809300ba01c403f821100fa13d406e401d8106001c0cb83b306660e7c1e1829114a211c44ea8fdb10fd0046008801c80b7004402d40a180222ad204ec0110b15026e008855c812f0044588409580222cb2049c01118d5023e0088d02811b00446174083802227f203fc01113ed01f60088cc480f700445c3407580222baa039c011166101c60088d0680df0044563406b80222c12032c01115b1018e0088b290622004438c8b2900bf00441a1946900390176008801319bd008629f8006801303dc16a80088023036401080110b2e11fc02e859700da4a3c10080bd15a10176036859700ba017c55f4061967a01da02fc02101b10176007806d021a068a02cc55325ba14ac2bd91cd0151015e1578006803b334458d8211003a004c67c401d99721adc1d3819713ba015c2a3938905ce016423d8807003901669c5846727120a0c0cb806d19e219249de8cf480af27741d3819700ae31840368bd70df6216c43187ab104e1f1c1eb81dd0366) (ReplayFast.packedGroup 4 0x5450891a3011d00160368005026a021c003802100ee022c34d835d003a002c00981cd074e009c03f400b811201da003c087000a0084003801516662e745d0804f02a60be40084007800a01ec018801502a5001600f800b000e00140368bd500f6010c562400b80da01dc0038005010e003c02a8b3917b20be4045800b00f2104c5cb400f8bbe002e0458029010601e45f08059004a2e62003c077035a022a002c015000e0014010804b0a46002c03883a700f60104842818f0091002e0318070800f002c0108005000e005419e813f1166568c0078ad100ae0822007c5df00ee020c5694007802a001c005800f05f2007c0108005002301ec01f834328d2307c6038978801f007c03d8005002a00fc1a194691689002e00280150016018c56b400b95ae01ec01f834328d23082003c087000a01ec00a8adb008651a46124005800a1ea4a734005800a0c8c3da80211fca012a002cfe70f521eac3da87c1000a001c0438fe70f520014291807709aa0084045803928321a5c7948cba800f09dc8d540059fce1ec43fa87a90f6a0c8c043807b004200142718683098256ac0058b070086001a005cfe70f561f043d487b51f0a46ac05b8fed27e2052425382db07aa00ac1eb4005810e105c26b80370009001ea348cba800b01ec7f387a90f6a))) (q (ReplayFast.packedGroup 3 0x4de40068a11141e509c50e400d80f651a2005c0610001001e002802114f213040438aa10d6e225c036802d0006000400a8a530646002404f8217022220ea001c005000201eca34805c8003001c043800500f6000c00080431521000e03d804300bd0006002806d005a001c000800300f6010c0028015149d000e03d801f0006468c01f8a2b284e2a2a000c007010e0014036802d1542000400a8a5280032a3402d8001025e002c1d980b1004e06da005ca8d00b628bc10e800880033f9c05b87a90f563e143da87c127e23fb48d583d507ae000425382d5038e03dc0d3800d165618e2003c00500da00b402e8a1f1432) (q (ReplayFast.packedGroup 1 0x438a80290839000600280870002000c03d94691445000e03d800300020014036802d002a001c10b800928d22842003c015000a000400180070016) (ReplayFast.packedGroup 0 0xee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36912 : (runProg 6 (evenMask 217) (s36912,get4 s36912 0) p36912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h42 h46 h52 h64 h76 h84 h93 h95 h102 h104 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z827 1),Z4723,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1677 1),(R Z5452 u36 36),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2761,Z6757,Z2761,Z2761⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4003 u36 36) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4879 u45 45) u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1956 102),(R (R Z5681 u36 36) u45 45),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z2939 57),Z6903,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4247,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),(R Z5024 u14 14),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨(R u95 Z3255 95),Z7275,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4494 u36 36),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1425 84),Z5305,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z6358,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R (R Z4749 u14 14) u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1750 102),Z5496,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2825,Z6799,Z2825,Z2825⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4046 u76 76),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1079,(R Z4902 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5703 u36 36),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7038,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4298,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5048 u14 14),Z1235,Z1235⟩,⟨(R u42 Z2245 42),Z6006,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3321,(R Z7482 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z680,Z4604,Z680,Z680⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5326,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R Z4795 u76 76),Z915,Z915⟩,⟨Z1797,(R Z5596 u36 36),Z1797,Z1797⟩,⟨Z2853,Z6828,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z314 7),(R Z4098 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R Z4947 u14 14),Z1121,Z1121⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5810,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z3045 121),(R Z7108 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4347,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5210 u36 36),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6126,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3373,(R Z7593 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R Z4639 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1586 95),Z5387,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨Z2626,(R Z6634 u104 104),Z2626,Z2626⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R Z4836 u76 76),Z969,Z969⟩,⟨(R Z1868 u116 116),Z5641,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2873,Z6884,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z331 71),Z4203,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z4983 u14 14) u45 45),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5834 u45 45),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3120,Z7204,Z3120,Z3120⟩⟩,⟨⟨(R Z540 u76 76),Z4450,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5256 u36 36),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u112 Z2435 112),Z6218,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3430,(R Z7747 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z775,Z4691,Z775,Z775⟩,⟨(R u95 Z1635 95),Z5411,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u52 Z2668 52),Z6724,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4730,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z5476,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2770 u125 125),Z6763,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4027 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u29 29),(R Z4889 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z5685 u36 36) u45 45),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4262,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1217,(R (R Z5030 u14 14) u45 45),Z1217,Z1217⟩,⟨Z2228,Z5872,Z2228,Z2228⟩,⟨(R u126 Z3291 126),(R Z7327 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R (R Z624 u14 14) u29 29) u45 45),(R Z4503 u36 36),(R (R (R Z624 u14 14) u29 29) u45 45),(R (R (R Z624 u14 14) u29 29) u45 45)⟩,⟨Z1433,Z5309,Z1433,Z1433⟩,⟨(R u57 Z2518 57),Z6386,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R (R Z4776 u45 45) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u106 106),Z5501,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2832,Z6806,Z2832,Z2832⟩⟩,⟨⟨(R u102 Z289 102),(R Z4058 u14 14),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4924 u14 14),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5707 u36 36),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7046,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5052 u14 14),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2267 u36 36) u48 48),Z6026,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3328,(R Z7512 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z689,Z4614,Z689,Z689⟩,⟨(R u126 Z1539 126),Z5348,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2596,Z6518,Z2596,Z2596⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R Z4801 u36 36) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1813,Z5622,Z1813,Z1813⟩,⟨Z2857,Z6838,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z318 71),(R Z4104 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R Z4951 u14 14),Z1126,Z1126⟩,⟨(R u121 Z2121 121),Z5815,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3055 121),(R Z7131 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z499,Z4352,Z499,Z499⟩,⟨Z1317,Z5219,Z1317,Z1317⟩,⟨Z2418,(R Z6150 u104 104),Z2418,Z2418⟩,⟨Z3380,Z7622,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),(R Z4644 u45 45),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R Z5393 u45 45),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨Z2655,(R Z6654 u104 104),Z2655,Z2655⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z4843 u36 36) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1893 u38 38) u45 45),Z5647,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2877,Z6888,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z335 7),Z4218,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z4988 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z5854,Z2196,Z2196⟩,⟨(R u126 Z3201 126),(R Z7222 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z545,Z4460,Z545,Z545⟩,⟨(R u95 Z1372 95),Z5282,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2440,(R Z6254 u28 28),Z2440,Z2440⟩,⟨Z3441,(R (R Z7762 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u112 Z788 112),Z4699,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u95 Z1641 95),Z5415,(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨(R u52 (R (R Z2689 u20 20) u36 36) 52),Z6731,(R u52 (R (R Z2689 u20 20) u36 36) 52),(R u52 (R (R Z2689 u20 20) u36 36) 52)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z4736 u14 14) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5482 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6768,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4032 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1054 93),(R Z4893 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z5695 u36 36),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u121 Z2951 121),(R Z6949 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4267 u36 36),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1222,(R (R Z5034 u14 14) u45 45),Z1222,Z1222⟩,⟨Z2234,Z5970,Z2234,Z2234⟩,⟨(R u126 (R u112 Z3302 112) 126),(R Z7439 u104 104),(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨Z629,(R Z4510 u36 36),Z629,Z629⟩,⟨(R u95 (R u93 Z1475 93) 95),Z5314,(R u95 (R u93 Z1475 93) 95),(R u95 (R u93 Z1475 93) 95)⟩,⟨(R u121 Z2541 121),Z6426,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R Z4782 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1787 u36 36),Z5506,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2839,Z6812,Z2839,Z2839⟩⟩,⟨⟨(R u102 Z293 102),(R Z4063 u14 14),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1105,(R Z4933 u14 14),Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z5794 u45 45),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z7069,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u42 Z444 42),Z4311,(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u121 Z1271 121),(R Z5056 u14 14),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2285 112),Z6054,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,(R Z7530 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z700 u110 110),(R Z4627 u45 45),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1545 126),(R Z5357 u36 36),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2610 u116 116),(R Z6546 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z4808 u76 76),Z943,Z943⟩,⟨Z1817,(R Z5627 u45 45),Z1817,Z1817⟩,⟨Z2862,(R (R Z6843 u28 28) u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z322 71),(R Z4111 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z4960 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z5826 u45 45),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z7136 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,Z4362,Z514,Z514⟩,⟨Z1328,Z5243,Z1328,Z1328⟩,⟨(R Z2427 u45 45),Z6174,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3386,(R Z7690 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z4675,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1604 95),Z5403,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2659,Z6698,Z2659,Z2659⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3976 u14 14) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4847 u36 36) u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1899 102),Z5652,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2888,Z6893,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),(R Z4223 u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R (R Z4996 u14 14) u36 36),Z1182,Z1182⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,⟨(R u126 Z3208 126),(R Z7249 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z551,Z4466,Z551,Z551⟩,⟨(R u95 Z1379 95),(R Z5288 u45 45),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u112 Z2486 112),(R Z6310 u28 28),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3449,Z7829,Z3449,Z3449⟩⟩,⟨⟨(R u112 Z800 112),Z4706,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1649,Z5437,Z1649,Z1649⟩,⟨Z2735,Z6741,Z2735,Z2735⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R (R Z4745 u14 14) u76 76),Z873,Z873⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5486 u45 45),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u126 Z2813 126),Z6789,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z247,(R Z4038 u76 76),Z247,Z247⟩,⟨(R u93 Z1067 93),(R Z4897 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1986 7),(R Z5699 u36 36),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4289,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1226 84),(R Z5044 u14 14),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2239,Z5986,Z2239,Z2239⟩,⟨(R u126 (R u112 Z3306 112) 126),(R (R Z7448 u28 28) u104 104),(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4600,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u95 (R u93 Z1485 93) 95),Z5322,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R u121 Z2548 121),Z6450,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R Z4790 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1792,(R Z5592 u36 36),Z1792,Z1792⟩,⟨Z2848,(R Z6819 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4073 u14 14) u36 36),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1112,(R Z4939 u14 14),Z1112,Z1112⟩,⟨(R (R Z2054 u38 38) u48 48),Z5805,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z3031 57),Z7076,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z483,(R Z4324 u36 36),Z483,Z483⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5202,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2336,Z6102,Z2336,Z2336⟩,⟨Z3355,(R Z7589 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z704 u110 110),(R Z4632 u45 45),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R Z5361 u36 36),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u52 Z2619 52),(R Z6566 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z4829 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1859,(R Z5631 u45 45),Z1859,Z1859⟩,⟨Z2866,Z6863,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z327 71),Z4191,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z4964 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5830 u45 45),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u52 Z3079 52),Z7195,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z519,Z4434,Z519,Z519⟩,⟨Z1339,(R (R Z5250 u36 36) u45 45),Z1339,Z1339⟩,⟨(R u112 Z2431 112),(R Z6194 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,Z7729,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),Z4686,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5407,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R Z2663 u116 116),Z6717,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3649⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3990 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4873 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1905 102),(R Z5676 u36 36),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2926 u116 116),Z6897,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4235,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,(R (R Z5000 u14 14) u36 36),Z1197,Z1197⟩,⟨Z2217,Z5862,Z2217,Z2217⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7253 u28 28),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z559,(R (R Z4482 u36 36) u45 45),Z559,Z559⟩,⟨Z1391,Z5298,Z1391,Z1391⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),Z6334,(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,⟨Z3472,Z7850,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z4714,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z5446 u36 36) u45 45),Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),Z6751,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4724,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5453 u36 36),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2766 u125 125),Z6758,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4014 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1023,(R (R Z4880 u45 45) u76 76),Z1023,Z1023⟩,⟨(R u102 Z1957 102),(R (R Z5682 u36 36) u45 45),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2940 57),Z6905,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4248,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,(R Z5026 u14 14),Z1212,Z1212⟩,⟨Z2223,Z5869,Z2223,Z2223⟩,⟨(R u95 Z3256 95),Z7289,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4496 u36 36),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1427,Z5306,Z1427,Z1427⟩,⟨Z2507,(R Z6362 u28 28),Z2507,Z2507⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R (R Z4750 u14 14) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1751 102),Z5497,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2826,Z6800,Z2826,Z2826⟩⟩,⟨⟨(R u102 Z286 102),(R Z4054 u14 14),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1082,(R Z4903 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5704 u36 36),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7040,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4299,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5049 u14 14),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2246 42),(R Z6010 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3322,(R Z7491 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z681,Z4609,Z681,Z681⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5340 u36 36),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u52 Z2564 52),Z6506,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z4796 u76 76),Z917,Z917⟩,⟨Z1799,(R Z5597 u36 36),Z1799,Z1799⟩,⟨Z2854,Z6832,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z315 7),(R Z4099 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,(R Z4948 u14 14),Z1123,Z1123⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5811,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z3046 121),(R Z7118 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z491 u106 106),Z4348,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5214 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6130 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3375,(R Z7594 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R Z4640 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5388,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨Z2632,Z6638,Z2632,Z2632⟩,Z3616⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u84 Z997 84),(R Z4837 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5642,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2874,Z6885,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z332 71),Z4204,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z4985 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5835 u45 45),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R Z3121 u116 116),Z7208,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z541 u76 76),Z4451,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5257 u36 36),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u112 Z2437 112),Z6230,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,(R Z7753 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4695,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u95 Z1637 95),Z5412,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u52 Z2671 52),Z6725,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),Z4731,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5478,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2771 u125 125),Z6765,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4028 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1050,(R Z4890 u76 76),Z1050,Z1050⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z5686 u36 36) u45 45),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u57 Z2947 57),Z6925,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4263,Z387,Z387⟩,⟨(R u84 Z1219 84),(R (R Z5031 u14 14) u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2230,Z5954,Z2230,Z2230⟩,⟨(R u126 Z3292 126),(R Z7358 u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4504 u36 36),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1435 84),Z5310,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2522 57),Z6398,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z4778 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨Z2833,Z6807,Z2833,Z2833⟩⟩,⟨⟨Z290,(R Z4059 u14 14),Z290,Z290⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4925 u14 14) u36 36),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5790 u45 45),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7047,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z4307,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z5053 u14 14),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2273 112),Z6030,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3333,Z7516,Z3333,Z3333⟩⟩,⟨⟨Z690,Z4616,Z690,Z690⟩,⟨(R u126 Z1541 126),Z5350,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2605,Z6530,Z2605,Z2605⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z4804 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1814,Z5623,Z1814,Z1814⟩,⟨Z2858,(R Z6840 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z319 71),(R Z4107 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,(R Z4953 u14 14),Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R Z5823 u45 45),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3056 121),(R (R Z7132 u28 28) u104 104),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z500,Z4358,Z500,Z500⟩,⟨Z1322,Z5220,Z1322,Z1322⟩,⟨Z2420,Z6154,Z2420,Z2420⟩,⟨Z3382,Z7629,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R Z4646 u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z5394 u45 45),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨Z2656,(R Z6674 u104 104),Z2656,Z2656⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4844 u36 36) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1894 u38 38),Z5648,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2878,Z6889,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),Z4220,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4989 u14 14),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨(R u126 Z3203 126),Z7227,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z547,Z4462,Z547,Z547⟩,⟨(R u95 Z1373 95),Z5283,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2441,Z6294,Z2441,Z2441⟩,⟨Z3443,Z7822,Z3443,Z3443⟩⟩,⟨⟨(R u112 Z794 112),Z4702,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u95 Z1642 95),Z5416,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R u52 (R (R Z2691 u20 20) u36 36) 52),Z6733,(R u52 (R (R Z2691 u20 20) u36 36) 52),(R u52 (R (R Z2691 u20 20) u36 36) 52)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z4738 u14 14) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5483 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),Z6772,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4034 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1058 93),(R Z4894 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1977,(R Z5696 u36 36),Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z6953,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4278,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1223,(R (R Z5035 u14 14) u45 45),Z1223,Z1223⟩,⟨Z2236,Z5974,Z2236,Z2236⟩,⟨(R u126 Z3303 126),Z7443,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4590 u45 45),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u95 (R u93 Z1476 93) 95),(R Z5315 u36 36),(R u95 (R u93 Z1476 93) 95),(R u95 (R u93 Z1476 93) 95)⟩,⟨(R u121 Z2542 121),(R Z6430 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R Z4784 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1788 u36 36),Z5507,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2840,Z6815,Z2840,Z2840⟩⟩,⟨⟨Z294,(R Z4064 u14 14),Z294,Z294⟩,⟨Z1106,(R Z4934 u14 14),Z1106,Z1106⟩,⟨(R u71 Z2023 71),(R Z5795 u45 45),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z7070,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u42 Z455 42),Z4319,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5193,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6058,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3351,(R Z7568 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z701 u110 110),(R Z4628 u45 45),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1546 126),(R Z5358 u36 36),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2611,(R (R Z6550 u28 28) u104 104),Z2611,Z2611⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z944 84),(R Z4810 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1846,(R Z5628 u45 45),Z1846,Z1846⟩,⟨Z2863,(R Z6844 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z324 71),(R Z4114 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z4961 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u106 106),(R Z5827 u45 45),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3060 121),Z7175,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z515,Z4363,Z515,Z515⟩,⟨Z1336,Z5244,Z1336,Z1336⟩,⟨(R u112 Z2428 112),Z6178,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3388,(R (R Z7692 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4679,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1606,Z5404,Z1606,Z1606⟩,⟨(R Z2660 u116 116),Z6713,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3984 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z4848 u36 36) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1900 102),(R (R Z5672 u36 36) u45 45),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u52 Z2897 52),Z6894,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4230,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,(R (R Z4997 u14 14) u36 36),Z1184,Z1184⟩,⟨Z2213,Z5859,Z2213,Z2213⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7250 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z553,(R Z4477 u36 36),Z553,Z553⟩,⟨(R u95 Z1384 95),(R Z5289 u45 45),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u112 Z2487 112),Z6318,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3469,Z7831,Z3469,Z3469⟩⟩,⟨⟨(R u112 Z804 112),Z4707,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1650,Z5440,Z1650,Z1650⟩,⟨(R (R Z2740 u54 54) u61 61),Z6744,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R (R Z4746 u14 14) u76 76),Z881,Z881⟩,⟨(R u102 Z1739 102),(R Z5487 u45 45),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6793,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4040 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1072,(R Z4898 u76 76),Z1072,Z1072⟩,⟨(R u7 Z1987 7),(R Z5700 u36 36),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6991,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4290,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5045 u14 14),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2240,(R Z5990 u28 28),Z2240,Z2240⟩,⟨Z3317,(R Z7449 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z644 93),Z4601,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u95 (R u93 Z1487 93) 95),Z5323,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u121 Z2550 121),(R Z6474 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z907,(R (R Z4791 u45 45) u76 76),Z907,Z907⟩,⟨Z1793,(R Z5593 u36 36),Z1793,Z1793⟩,⟨Z2850,Z6822,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4074 u14 14) u36 36),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R (R Z4940 u14 14) u36 36),Z1114,Z1114⟩,⟨(R (R Z2055 u36 36) u48 48),Z5806,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u57 Z3032 57),Z7078,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4334,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5203,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2339,Z6110,Z2339,Z2339⟩,⟨Z3357,(R Z7590 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z705,(R Z4635 u45 45),Z705,Z705⟩,⟨(R u95 (R u93 Z1583 93) 95),(R Z5362 u36 36),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u52 Z2620 52),Z6602,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R Z4832 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5638,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2868,Z6868,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z328 71),Z4194,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z4965 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5831 u45 45),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7198,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z532,(R Z4438 u45 45),Z532,Z532⟩,⟨Z1340,(R Z5253 u36 36),Z1340,Z1340⟩,⟨(R u112 Z2432 112),Z6202,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3425,(R Z7741 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4687,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5408,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2664 u116 116),Z6718,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3998 u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4874 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1911,(R Z5677 u36 36),Z1911,Z1911⟩,⟨(R Z2928 u104 104),Z6898,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z344 7),Z4236,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R (R Z5001 u14 14) u36 36),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2219,Z5864,Z2219,Z2219⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z7254 u28 28),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z561,(R (R Z4484 u36 36) u45 45),Z561,Z561⟩,⟨Z1421,Z5301,Z1421,Z1421⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z6346,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,Z3475⟩,⟨⟨(R u1 Z817 1),Z4715,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R Z5448 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2755,Z6752,Z2755,Z2755⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4726,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5473 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2767 u125 125),Z6760,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4018 u45 45) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1044 u29 29),(R (R Z4881 u45 45) u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1960 102),(R (R Z5683 u36 36) u45 45),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z2941 57),Z6906,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4251,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),(R Z5027 u14 14),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2224,Z5870,Z2224,Z2224⟩,⟨(R u95 Z3257 95),Z7294,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4501 u36 36),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1429 84),Z5307,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),Z6374,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u20 20),(R (R Z4772 u36 36) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1754,Z5498,Z1754,Z1754⟩,⟨Z2827,Z6803,Z2827,Z2827⟩⟩,⟨⟨Z287,(R Z4055 u14 14),Z287,Z287⟩,⟨Z1088,(R Z4921 u14 14),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5705 u36 36),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7041,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4300,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5050 u14 14),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2252,Z6014,Z2252,Z2252⟩,⟨Z3326,(R Z7502 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z683,Z4610,Z683,Z683⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5346,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u52 Z2576 52),Z6510,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z4797 u76 76),Z932,Z932⟩,⟨Z1805,Z5619,Z1805,Z1805⟩,⟨Z2855,Z6833,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z316 7),(R Z4102 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,(R Z4949 u14 14),Z1124,Z1124⟩,⟨(R u57 Z2097 57),Z5812,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3047 121),(R Z7129 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4350,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5216,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),Z6138,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,(R Z7596 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R Z4642 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 (R u93 Z1591 93) 95),(R Z5391 u45 45),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨Z2651,Z6642,Z2651,Z2651⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3895 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4840 u36 36) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5644,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2875,Z6886,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z333 71),(R Z4206 u36 36),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z4986 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R Z5836 u45 45),Z2189,Z2189⟩,⟨(R Z3123 u116 116),(R Z7217 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z543 u76 76),Z4452,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1365 u28 28),(R Z5277 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2438,Z6234,Z2438,Z2438⟩,⟨Z3437,(R Z7758 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4696,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u95 Z1638 95),Z5413,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u52 Z2677 52),(R Z6726 u104 104),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),Z4732,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z5479,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2800 126),Z6766,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1051 93),(R Z4891 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z5693 u36 36),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6926,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4264,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R (R Z5032 u14 14) u45 45),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2232,Z5958,Z2232,Z2232⟩,⟨(R u126 (R u112 Z3293 112) 126),(R Z7413 u28 28),(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩,⟨⟨Z626,(R Z4506 u36 36),Z626,Z626⟩,⟨(R u84 Z1438 84),Z5311,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),(R Z6410 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,(R Z4780 u76 76),Z897,Z897⟩,⟨Z1779,Z5503,Z1779,Z1779⟩,⟨Z2834,(R Z6808 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u102 Z291 102),(R Z4060 u14 14),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4929 u14 14) u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5791 u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z7049,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,Z4308,Z436,Z436⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5054 u14 14),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u112 Z2274 112),Z6046,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3337,Z7521,Z3337,Z3337⟩⟩,⟨⟨Z692,Z4618,Z692,Z692⟩,⟨(R u126 Z1542 126),(R Z5354 u36 36),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2607 u116 116),(R Z6538 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R (R Z4805 u45 45) u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1815,Z5624,Z1815,Z1815⟩,⟨Z2859,(R Z6841 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z320 71),(R Z4109 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,(R (R Z4954 u14 14) u36 36),Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R Z5824 u45 45),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3057 121),(R Z7133 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z503,Z4359,Z503,Z503⟩,⟨Z1325,(R Z5235 u36 36),Z1325,Z1325⟩,⟨(R (R Z2423 u45 45) u48 48),Z6166,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3384,Z7642,Z3384,Z3384⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4648 u45 45),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1597 95),(R Z5395 u45 45),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2657,(R Z6686 u104 104),Z2657,Z2657⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3974 u14 14) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4845 u36 36) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1895 u38 38) u45 45),Z5649,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u52 Z2884 52),Z6890,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4221 u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z4993 u14 14) u36 36),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2202,Z5856,Z2202,Z2202⟩,⟨(R u126 Z3204 126),(R Z7228 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z548,Z4463,Z548,Z548⟩,⟨Z1375,(R Z5286 u45 45),Z1375,Z1375⟩,⟨Z2444,Z6298,Z2444,Z2444⟩,⟨Z3445,(R Z7824 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z798,Z4703,Z798,Z798⟩,⟨Z1643,Z5417,Z1643,Z1643⟩,⟨(R u52 (R (R Z2692 u20 20) u36 36) 52),Z6735,(R u52 (R (R Z2692 u20 20) u36 36) 52),(R u52 (R (R Z2692 u20 20) u36 36) 52)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R (R (R Z4739 u14 14) u36 36) u76 76),Z859,Z859⟩,⟨Z1706,(R Z5484 u45 45),Z1706,Z1706⟩,⟨(R u126 Z2809 126),Z6773,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4035 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1060 93),(R Z4895 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1981 7),(R Z5697 u36 36),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6958,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4282 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R Z5042 u14 14),Z1224,Z1224⟩,⟨Z2237,Z5978,Z2237,Z2237⟩,⟨(R u126 (R u112 Z3304 112) 126),(R Z7445 u28 28),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨Z632,Z4598,Z632,Z632⟩,⟨(R u93 Z1481 93),(R Z5319 u45 45),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u121 Z2544 121),Z6434,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z4786 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1790 u36 36),(R Z5589 u36 36),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2842,Z6817,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z303 7),(R Z4070 u14 14),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1108,(R Z4935 u14 14),Z1108,Z1108⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z5802,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u57 Z3029 57),(R Z7072 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4320,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1276 121),(R Z5196 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,(R Z6062 u28 28),Z2332,Z2332⟩,⟨Z3352,(R Z7578 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z702 u110 110),(R Z4630 u45 45),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R Z5359 u36 36),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R Z2612 u116 116),(R Z6554 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R Z4811 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1848,(R Z5629 u45 45),Z1848,Z1848⟩,⟨Z2864,(R Z6845 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),(R Z4115 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z4962 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z5828 u45 45),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3069,Z7189,Z3069,Z3069⟩⟩,⟨⟨Z517,Z4364,Z517,Z517⟩,⟨Z1337,Z5245,Z1337,Z1337⟩,⟨(R u112 Z2429 112),Z6182,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3390,(R Z7696 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4682,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5405,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2661 u116 116),Z6714,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3645⟩⟩,⟨⟨⟨Z141,(R Z3986 u76 76),Z141,Z141⟩,⟨(R u84 Z1013 84),(R Z4870 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1902 102),(R Z5674 u36 36),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2913,Z6895,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z341 7),Z4231,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1191,(R (R Z4998 u14 14) u36 36),Z1191,Z1191⟩,⟨Z2215,Z5860,Z2215,Z2215⟩,⟨Z3211,(R Z7251 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z555,(R Z4478 u36 36),Z555,Z555⟩,⟨(R u95 Z1385 95),(R Z5290 u45 45),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u112 Z2490 112),Z6322,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3470,Z7839,Z3470,Z3470⟩⟩,⟨⟨(R Z805 u76 76),Z4711,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1652,Z5441,Z1652,Z1652⟩,⟨(R (R Z2741 u54 54) u61 61),Z6749,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R (R Z4747 u14 14) u76 76),Z882,Z882⟩,⟨Z1741,Z5494,Z1741,Z1741⟩,⟨(R u126 Z2816 126),Z6794,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4042 u76 76),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1076,(R Z4899 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5701 u36 36),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z6994 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4291,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R Z5046 u14 14),Z1228,Z1228⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨Z3318,(R Z7450 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z647,Z4602,Z647,Z647⟩,⟨(R u93 Z1490 93),Z5324,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2551 121),Z6478,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R Z4793 u76 76),Z908,Z908⟩,⟨Z1794,(R Z5594 u36 36),Z1794,Z1794⟩,⟨Z2851,Z6823,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z309 7),(R Z4086 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,(R (R Z4944 u14 14) u45 45),Z1118,Z1118⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z5808,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u57 Z3033 57),(R Z7085 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4338 u45 45),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1288,Z5204,Z1288,Z1288⟩,⟨(R (R Z2342 u110 110) u125 125),Z6114,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3359,(R Z7591 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),(R Z4637 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1584 95),Z5385,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u52 Z2623 52),(R Z6610 u104 104),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R Z4833 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1866 u104 104),Z5639,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2869,(R Z6869 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z329 71),Z4195,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R (R Z4979 u14 14) u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5832 u45 45),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R Z3118 u116 116),Z7202,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z535,Z4446,Z535,Z535⟩,⟨Z1341,(R Z5254 u36 36),Z1341,Z1341⟩,⟨(R u112 Z2433 112),Z6206,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3427,(R Z7744 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z758,Z4688,Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5409,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6719,Z2665,Z2665⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4001 u36 36) u76 76),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4877 u45 45) u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1914,(R Z5678 u36 36),Z1914,Z1914⟩,⟨(R (R Z2929 u104 104) u116 116),Z6900,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4239,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R (R Z5021 u14 14) u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2220,Z5866,Z2220,Z2220⟩,⟨(R u95 Z3246 95),(R Z7256 u28 28),(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨Z564,(R Z4490 u36 36),Z564,Z564⟩,⟨(R u84 Z1422 84),Z5302,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6350,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3489⟩,⟨⟨(R u1 Z823 1),Z4716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R Z5449 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2757,Z6753,Z2757,Z2757⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4727,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5475,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2769 u125 125),Z6761,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z194,(R Z4026 u76 76),Z194,Z194⟩,⟨Z1046,(R (R Z4882 u45 45) u76 76),Z1046,Z1046⟩,⟨(R u102 Z1969 102),(R (R Z5684 u36 36) u45 45),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2945 57),(R Z6907 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4254,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1215 84),(R Z5028 u14 14),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2226,Z5871,Z2226,Z2226⟩,⟨(R Z3258 u125 125),(R Z7322 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4502 u36 36),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u84 Z1431 84),Z5308,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2512 57),(R Z6382 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R Z4775 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1757 102),Z5500,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2830,Z6805,Z2830,Z2830⟩⟩,⟨⟨(R u102 Z288 102),(R Z4056 u14 14),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1097 u30 30),(R Z4922 u14 14),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),(R Z5706 u36 36),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4303,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z5051 u14 14),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2258 42),Z6018,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3327,Z7506,Z3327,Z3327⟩⟩,⟨⟨Z686,Z4612,Z686,Z686⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5347,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6514 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R Z4798 u76 76),Z935,Z935⟩,⟨Z1808,Z5620,Z1808,Z1808⟩,⟨Z2856,(R Z6834 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z317 7),(R Z4103 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,(R Z4950 u14 14),Z1125,Z1125⟩,⟨(R u57 Z2099 57),Z5814,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3048 121),(R Z7130 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,Z4351,Z493,Z493⟩,⟨Z1316,Z5218,Z1316,Z1316⟩,⟨Z2401,Z6142,Z2401,Z2401⟩,⟨Z3378,Z7612,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R Z4643 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z5392 u45 45),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2652,Z6650,Z2652,Z2652⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3899 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R (R (R Z4841 u36 36) u45 45) u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,Z5645,Z1871,Z1871⟩,⟨Z2876,Z6887,Z2876,Z2876⟩⟩,⟨⟨Z334,(R Z4207 u36 36),Z334,Z334⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4987 u14 14),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2194,(R Z5837 u45 45),Z2194,Z2194⟩,⟨(R u126 Z3200 126),Z7220,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4458,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5281,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2439,Z6250,Z2439,Z2439⟩,⟨Z3439,(R (R Z7759 u28 28) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R Z783 u48 48),Z4698,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u95 Z1640 95),Z5414,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6730,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4734 u14 14) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z5480,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2803 126),Z6767,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4031 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R Z4892 u76 76),Z1053,Z1053⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5694 u36 36),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2949 121),Z6929,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4266 u36 36),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R (R Z5033 u14 14) u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2233,Z5962,Z2233,Z2233⟩,⟨(R u126 Z3301 126),(R Z7418 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4508 u36 36),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1443 u76 76),Z5312,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 Z2538 121),Z6422,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R Z4781 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1782,Z5504,Z1782,Z1782⟩,⟨Z2836,Z6811,Z2836,Z2836⟩⟩,⟨⟨(R u102 Z292 102),(R Z4062 u14 14),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1103,(R Z4931 u14 14),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z5793 u45 45),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R Z7058 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z4310,Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z5055 u14 14),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2276,Z6050,Z2276,Z2276⟩,⟨Z3339,(R Z7524 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z695,(R Z4626 u45 45),Z695,Z695⟩,⟨(R u126 Z1544 126),(R (R Z5355 u36 36) u45 45),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2608 u116 116),(R Z6542 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R Z4807 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1816,(R Z5626 u45 45),Z1816,Z1816⟩,⟨Z2860,(R Z6842 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z321 71),(R Z4110 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z4958 u14 14) u45 45),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z5825 u45 45),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),(R Z7134 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z512,Z4360,Z512,Z512⟩,⟨Z1326,Z5241,Z1326,Z1326⟩,⟨(R Z2426 u48 48),Z6170,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3385,(R Z7645 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),Z4674,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1598 95),(R Z5396 u45 45),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2658,Z6690,Z2658,Z2658⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3975 u14 14) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4846 u36 36) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1898 102),Z5650,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u52 Z2885 52),(R Z6891 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4222 u45 45),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R (R Z4994 u14 14) u36 36) u45 45),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2207,Z5857,Z2207,Z2207⟩,⟨(R u126 Z3206 126),(R Z7238 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z550,Z4464,Z550,Z550⟩,⟨(R u95 Z1378 95),(R Z5287 u45 45),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2453,Z6306,Z2453,Z2453⟩,⟨Z3446,(R Z7826 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u112 Z799 112),Z4704,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1646,(R Z5431 u36 36),Z1646,Z1646⟩,⟨Z2719,(R Z6738 u28 28),Z2719,Z2719⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R (R Z4743 u14 14) u45 45) u76 76),Z864,Z864⟩,⟨Z1712,(R Z5485 u45 45),Z1712,Z1712⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6783 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4037 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1064 93),(R Z4896 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1984 7),(R Z5698 u36 36),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z6961 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4283 u45 45),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1225 84),(R Z5043 u14 14),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2238,Z5982,Z2238,Z2238⟩,⟨(R u126 Z3305 126),(R Z7446 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u93 Z635 93),Z4599,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u95 (R u93 Z1484 93) 95),Z5321,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R u121 Z2547 121),Z6446,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),(R (R Z4787 u36 36) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,(R (R Z5590 u36 36) u45 45),Z1791,Z1791⟩,⟨Z2843,Z6818,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z304 7),(R Z4071 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1109,(R Z4937 u14 14),Z1109,Z1109⟩,⟨(R (R Z2053 u36 36) u38 38),Z5804,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u57 Z3030 57),Z7075,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z472,(R Z4322 u36 36),Z472,Z472⟩,⟨(R u121 Z1277 121),(R Z5200 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R Z6082 u104 104),Z2334,Z2334⟩,⟨Z3353,Z7587,Z3353,Z3353⟩⟩,⟨⟨(R Z703 u110 110),(R Z4631 u45 45),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R Z5360 u36 36),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨Z2613,(R Z6558 u28 28),Z2613,Z2613⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R (R Z4826 u36 36) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1853,(R Z5630 u45 45),Z1853,Z1853⟩,⟨Z2865,(R Z6847 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z326 71),(R Z4116 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z4963 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5829 u45 45),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3071,(R Z7192 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z518,(R Z4422 u36 36),Z518,Z518⟩,⟨Z1338,(R Z5249 u36 36),Z1338,Z1338⟩,⟨(R u112 Z2430 112),Z6190,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3422,Z7717,Z3422,Z3422⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4683,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5406,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2662 u116 116),Z6715,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3647⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3988 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),(R Z4871 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1903 102),(R Z5675 u36 36),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6896 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4232,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1196,(R (R Z4999 u14 14) u36 36),Z1196,Z1196⟩,⟨Z2216,Z5861,Z2216,Z2216⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7252 u28 28) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z557,(R Z4479 u36 36),Z557,Z557⟩,⟨(R u95 Z1386 95),(R Z5291 u45 45),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u112 Z2499 112),(R Z6330 u104 104),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3471,(R Z7845 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z811,Z4713,Z811,Z811⟩,⟨Z1658,(R Z5445 u36 36),Z1658,Z1658⟩,⟨(R (R Z2743 u54 54) u61 61),Z6750,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,(R (R Z4748 u14 14) u76 76),Z884,Z884⟩,⟨(R u102 Z1744 102),Z5495,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6795,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4043 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1077,(R Z4901 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5702 u36 36),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6997 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4295,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,(R Z5047 u14 14),Z1232,Z1232⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨Z3319,(R Z7452 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z679,Z4603,Z679,Z679⟩,⟨(R (R u93 Z1498 93) u125 125),Z5325,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2556,(R Z6494 u28 28),Z2556,Z2556⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R Z4794 u76 76),Z909,Z909⟩,⟨Z1796,(R Z5595 u36 36),Z1796,Z1796⟩,⟨Z2852,Z6826,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4091 u14 14) u45 45),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1119,(R Z4946 u14 14),Z1119,Z1119⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R Z7097 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4340 u45 45),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5206,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6118,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3372,(R (R Z7592 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R Z4638 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1585 95),Z5386,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2625,Z6614,Z2625,Z2625⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z4835 u76 76),Z958,Z958⟩,⟨(R (R Z1867 u104 104) u116 116),Z5640,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2872,Z6871,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z330 71),Z4196,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z4982 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u42 Z2151 42),(R Z5833 u45 45),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3119 u116 116),Z7203,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z538,Z4447,Z538,Z538⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5255 u36 36),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u112 Z2434 112),(R Z6214 u104 104),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3428,(R Z7745 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z764,Z4690,Z764,Z764⟩,⟨(R u95 Z1634 95),Z5410,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R u52 Z2667 52),Z6720,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4002 u36 36) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4878 u45 45) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1923,(R Z5679 u36 36),Z1923,Z1923⟩,⟨(R (R Z2930 u104 104) u116 116),Z6901,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4243,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),(R Z5023 u14 14),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2221,Z5867,Z2221,Z2221⟩,⟨Z3254,(R Z7273 u104 104),Z3254,Z3254⟩⟩,⟨⟨(R Z569 u28 28),(R Z4492 u36 36),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1424,Z5304,Z1424,Z1424⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),Z6354,(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,Z3491⟩,⟨⟨(R u1 Z825 1),Z4722,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),(R Z5451 u36 36),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2758,(R Z6754 u28 28),Z2758,Z2758⟩,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36912 ok36912)
