import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s25215 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125353386082358) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 12482723894) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 6493974571253223391252) (lf 114912455598217) (lf 114912455598217)) (node (lf 14093884496544902529118) (lf 15570763880) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 221195) (lf 774702702281457688) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 15301640276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966907031) (lf 7305649325995941199894) (lf 14966907031) (lf 14966907031)) (lf 3195173)) (node (node (lf 10134659219) (lf 1144016568389681180) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 7674521149379438624776) (lf 3959873587) (lf 3959873587)) (node (lf 1892455) (lf 8560199061995336056858) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 85232590831888008332066826) (lf 11543150636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019321196232862) (lf 7305604284502109274124) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13503516619794991923246) (lf 7674755351953225105444) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10201653272))) (node (node (node (lf 1335443) (lf 1116998270033264704) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1144040757645852726) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713357) (lf 90169885884436) (lf 13624713357) (lf 13624713357)) (node (lf 3318163) (lf 114362363281476) (lf 3318163) (lf 3318163))) (node (node (lf 253969) (lf 864774696976515096) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 128658162139236) (lf 95119232770189) (lf 95119232770189)) (node (lf 1826911) (lf 7674737329858134196246) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 46732801155093) (lf 15435874332) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503480342) (lf 7305649318299359805448) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076870068535266394278) (lf 7305703374689027883040) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309935)) (node (node (lf 2214846491) (lf 11543412780) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 7305649320498383061004) (lf 4765294659) (lf 4765294659)) (node (lf 974899) (lf 7674737338654227218470) (lf 974899) (lf 974899)) (lf 229383))) (node (node (node (lf 11074084997) (lf 737291) (lf 11074084997) (lf 11074084997)) (node (lf 95668720124038) (lf 1144016568389992506) (lf 95668720124038) (lf 95668720124038)) (node (lf 14027448519) (lf 855785094202769428) (lf 14027448519) (lf 14027448519)) (lf 3293453)) (node (node (lf 1433759) (lf 94561490010140) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 909820591069544490) (lf 7449468967) (lf 7449468967)) (node (lf 7181475939) (lf 7010483408616565243930) (lf 7181475939) (lf 7181475939)) (lf 3473719)) (node (node (lf 10256524826167014998022) (lf 426024) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 102816351084699) (lf 12349145096) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904835915977) (lf 7674737335355692335136) (lf 136904835915977) (lf 136904835915977)) (lf 3219847)) (node (node (lf 14966579355) (lf 139646432886836) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 107761535320076) (lf 15369543875) (lf 15369543875)) (node (lf 958549) (lf 111062083518506) (lf 958549) (lf 958549)) (lf 125353386082344))) (node (node (node (lf 1630343) (lf 83565568294936) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331929608) (lf 126456722931776) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1728595) (lf 114359142055956) (lf 1728595) (lf 1728595)) (lf 3162395)) (node (node (lf 10805715085) (lf 136347495333916) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605737) (lf 5903624711100845686792) (lf 35737416605737) (lf 35737416605737)) (node (lf 59930162520133) (lf 7453250302382673575962) (lf 59930162520133) (lf 59930162520133)) (lf 3547567)) (node (node (lf 101715631349911) (lf 128649974677544) (lf 101715631349911) (lf 101715631349911)) (node (lf 96111964126363120197550110) (lf 6272559594774731063308) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130857656139978) (lf 91270471270436) (lf 130857656139978) (lf 130857656139978)) (lf 9060024331)) (node (node (lf 87046200935750735069642768) (lf 688180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893165251) (lf 82473304375316) (lf 13893165251) (lf 13893165251)) (node (lf 1693419988264583272) (lf 130853695766576) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 9060384820)))) (node (node (node (node (lf 286739) (lf 1105974) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 1144019866924613686) (lf 12013854883) (lf 12013854883)) (node (lf 936859236700815496) (lf 7305631310497920057364) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773386943) (lf 107764890763326) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269899) (lf 94568200896536) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 17046683732) (lf 26941055131661) (lf 26941055131661)) (node (lf 122059885166742) (lf 91269531746326) (lf 122059885166742) (lf 122059885166742)) (lf 3211559)) (node (node (lf 10403111059) (lf 1035933474257109020) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 6125012661583527231496) (lf 12550824083) (lf 12550824083)) (node (lf 108203214782563847118798918) (lf 130852219371546) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391845)) (node (node (lf 86871821664394) (lf 1026915279751790636) (lf 86871821664394) (lf 86871821664394)) (node (lf 175926223028256) (lf 6051252709085342334988) (lf 175926223028256) (lf 175926223028256)) (node (lf 140203773485263) (lf 6494019617145101828134) (lf 140203773485263) (lf 140203773485263)) (lf 9060122652))) (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 864793388674187322) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712269) (lf 7010510426915794632724) (lf 1712269) (lf 1712269)) (node (lf 3514795) (lf 114362765934666) (lf 3514795) (lf 3514795))) (node (node (lf 81605370723245044590002182) (lf 1035911484024766488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470540) (lf 139653412798566) (lf 96768634470540) (lf 96768634470540)) (node (lf 12913153249393756454942) (lf 8191264178321450680342) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211569)) (node (node (lf 83417800140907063963435012) (lf 16643981340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16644513944) (lf 828753600028393480) (lf 16644513944) (lf 16644513944)) (node (lf 9076870067985174806694) (lf 891813892027105312) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391859)) (node (node (lf 2080595991) (lf 11543511084) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 91268860657676) (lf 15235326147) (lf 15235326147)) (node (lf 811059) (lf 8191291208715307974694) (lf 811059) (lf 811059)) (lf 136348770959388))) (node (node (node (lf 11074183301) (lf 786443) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 128655343566906) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 104463537258516) (lf 14966972619) (lf 14966972619)) (lf 3260687)) (node (node (lf 1187857) (lf 1053936877918584860) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 909831586185822270) (lf 16040468655) (lf 16040468655)) (node (lf 7181459491) (lf 7674566195271317061658) (lf 7181459491) (lf 7181459491)) (lf 3440955)) (node (node (lf 10671546515) (lf 125351036895272) (lf 10671546515) (lf 10671546515)) (node (lf 102816283967642) (lf 107761266884616) (lf 102816283967642) (lf 102816283967642)) (node (lf 136355080093896) (lf 111061412429856) (lf 136355080093896) (lf 136355080093896)) (lf 3441021)) (node (node (lf 8191210140627843104918) (lf 12482723892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026930679425286276) (lf 7674755338759085572108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121147447) (lf 12349472816) (lf 8121147447) (lf 8121147447)) (lf 1138728))) (node (node (node (lf 79790579942186610048679940) (lf 864774695634042904) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 1026930672914825288) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107586627) (lf 130851816718356) (lf 6107586627) (lf 6107586627)) (lf 3293467)) (node (node (lf 11879456905) (lf 5637586972) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 6493920521460625080328) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 107598678076773038304280644) (lf 909828290133966874) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342667)) (node (node (lf 101715094446217) (lf 139646433181736) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691405487) (lf 7453151215494289850380) (lf 106115691405487) (lf 106115691405487)) (node (lf 1071985919098699946) (lf 93469494558756) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 83571943735320)) (node (node (lf 864779649745617040) (lf 125351037239348) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 40136939708425) (lf 6493947549655459119124) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712122600) (lf 1044939579503476798) (lf 16712122600) (lf 16712122600)) (lf 128652189450292)))) (node (node (node (node (lf 1204357) (lf 102263641767994) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 126450683035702) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328513094792527882) (lf 8781370836397368541204) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1148553160883421374) (lf 7674755366246876266558) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 80999653353768227677749252) (lf 10200973336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 1144040757645852762) (lf 59926403964941) (lf 59926403964941)) (node (lf 1108007568218308758) (lf 96767089967126) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326247)) (node (node (lf 14161240211) (lf 125351037141020) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 6272613635771236352008) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 108203214782563297027211302) (lf 90170691190816) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359079)) (node (node (lf 18143888236557) (lf 837764094328520748) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 828750301761896460) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144045712696983758) (lf 7453277330577507614758) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 102263641554972))) (node (node (node (lf 4630585349) (lf 128652189450324) (lf 4630585349) (lf 4630585349)) (node (lf 125355399856260) (lf 102260621869114) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 7674593213570546450452) (lf 5436465227) (lf 5436465227)) (node (lf 3211529) (lf 8781695125257353756746) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 128653061865496) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 909801899371872264) (lf 3288719403) (lf 3288719403)) (node (lf 139652943691934) (lf 8191291199919214952470) (lf 139652943691934) (lf 139652943691934)) (lf 3391797)) (node (node (lf 10201768082) (lf 94564442800168) (lf 10201768082) (lf 10201768082)) (node (lf 34638576050203) (lf 91268592222216) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500754985) (lf 7453340377673756033056) (lf 66527500754985) (lf 66527500754985)) (lf 3375481)) (node (node (lf 6375596055) (lf 128654404042796) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 7453277316283856453644) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 96768432144426) (lf 2023635) (lf 2023635)) (lf 9060139048))) (node (node (node (lf 1105927) (lf 15436177510) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 109964048269376) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 7453376399873705295892) (lf 16040845519) (lf 16040845519)) (lf 3195157)) (node (node (lf 5435957261) (lf 3624304668) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 5460866824533992112136) (lf 12819226791) (lf 12819226791)) (node (lf 15369789603) (lf 6493992588950267789338) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 13745439023113) (lf 1053944574500093992) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 111059801817096) (lf 35738356211759) (lf 35738356211759)) (node (lf 61030211084331) (lf 114359947362336) (lf 61030211084331) (lf 61030211084331)) (lf 3359103)) (node (node (lf 35736342732825) (lf 1144019866924613684) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630151028807) (lf 8781559983183671934988) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114800375) (lf 104465416306736) (lf 17114800375) (lf 17114800375)) (lf 94567328563244))) (node (node (node (lf 79791760605869320014209030) (lf 1143997876691763224) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102816082665643) (lf 125357748158536) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531287650685304900) (lf 8191048005539336503318) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3490077)) (node (node (lf 14027202705) (lf 442396) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 7305577260705321746440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 128108474425541) (lf 8191210137324945391642) (lf 128108474425541) (lf 128108474425541)) (lf 3424597)) (node (node (lf 828750302635278484) (lf 1144039658134208552) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 140200686117023) (lf 82472767504396) (lf 140200686117023) (lf 140200686117023)) (node (lf 1639370194860933164) (lf 909828290805055524) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 837753102903230488)) (node (node (lf 864779649745617040) (lf 15435874356) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 44535120437257) (lf 7305604288900155785236) (lf 44535120437257) (lf 44535120437257)) (node (lf 1040507) (lf 909835988728627270) (lf 1040507) (lf 1040507)) (lf 136348502523956)))) (node (node (node (node (lf 1335431) (lf 900825487650652224) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 1053967664244621366) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027415749) (lf 7010501419716539875348) (lf 14027415749) (lf 14027415749)) (node (lf 3227907) (lf 114361960628286) (lf 3227907) (lf 3227907))) (node (node (lf 11611021453) (lf 1026904284635512856) (lf 11611021453) (lf 11611021453)) (node (lf 59926403915789) (lf 15301640288) (lf 59926403915789) (lf 59926403915789)) (node (lf 12765696389844703002650) (lf 104463671476246) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522857)) (node (node (lf 46731190509587) (lf 128649974775836) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437260579116744491030) (lf 87970057289736) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 131407277777063) (lf 7674593220167616217120) (lf 131407277777063) (lf 131407277777063)) (lf 3539303)) (node (node (lf 1279039888305635340) (lf 105564659515436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115624272032) (lf 7453205258689818394636) (lf 106115624272032) (lf 106115624272032)) (node (lf 1144045712428351662) (lf 12349390886) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 9328820252))) (node (node (node (lf 2483200005) (lf 136348502523988) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 1144016568389894202) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 7453250299084138692628) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 8781695128555888640080) (lf 3178765) (lf 3178765))) (node (node (lf 1695883) (lf 125351036780572) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 909817292534661156) (lf 3154468903) (lf 3154468903)) (node (lf 1585320401457250336) (lf 6125039693076896153626) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522869)) (node (node (lf 1237015) (lf 105557411659816) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 93467615510536) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731139051561) (lf 7453367399271520305184) (lf 57731139051561) (lf 57731139051561)) (lf 3473785)) (node (node (lf 12819112095) (lf 5637586996) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 12349177868) (lf 55531042054213) (lf 55531042054213)) (node (lf 1728691) (lf 7453340383171314171946) (lf 1728691) (lf 1728691)) (lf 9060384808))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (node (lf 57727649128485) (lf 12885688384) (lf 57727649128485) (lf 57727649128485)) (node (lf 1513254010252492816) (lf 111060607123476) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3227927)) (node (node (lf 3288604689) (lf 6442876956) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 7453115184498247565320) (lf 1450033) (lf 1450033)) (node (lf 15772442819) (lf 7453232287984164061210) (lf 15772442819) (lf 15772442819)) (lf 3408193)) (node (node (lf 88520954929301) (lf 12885426216) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576148511) (lf 127552476479496) (lf 34638576148511) (lf 34638576148511)) (node (lf 109412288176132714901618730) (lf 8781695102167609573408) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3473791)) (node (node (lf 35736342700049) (lf 1144024264971190324) (lf 35736342700049) (lf 35736342700049)) (node (lf 12027736546106405347334) (lf 5903633724897170210836) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2089207) (lf 111062486171696) (lf 2089207) (lf 2089207)) (lf 1116987274916986924))) (node (node (node (lf 900799099506311300) (lf 864774695634141208) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167038635) (lf 139651399532616) (lf 129205167038635) (lf 129205167038635)) (node (lf 14967005383) (lf 7674566193072293806102) (lf 14967005383) (lf 14967005383)) (lf 3244321)) (node (node (lf 1812111379) (lf 1026922976333217820) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944592) (lf 8781316786604770230280) (lf 105564995944592) (lf 105564995944592)) (node (lf 127558718603460) (lf 7674737332057157451802) (lf 127558718603460) (lf 127558718603460)) (lf 3391835)) (node (node (lf 1269787) (lf 17046683688) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689390) (lf 6493947545257412608012) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61030076833839) (lf 7453367401470543560740) (lf 61030076833839) (lf 61030076833839)) (lf 83572212580376)) (node (node (lf 2885984291) (lf 17046683700) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 8781343814799604269076) (lf 128107132035271) (lf 128107132035271)) (node (lf 1007725) (lf 999910180299456586) (lf 1007725) (lf 1007725)) (lf 109960223064118))))) (node (node (node (node (node (lf 286725) (lf 125353654517814) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 105558753935414) (lf 12013838499) (lf 12013838499)) (node (lf 128106595131529) (lf 828750302298767380) (lf 128106595131529) (lf 128106595131529)) (node (lf 14093884496544902529086) (lf 15973417070) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 352267) (lf 774702704831594520) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 15435874388) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16577716375) (lf 7453223278585886048278) (lf 16577716375) (lf 16577716375)) (lf 3227941)) (node (node (lf 10403094675) (lf 105558753935388) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 82472499068936) (lf 3691405347) (lf 3691405347)) (node (lf 61029942616103) (lf 8781559990880253329434) (lf 61029942616103) (lf 61029942616103)) (lf 3440993)) (node (node (lf 85232590957989897477251082) (lf 1144008871808237612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 7453178237092054122508) (lf 1581121) (lf 1581121)) (node (lf 140203773485287) (lf 111061680865316) (lf 140203773485287) (lf 140203773485287)) (lf 1116976279532273688))) (node (node (node (lf 1597587) (lf 109960223260744) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 15704342582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663117) (lf 8781388850795878055956) (lf 1663117) (lf 1663117)) (node (lf 3326211) (lf 111063962566726) (lf 3326211) (lf 3326211))) (node (node (lf 385041) (lf 109961363914776) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 136354743648356) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332690034767) (lf 108861718052886) (lf 53332690034767) (lf 53332690034767)) (lf 3309867)) (node (node (lf 46731190509573) (lf 1144040757645852700) (lf 46731190509573) (lf 46731190509573)) (node (lf 136902151184537) (lf 7453223270889304653832) (lf 136902151184537) (lf 136902151184537)) (node (lf 8781695141208057757862) (lf 7453277327278972731424) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342703)) (node (node (lf 2214846487) (lf 1144008871808499756) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 7453223273088327909388) (lf 5033746499) (lf 5033746499)) (node (lf 1007715) (lf 108862791794726) (lf 1007715) (lf 1007715)) (lf 229387))) (node (node (node (lf 13221568645) (lf 136348502523994) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 125356808634426) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 909828289731313684) (lf 14966989007) (lf 14966989007)) (lf 3162383)) (node (node (lf 1695903) (lf 94561624227868) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 909820591472197674) (lf 11879702699) (lf 11879702699)) (node (lf 7181492323) (lf 7231844337501482516506) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 10256632915856673923078) (lf 139646432870440) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 104466155454634) (lf 7305766411889671651336) (lf 104466155454634) (lf 104466155454634)) (node (lf 136904835899593) (lf 108862389141536) (lf 136904835899593) (lf 136904835899593)) (lf 3375485)) (node (node (lf 12819095703) (lf 864793387331960884) (lf 12819095703) (lf 12819095703)) (node (lf 15369576645) (lf 7453376395475658784780) (lf 15369576645) (lf 15369576645)) (node (lf 958517) (lf 114360618450986) (lf 958517) (lf 958517)) (lf 125353654517800))) (node (node (node (lf 1122313) (lf 774702701744455704) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331913224) (lf 128655746220096) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6107603027) (lf 8191291198819703324692) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 11879456909) (lf 139646432870428) (lf 11879456909) (lf 11879456909)) (node (lf 35737416572945) (lf 6051198663690790535176) (lf 35737416572945) (lf 35737416572945)) (node (lf 55531981545509) (lf 7453277323980437848090) (lf 55531981545509) (lf 55531981545509)) (lf 3227975)) (node (node (lf 101715094462601) (lf 688168) (lf 101715094462601) (lf 101715094462601)) (node (lf 96114251527134608856825886) (lf 828743704692031500) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 130857656139946) (lf 6494019616045590200356) (lf 130857656139946) (lf 130857656139946)) (lf 9060139019)) (node (node (lf 87046201075363972919820304) (lf 139646433132596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486430125394151096454) (lf 6051225691885624573972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 206716307161204) (lf 8781695110963702595632) (lf 206716307161204) (lf 206716307161204)) (lf 9328820276)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138742) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 13422362678) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747592) (lf 7453205263087864905748) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140204243271902) (lf 7453376422963449479230) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1400971) (lf 83566508015640) (lf 1400971) (lf 1400971)) (node (lf 59926672416811) (lf 786522) (lf 59926672416811) (lf 59926672416811)) (node (lf 135254830104726) (lf 8560036930209727168534) (lf 135254830104726) (lf 135254830104726)) (lf 3227943)) (node (node (lf 12013723795) (lf 12885426204) (lf 12013723795) (lf 12013723795)) (node (lf 102266595197074) (lf 6272586614173472079880) (lf 102266595197074) (lf 102266595197074)) (node (lf 108203214782563847118798886) (lf 6272631663363885400096) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613)) (node (node (lf 102265185853578) (lf 11543167020) (lf 102265185853578) (lf 102265185853578)) (node (lf 1441187619047604256) (lf 6125039685380314759180) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140203773485231) (lf 7453250308979743342630) (lf 140203773485231) (lf 140203773485231)) (lf 9328558108))) (node (node (node (lf 872488965) (lf 13422362635) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 8412580091001303466042) (lf 94569074278532) (lf 94569074278532)) (node (lf 1613965) (lf 7231871355800711905300) (lf 1613965) (lf 1613965)) (node (lf 3547567) (lf 122059347443786) (lf 3547567) (lf 3547567))) (node (node (lf 1187979) (lf 8486529178191163850776) (lf 1187979) (lf 1187979)) (node (lf 95119165653132) (lf 136355146301546) (lf 95119165653132) (lf 95119165653132)) (node (lf 12913288357382577569822) (lf 8560199059796312801302) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244337)) (node (node (lf 83418980732527781374738436) (lf 17046683676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261784) (lf 7010510420318724866056) (lf 136352328261784) (lf 136352328261784)) (node (lf 1908841) (lf 909828290536620064) (lf 1908841) (lf 1908841)) (lf 3473779)) (node (node (lf 4228112411) (lf 125355869110316) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 828755799320117260) (lf 13624729795) (lf 13624729795)) (node (lf 679987) (lf 130853024677926) (lf 679987) (lf 679987)) (lf 139647305891868))) (node (node (node (lf 13221666949) (lf 15301640199) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 9371999934020294885434) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 7305793440084505690132) (lf 16040714443) (lf 16040714443)) (lf 3293455)) (node (node (lf 1140957193) (lf 11543085084) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 909831586588475454) (lf 11745452199) (lf 11745452199)) (node (lf 15504023779) (lf 87971265249306) (lf 15504023779) (lf 15504023779)) (lf 3522875)) (node (node (lf 711652314142883974) (lf 442408) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564735) (lf 7453376393276635529224) (lf 1564735) (lf 1564735)) (node (lf 136355080077512) (lf 8191264183819008819232) (lf 136355080077512) (lf 136355080077512)) (lf 3473789)) (node (node (lf 1318945) (lf 105559156588596) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 111060070252556) (lf 1630279) (lf 1630279)) (node (lf 8523800679) (lf 1071957878195994672) (lf 8523800679) (lf 8523800679)) (lf 136348502523944))) (node (node (node (lf 79791760533807327459983364) (lf 1026904284635299864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 13422461000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728707) (lf 6272586621870053474326) (lf 1728707) (lf 1728707)) (lf 3375389)) (node (node (lf 14026940553) (lf 6442893340) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681310224) (lf 828743704423596040) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 107598678076773038304280612) (lf 12349292570) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178833)) (node (node (lf 101715631349897) (lf 125351037239336) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691405471) (lf 81373255860236) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315742821) (lf 828759099465662500) (lf 7315742821) (lf 7315742821)) (lf 83571943833624)) (node (node (lf 88521290481808) (lf 786484) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729796874311) (lf 828747003763834900) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905708339384) (lf 1071961177267748926) (lf 136905708339384) (lf 136905708339384)) (lf 425991)))) (node (node (node (node (lf 1335429) (lf 102263910301754) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 737334) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 6125057704176870785044) (lf 15772278987) (lf 15772278987)) (node (lf 3162371) (lf 111063425695806) (lf 3162371) (lf 3162371))) (node (node (lf 9887580933094851559428) (lf 864774695634255896) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055082509) (lf 15704342618) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909840411) (lf 909828289865531414) (lf 52232909840411) (lf 52232909840411)) (lf 3408169)) (node (node (lf 7748434236364146507923) (lf 688156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 828750301493461000) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 131407277777123) (lf 8191093047033168429088) (lf 131407277777123) (lf 131407277777123)) (lf 3408231)) (node (node (lf 15944730714125) (lf 837764094731173932) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 7010483400919983849484) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144045712696983726) (lf 96768163708966) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 102263909990428))) (node (node (node (lf 1409392645) (lf 688135) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 102261024522298) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465223) (lf 91269397528596) (lf 5436465223) (lf 5436465223)) (node (lf 3227913) (lf 127557308317776) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 94560953106460) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 909801899774525448) (lf 3288719399) (lf 3288719399)) (node (lf 53332689952801) (lf 127553416003606) (lf 53332689952801) (lf 53332689952801)) (lf 3424565)) (node (node (lf 83572884127876) (lf 11543085096) (lf 83572884127876) (lf 83572884127876)) (node (lf 32439015923739) (lf 6494019600652427411464) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273269289) (lf 7674701306558673305632) (lf 57731273269289) (lf 57731273269289)) (lf 3408249)) (node (node (lf 6375858207) (lf 139649520484396) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 96766418878476) (lf 15235375299) (lf 15235375299)) (node (lf 2023603) (lf 855785095679164458) (lf 2023603) (lf 2023603)) (lf 9328574504))) (node (node (node (lf 73735) (lf 15704342535) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 12885590080) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 7674737328758622568468) (lf 1712209) (lf 1712209)) (lf 3227925)) (node (node (lf 2214731785) (lf 105557411659804) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 5682227753418909384712) (lf 16040452263) (lf 16040452263)) (node (lf 15772475619) (lf 7305649328194964455450) (lf 15772475619) (lf 15772475619)) (lf 3309887)) (node (node (lf 18143619768329) (lf 12482723880) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356211743) (lf 8191264170624869285896) (lf 35738356211743) (lf 35738356211743)) (node (lf 59930565173323) (lf 8191291205416773091360) (lf 59930565173323) (lf 59930565173323)) (lf 3383707)) (node (node (lf 53328528777241) (lf 109956800512052) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630151012419) (lf 114358605185036) (lf 56630151012419) (lf 56630151012419)) (node (lf 16712130791) (lf 107763951239216) (lf 16712130791) (lf 16712130791)) (lf 94567328858156))) (node (node (node (lf 110511187435657) (lf 774702701744554008) (lf 110511187435657) (lf 110511187435657)) (node (lf 129204361732267) (lf 126457259802696) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531287650685304852) (lf 828750302432985110) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3522845)) (node (node (lf 7674638256168252833928) (lf 139646432886812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105564995961004) (lf 7453151213295266594824) (lf 105564995961004) (lf 105564995961004)) (node (lf 128108474425509) (lf 7305793443383040573466) (lf 128108474425509) (lf 128108474425509)) (lf 3490133)) (node (node (lf 828746454143238280) (lf 15435874344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551866543) (lf 6051225687487578062860) (lf 140200551866543) (lf 140200551866543)) (node (lf 1957999) (lf 12349374500) (lf 1957999) (lf 1957999)) (lf 900803497418096664)) (node (node (lf 105563922038928) (lf 1144040757645852724) (lf 105563922038928) (lf 105563922038928)) (node (lf 57729796874249) (lf 7453178241490100633620) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007723) (lf 13289062470) (lf 1007723) (lf 1007723)) (lf 136348770959412)))) (node (node (node (node (lf 1597575) (lf 105562445135936) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 15301640246) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712331) (lf 7305649324896429572116) (lf 1712331) (lf 1712331)) (node (lf 3252619) (lf 122058542137406) (lf 3252619) (lf 3252619))) (node (node (lf 11610988677) (lf 10200989720) (lf 11610988677) (lf 11610988677)) (node (lf 11068532859376786292772) (lf 15435874400) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12765696389844702937114) (lf 8191210135125922136086) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162411)) (node (node (lf 46732801122323) (lf 786460) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 6125057697579801018376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135805324288199) (lf 91270202834976) (lf 135805324288199) (lf 135805324288199)) (lf 3391851)) (node (node (lf 1279038238836817932) (lf 9371810775139363586092) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624206496) (lf 7674566187574735667212) (lf 106115624206496) (lf 106115624206496)) (node (lf 1007735) (lf 7453340380972290916390) (lf 1007735) (lf 1007735)) (lf 9328869404))) (node (node (node (lf 4630683653) (lf 9328918618) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1053944574500356154) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 93468420816916) (lf 6375989319) (lf 6375989319)) (node (lf 3195149) (lf 130857453863016) (lf 3195149) (lf 3195149))) (node (node (lf 1302663) (lf 128649974317084) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 909817292937314340) (lf 4228243499) (lf 4228243499)) (node (lf 193520556703776) (lf 6272613645666841002010) (lf 193520556703776) (lf 193520556703776)) (lf 3359031)) (node (node (lf 30238247673875) (lf 6040223784) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911276715) (lf 828759097586614280) (lf 105015911276715) (lf 105015911276715)) (node (lf 66527500509225) (lf 7674728328156437577760) (lf 66527500509225) (lf 66527500509225)) (lf 3506553)) (node (node (lf 14966595743) (lf 125351036895284) (lf 14966595743) (lf 14966595743)) (node (lf 46734143692805) (lf 7453340366678639755276) (lf 46734143692805) (lf 46734143692805)) (node (lf 135255098540210) (lf 8781505956480817807402) (lf 135255098540210) (lf 135255098540210)) (lf 9328820264))) (node (node (node (lf 1122439) (lf 16644137080) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 1144019866924875840) (lf 57727649128457) (lf 57727649128457)) (node (lf 1513262256791076880) (lf 8191264177221939052564) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3277079)) (node (node (lf 5436088337) (lf 125351036878876) (lf 5436088337) (lf 5436088337)) (node (lf 26941189365801) (lf 76974940848136) (lf 26941189365801) (lf 26941189365801)) (node (lf 15772442787) (lf 8560036932408750424090) (lf 15772442787) (lf 15772442787)) (lf 3440961)) (node (node (lf 84122774184073) (lf 1144019866924613672) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705591) (lf 5534689831825006821388) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407411962027) (lf 6272640672762163413028) (lf 131407411962027) (lf 131407411962027)) (lf 3506559)) (node (node (lf 53330676293657) (lf 6443139124) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490512067) (lf 828744804740546580) (lf 13490512067) (lf 13490512067)) (node (lf 2023655) (lf 114361021104176) (lf 2023655) (lf 2023655)) (lf 9060139060))) (node (node (node (lf 900803497552822404) (lf 1026904284635398168) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129205167055019) (lf 737364) (lf 129205167055019) (lf 129205167055019)) (node (lf 14967005335) (lf 87970996813846) (lf 14967005335) (lf 14967005335)) (lf 3277089)) (node (node (lf 1812127763) (lf 1035930175722176540) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 6272568599774962565128) (lf 1466419) (lf 1466419)) (node (lf 127558718603428) (lf 108861986488346) (lf 127558718603428) (lf 127558718603428)) (lf 3539291)) (node (node (lf 32437673631771) (lf 94561624293420) (lf 32437673631771) (lf 32437673631771)) (node (lf 1144019871287689374) (lf 828747003226963980) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69826438324303) (lf 7453376408669798318116) (lf 69826438324303) (lf 69826438324303)) (lf 83571944194072)) (node (node (lf 2886000675) (lf 102260219002934) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 6051252713483388846100) (lf 114912455614601) (lf 114912455614601)) (node (lf 208915397509228) (lf 1044946176573243466) (lf 208915397509228) (lf 208915397509228)) (lf 9060384822))))) (node (node (node (node (node (lf 548869) (lf 126452897726518) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 1026926274868150326) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 7010483405318030360596) (lf 128107132035209) (lf 128107132035209)) (node (lf 14093884496544902398014) (lf 1071984267011932264) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 614411) (lf 8412490000317058220056) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 15704342612) (lf 1417261) (lf 1417261)) (node (lf 16577519767) (lf 90170020102166) (lf 16577519767) (lf 16577519767)) (lf 3309861)) (node (node (lf 12013707411) (lf 105559559241756) (lf 12013707411) (lf 12013707411)) (node (lf 3691405331) (lf 5903651732698609958920) (lf 3691405331) (lf 3691405331)) (node (lf 57731273252903) (lf 114359544709146) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 85232590957989897410068490) (lf 837764092583657516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 7674539165976971395084) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411994831) (lf 114360215797796) (lf 131407411994831) (lf 131407411994831)) (lf 9328459804))) (node (node (node (lf 1597603) (lf 1035937874518523976) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 16643981366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712325) (lf 6272640663966070390804) (lf 1712325) (lf 1712325)) (node (lf 3350935) (lf 114362497499206) (lf 3350935) (lf 3350935))) (node (node (lf 647185) (lf 1026904284635758616) (lf 647185) (lf 647185)) (node (lf 96768634470564) (lf 139653278580836) (lf 96768634470564) (lf 96768634470564)) (node (lf 69825498701915) (lf 7674755344256643710998) (lf 69825498701915) (lf 69825498701915)) (lf 3457325)) (node (node (lf 46732801187861) (lf 15704342556) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886417560) (lf 90169080578056) (lf 12886417560) (lf 12886417560)) (node (lf 9076843046387410583718) (lf 96767761055776) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3482023)) (node (node (lf 4228128799) (lf 11543461932) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 90169349013516) (lf 13356277955) (lf 13356277955)) (node (lf 1007667) (lf 111061815083046) (lf 1007667) (lf 1007667)) (lf 1138716))) (node (node (node (lf 10000375941) (lf 136348770959450) (lf 10000375941) (lf 10000375941)) (node (lf 126455045701766) (lf 9371972912422530613306) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040730831) (lf 12349243412) (lf 16040730831) (lf 16040730831)) (lf 3211535)) (node (node (lf 1695919) (lf 94563637493788) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 111063023394890) (lf 11879702695) (lf 11879702695)) (node (lf 6913024067) (lf 7305631313796454940698) (lf 6913024067) (lf 6913024067)) (lf 3359035)) (node (node (lf 10256632915856606773254) (lf 102258474139688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155454618) (lf 7453340364479616499720) (lf 104466155454618) (lf 104466155454618)) (node (lf 1117020816129425608) (lf 8560181050895361425440) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391869)) (node (node (lf 14966579351) (lf 102260621656116) (lf 14966579351) (lf 14966579351)) (node (lf 13490495621) (lf 7674737324360576057356) (lf 13490495621) (lf 13490495621)) (node (lf 8523817079) (lf 8191291210914331230250) (lf 8523817079) (lf 8523817079)) (lf 126452897726504))) (node (node (node (lf 22541666164741) (lf 83566373601304) (lf 22541666164741) (lf 22541666164741)) (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 8560226080294565445652) (lf 5704933443) (lf 5704933443)) (lf 3244315)) (node (node (lf 14026940557) (lf 102258474139676) (lf 14026940557) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 6124985639985762959368) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 57731139018789) (lf 96767358402586) (lf 57731139018789) (lf 57731139018789)) (lf 3293511)) (node (node (lf 88520954912905) (lf 139646433132584) (lf 88520954912905) (lf 88520954912905)) (node (lf 96114251527134608588390430) (lf 7010429357724455305228) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 130857655943338) (lf 7010528450110397169700) (lf 130857655943338) (lf 130857655943338)) (lf 83571943637016)) (node (node (lf 106113677910169) (lf 126450683035700) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 6125012668180596998164) (lf 1646665) (lf 1646665)) (node (lf 206716307144808) (lf 909831590682116158) (lf 206716307144808) (lf 206716307144808)) (lf 9060433972)))) (node (node (node (node (lf 1106053) (lf 136348502523958) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 688182) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 7674566191972782178324) (lf 1663051) (lf 1663051)) (node (lf 140204243271870) (lf 7674737351848366751806) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1663115) (lf 83569326587928) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 15301640282) (lf 24741897609229) (lf 24741897609229)) (node (lf 135254024700054) (lf 7453250300183650320406) (lf 135254024700054) (lf 135254024700054)) (lf 3260711)) (node (node (lf 14161207443) (lf 1144019866924613660) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 6493947543058389352456) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 108203214755541699262988326) (lf 7305649331493499338784) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457381)) (node (node (lf 837756402512576650) (lf 1144008871808253996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926222913568) (lf 6272613637970259607564) (lf 175926222913568) (lf 175926222913568)) (node (lf 140203773452495) (lf 93469628776486) (lf 140203773452495) (lf 140203773452495)) (lf 9060139036))) (node (node (node (lf 1409359877) (lf 13422911560) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642914) (lf 105565599039546) (lf 125355869642914) (lf 125355869642914)) (node (lf 114362766885004) (lf 7305658332095684329492) (lf 114362766885004) (lf 114362766885004)) (node (lf 3383707) (lf 127556905664586) (lf 3383707) (lf 3383707))) (node (node (lf 1187975) (lf 125354526933016) (lf 1187975) (lf 1187975)) (node (lf 96768634421388) (lf 139653681234026) (lf 96768634421388) (lf 96768634421388)) (node (lf 17114587343) (lf 8781559988681230073878) (lf 17114587343) (lf 17114587343)) (lf 3309873)) (node (node (lf 83572884127876) (lf 94561624227880) (lf 83572884127876) (lf 83572884127876)) (node (lf 136352328261784) (lf 7231871349203642138632) (lf 136352328261784) (lf 136352328261784)) (node (lf 57731273498665) (lf 12349341728) (lf 57731273498665) (lf 57731273498665)) (lf 3539315)) (node (node (lf 6375596059) (lf 9371972904725949218860) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 7453250294686092181516) (lf 14161600707) (lf 14161600707)) (node (lf 111830139851395718072385586) (lf 7305703380186586021930) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9060122664))) (node (node (node (lf 13221798021) (lf 15301959780) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 136351925076026) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 7674728321559367811092) (lf 14966972615) (lf 14966972615)) (lf 3326223)) (node (node (lf 2214731789) (lf 1116987273641295900) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 936859781019861066) (lf 12819226795) (lf 12819226795)) (node (lf 15772459235) (lf 6125057707475405668378) (lf 15772459235) (lf 15772459235)) (lf 3211583)) (node (node (lf 1253401) (lf 139646432886824) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 108860778528776) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925227) (lf 8560199065293870940192) (lf 1925227) (lf 1925227)) (lf 3506557)) (node (node (lf 35736342749213) (lf 1026926274868150324) (lf 35736342749213) (lf 35736342749213)) (node (lf 43435608825923) (lf 8191264172823892541452) (lf 43435608825923) (lf 43435608825923)) (node (lf 8523800631) (lf 7305766433879904206896) (lf 8523800631) (lf 8523800631)) (lf 136348770959400))) (node (node (node (lf 79791760605864921497911300) (lf 1035911484024258584) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267570048622602) (lf 13422510152) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728659) (lf 7010456384819777716246) (lf 1728659) (lf 1728659)) (lf 3391773)) (node (node (lf 11879587985) (lf 125351036895260) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 7010429355525432049672) (lf 106114751783085) (lf 106114751783085)) (node (lf 107598678058756990325784612) (lf 1044936278955327514) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342673)) (node (node (lf 6789122479188201341064) (lf 786472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200686117051) (lf 8781316788803793485836) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315742765) (lf 7305703376888051138596) (lf 7315742765) (lf 7315742765)) (lf 83572212269080)) (node (node (lf 105563922088088) (lf 15301640244) (lf 105563922088088) (lf 105563922088088)) (node (lf 44535120453641) (lf 7010456383720266088468) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712122552) (lf 909834889216999492) (lf 16712122552) (lf 16712122552)) (lf 425995)))) (node (node (node (node (lf 1597573) (lf 12482723851) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 786486) (lf 29139809902627) (lf 29139809902627)) (node (lf 15772246211) (lf 6272631656766815633428) (lf 15772246211) (lf 15772246211)) (node (lf 3187075) (lf 8191264200311683235902) (lf 3187075) (lf 3187075))) (node (node (lf 9887652990688889487364) (lf 83568521297944) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926672416805) (lf 16643981402) (lf 59926672416805) (lf 59926672416805)) (node (lf 50033349713947) (lf 12349259798) (lf 50033349713947) (lf 50033349713947)) (lf 3424553)) (node (node (lf 1220629) (lf 737308) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 7453205256490795139080) (lf 30239992635415) (lf 30239992635415)) (node (lf 128108608643271) (lf 7305658338692754096160) (lf 128108608643271) (lf 128108608643271)) (lf 3424615)) (node (node (lf 18143888187405) (lf 9371783753541599313964) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 7231844329804901122060) (lf 106115288670369) (lf 106115288670369)) (node (lf 1076488969238724782) (lf 855785095410728998) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 105562444922908))) (node (node (node (lf 2483134469) (lf 1106004) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 1035930175722389562) (lf 30239724216359) (lf 30239724216359)) (node (lf 6376005711) (lf 8781397857995132813332) (lf 6376005711) (lf 6376005711)) (node (lf 3260681) (lf 130855843250256) (lf 3260681) (lf 3260681))) (node (node (lf 1302667) (lf 3489988636) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 909811794976522266) (lf 4228259887) (lf 4228259887)) (node (lf 193520556818512) (lf 8781695096670051434518) (lf 193520556818512) (lf 193520556818512)) (lf 3473717)) (node (node (lf 10000416900) (lf 1144008871808172072) (lf 10000416900) (lf 10000416900)) (node (lf 11585104751532957909034) (lf 7010528434717234380808) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66527500738633) (lf 104464342564896) (lf 66527500738633) (lf 66527500738633)) (lf 3424633)) (node (node (lf 10805829787) (lf 102258474139700) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 855785093665898508) (lf 1613893) (lf 1613893)) (node (lf 1859795) (lf 909828291207708714) (lf 1859795) (lf 1859795)) (lf 105562176487464))) (node (node (node (lf 188423) (lf 15704612970) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 1144019866924777536) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412361) (lf 108861583835156) (lf 53331750412361) (lf 53331750412361)) (lf 3162391)) (node (node (lf 3288473609) (lf 109955995041820) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 5903588682303826657288) (lf 16040583343) (lf 16040583343)) (node (lf 15504007363) (lf 7453223280784909303834) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 18143619751945) (lf 1144016568389681192) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 8781559980984648679432) (lf 69823350956087) (lf 69823350956087)) (node (lf 59930564976683) (lf 127554087092256) (lf 59930564976683) (lf 59930564976683)) (lf 3408255)) (node (node (lf 35736342732817) (lf 109957203165236) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027628456416746422278) (lf 130851279847436) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040055) (lf 7674737344151785357360) (lf 2040055) (lf 2040055)) (lf 11543085067))) (node (node (node (lf 684626317392527492) (lf 83566373699608) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308434414017740820) (lf 7305631311597431685142) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178785)) (node (node (lf 1204243) (lf 864793387331960860) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 7674512142180183867400) (lf 97318457409680) (lf 97318457409680)) (node (lf 125909316706469) (lf 7453367395972985421850) (lf 125909316706469) (lf 125909316706469)) (lf 3539285)) (node (node (lf 828750302635278472) (lf 15704342568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 140200551866527) (lf 6125012663782550487052) (lf 140200551866527) (lf 140200551866527)) (node (lf 69826438324327) (lf 7305766427282834440228) (lf 69826438324327) (lf 69826438324327)) (lf 83571944095768)) (node (node (lf 1335331) (lf 15704342580) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 7674539170375017906196) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007707) (lf 936859785516154954) (lf 1007707) (lf 1007707)) (lf 102263909990454)))) (node (node (node (node (lf 1204363) (lf 12886007872) (lf 1204363) (lf 1204363)) (node (lf 55528894308389) (lf 1144039658134208566) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027415693) (lf 7453223277486374420500) (lf 14027415693) (lf 14027415693)) (node (lf 3260675) (lf 108864805060676) (lf 3260675) (lf 3260675))) (node (node (lf 774698310208405636) (lf 8633913979596758794264) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 17046683744) (lf 97318390292645) (lf 97318390292645)) (node (lf 12765696388194831515674) (lf 7453367393773962166294) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195179)) (node (node (lf 29139004497941) (lf 1035953265466703900) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 6272631650169745866760) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 128108608413863) (lf 7305676353091263610912) (lf 128108608413863) (lf 128108608413863)) (lf 3309933)) (node (node (lf 1279039888305586188) (lf 109962706092076) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 869299194036617376) (lf 87970325725196) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 974947) (lf 8560145025396877279270) (lf 974947) (lf 974947)) (lf 126453166161948))) (node (node (node (lf 9463472261) (lf 128652189450330) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 12482986042) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 7453277320681902964756) (lf 7449731143) (lf 7449731143)) (lf 3244301)) (node (node (lf 1433735) (lf 327708) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 11141029926) (lf 7449468971) (lf 7449468971)) (node (lf 1859683) (lf 6493974574551758274586) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 30238650343447) (lf 6442876968) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276699) (lf 96766150443016) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904835916005) (lf 107762877497376) (lf 136904835916005) (lf 136904835916005)) (lf 3539321)) (node (node (lf 10671579287) (lf 126450682740788) (lf 10671579287) (lf 10671579287)) (node (lf 55530236715013) (lf 104463000387596) (lf 55530236715013) (lf 55530236715013)) (node (lf 991349) (lf 7674737340853250474026) (lf 991349) (lf 991349)) (lf 9328869416))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331929636) (lf 125357211287616) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027399313) (lf 8560199058696801173524) (lf 14027399313) (lf 14027399313)) (lf 3293463)) (node (node (lf 5436219409) (lf 126450682724380) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 5534689829625983565832) (lf 35737416622125) (lf 35737416622125)) (node (lf 8634112179769926238370) (lf 6494019610548032061466) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506497)) (node (node (lf 101715094462613) (lf 13422362664) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216672815) (lf 6051198665889813790732) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407411765419) (lf 828753601907441700) (lf 131407411765419) (lf 131407411765419)) (lf 3539327)) (node (node (lf 53330676293649) (lf 125351037141044) (lf 53330676293649) (lf 53330676293649)) (node (lf 13893181639) (lf 7453160227091591118868) (lf 13893181639) (lf 13893181639)) (node (lf 2039929) (lf 8191291214212866113584) (lf 2039929) (lf 2039929)) (lf 9328574516))) (node (node (node (lf 900803498022609030) (lf 1053925882802274328) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129205167022243) (lf 786516) (lf 129205167022243) (lf 129205167022243)) (node (lf 14161600663) (lf 6272631657866327261206) (lf 14161600663) (lf 14161600663)) (lf 3293473)) (node (node (lf 5570224147) (lf 12482723868) (lf 5570224147) (lf 5570224147)) (node (lf 3691421747) (lf 828744803935240200) (lf 3691421747) (lf 3691421747)) (node (lf 125909249589412) (lf 7674755346455666966554) (lf 125909249589412) (lf 125909249589412)) (lf 3318163)) (node (node (lf 50031738724379) (lf 864785690750517292) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588751483038) (lf 7010456379322219577356) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69826438291535) (lf 7674737337554715590692) (lf 69826438291535) (lf 69826438291535)) (lf 1026904286984699928)) (node (node (lf 87650737709102135901454371) (lf 102261024309302) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 128106595147913) (lf 6125039689778361270292) (lf 128106595147913) (lf 128106595147913)) (node (lf 2089087) (lf 1071967774337515594) (lf 2089087) (lf 2089087)) (lf 9328820278))))) (node (node (node (node (node (lf 155659) (lf 128652189450294) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 12885426230) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747652) (lf 7231844334202947633172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140204310388927) (lf 7453367415764194721854) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1155211) (lf 8486276976612030644248) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 16643981396) (lf 26941055131685) (lf 26941055131685)) (node (lf 135254830104774) (lf 7453232285785140805654) (lf 135254830104774) (lf 135254830104774)) (lf 3162407)) (node (node (lf 14161191059) (lf 1026926274868150300) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 6051225685288554807304) (lf 12550824099) (lf 12550824099)) (node (lf 61029808136231) (lf 8191291202118238208026) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 102815008776339) (lf 864785690750533676) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223028272) (lf 84671790792716) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411994799) (lf 130852890460196) (lf 131407411994799) (lf 131407411994799)) (lf 94567328481308))) (node (node (node (lf 7158066364012550996100) (lf 13422362631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 17046683702) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027366541) (lf 6494001592850987663380) (lf 14027366541) (lf 14027366541)) (node (lf 3449251) (lf 127556637229126) (lf 3449251) (lf 3449251))) (node (node (lf 647199) (lf 10201235480) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 136354877866086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 69825364451407) (lf 111060741341206) (lf 69825364451407) (lf 69825364451407)) (lf 3178801)) (node (node (lf 46732801122309) (lf 1117021358502264860) (lf 46732801122309) (lf 46732801122309)) (node (lf 16644571321) (lf 6272640657369000624136) (lf 16644571321) (lf 16644571321)) (node (lf 9076870068535266164902) (lf 855785095008075808) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359091)) (node (node (lf 6375612447) (lf 1026915279752134700) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 7453232280287582666764) (lf 14161584323) (lf 14161584323)) (node (lf 811091) (lf 114360350015526) (lf 811091) (lf 811091)) (lf 136348502523932))) (node (node (node (lf 11074117765) (lf 1106016) (lf 11074117765) (lf 11074117765)) (node (lf 126455515504774) (lf 126456320278586) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893198023) (lf 7453340371076686266388) (lf 13893198023) (lf 13893198023)) (lf 3244303)) (node (node (lf 7600842271574581133446) (lf 1026915279751708700) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 1507451) (lf 12819243183) (lf 12819243183)) (node (lf 6913024035) (lf 7453205266386399789082) (lf 6913024035) (lf 6913024035)) (lf 3391803)) (node (node (lf 10268893331) (lf 105557411676200) (lf 10268893331) (lf 10268893331)) (node (lf 104466155389082) (lf 104462731952136) (lf 104466155389082) (lf 104466155389082)) (node (lf 128108541542600) (lf 7674755349754201849888) (lf 128108541542600) (lf 128108541542600)) (lf 3416479)) (node (node (lf 14966841503) (lf 1035930175722176564) (lf 14966841503) (lf 14966841503)) (node (lf 15369543813) (lf 108861046964236) (lf 15369543813) (lf 15369543813)) (node (lf 8121147495) (lf 909828291610361904) (lf 8121147495) (lf 8121147495)) (lf 1105960))) (node (node (node (lf 40134926082057) (lf 83566507819032) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 139650862661696) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933395) (lf 122055723565076) (lf 5704933395) (lf 5704933395)) (lf 3277083)) (node (node (lf 10805715081) (lf 105557411676188) (lf 10805715081) (lf 10805715081)) (node (lf 11215841098488869093392) (lf 6272559592575707807752) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 59930162274341) (lf 855785094605422618) (lf 59930162274341) (lf 59930162274341)) (lf 3342663)) (node (node (lf 101715631349909) (lf 737320) (lf 101715631349909) (lf 101715631349909)) (node (lf 96114251522628260181950494) (lf 7305577262904345001996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 129207784521898) (lf 7305676355290286866468) (lf 129207784521898) (lf 129207784521898)) (lf 83572212072472)) (node (node (lf 106113677861009) (lf 737332) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120453701) (lf 6272586620770541846548) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905775456441) (lf 12752191550) (lf 136905775456441) (lf 136905775456441)) (lf 125353654517812)))) (node (node (node (node (lf 1138821) (lf 136348770959414) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 139646433132598) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 87970862596116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140204243140798) (lf 108864402407486) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1155085) (lf 1026904284635496472) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 15435874394) (lf 59926403964965) (lf 59926403964965)) (node (lf 135254830006422) (lf 7453277321781414592534) (lf 135254830006422) (lf 135254830006422)) (lf 3309863)) (node (node (lf 12013756563) (lf 13422362652) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 7453178234893030866952) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 108203214782563847118569510) (lf 7453223284083444187168) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539301)) (node (node (lf 18143888236565) (lf 7084387488397454164012) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 6493974566855176880140) (lf 106115691389105) (lf 106115691389105)) (node (lf 140203773452463) (lf 828759099599880230) (lf 140203773452463) (lf 140203773452463)) (lf 9328574492))) (node (node (node (lf 2483101701) (lf 1117002667811340360) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 109963645616186) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 7453232284685629177876) (lf 1695823) (lf 1695823)) (node (lf 3178761) (lf 130855440597066) (lf 3178761) (lf 3178761))) (node (node (lf 1302673) (lf 9371981900930087698456) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (node (lf 17114587295) (lf 114359276273686) (lf 17114587295) (lf 17114587295)) (lf 3375413)) (node (node (lf 83572884127876) (lf 864785690750451752) (lf 83572884127876) (lf 83572884127876)) (node (lf 1531963) (lf 7453232278088559411208) (lf 1531963) (lf 1531963)) (node (lf 66527500755017) (lf 7305766425083811184672) (lf 66527500755017) (lf 66527500755017)) (lf 3252619)) (node (node (lf 4228112407) (lf 126455380754476) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 93467883945996) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 7453277332776530870314) (lf 2023651) (lf 2023651)) (lf 9328558120))) (node (node (node (lf 7231862348606289805445) (lf 15436144742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 139650460008506) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714439) (lf 107762072190996) (lf 16040714439) (lf 16040714439)) (lf 3178773)) (node (node (lf 3288473613) (lf 1144008871808172060) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 936859781422514250) (lf 16040452267) (lf 16040452267)) (node (lf 15369789635) (lf 6272631660065350516762) (lf 15369789635) (lf 15369789635)) (lf 3244351)) (node (node (lf 18143619768341) (lf 864793387331960872) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956091) (lf 7674755336560062316552) (lf 69823350956091) (lf 69823350956091)) (node (lf 61030211084363) (lf 8781559994178788212768) (lf 61030211084363) (lf 61030211084363)) (lf 3539325)) (node (node (lf 53330676293663) (lf 12885426228) (lf 53330676293663) (lf 53330676293663)) (node (lf 56629748359235) (lf 8560199054298754662412) (lf 56629748359235) (lf 56629748359235)) (node (lf 7986798647) (lf 7453340386469849055280) (lf 7986798647) (lf 7986798647)) (lf 94567328546860))) (node (node (node (lf 79791760605869319544422404) (lf 10200776728) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884532267569981440010) (lf 13422559304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734814781461) (lf 7453178242589612261398) (lf 46734814781461) (lf 46734814781461)) (lf 3440925)) (node (node (lf 14027071633) (lf 126450682740764) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 7231790284410349322248) (lf 106114751766673) (lf 106114751766673)) (node (lf 107598678076773038304034852) (lf 7453340374375221149722) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391829)) (node (node (lf 720660063086346376) (lf 15301640232) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200686117039) (lf 7453160222693544607756) (lf 140200686117039) (lf 140200686117039)) (node (lf 7315693613) (lf 96768029491236) (lf 7315693613) (lf 7315693613)) (lf 83571943850008)) (node (node (lf 105563922088080) (lf 1144039658134208564) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729259986953) (lf 7231817312605183361044) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905708339384) (lf 13154844740) (lf 136905708339384) (lf 136905708339384)) (lf 1138740)))) (node (node (node (node (lf 1204359) (lf 12483387450) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 139646433230902) (lf 55528894275619) (lf 55528894275619)) (node (lf 1053955576127045770) (lf 6493992585651732906004) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 3195139) (lf 8781560010671462629438) (lf 3195139) (lf 3195139))) (node (node (lf 9887652997286160605194) (lf 83568923951128) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59926672416781) (lf 17046683738) (lf 59926672416781) (lf 59926672416781)) (node (lf 12765696389844703002698) (lf 7453340372176197894166) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457321)) (node (node (lf 15944596496403) (lf 126450683084828) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638307581975) (lf 7674566185375712411656) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407277777095) (lf 7453232291282698944544) (lf 131407277777095) (lf 131407277777095)) (lf 3457383)) (node (node (lf 1279039888305635348) (lf 8412580083304722071596) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115624272048) (lf 7305631306099873546252) (lf 106115624272048) (lf 106115624272048)) (node (lf 1144045712696787118) (lf 909828290939273254) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 9060384796))) (node (node (node (lf 4630618117) (lf 688139) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 12482936890) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 6494019607249497178132) (lf 7449747535) (lf 7449747535)) (node (lf 3293449) (lf 8781650092559614853200) (lf 3293449) (lf 3293449))) (node (node (lf 1433739) (lf 6442778652) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 909811795379175450) (lf 7449485359) (lf 7449485359)) (node (lf 193520556818464) (lf 6051252716781923729434) (lf 193520556818464) (lf 193520556818464)) (lf 3506485)) (node (node (lf 10201768068) (lf 3624304680) (lf 10201768068) (lf 10201768068)) (node (lf 11585104751532957909018) (lf 7231889363602151653384) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66527500738601) (lf 7305793446681575456800) (lf 66527500738601) (lf 66527500738601)) (lf 3449251)) (node (node (lf 10805829783) (lf 105557411676212) (lf 10805829783) (lf 10805829783)) (node (lf 46734143692867) (lf 909828289194442764) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859763) (lf 1044936280029069354) (lf 1859763) (lf 1859763)) (lf 109960223064104))) (node (node (node (lf 319495) (lf 1144042957541720170) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 12885639232) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750363153) (lf 7674755343157132083220) (lf 53331750363153) (lf 53331750363153)) (lf 3211543)) (node (node (lf 5435957257) (lf 5637570588) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 6272523563778688778248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15504007331) (lf 6272640667264605274138) (lf 15504007331) (lf 15504007331)) (lf 3375425)) (node (node (lf 1261025489527668744) (lf 1026926274868150312) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638576148527) (lf 114358336749576) (lf 34638576148527) (lf 34638576148527)) (node (lf 61030076604459) (lf 130852622024736) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 53330676293661) (lf 13422362676) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 5682272796012252938260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114783975) (lf 108863462883376) (lf 17114783975) (lf 17114783975)) (lf 11543863340))) (node (node (node (lf 7379382255801213173892) (lf 837753097467265048) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204227498147) (lf 136352864600136) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531287650685190164) (lf 7453205264187376533526) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3211553)) (node (node (lf 1543675923) (lf 102260621656092) (lf 1543675923) (lf 1543675923)) (node (lf 105564995960976) (lf 81372987424776) (lf 105564995960976) (lf 105564995960976)) (node (lf 128108474179749) (lf 7453376403172240179226) (lf 128108474179749) (lf 128108474179749)) (lf 3359067)) (node (node (lf 828750302635262088) (lf 16643981352) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 864796144299262110) (lf 6272586616372495335436) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61030076833871) (lf 7453340379872779288612) (lf 61030076833871) (lf 61030076833871)) (lf 83572212531224)) (node (node (lf 2617548835) (lf 16643981364) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 84672327663636) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007675) (lf 13557497930) (lf 1007675) (lf 1007675)) (lf 105562444922934)))) (node (node (node (node (lf 1335435) (lf 12886040640) (lf 1335435) (lf 1335435)) (node (lf 55528088969221) (lf 15435874358) (lf 55528088969221) (lf 55528088969221)) (node (lf 1663173) (lf 7674584206371291693076) (lf 1663173) (lf 1663173)) (node (lf 3293443) (lf 111063828348996) (lf 3293443) (lf 3293443))) (node (node (lf 139275) (lf 102264782405656) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 126459138850916) (lf 97318390292621) (lf 97318390292621)) (node (lf 104576584825607806998102042) (lf 107762206408726) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244331)) (node (node (lf 46731190542357) (lf 15301640220) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512780695877238806) (lf 828752500516749320) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076870068535266394310) (lf 7453250305681208459296) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3285391)) (node (node (lf 1302559) (lf 1053936877918912556) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 6272631652368769122316) (lf 1597507) (lf 1597507)) (node (lf 974931) (lf 107763280150566) (lf 974931) (lf 974931)) (lf 128652189450268))) (node (node (node (lf 10000343173) (lf 1106010) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 12483035194) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 96766955749396) (lf 7449862223) (lf 7449862223)) (lf 3260685)) (node (node (lf 1695879) (lf 136347495235612) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 11141079078) (lf 4228243495) (lf 4228243495)) (node (lf 6913040483) (lf 828750302701420570) (lf 6913040483) (lf 6913040483)) (lf 3424567)) (node (node (lf 84022336846697872777953286) (lf 128649974415400) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 909828288926007304) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108608659657) (lf 7453376406470775062560) (lf 128108608659657) (lf 128108608659657)) (lf 3187075)) (node (node (lf 12819095707) (lf 442420) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 7453367388276404027404) (lf 55531042021381) (lf 55531042021381)) (node (lf 958565) (lf 108863060230186) (lf 958565) (lf 958565)) (lf 9060483112))) (node (node (node (lf 1368199) (lf 17046790270) (lf 1368199) (lf 1368199)) (node (lf 10920940888539839889416) (lf 9371972915721065496640) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912791167120) (lf 8781559987581718446100) (lf 114912791167120) (lf 114912791167120)) (lf 3408153)) (node (node (lf 9731940489) (lf 426012) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622121) (lf 5682263782215928414216) (lf 35737416622121) (lf 35737416622121)) (node (lf 1876069) (lf 7010528444612839030810) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 88520954929289) (lf 125351037141032) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216672799) (lf 6124985642184786214924) (lf 69823216672799) (lf 69823216672799)) (node (lf 129207851638955) (lf 7453232293481722200100) (lf 129207851638955) (lf 129207851638955)) (lf 83571943604235)) (node (node (lf 87045020344130017658339344) (lf 126450682986548) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15503794375) (lf 7674521155976508391444) (lf 15503794375) (lf 15503794375)) (node (lf 1693419988264583272) (lf 127555160834096) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 109960223064116))) (node (node (node (lf 106507) (lf 10200875032) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 1035953265466703956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16577716423) (lf 7010501420816051503126) (lf 16577716423) (lf 16577716423)) (lf 3359011)) (node (node (lf 5570256915) (lf 1116994970222805020) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 7453160220494521352200) (lf 3959857203) (lf 3959857203)) (node (lf 127558718357668) (lf 111061009776666) (lf 127558718357668) (lf 127558718357668)) (lf 3342687)) (node (node (lf 85231410240267290920763402) (lf 94564442865708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287591070) (lf 7231817308207136849932) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69826438291503) (lf 108862657576996) (lf 69826438291503) (lf 69826438291503)) (lf 1035911486239457304)) (node (node (lf 11208532131) (lf 1026922976333217846) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035269) (lf 6272613642368306118676) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438225983) (lf 13960151120) (lf 69826438225983) (lf 69826438225983)) (lf 9328869430))))))
set_option maxRecDepth 524288 in
private def p25215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6dc0634f319e6209ba7d0c05b008201e27cfc03d1ccd192632480a89e5b058c7964f9d8082399a7bcc0571ef13e6e0788441018d23d60788443018d1b96372809491cb23941aa88f49f33056c03a4f97870a077a7cac2b91da9105e04684169f2702cc06282f49f230c5c3474f8f84de00240bf4ed99db20d8a7c6c02b01293e2e05982f68dd73c9434f44598dd61162326c64d01513e2614282f48283014c0a981409f0f02bc06082f48c87190c054423d850a0b9a119c23304791ca63a387290b5925161a789449f0b014c126802f00d13e0e19883609ddf3bbc3174f0b82a6034c12882b30d1d0bae1c282ea9db30e0c17b468f80a63c2c37e868f047600240018ed89e17014c31b865d1e151b4638f86d09f0302bc7bfc0c105ed3df614282f09ef70a8c17c4f7981f606a40418331062e05fc7b38f779e0219927bac3a108663b9600580a91dca185a7b9c6fd0d453b9e0458ee69ee308041544f6f82023cda373c6d50dcd1b9637280a88543011c1508f6d840208aa7b5c64501513c9e79381de9ed33c9431e4f6781f604fa134c08304d13d262de8f489ecb0b841c64eb79d6e1a527b1c34f070d1b1e3a386c69ec31c7c3504f5f81223d7635186fd0c813d6e06482f69eb3038c15182f085d30a141744f57810e038c1518f188ddb1cd436d46158c2a1bb27aac2a305e917862f08f538bf61ccc3a387449ea309747a7c6b50d2f1c9434b4f03815e02ec7814f4d82ba05641cc4f4b9d3212da7a4c5c50bc13d1e1358edf9dbe1a7a37cc7470df13d16250848a9e873c0434f47358e6e1cd2325c64b01511bbe3a386ee9d07170c17f830e8d8b1a6c74182e48d1307ec3448ed48c5b0e1c31686c49e830bfc1864f3f86020d6c19b4f3d81c23b3a79dc0e702be01d279cc0df0c493c862e18f209e6f01740e1814a9e6b05ac1c880e703d139260b58e489e430bfc7904f3384d63cc60548ee50d393cbe39f869a9e5b037c03a4f2b87060baa794c72f0d153c9e33c8f258e5e18ca78dc05704a23c6a791c05502811ab602a86ac9e430c3475a83369e3f1d4c3624f1d8d3a3c141734f1b805a01a231dc7410c753b4e76982e69ca316b42fd8e510e4d3c66023809c9e2f020c02b81fb1e1e1a2613586891e2b1d0434e4f1380ae3c3a788c1a1032202a404986e58c861cfc31c4625810e00f404e46218dce185605486250c990016343868f0c2a188431786e50009191e32380a8800b001403646e38e5e1b8a787c1fb04793c3607d8efc9e1701a4000813e9e1301047324f0781220b9431d8f058e821aa2781c03f00e93bfe77f80a89dfb3bf40544f018e5e196277fc6590e5e191a77ec6490cb604fa356c0a90c8e186e30d865902890f5e31086ac800b00141eb4ecf810e3b3a77dc73f0ca93be610e89809def053403a4ef580aa00bc06981531da301a40548ed10c5d090602f82409de71c7c3334ef18a7e08c2777c6150caa0502776c73f0d0d3bae02d80749dd31d043314ee784020a0a772c7410c893b8e1c1842f03be02a47688674831702240c54ee18152191c76fc61b0cb2050276ec10102953b6e0b480749db304fc03486550e7e18ba328c7410ca139de0468e769daf00f403a471b8e8e1c6a119c68f01521884325422d845a004c1194ed583f608ea769c0a90d4e3b4639f86429d9f011404e4ecd80b601ea765c015004a08aa200c04308011d0e3a185fa9c93039c03a418d81120632361c3cb09190dee2e28e4886f30dec06083788c5718ac3614eb59d6a1b12105c209041616ea764c5410bd13b1e0be81969d8b1ccc358c7470d61189e39a86270db60e1a36bc2d9070d18a638286290dba0e22316c62d0dad18162e686049d870e2418e8ec18dae1aee3a986ba9d7f12d475ec6ef0e8e1c0275dc1d707113ae62f886048d671acc1c48eb78c4e1b6a3a8c7511d6b1d4c3574eb3861e39ee2fd8e7b0d65178e2de85e29d630bf411b831a9d5f19bc378c7370de11bde37b87530cd53ab62e8860c9d571d4c37b4ea98c4e1afc18e4ea7868a0d1c18382809d4b19bc751c7370d653a86010802309b93a7e10782cf05013a76166827e9d3712d474cc7350e6e1c0a74bc5cd06aa0c6a74ac20304020d22749c3450692022c10082cd05013a461b683449d1f016c07480749d1b04140964e8b811a111c1d584169d1304040964e8796ae0fac5a64e85825a00841184e838e7e1a9a2f7c5d50bdd3a0605980c303d5196e38f865a9cff0f8c73ec5150a3616ea385c5fb0e1639ee39b87489cf3080c10285ba9cef112420b4e758baa17a2739c0e7036e057c0f44e7188a2031a737c5af0b6a122a736c5d30bdd39ae25284b89cd3039c0db815f03d5399e073805b02d601d20f9c0ad017607ba0f6c1f3015e07b2732c05b080a01e2731c5d10bd9398617b8e5f818207ba72ec05b01d201e22d8c05b080601e2247c2c90b31122624785b10911396e0dd81ea9caf110472b440180b603ac20080789cb3016c075840100ed395e1fd845e9cab17ec1c387450e8e1b62729c4970bf61bdc728c7530e85393e103827e9c9b16f42f084eb0e661c263a387089c9716f42e285f10a4a14a429585731c9317843018e478e6239163a98750822304440c44e438b7a17242f14e418ada25d271fc5f706020d3419a4249840e0b2c1244e3d846e09722efc5bd0bbd) (q (ReplayFast.packedGroup 6 0x36be15a808303f60cc4137869d0e82191434f872f0d1618cc30c81ab00ae03e4647818f162a0354128802d01523c3c005806d085e14041cf83cf07ca0f8c69f4d91856a020c0fd833104de1a743a086a91a472bcc60580d504a20baa671c155031e30f633181de8c37020c15a8075047e186c0fd81e3029a05840ac8bb10e5e1a7c137833119d12ec63198b3f188619a606a8f1a8cb307ec02b80830d3e1a7439787410c3218cc3458645001601b478780a9079e0f94280842f07c633da30dc23f03c605846cb41e3836e01ee07081ea80eb08fc02e807519c636446d7808103560cc415f81fb04de1a8c37e866903c62ec430d86591a46064464780f9187a056c03d465980ba06dc0af814a8c37020407a810102fe064c61e41e38c36371a03ac23f0cb201d46e0407b9e06052a03ac057056a017404181fb1cd2078c6da8b83198e033c14481a504d61a743a086450d5202a468f824b04a633a466a8d0102c6010403a807b1d1303ac1fe8cfd086633da6dac1fb056a36d45db8d2b1cb3033c14481911b7139261448bb69b6b0ad40fd8e0700ba058c6da824b029602bc78180751b9e010464780f91839381e07a8101191e373e6e78191031e2da26e7cb990326302a6dac2b5010607ec198826f0d3a1d043548db505122e6406c82ea9b6b058c15a8083066209bc34e87410d52347c5cc80cf1b72064c6da803f181536e6041833104de1a8c37e8641191e00040484d1f856a347a6dacb9903263a2460541e383c6186c67441e383f6020c02b82b503560cc4137869d0d461d0437e86450cee19a46da8c8f030603d407c861b056a01746218d2b02b603641c281e3029602a40e284a31bf136d606f805d0c363e646cdcd2b031e310a68fc0d9070a0b92681c289050e2e8a647c08303560cc47b0817e8cb30ad46c58cd9010606ac1988e691a2e03646478ba70512064413686a30dfa19043348658991f186c6cb4663810619ec33b871f0e821a843318f8e8c3700f402e8f2c85d33c1434e42e79ebe09b211fc61b047e366c6e78cef1b72325c02b82b3010206a40fd82e71a6203641748bbb05120644135869d0d461d0437e86450c8202a40488029006e00cc7038c471bca016c0b4807b1cb20fdc70884331c150ba667780fb03520204643803d01be016c77b82e8990f037c7e342e983f60acc02b8f4685cf0ba45dd82e70cab35dc02086259cce3792173c2b3010207ec144826b0d3a1d0435480cf04960b9a174c05b007a39246f2423f847e338c6c88daf191e02040d5833101f6015c15f81fb062e3efa11fc2e90c4a370415a808303f608fc6378b6f03560cc4067828904de1a7435187410dfa1aa432086691926195463b81910cb30244000817e8cab0a240678f9d02d6320c12582e506cb0e0c192423f83f6020c02b82b5035e0c5c32a8c871706331c0678289070a09ac34f869d0e5e1d0432c868b0c8a1b347d6823f01520d945f98501085e15f42fe803f19d2340c76d80b10b31321e18b81af03f6020c15a833104de1a7c34e872f0e8219643668f671f0605341c183850d4f0c946954655862e07ec0418057056a19545c1828904d61a7c397868b1daa092c344cfc30082335232ac317035e07ec0418057056a0cc47e04625856a016c6c58cd9190e2e9c04181ab066203ec144826d0d461bf4334817f0322064c68b8c2f01ce00fc0b2807485d3016c06f803d0d123ef46708c8d1dee00f406f82b51ece195439f86a71b6a347c06c838505d218926dace671b693ef67de8fc918dd3f2e01e80df00b63bda7e4c317035e07ec01e80df056a3f146638fc90e5e3b6c6744fc98106037c34f826b1f8f0a143124edb80ae016c32c8fad1db62fca7e2c03d1f87016c7248ce89f7b07ec0418057056a06ac198826f0d3e1a7439787410cb21a2c33b86cd1f7a03647e183171daa0b8c7c14fc3807a016c6498e4918ed3ef601e80df00b63bdc0d5803d01be016c7b38c931f3e31dc1c281df031e3b6c5ee4f678356015c18b8f668d131a2466c4fb981f63c6602a8ede8d1300f406f805b1dee321c07d80550356362c19880df056a3b7c344461b8c36384a777c0fb0352035402b8eef1e35357e00b802307c51ab60408fb88c37186c6d246898106021c137826d03f20a1478c8d5e86cf1ab40a284a70cba1b4c1b3461b8c361a2418b8ca69f7703e45ee4fb7808a04b2344c2bf00ae3ef45878ce319c231bc06a8251010607ec0d78f0b1daa1a3c663868b02a21cbc5f9869f1e7a0a14135461b9f76186c6d283171f6e31ba30dcfbb0d123eec04081ab1f7a36446c58b2f190e2e9c15a833100a603ec144861b04d93ef60d5808100ae0afc7de8daf191e0cc40fd8fc181f63efe137861b8c361a7a7dec2bf00ae06ac0408dc1066207ec137869f0e5e19643458ed504a22bfc07d81449f77366c6e78cef1b722d145dd82b3010207ec12880d505123c74135468999b22c3c6718b8319c2015c15f825100fe0a243444fb9830a3d8613786679ec2199a7dbc081057e0c5c6478aff191a2dbc12880d5066207ec1448f1d04dd1b4e37e86d28d9f0afc02b81ab1f063b54345872f0d9d3ed66e38251167d3ece6cb8fb1862e324a374c6d50dd13a3e0208e8e9f3300fc7cc4faf8e7e19827d6c0f7029e04fa7d5c2ab1f53038c17b4fa783fe3e9616982409f47) (ReplayFast.packedGroup 6 0x9ac34f8f011e093c7601980909e0736940368f031e3a2c545d38f2182d234aa78ec1fb010606e40708f3d050a0b9c1c181e902ca059c59f4f039b4a07ec7818b1501be3f1c7844f1b84563c5e10285669e1f34fc1fd8fa09cc307ec15882871cc13c0e6d28f031e1d3c461d283f507913c3e0708f0b050a0a1c591804701393c2e0fd8f0985623982781cc871e053c1e16a80c69e0736940fd82b104d61a7c7808f9f007a310c07c86c51e06324a782cc43192603e4781c1a91e451d1e27b83c88d0f1d1c343812d09e6041c2dd85e7065118fe07d81a10c7218fc7d7867b02fe077c197838306ed3bde75584a3092d3bd60d0818f005a0b9276fc4f704593b761b282e69db707e4017826b0dd601a276bc45503c11d4e14482b101061d4c00182e69dab0aa44394ec9806a07e474fc0911eba09aa74ecf1904d53a367808f229d0b0e441924e7f81de07aa730cf1d04d50ea62fd86df07110e9e1d483a70b7539761c880e11cb306e40f74e5782ce01ea727c62f1b8f3bec7914db9863636d635d86ae9b5f1a0c34f4d9781ce05946c8c03f1dd5362e0c98d228d9b09bc78a86cc9a4703e43a44d1f81f605121b3c1b306cd345e0d88ede85cf0ac41734c8f857636e23a9c07f1e0d1b9603f86e48467015c119474f819a3c423a6c0611cfd001602c80048e97068c77a47498576323a1bdc5f106f51d1e0248e848e8b03b4730474183463eb239fc0e91dad1cde0308f9a8283068c0a0472f83463c2a395c07f1f191c9615c8f168e4717dc79047218bee3cfa38bc049045518162f8860480d3014c034406f80a601ba035c05300d501c602980708ab317cc2ac449f8bea127a24dc5f50935125e2fa849689db16fc276417f810205fa11dc0570475025603f809484d7020c1354181810206020c2c0810309024603f80908823021420843d580b20f521ecc05907b1060e0408182828b01540a2414380aa050a09fc055027d103e042840e812701fc049409780fe025a188c5c306210c3e2e1830e8627170c18944778b8211da23ac5c108e911ce2e08472861b170c186426f810609ba300c5f10c010cd62fb8334893b17d424e44998bea126219cc5f706710cde2fb83368bcb16f42f244718b8211c2301c5f10c0513be2df84ee89d316fc27444eb8b7e13aa38ac05d1f311c1e39b87148d7f1cdc35f46958e6e1a52370c7470e5519b63a3866c8c331cbc30c46838e5e1a0a329c72f0ca5190e39f86428c271cfc30946df8dc21b7a365c6e10d951ae637086b88d331b8434c46738dc219ca382c7070e091bce38386f28ce31c1c33847118e4a1c5a386c7250e19188e3a9862283fb1d4c0fe46ff8ea61c4236ac6d50e451bf636a86fe8ae31bf42b8471f8dfa1c82342c6fd0d0919ee38f867a8c2f1d0430b46818e821a022fdc74f0bf51cb63a685fa8e571d142fd47278e9617ea38ec7490bf516b639685ac8cff1cac2d646238e4e16b22b8c71d0ae107f633f81fc8017188c005461f8c3e002a30ec61d0015186630c800a8c2f185c00546138c26002a172c0d300a60b92628c33103560aec1b04bb180ae3e52355c1a10d552e9e06f803d1dd52cbe2e18f408d8b016c79d46a983723cd2351c5d31d911a762ea85ec8d37022c74f468b81163a72343c0491d19198602685b08cb303ac72b424580be0912121c05f0485091e02f82468507022c141427f811609fa140c08b050119160458e4e87c701841f1414b80ba052a03bc05b00ed01f602d807c813b021c04e407980b601e2088c0890221062604481888c6705747b742eb80823972174c0eb1e11092602f824880db01b470942e78d8a09aa11fc25101b206840fd80810566015c07c8155031e00b478d862f0e7e184c33086870d36002c35581811e1e3b5413584c508d20ccc2e7828b1ca1045e0b18de480eb017401e8f3a80db08fc03a82eb00da3762054c05d036e05840a5406d856a01b40548cd9161e2e0c6708cc704a201fc14481fb04d60ba468f40a98152045c6e042e59e4e01a208bc081056a0cc40fd826f0d461bf4320811701aa02045e582891f1909b602b8069005204b208bc2b5162a396456c40a981020ad46c58b2f1a2e2e9c19880d5032200ac14482e680db370467181b7056a0174041806d17e633645878b83005a015c0fd80d504a20a24135869f0d3a1a8c39787410dfa18cc34586a90c8219a476a82e50122053408b83530296008c32c406d8106338c0db82b500ba06ac198826d03f609bc34f872f00da052c0a68161176101b615a8083066207ec137869d0e82191434f872f0d1618cc30c80570356008c07a8c8f185e035412880a91e1e10bc2808c51032600b4005806d07a60f941f18bc298a314042178b690056002c03683d307ca0f8c6284c2f95e6064c56c426d81062e9c617828901f2064c136866702fd338e0db805d02b23b72175c2eb1bb11aae04080f9031e05fa352c1b702c201ea175c2eb1b81186e35a87250d490bae03a823f0c36364467182eb161e331c3558bf302ba33a2175c1fb01060ad402e83311b5e09bc34e87410d52348c0ae8d2b167e3ed406982ea9a470ad46914ce3856a2cbc66c8d1701aa06ac198838519c630bc0ae8d969b2336946c88b0f198e1aac6da8bf28d57094406a82b502aa3c6c319872f0d560baa6c8c05d1b5e36446dac1011f6d))) (q (ReplayFast.packedGroup 6 0x13cc1174acf819202bc05882b107e601c4566c62f1e0a18da03dc07b198d1a1e6d28c871e0e33fc3438f2b029a369433e8acd008a011c3484acd81b207ec7a08f08847f2b34567823f18ad3cae0a68da5190e01ec5878cc71cae059c66a8f03008e3d02343cda5190e1a1c783c25116a11a1e6d281fb190e01b455c80d91e0e2c3c7878bf3008a18cc63781531cae3c2466a82850d0d3c3e0fd82b102aa19a472b862f19aa3cbc0238f0e9e0f2ae46d2806d0cfa3c1c0088045008e3cdc348815502a62f72783cf070c663c64653c153194d3c6678c887d1e1634e278cce571b053c1e66c81a101b207ec1588083010e1a443b4887d1e0e09ac785c2851e353c1e02b869f1e2a3c947b5866918bd1a4672b8691031e307266cc15518b12ae6036807b1572331a643cdd91b8200f406f82b11b4a07ec66c8f9f198e3bac0a6816902c62fcc6438c6f01ee09ac0d18f1899b3369466c803d01be018c33e825300f210147164cd99bb233646e044598c86116266cc03d01be020c1588f0719b233f402b81fb01ba2e9c03c8e6702c6331c63781a3190e09ac7958f1504a63c2a795c0dd1e113c2e7b58d0108660ff467b4f078562020c01e80df00b6021c0368da50cc2015c0fd80d9174e05340b481631e1e068434f86a11e2a3c04779867b1e0e3daa730c2d50b3134e606c8f0a99530364784467d9e5601b46d286610cfa06846548d39029a18cc57f80fb008a3d040fd82b11d3934e60368da50cc219f40fd804501b2020c04e82851db932a60228b2382d23baa33ec1a103f60ac469c814d1646037c579818f01f23d7433e4b239a72053406c81a103f6015c158808319522bcc0c780f90cce39841978b23008e3c3c656c1a10d3e1a8478a8f011de619ec7b5818103c2077c251838316a60de43048b55087a3c8c5a58cab89022bfa654c14d010e07ec158803d02c63c3c02d80d90342015c15880830d3e1a8478a8f011e523bcc33d8f6b1e2610bc7838f75031e03e40f081810946398465581c71e4632a2655c05b018e0b547918c83195a0ba42818caa9eeb3cb45ee4f078342317c0c780f903c206042518f07038e38aa783c42f018e0b5478384371c5d3c1e7918ca498bf10bc62b8435086e316c62f81c71e0d3cae06f8b508cfb02bc05880d903420ddc1c181df015e02c4158867d0cea3c161eb8f2b1ec134e65d38b508d0f3c6c43e46619b4a07ec158806d00f6092c12882530cc234e45cc8b151a1e34ac6a68289019e01041358f730c823c740b486869a73094c128824b03f634e46cb8fb5072239760b383249a730ac469c8bb718860a24067819300663a7a69cc2b11cba09ac7b986411e0a03740678d3915b22e8c1748bce9e0b1aa47824e5d8512340c7ce8ad89a732d3c7ce8d808cc3094c128824b03f6015c15880831cba2c546878d2b1a9a037c01e8ba700f205a40b182e90cc20ff46058c771a8e34e469f80f903523dd272ece5d01c2094c12581fb00ae0ac40418fb51ae237ec01e8d970d8a01e417486611886324c1fe8df51bda03e40d48df11eeb037401d8f749ebf059c0f4468d9ebe199a03dc07b0d1a36940fd8bcb01aa3e0e1448f089edf01a40158bb69ec307ec797826f1ebf0cbc1bb4f0383f60ac4135869f1e4a3c0a03dc07b1a913d76197866782fe199c1374abb9a8e10dc21a8d4f0c12352a03dc68d1b4a01b403d8df7029a2aea7a3cc591e4f05446534f21889e3bbe1d283e280f701ec7778df6911304a4444812a9ddf3bbc023816701c207ec1588f030c5e3cbc787cf4104d53c0e3348c589ddf395c6b88e5702ce058460e8eef190501ee0dc807a9caf035415882871db52aee0708ab983720e440f8469183f6015c15880830d220a1c60e8ab9157603e4334802d0c5e18c47768f2f0c26194411d8f1304de1314094812b0b9e0ccc444cb2f08ca1a9e31186ae8d2303540fd82b11db609ac60e869f1e4a19a2346cda503f6020c036868d029a22243488b990512033c17383830d4d1a460a68691019e3a145db4691829a07ec0418e5715b20a243484e57829a039c79380411dd5392671685051c4522263468fcb16a11a461738383064a2cfa346ce49019e1a345cc8ad90d223e745db4691819e0a9c6818bb702d62222346ce4901ba029405080c91b4a0ac403680871cae2c546a3805b1e06343c7878f130d1a1a4432d86d50b02353c16a8445018e070c7968c769e1f0ba46a685051e1d3c0e0fd82b1050e09ac34f8d2b1e022e9c0b4816318163c0c63b4e57819236940368f211e8e011c72b8f41850a027272bc06d1b4a3c8405080c903f60ac4135869f1e022cfc0dc83911cae2bcc07c8f4103e13d1e0dc81fb1e8e2bcc72b8b3e9e8f0ac4591828704d61a7c78080a101f22cfc7428f4182c23c8c57f4f2180da06e40648f2102ca07aa790cc871e42369279fc5d90c153c860fd82b104d61a7c78080a1174e057c0b58c4319263c0e07c8f229c9336940fd82b1010601b47818e4917322c54144826b05ce3dcc1c186411e3a3c843534f3b8202052a78ecb991b9e3c746054e4983f60ac47248ad9051209ac34f8f731e0219047828ce315fe3cd60d48f2d81f63c8a782cad9185e3c745794e499b2e3c9c7ce8e4902be2edc14481fb05623c12724cf9d01ce06e40fd808303d20e0c72482e69e4f07ec6818f089e0b) (q (ReplayFast.packedGroup 6 0x1cfa670cbdd1b8e324a32cc15b1b4a0ae40fd806d0cb22d1419887491ef209bc07c8aff0d422bcc0db81590da233640f4489d97761d247bc80f916de1c545b4465999c21962362cde503f61d2407c8c4282b701b46d282b903f6020c02b815b0d8a376444e8b4515b20cc4043826f0d3e3c547808f6b1ece10bc57f805d018e07145a984351b0710a45a7489d857207ec44e8d83177522766ec82b903f6020c02b8f39050a09ac1a38f151ed6227417b4dc780b605a439f489d83f60ae479c828504d61a843688dd907062e9c44e8d31031e311c6d7c1691bc9227621782b906620d8c2fe8ab90aca2922362c15b1b4a0ae40fd808300ae19645a28ad9066206ac043826f0d3e3c547808f6b1ece10bc57f805d1f4519666d282b903f6020c02b805b0cb22eec19881ab04de1a7c78a8f011ed63d9c2178b6f036e057c06383470ee1196615c81fb0106015c79c803d050a09ac34f8f151e0219647398e671bca3d9c6494659807a021c02d8ba70d8a0794063842f1ed6191e0d581a9192d056e6d282b903f601b41648ce102b62d1458a8331031e09bc579869f068e1594780889d1ece2bfc0ae8b3e82b7376416482b903f6020c02b86470cb22eec5e88dcf066200fc137869f1e2a3c047b58f67087a2dbc5e1815b07f601da32ccdd90592020c79c82850cb209ac1a385651e2a3dac52483311c2e10f4705464785920ae40fd80571b5e191c5e44daf9bb20b2415c81fb0106015c79c828504d60d1c2b2869f1e2a3c047b58dc71b5d37660d581a11a61371e21b8e17066229226d7ce111a8e3d9c0c78ca50e2a315a6c1cdcf06621c541378b6f0d3e34e67808f669a073ce404e8b15008a063c5794ce180da03040f782ed072a2edc79c8b3e8c8f020c5dd8bd1066206ac21b8f30857b0af43234cd987060e546288ce31f6532b61638c9d87260bda646c1c706ed321e02986431db6128c1478e528007002431780690002000c3a4400986620aec7d78f2f187a00241374c5d87260b1c7ac4c3d866206ac0bf4c39858e2ae25e7c38f058e0bda5d6c36b018d2b3e2b38205099a08c2566c2c7038e23d2561c2c701d23d52560c1c7127d07e60fc826b1b5e089255cc5990b2e2ade2698566956b068461e49518c7619da1d3c3a707910b96015819105c924fe16a8e7090c313342b346538ca618f2036c06d1bed1cbe717843f1c551a4638a8c9280db01b46ec4675819a18d433d8e5503bd19861468ec885cf13cc2dd41298056032c74f407b832603e401580cb03f6020415c805700d218bc3188eed1e5e184c3288bb11e2609ac13785cf098a0a34199888880db01ec0368da500ae0acc33080d9025233845c1808303f60a24135869f1e2a3c941738bf30c6631bc0d18f6b0cea2c3c128802b02a601a233ac2b319c22e0c0fd82e717e60a2404180d9007e05a476e82531dd63b347448d0085cf03640ca80330ce904a61738691175a04a40aa8153187218cc6464129805606445608ac304a2068406c834b05ca01a431786311f5e18ec3288091052e17ec3658129187218cc64680fb0e5e38fc0bf412981f21aac094875385fe0cd2348c2b303f62f2c015869086cb14042a342e79b820d9417346878c662da21b2c68716a200a40a68bcb032200dc1b282531d9a38b42018e1e86cb03641b287528d0f0acc0fd868685cf07ec06c82b305ce094c3438861127e25441448191012f09ac7b98641012d25460148bcf16de058c3198ecd16d2100c01d8bbe90c30acc0fd8687000206845e582891d391a1e3488bca85cf07ec173868710c224fe56c8aff006618cc579486190c218cc0b48b6f05123b52430c1cb1b9e24fc0198b6f02c62182343c2e703f6072c159869115b22dbc0b186331b9e2182173c1fb0566015c34382e701f6068404080d915b20a240c8826b0cce0cbc65642e7805207ec04080d912a205a417382a71a0621ca173c16905cd25460fd893f00662f2a49fc0d91f062da2343c1fb01020364159869115b21a1c0fd803f02d224fc5d182e7864a21f41c18f0b05cd24fe1098287054e21ca348c0d9032219d2343c1fb01b2072c1598dcf179619d61448e9e8cc3369403d806d0cc233845c18cc703f60a2406786a9161e094478446618cc2370203dc07b1bb1193e6e3864f0cea04a40ef867d861a1ac432dc6d9070d187679183158cb6187203dc07b1b810ac67278f84847f0e4407081b9047705840f8407b990e3694783807b01ca36940fd82b1190e01b41a5823b01b208fc55a8ab7161e3c3c5f9863318de054c39783150d0e0a2c2138cf5006201a43178f2f159a09ba11fc07b01ca08ec6d2806d0cfa08fc3198ca70c6601140728f410d0f03640fd82b104d61a7c7928f0100d2000401884270282327211fccd90d22011c78182851e3625d211dcf2b157101ee6d28c871e0e1a1c07080c91b4a07ec643806d069601ec11f8ab5156e2c3c11d8bf30c6631bc0a98e571e1233541428717040608142b38e93127e1c8c4a8423b83f60ac41a581550cd218bc7768f2f047609ac137828b06022b3619b8f1f0e8508fe34380e100f6032405780b11b4a0ac4036867d047e053472b8d39050a38a45678e2d159a01a40188e1f1dbe360a11fc23f0c66329c11f80451e3108fe11f8cd9019207ec3488f09050a2b3c4308047031e317443e856709b6) (ReplayFast.packedGroup 6 0x129c0ae8d4b0d1f07140a5407b981630740ef82a300f518d67ab8d711a1e063c60e8101008a04be0ae812e8b5b06dc7ab8d7107a70e5411d426d9eae320a04bc1df00f70e0c17c40038012369415c81fb00da01ec09c80030356025c5dd802b00d218bc3188f2f0c7609bc0bd8092812f06ac5658ac91bb20ae40fd808300ae025c79e8c4701f200b4034862f0c623bb479786130ca22ec4789826f098a173c199817b025611942d6862b0639000e0368da5001201ec15c81fb000600c41378331177600ac03486310c761b3c6238ce31a6201c60c8809280630ae404180570d3e3c547928f291ed601a40388f13085e00c401583e507a214045df8eef1785000e0368da5001201ec3478de50d1e0ae404b826d1a622b2c564800302720b640c08c4702ba21e41e98d770e2e3c5c43e43d3857207ec7c2862f1dda3cbc5d88f1304de173c199831d05633b041c34181857207ec041805701f200b40c780690cce18bc318863506663ebc77686130ca219ec0c08bb11e2613140f084690b9e321c444426d810e017415c81fb0106015c0db8f3d188e03e401680690c5e3bb432186131e2610bc1e980c71c160b2470b8481087e3852001c383056235e40018bbb05ca34c2001c2b903f60cc40018e0704de373c34f8f2500d200ac5db815d04d935e6709868f857207ec0418057066209bc34f8f151eae3c947948f6b1f0a01a40388f13085e00c41f283d10a0235e47778d7a85630e54158868f1bc91b3e0c980928d1f07ec5db8ce30ceb362c62142b1872a3d5c6f282b903f60cc41378d710d3e3c947c2407b857207ec03d8c97066209bc34f8f251f0a01a4641802b1c9d01ee32382b903f60b64347831715922b2c03d8d3105622eec015819100d204a4148867485630ae4323868f062e03ec1588d770d9e3dea03dc2b90c8e1a3c18b8de501f60ac46bb8acb15921b3c7bd8bbb00f62ace72e8c468d9f0e0c15c81fb1566325c19886cf04de3ec434f83951e4a31dc7c282e51906393e7ab8b6e95670e0c15c868f062e37941ca8d311dea311c1728bbb1d9e025e14282a31db635da004cda500da002404b8b0f01d20b1c55982f69bf332b46634daf99d2345e074874295670e3c6744097857207ec04b80af01d2038c0768ad9162a06440d08ab31a072bfc59f86330d522bcc19780f90ccd2ace0d082c7057207ec07d8667065e0ddc1c78b3e812f025c5594ce195fe2cfc591c1c3071e18cc3548af3065e09bc3508ef30d5608ec58a4ab3979e2cfa08bc38f0372193c7af8c2e81ff045c1784097812e03fa558c1631e6e00447754097995a0ae40fd80971bed1a2626684f882cb06446954097811e0b1c1c7874305e2373c142809682bf064c0f48165188503fe15c81fb02be1a2407f8b9903421c546e78b6901f2199c1978bb70d53070c163838f06ed03fe0e182c7057207ec02b8e1f1a56068407f4689857207ec02b84a30d522dbc5db80fb058e0e3c178828504d61d0c6e786670d120cbc6468bcc8e8700fc59146a989462f3c3a18c93010e016c16382b903f6015c07d8667065e1aa40e38df90d1222767c4826a8d530ae404180570d5234aa3a1cbcf09460ae40fd8d03050a09ac34f8f011e5a324a354c0c71dc60dda344c0fb1a2d128e0d081a918ed057e2518075176e057c73380111e6d193e0dc8393058e0ae40fd81a901f61a32251c1b9058e1aa464982b903f6015c0d480ff176d045e142826a81ff016c04180871e72031c142842f1e6500266d282b903f601b407f80e901c603b45878b45162a2b646ec83310322199c00480010c72024a07fcda5057201b407f8cef161e045c66384a31706193c63786890cc23354747816319d11a260ca871517e5193e2518b83022e331c02b83170c9e2fcc01981950e82195c331c63b0125193e18b84a31706045c66381a50c9e3354747816919d1193e15c81fb051a09ac34f8f010285128e08b815b998e0ae40fd8f39050a09ac34f8f0102b631bc70f8ce882b7015c18b874117e6371c67441179f8a2e0c08b8c6f1ce60e546744117862e06bc08b8d9717e5045e15c81fb01ee04fc32b8f1504d60a3434440ff9b4a0ae40fd808300ae01b40ad84a31bb2195408b8ab115662d1458a83310e92323c331826f01fe0a440f086a11e2a3bcc7b587431dee060a08bc2b90cc20b6444e8d771d1e045c15c86611bb207ec64b80fb0cce0ccc6d78c9701f634c46ec8c470066193a44ec2b90cc207ec6c58f79113a1c546218c1d02c63a3a44ecbdd19063a3c0b48c928cab023c15c81fb0322373c58a8d31066209bc34f8f011ece1c5463b44a383f605642518b451b163de45798ce315fd128e15c86610946195232cc2c905e9128e0fd8d8b1ef2128c0af8e8f1b2e30720acc08f057207ec0c98625168a30bc198826f0d3e1a8478086d11ece336457f81b702b207a2312c659188e00fc3124659857207ec198826f0d3e1a8478086d11ece128c739839519b2310a251cd9717b9056e6d282b903f6020c02b806d02b619646ec889d168a2b6458a83311ef2021c331826f15fe07843508f1500ba3bcc7b58183085e128c5a981c50902031c5a582c9087a2d5244ecda503f622746d2806d19c2393c70f8de49c9f338464b82b903f637647dc8fc704d533860fd87491ef203e46708e1f0e2a310a70fc05b02c6)))) (q (q (ReplayFast.packedGroup 6 0x36bc03a8cef1586335401e80c91f8a331c06d8cfd00f6093c7328d0080f7331c06d8cfd00ea33bc5618cd517e600e46748ac319aa00f416380a301920e3c732840105e2340467a828509ca07e203ac0c900ea2e0c06880cd19fa331c6748f9d02d601f466a83fb080a0a3467b8d010a0a093c39240759f8a056a004c00101923694036800900ea01ec04b8ad9019a2c5459f8633022e2bfa04bcd171b2e029a03dc07500f62cfc3198aff01f60b1c1c781fb0142025a052c1b91ebd01ee0648cad1b8e34ac06d84291be901d60fd80a3019201ec03a8c2f15b2033458a864f19c101d603a80a5014d03fe07f80cd01b62f2207fcb9901a2351a053cbb7019a34aa052c075072639cc0dc839301922edc0af864f192501ee03d8af3167e032405180a101f207ec163838f16462bfc04bce8d0146032434f80fe80f7021c16381fb014a028c064803d195a01d45d3807907ca05c40e1807b0e6e3ce4202828504d61a7c3718e231c920f6203dcd2b01b637d203ac38f058e3d6a004c0011b4a01b4004807500f6029c11f809715b2033458a40979a2e025a053c07500123694000806d16a2371c6f2809781923de4348407b801201b46d2800100f6365c59f407b8146032468b839502ce029c0db81f080eb002408a8da50002028c064806d00ea195403d8ad91a2e2eda03dc06d1b4a000406480a30012045403a8097167e028c064811500ea195438a807a812f345c58a80db1b0501d60ac8625012e2cfa004cda503f6000405180c900da002409480750476060c362423b847603e43a4823f97760334698423b981603345b441839c3e384c0fd8f791f761d2203acda500da000406480a3001201d436241819bca07ec31a40759b4a07ec03680010192028c004807502532d146918af280eb03240b58031872a3dfc0f4400983f601d46e78009066209bc34f8f011ece00c40388e1f1b3501d60ac809700f62edc03a8b3e80f707ec03d80a6812f07ec1e980a71f3e2eec04b8b6e814f07ec5a28aff012f0cc47b38f4304dd01ee5db8f39050a09ac34f8de51a72324a038caf3031e2c52018cc77031e2f72004cc47031e34c2001c463092d00066e08da500da0024000800319fd001607882f680070b1c01881a1000634ac0768c9c800700c40d081a90006093400282c7057207ec1c7807b173201c4323407b871e00c40d081a900060934002819f058e03b41788285047607ec15c8b6f0cea04a40c98bdc800b01ec6b88c5d1a55000e01881ad0342067c16382b903f6000c00284a31732352c01580690c5e3bb47978f1304de0cbc1c086091a9e141c2408d3e800b000c04b8031033e0b1c15c8393094d000e04b80310302000c0718087035a0684053819f058e0ae42518d4b00ba060c49f8acd089a353c6a38d3f0a0e0fb40028f12830306840cf82c705723e143178f61072634aa04bc031035206840cf82c705720e3c7b0862f1f0a01a4015802d00f61a1c5b7407b871e0b1c7ac8c83047e343a018c2b903f6020c02b80970062093412a8181176e35c46fd802b052202cc07680f11a5637d40c8807b025237b4142804d09ee08bc012874f086e10cc6fe8df10a2e0b961fa83e285230b1c17b82c7072634ac0c88f89025106060c0838f058e020c3258f7305ca09aa0c0cbcf01e202cc1c782c703020a440c8864782520b9614282f2852303c407680b3058e35346a38abb086e10cc6a78d3f0a2e16620c0cbc9086e10d45e88bcd0c1230e2018c0970c8e07ec15c803104d60604137834b0bee0b645db8d2b05ca0a445628e548c8f025c0c082c705720e4c0dc84a79ec218bc7b7418183f60ae4018826b050a09bc19782c7071e0bc4097c0af06ed025e1638097025e09347d4838f02cb3d5c6b8412f857204bc31781fb1e5e09ac142826f0bee059469584a718862b140c044a781c63b3a0c1c05d0386031a0b2c12f0c5e0ae40fd8f2f04d60a1407182c7071e0bc2097c0e3058e3e147d4838f1eaa35c204bc393058e3ea2001cc5d1ae1000667f80091b4a01b400180e301da03c40008e1280f700ac1f8806b1ed2024a000cdd9057207ec0418057066209bc34f86a11e2a00c47928f011de619ec3688f6b049a3d9c0388c3d030603d400080f900d601ec04b84a7070605946958ed71be9025e63b8ed7194901ee6058ed718ad01c66e7812f16de064463b400380da000c0d58dd90c8e0f4c6f2400380123694001824d057207ec036807b00e237945dd802b0d9e34c40c88129050a025c33186768d9f0e54559819302520a1417c407180da36940048003049a01ec15c81fb0106015c198826f0d3e1a8478a8f731e023bcc3688f6b0c823d9c367871700e204040978c3d03060004253838302ca024c5db416582ba0c92097c879025e05945db412f80920404097487997460644687407196de31dc01580708e2f373c61e800101f2024c5b446cf9b4a0ae40fd833104de1a7c7808f670d421b4403680090006093403d826d19b2338c33ace5d192509b613683d30c6b19d45db43d3836e0f4a2d6cba31b163072136cb6f1b162f7203dc07b03c33d5c6bb407b857207ec0418057066209bc34f86a11e2a3c947808ef30cf61b447b58f6704da16b431a8c3d030603d400080f900d601ec25383831ef60f942178d0f03c2115422f8d80894f0cc455a83631a56) (q (ReplayFast.packedGroup 6 0x11cc2cf85e283d31344267802683c3072c22984ba83b31bb41c441c9824a066a0dbc5d90c1d06ce78f866a835b09e42b141ab84f20d0a0c1c2ff067106067a985e282cb020403f815b83ae066209fc4630939045e04380e1018d03fe008822a81af142c388867e81a3077c4a88090814b012411840a1814a06a405040a5814a31b40d88cf0814b06bc0d581b318e1028e07781ee814306b40d58c9a813f3bec31c407589a61582038c5d90c1901be074806d808616c2018c1af062e04fa004c0d1006e0252000cdc1000201b4004803101a6032c6a48df700ea3d1c3528bca80630024000814d00da01bc0188b0f198e016c066873f170500c603780091b4a0004036803100e2027c59f80090192060c000409f81420ae40fd814d1a2e2c540ec809f15fe18cc0808b45066209bc35086d106c617f40a580c1018607145a985ff15722d5204fcd170146029c5a24071857207ec0388df7029a016c064873f1b9e2f3c11d406f9bee000406b806c80630024000814d00da00c40e580db01fe01bc5a74031801200040a6806d013e0024000806d00622cfc7e580a4806303241ca8f7f006102966fa80d1176d027e58a80ff00df016c39f4031819205341ca81e8801333fc01880091b4a0004036816503c201bc0fc82c7022e054c04f8c9280df00046d28009006202940378e12828b03c417a406f82ca051406080c3039237640fd805700de38ac397843b1c4612143078ab8828b053479d8dd90302329c19882b903f6015c0418c7702b6352a052c0311bb201b40008da50012078405281c5028902966ec82b903f6015c0a681b70902384c711806f014a10f471782c9000907860f08165036e07e63198df683c3059415c81fb00ae020c6ec81e1018202bc0fc81c5047e384470a84350c963dcc44e423f83f6015c0378e29086a38aa0fccdd9028b060465381fb05720cc4137869f1e02051463b41e1829a3cec0dbcca71a9106066988153192d059662c81551a91029602e806f085e052c00e80111c0e038c06382ed013900c667f806d000236940048031014a03b47bf80ed029a07a2052c2b903f60e4c052415989ba16ea0a2c0fb062e0512052c39503023792018c0ed029a056401881b7014a0e4c0f840a582b200c40db80ed029a37940f481fb014a18d20acc0ed029a0e540ac839501da05340f8819f036e06ec79382b903f6015c0418c4717ba078462d40318062324a052c1fb05720cc413786a10da206ac1c1836103c63ec2018c151188500266d282b903f60004036803100122c3c58a8071167e2c3c05280f102ca2f3c5a24165814a03c415c81a103f6015c0a6833100de028c1378aff0d420404368812902ca2b640c88f89191d059615c81010252017421780f1010e031c0e28b53087e2d5455c85fd1db104a6060814a814b2cfc5a780a5168a0b1c15c81a103f60e3c3198aff01f62f3c05780e315b2064434640a5834207ec02b806f086a10cc5a98b4b1956028e0fd82b9066209bc35086d101f60c5c3a481d118a101c658a81a115e601c40a78d03025100266d282b9000201b400480a31b5e07e2051c14d01d236440a68e8f057207ec0b2814d1d1e03a402d873f1dd601f46e7800f07f6028c0528ab1159a1222004c06d000200246d24183829a3642004c183029a00220c1c2b9030607e60a68e8f198e2fcc66a814f18de33a470f8b83032a19820c1c14d1d1e0ae40fd8057030605967e58dcf02c9060e0a68e8f01d2016c041873f1dd6373c007802901460294163838f15620bc4251828504d63c547b98f6b0c82317c78e8091029e2dba018cda5057207ec000814d00da03b40188d97161e060c0f482b903f6015c041819f037206dc0dd8b4515fe2d4c0f0c33102b703ec18b83670d5900c65a8815b029a00c4674418387262d140c0c3310d9a33620b2cbb70cc235c20adc0d7029a03b47e58181072605660dc81e881af053401840a5977619846bb40a38e9216b407c866116d100c60768030812f0ebc1d685ba80df020c15d83311e6100260748d908003370467f80010012032c06b80d3014603246d2806d00de2e645e48097014a2eec5db81b907263d7a052c1fb066209bc34f8f011ece338c5b74097812e2eec1c982c70009025e0fd833104de1a7c7808f6704d901be000800901ae034c0648da500da01bc04b816502b20e4c0528df6812f09340ad8f3d0546025c6b8416580de000400480d31b4a07ec051806d02ca34c4198826f0d3e3c047b38c771a5605741a3887682cb07ec79e828504d61a7c7948bb119c601d40afcfb31bc901d61ca8e5c80df0004004806d00ea01ba0adcf571a1d01d606b80d300ea05666a381179a56029e163809f871e001203ac0c9195901be000800901ae034c6d281fb013e028c02b806d00ea34c46058d47066203e4016826f0d3e3c9479486191eae0e7c687824d00de3c4c1f283cf0a0201ec69f40758012369400080a3019201b403a824d02ca07840fd833104de1a7c7808f671eae0f4c64140758002002406b809f014603246d2806d00ea025c62180f9005a37940fd8057066209bc34f8f251e5218640378f13073e0f941e7850100f637c204bc3950e8901ee22083e280eb07ec708833104de1a7c7808f67194a0f4c6fa4009800203246d2806d00122c3c03a8cef00f62e0c0668df880f7) (ReplayFast.packedGroup 6 0x22c5cf81911a1515562aa879e83f316f4396871d0de607e23b6cd6518fa0c5c6ad476782420c3c3adc6a90ee11c96191875b0e4a1fd43ee87fd05fe0c3c35b86f308e6118c3ff475b8eb61d9c3b681250eed1d9e08f811d0fc51d6e3b3878b02421e62392c725003a0c8c007812d016e007c1208001016a02ac3cc81eb0f760c8c3bb80ab001e3bac04380890ef21d6c0a98af68e4b1c943c9878b06020c3c35b86f308e6118c3cd475b97fa2b845ec831704a230141c78c008e4b0074191800f025a1d6c392478798920c5c619477188c611ca392c771016a02ac40981eb0e491d6e00e8323001e04b405b801f048202ac00080b50eb607ac44e817d0e4a20ea3bccbd716b606445ec475b860202243b68779061e05f43578bd717ca3c7c18b83368e4b074c60746f588e61bae18786a98d721bd2289c087011602245b98ccf0512334224ac00f054f007c1154001816a021c00e808b0296205c00084950a261bac39286a906461f343f987a9108a05f4391821304320a9c3ec472580021a7442d4703805601a2375c01d016a052c392869d0f52021c04486eb19ce338c381472586461c943d44513892a000440b801d016a052c09c80b70156021c045801f06ee1d6c18087950e4a1ea43c2830b0f16144c18e86bd0d620c3410982190f0e0bdc15345138baa17342e787ab0f3a3ab430785e908f6144c2dd47958d3a1ea4044884502fa339a3adc01d016a052c3c7880f0d3a1c960b0815d0e4912560008817003a02d40a580ab092a1d6c0be879503de1f3c34e815d11391f3e407834d10411e5605a801d02961d3c000885a8eb71e3c3d4834d0f2a1d3e191869c892b21143ff834d0d3a0c8c40d4001902e000424a874f10160d3440f474f816a00741a5814b016e02ac17a839702c20e6a380c087011602245bb8cbb032a2f9a24ac08b102e000405c80b7011a125455c85650e021d3c04487cf0eb634223e7c08d011233fa3adc5bd0bee153c2ab85fb0d962aec19c474f900e0d6c42b4701816a007440b80010f4a0d2c0a587011e9a2ad2364c2a9016e1b22380c0b70116021c15486c981560bda24ac5d900020d2c306860f08f6125404580b9016e023400e801f10c2165418584cb0b75125604580870556003c00f823080031e9440b813900020454405875b0fdd000640b8001092915560be883c892b2aec09c85bd0bee1b842fd86bd0d960cdc0be86c90ffd0a2e3e7856d0fd1000640b880b02720234043808b05160aa43808567097a02dc00f8241011a022404585550002172418085bd0bee1b243f786bd0d621b1c394830d066e0cd424a828f0fa51c0642a85558ada1f5a145c81705161c044058301027202dc055808d010e003c04586a907260bd41558213159e1b244a886bd1b9e1ac4363830d066a15543f44701803a02d40a58f4d003a1c9405486eb810e022438046c98b920c72145c817016e02d41bb828b0f1e1fdc2de85f7003a02d40a5808701121b2437086d90712072c392815d0e06339a364c0870116200c3e882a905560b6410983870db21ac459787dc851716f440b85f70272021c04583010b921b243ca831d0d7a1afc36386e10db638fc1c382d905160aa43c346c9816a02dc1bb88170d921baa392c08701121c5e38b87248dd71bac3a746c98b920c0409c86c895770c0417f87dc956b021c0458331175e064c61d47178e2e30140c98b928e9f205c3cd87ff0b920c0409c80b7016a021c1bb881b069a1d3c18e8717066e2ace36386bc95633aa43ab47258e4a3302397c6b90e5d22760438089113a2fda4a8c087011232fc5bd819517d524fe315873c8d9305f419b8ea90d9122766658195170d222600e800f0269200e046808b0ada15bc401880690fb0bfc75946eb99c6007405a814b02ba1ffc3cd86eb103521e6252849890ef00ac0358f690e55200e43088028eb71724180830f1b6a0c723a7c5c906020d34761473f832a063c5c247378bea1b8239ac7090dc2168c275472f8e7a177a392cbed032a2df238bc18f03222d9238ac19317391c066738bb503263102375c0870dd61c0c1a687008e072ed40c88d268e03204c0eb8d2c8dd7022465f8ce703ae0d3440946d199d6064c5dc46cf8b861ac4370829906251b36106820f0b751b160ff82428d5b015c0fb861285cb0e9417246a581da0e541784223849a07dc11146a1837e0cfc0c646918b96180a346c0ed0d0f06ec063467f9bde0fc46ff467785860bd233ac46b08fe0ebc2dd464f80ba193a1d3c04d074d19ae32380c701120d22332c5bd0cc73d4c721466182a23242005c6e9001519562ea83250bd9193e03084888643113c305431986321684190417f835203ec0bf4431886218d2323c08b059a031a31ac0551dc1189637582688c130a242d8c1fb04d116b602684f7046114160d48e8d0cca05fa272c2ef01320aa2223c0c50166090c009807887a7111c1e944cf83463bfc0a144a7837e0cfc166837685f30cfc34542f385f202c417944a39d461b6a242c35b1c86391c75c443b846e3652217c4bf09d504de382875a826304dc00881308803150c73a43d9859a0dfa1e9c3ab07c50eb617e86b906190e7e25284b686cf0bf41aa831c857709e41a44291899a1582137c4a5093509b6379873b0bc5093e2e285e2847f1ccc2f1423b8e021c0c37781f98e6a))) (q (q (ReplayFast.packedGroup 6 0x1dfc1188b2504962cf41c78b47062e1f6c10e880080d71e2402d806b00c2017c00d800d07ca1a742ea85e90f8a1ec45a68b3107ce2d243e3876107911ec6030805f00ba0fb43e08ca31b460e443c08e0f00ce0c5c3d847c5817602b40f887c10f0202ec05681f100b62c6402e8b03002e00340a7813315ed1f063c087ab80c201741f68ca302a6350a3c4c06b0baa1a7419185e90f8e018402f800d00321e243d583ed1b461d8412682311afd1eae05e80ad00be016c006801916621d8411887c08f1302f4056805f00b6003400c87ab04621e2459887c1964a092c3f347ab8a8620a23c4c0bd015a017c006801904621e246b082570fd11e2605e80ad049a094417b8d6e8cfb0bf433e47618a7a1d823bfc53d0a861eaa3b0c809046e213a035c7e3029a17542f4877f017a02b402d800d00321fcc2a1854105ee08c403587c70f12138e125824d167903f6380830c80d7003400c8231015a02f417b83e500c2017c02e805b00a22cc455f8da71912368c55e8d611b260ffc017825701aa367c03587610f621eb43e287c10742138c273862f0b9e0bf410b861301fa39423c4c05b164a361412887888fe702fc05e80ad00be016c17b845f16ae369c6ed82510f8d1fbe05f80bb09611e2605e800d003200143c482311add1fa617b8d928fcf0bdc59e47e38efe19523eec05d00b6321459281531a211f6602f805d00b62cc464481531a351dfe2ea869d00be017402d8017001a0c8c2f4877f1662369c64487890efa05440998c328f1302fc05687d88efb1dac3b4805f001a0064118877d043a35823bfc69d0efe1e223ecc54308bd1e2602d8323002e0034099878915ed1dfe34e832300ba005c006877f195e04cc63081510f011dfe34e877f064602fc056805d002e00342ea85e902662f843ec876f0a82117a3ecc05d02aa31ec1ca866104a21eb409087b88eff02fc056845f1cea0c8c05d80ad002e00342a0876f02a2054c09981eb181d1dbe3b4877f0edd1f5e0a78afc8fa71f4c0a9815517b51f4e601815118e51f46580814f15e91ed63df81db0f691f3e1aa86050f9b0e1c3e1c6df0eb91ef6411877303b620623ddc15302aa2f7a3bfc2370efd1ece05e80ad05ed1e3e1b6839a8f131e243c747af84a209346b547ab8ff208dc41247a9801a006411847a5817e02b422f4233856608ca3cfc33d06151e7601e80df00ed1e6e22783e28ad3134c2b446c58a3a1b123ccc20b0481192e0d48d1e836301540d8864a876711ac1d985ba8f2f037c03c479583b21792378c4730de21b6a3c9c7930f2a21ac09089108f2b047409288a48f27223c46d811f13b91e3e3b28775024a1daa3c4c78f0f1204843cb478f823e04743f0478b8bae182a3c2c03f1d991dde2a385e88deb16a418844e9898213a22cfc59f0b421bd20fcc4cb03f11cb626682730ac51b4625284968cc70674757847482bf0d541c4400f811a022c55b40018002205c0af800e8aaf1c3c34c825c82bf202c3e48851046e021c04582a905561fbc16c82131ea22cba000c0ab0a5600040af85eb0f922144298885a82bf00043e488510a62175442d4001902e02ac00080b7016a198c2e985d7070202dc00f824101720234045885b10161f2442f815f0a6e0d6c4268db310c221542cb85571bd5198e29580b7003e090405585eb10b61f2429d8537105a213414cc4cb051f0f7c292400f801e205a0fcc53f09f1003e00781f910b50a2e1d18ee483f302ac34e400f8fae003c055878f0b9216f42fb808701161e2c2f187330d621b845978299051e2eaa007c00f0ffa003c3eb85bd0bee07e42b7866283f317242de85f703020234045856d109a2184418400f8fae16f42fb80ab001e07e42e485e30e661b842b7884c83f3021c04488030da207e2007c72d0de617dc043801d001e0a2c092813508e6167c2f18b630d9e1cca145c08d011621842de85f71016390c399828b0dc11cb62de85f70e761cb472188028e4b300c5f5819116c502ae392885b0156205c3bb87d6847708ec25b4777810e022c40585c90556084c3f78b2f0d721cf42f1476d810e022c154474389d61c0638686b48d4b0bf408e830e8aab0bf418740ab8156205a117cbfb03222d72055c001045e02ac3c2855511121c022aac785001e0e541c88e670f3a05f43de40ab803e0a14007822b015602dc00f8241050a003c0458089199e356c35285551ac51a96044808b199e02dc00f8241071e1a943b640ab816e007c12082850156022c10c87770e861e4c593825705ea36223c9c0b7010e022c126879f15f62b5c1c786a5166a2c4418b81910f1d1d0e055800f1cce1d0c380878a8eef0a1405b80ab010e022c044879916ed15561288b1d1cce1dda289c5bd06b60dea199c7c90a6e2132117c0b7050a02ac17a82670e4a216c00f8285011a003c04583330f2a08bc289433384ce023404583330aaa21843c987a50e66390c3cd47a58d620c343f7479d816e007c120808b011231ac66b8cdd19be2c2c18b879c8f3f09341258b328f3b09443d9422f845e218442a479b8bee16f43d988030fba086473d8b2e8eef1ddc3d2476d8eda1ddc3c7479985260bd466e4795810e0224146828716f11e4e3c9821904421f0a3c9c7af04361f9a3bcc4c109d51c0604587010ef206440c98bfe8ef31c04043808b16c2063c5c64777810e) (ReplayFast.packedGroup 6 0xc5c5a380a700b6029408a805d02de2d5c003877a814f068c02f805b166203dc0538b3d056604ae06c863480a31d7c0d1805b00be2cc407b80bd015a01443a0865702563bf406d80cd01b22d5c56d8b3d084e2d241d0803b0ffe2ce414f82f48257017c02d8b3105660afc59e87f5168d034e049801907d6029407b80a300b62d5c21981f300be016c5988051072a0e4459e8b470566037418b81af0ec63bf2051c05b014a053c58c814d00be2cc404980bb015a07c41c88b47062e2022049c3eb0fb100c60d180f71e4500663c4806100320f943d287e68033034c030812b1bae08f406980a50f1210ac2d8806100320fcc0a880bb04aa0e4405140198b62054406a802d00c21ee4334862f0c623bec31d87a9178e018400c8093012a064c30a8285051200c466982f91acd00c6030805d190235d407b8030847b1e2403083eb0479095606a806100be01746518da31c1e094415987dc847b38741f88e2482570e543d940d38f12029403080d31a5204ac690823d00c210a421582f0847b01840168b97019608f412a863d012509560308b970196017463a80f700be345408a84cf005a0f947928f0100d23e1401882551a1a34bc6a2801b014e0bc669b83f11a8108f60308b970196017463a80f700be345408a84cf017a02ec05680170e96063419783d71a5e06bc15f831700623e4432e824d0da634341b0838305e20a1414e823d1a390f5e00b80bb031a0cbc05e80ad00c20e3c3508d1d1efa08f602f80611a2a07ec15c80cb04d23dcc320872a82570294030805d01a631d407b805f1a2a04543c484cf0176005c33482b30c5e3cbc77d80311a5e04ac11e8b970e961a840c68d1d065e182211ec0a50f12034c0308115099e017c68a86690c6e0f5c159825101aa02b4006823d013904ae030805d18ea03dc08a84cf00be3454334862f0c62194431d80d5005a014409586251a821efc69b83b701261ffc5cb8d1d054234343568085083a34fa3dfc061084e024c5cb462580c2035422983f10f7e024c2158b968b63018402e8ca281a7034c3c480a502aa045402e805b1005034e1f58789014a055406980bb015a018402f805d002e00340ca818f101e36846508bc519f2068c04e818d050a0cbc2d88f57053e35f46de8f8503ee0ae431245b1802e02ec0c6832f00ba0184650805f1b423754409866904a23e443178e0d1e5e1a842d88dbc901f02943c483f1101e02ec00b81889027018400b82b3057e0ae46e686a11b59203e0c780610e9610ac679480781ee3a32401c16f0ec91ff60ca87fc8fff020c0fd86168ffb033404946538066033432946158526025222dc61508b51fde39e85e48feb0e3c3d940a5814a1fce250864e8fd3177c762830e8fb301843ec87e79be60fb46ff47e38fc6018402d8e8716b11f8e1f683ef1c651f760d78f908fb3016c5a04233849608ca3e2c5d10bd11f0639785548f7f34dc1f68d3a8f6b1ed46c240a5814a211a3dec7330d6215523dcc06100be368a1f9ce2507e6389a3dac24d0f7d152e35a869704bd029605283e5017e02b422f854a8f63132c27d47ab8b6a16bc246454b800e016c5ab45278a96152426584fc814b1eac29580070e8e1ec41f487ab0a4e001c1f2806b017e02b402f801908be369c71080a51b0a09343e540a589ee02923d8c00707ca02fc05680610f611eae00383e5017e02b403087ab0f63117c71247ab87de001c1f280bf015a117c7194527800e0f9405f80ad0f56149c1f7845f18c91eb635883128a4f001c1f280bf015a01843d645238a4e16bc29147ab800e0f9405f80ad00c21eac3d6c45f18a51eae00383e507d21e9462687ab00d6152a3d5c05f186214ac03584f7183e09343e587479d3617921f5c3e50f49006e00d800d0e8d001e03083eb000e37ca3d4c4f70f51194e0ca86528e971d2c6628193172d1d2e0ca818f1701001e3d68007029a1eac05d80ad03d51a060a98be0899f018402e8c7502a23022003c7ad07e20fac22b83e500c2006c00680070f02133c1e48e1c899f133c1f880611c39133e1f980611c4e13dc030805f00ba016c6518da318aa05bc6bf80f71f0a18bc77d80311c1e0e440f941438b8a1802003c7ad07e20fcc1f5845508ae0f94003878082830c5c15f84ce800f018400d800d02ce389c70e8d43079201740308ca30346017c6d1801909be13dc6bf824d005e3e140fb862f0c623bec34081410286089400380fb062e0a143a58cfb1c1e0ae417c8dbe8f5b0fac3c4c05b00c22d321f5c06b07d60f9c42c85e50e661bbc41a847108c620fa207c3a3081d1e1e399877d8d620c323b7c21d165d1da63b48ae115a2064456f47698ed22b540c98b048ed306540c78ad289df08842b784ee8ca7024c329812a8bd717442f5476187da0fc462542f795e20f9c577406b9cea1f1c3b482f700d61e2402f805d002e00343b787730ff21a743d687610fb232241c8815102661e1a3b7c7890a8615043d6876f0ef91eb63e3876905ee017c00680190d3a08c43d687d91ac20e5412b8d928f5b093412887dd072a35ba3bfc12108ed1da63c4865485ef01ac3c480bd017602b402f805b001a0064598869d0baa17a43bf81f116321ef42a182f7167a08c4592824b0f6a1da23bfc05b002e00343bf87690f5a04cc3dc812115ed1dfe02f805b16620174581800d0032)) (q (ReplayFast.packedGroup 6 0x2eee2dd8bb78216123212dc25304b62ca24dac2371369181e30385ba975b0da45d64bb5859218325d8c5db0a412eae246868f090d2e8e2e285c9144d2e7e05880af06fd14d629a853712b92e66163837e972f0d541c34aff86e62bfc1a143ad8be20eb22d0c5a109d513562ed85bb04ab135412a4b93895a182a11fc5c9047d1aa6354847496bb2d74357484585fa211249ac22112692e362958e74926b24d44c149b1936215b42b589aa970f18bc3a8c75112a12e1610e877889d317cc2744875843621d23bcc9510e021de207ec0fd0ef12e0e2fa85f315252e06251830e96fb08dc2854b799d5a114438a4b77895a0f742444b6f8f8a0c34295874296db039c03e44c18b7e13025b4c2fd0ecd2d9627c804d04552d8e2a187c48bc7178c723860296c311ac42b4829800e20a25aeceab09312d6e3a788a287b30d241ec8344884f17542134b0186da2c02147c5db051d2d667d2818496ab0bf45854b0584022c125a9c4a10c1d22ce2ec8afc893b125c459849c84db172413680a496a33a6c2f14b4f88c6126243cc46310f12d2e542856d13412d1605289e6967f0bf42e4831a96730b841c34773800e1dca59acb0f06852cce2e28a218b92171c5104b278892112c55a48b382f222ca591c9410a76275a32ec5bd0cb92c761a2834701162c3a459c4a111652c56044808b068d2c4669a8e190966386a587c3070612009a580c347068a022c2d98b009617170c75948b391662bf2582c2c305012c061b68ea7068e2bfe167860c8ab70d0c2ad85ba95fb0db43074afb80aa3c32579ca930ada2692578c56d13152bbe10c830c8f9b20f41aa87cc95b708644a84ad98db20e3256bc1d70b4a067256ac293062526c6550856f13611df672687330b521df22d0c5a101f919ce3f185e48b4b170c33786731d4617ec2d2830e885f1c0421749318442087449846f59d461bd21d6c2210759135e26b85ba95a7038c04e415780ce055a0c0c5bd030117862de85e08ddb075c3764ad18b6e0d0a567cf4b0bc52b3613a82aa92d708644b543ad8b860eb2313c6270bbd19f61aa867c959715bc370492f84420874497470b8762121a274c70b09d12b262ba85cb0c0108fe17e8729047d2b1613282aa9587075c1c546eb9826308c2838c1a88ef1bac23b4935843a24d255ec4bf0b9e1a9a55dc2fd0b9e188a36bc34b0dad1e1e3c38e42956f023c0ce488d83ae07444464ab58ba2182a4e0c22112a30bf418643ad875a17ea494c125101d0ea60eb83a8903f0b64152480f8b3e207a1c5c355101d056e33986df03ae0d241a181790696056c1c5808f05b20aa245acbf9182206445b648b38b663a42334c66908e922962e18180899f133c307489d868606fc0c444c18be613042b588898e1613aa3c3c2fd0f0d21f604d82a890d70bec409486581860dfa42bc5d90b751ea60eb834d0f5120be003882e8a4f149c27f485585860a0a1bec2cd037e0df2426c2fd06212116090830e907f11ac013483d8b9a0d54301483b8bb614a23b1c5f30986171c3948762906b3ad43a948318bee170c43e48258bae14a2107c20f040213ea353c2fd0d4e15520fcc3c303f1208e0de88218212062240fc5e30d071ccc35886ef0d05206e1da84fc903303bc22f48138f0e1792407c6b30aa9200e0eb819c8fff24940928a848ffb1abc18647f58aea29ca3f3c57515051f8e3d687328fbf009c18487dd88da16ea3ecc125024221a23e5c55509460e323dfc0dd08b11bb61c686ed0bbd1ef60da839a8f733a642f247b5878613f23d9c7bd1c851ea60ec8e428f4b0f1c11484fc8f2f24a40928a868f130d3c391477b800e1f7a3b1c7330bbd1d7e75283128e8f11dc3548312832f075c0cb474183b62192395c12503ae303a38ac5d10c1d1b8e2b5891e8d5b15ac54046a1981e31842598c668d3715d44fc468388e619a62d5830e8cbb3d4c2f246518b8a17244e0464593da15ac4fa44858b9a1212119c44b0465185601a8614844700bc111450581f614121bdc5bd06f5190610482448c7b07040c4463180661ff2317c3550c09189602a87408c13032c395403d807a1e5a2d8c1c10221156e2ad869a8b270b2c32241838102020c0c1459188a20b3c06344cf8b660d0a213c53d0bd110760ff824087e70db430643ef8a5a086c2b7842e87d70b1412343d78042004411843618022008c1e442f983fe0912178c4cd09f5012602481348037006c38a8cca84ab135c013423d8a2e1e6a119c55d082d089611282331182087446342338432086c46d4225916622e411088b4830b176c28f412b83860dfa069c591018a164a068c279054900667bb818480130e8421980090c7a1b8c1ea400780ba001c00c80d107da32bc1f48425193d034602e805b160502fe31e86830449029e01d85e4814b118c238403b8e66118c01d40a383ee08ca049c1a30255014606680d080771bbc238401b832a063c5c340078032006c00380a502a20fb4049811500ba016c035878302de0fac0f9805f1b4e0e546ed82510f95006e1f280bf015a117c003801907de0fb41f483e500c201743f18e21091212843a3805f1b4e006c3da4007814a03dc00c805b0146034c58c81a3000e10cc21c8b571e462d4432b84190c762d2401d87fd083a2b6a003c0a300b6029408a805d01a605bc3af8b1900be2cc4049801900a2) (ReplayFast.packedGroup 6 0x602661c2790555168e2d18e4c99831c042764cbf9bd236dc1988cec8d0f1a1c08f812111bd1a1e489811d13c1112604684490d0d2d3650e83f1169931c66388d2c96730d5459c4cbd84f2159a65dc0e5013932b6745842c9957034c2cc844b0acd19de071829f0ced3006209807497fb05bc1924bfb81620902342c29d05e518de3428636888f01e42238ab894bf0b0c52f4545899a13f21d7c51705ca08f42a283af09f92f9e1a28282828b0b0c14e8144971f1b34141406981aa01a25a4c2490555297e14e82f4948b0ff428e844707c528ee02d80e9018d0ec622483b094572ce42518aee943b28745a483ed1c4128761f383e916ad26262f98a3a8e4b262439249ff943a297c1a68a4493372654502835b145526561aa834f13fd263e4ca8987131e0d6c4cd499597ce26341a68994947717d42fb8a3a957300541f14877819621da022c04502692956025813494730d240df834293fb0d3c1aa89fc92af043c0c6485b941e28e41a68a5490a324e449789568f9303a402180788a4b03a403e4523802600941e4433390b60ccc5c7852b0f92132c05b801f04820f7c05c80b7011a022c29285230bae2ae23e4c85b0f9214c44284b8f905a2e3c42d401b80362ff25c7c53b0f911f0e3e1862e85130a341448c168ad302340458568971b2ae42b24b8185fe2e0242dcb8d10b52e2e6008b8f032632f2117c22f17c52e265c48cb703262fea145c43905152d9e0c98b8a8e971d2c5b3451f8bae134c28f454b8a960c42653c02500460c2a643c4cb190d2e162b58b8489af175c26b42c7853e0b1c1a481bf018d269e045808d10c122562258e608c133da4304488b91162254092886692ff0f74246472f8b921cbc4a8493d927a27a410d897e92d714346508318926324c44b589a6994b16a41864ca18c561c622d0c56f0b4132761e5848689d315ac27441d98b92076264dc4d30ac52df62e78b7c992f3d3c5e84c9385fa173c11b8aef0a161bfc3574c8f89a6160c2b1481f869a38fc1c38265103d321e094852887630ec420b42818d9a0a022d0c2210b41147e2c1851e990b039c0f54c8387e2374a346c4510d1931f62ec84af0c1d2ebe0e08bae8a43175c2c18520988308dc6204143894a050a19ac35b06020cd24ddc279068e0d0c087863c931331f44c489ba98fb06544dd4b75832a063c5ba40db834a036c3264c7781a61654228860e98eb0b3c1414c3d8b9e08dc61e462d9c7e0d343164b959806183a3e1c7c302bd2e462e086e096ff2dfc0c9818f17292dfe5bf819519852d9e5c88b6696bf2dec5af4c7383222fa25fecb6b17ee06446074bf197de06446034b91981206445f84b7b97ca06445fe49bb9722063c5bd4989832632fa4bdc97b137608644c4497b843a086c4bd471786b61c5a05fc539154500d601a8293017e1852034c02f00d131c65a08153192904b6010812c98df1b3413f406984ae01a219bc301066d316e0ca8920922f010427c8230859723ac45b8237122d081e265853d09f504a610382cb0481043662d8247021a04a225ac43f086e12d23bec05500ae0c7a18ac31f18da015418a42d385a6091a2d0c77d0b3a16823bec77d0bbd08fe2e1823e98db0c6c18f81af1e4531ae2dc85b30915319e388875898cb11b4246410980ba2c74084802695631734558860498bf06d40c64c5d88fe11e43664c5b8416091262cc43907460f52312c631013e189262bc4cd0ac531466cc83171bcd2d4e1a58b529897134c0d642398472142a623c40d0ac1310e092855498830c0418d4acf83962b3a61ec301069a0c6a61cc1ad04f22b42617c5b9091900c60a780308c2b033c30a4a4b8be2292a0a0c0570281307e02a8efc95ab2b5414bc5f9052e1b3c56c4ad58dc21c7436c8ea315aa0e32565c5bf159504de25a81371d711cd62df8734983b0bbc17680c68b1f175c2c7860c98233b1c7528e82981718341678aff068e043c0c441d983b2177a602c463023e11cc7578ec68d1b0b243464c0386e20dbc0634b81970225525ffc1d7096d2fe66228b4102a232525f9c2ad05560bb41414bed894a1812589c0431d992bae2b185930a511f5e17f834f0d650a6e268822709f5099e133829a8fa71f4c58987d715d52f7e17f8bde929f08644a74a4b8bee17cc52547dd8bb61f725f5c08901160d225d7c1c706890a1e1438db117660a346b7428797d60a1c1498bae97d72e941448d6897cf0d541a7898497bf0d3c19b4bdd822a19ca5edc2c30592158a5ecc2c304fd2d9602684f896330b841314b038b6e080c5b241bd837a04240a540ff804203fa340cb03181e1a0457b4b0396322c0c0aa8c7a9633053c0a88b1897af0b341414b3b80ba043441f4b1f86961ace359830c94532d046e482511b311fbe3f7864e92b711341f143678b9a0d9a4aac34f0711253e59c84a3165d253659d8c48928f25344aa834d12b525164a78945128d1ebe5148b1f0f5e35725e8c21904b92f3e10c8b2e92d304342dd496592ca02944b44b2981860f8a3b1c5bd0ec528a65948a28929f0d541ad894e8f6f001c3db45e38b8a178a594c25704962ca259dcb3b19312f366f38dc9070a34b259dc151168d28a66c787af1675280e514835b14052f2e35f87569793041408385ba906b2cbc1a788348ea31d4441e4bc5846e3a5a5e1c34f14012efe513834d149d))))) (q (q (q (ReplayFast.packedGroup 6 0x114e10e84bf05fa2aec3fe440b88f231ba141c28318ea0b3430641e189a62baa05fca6b03c202fc5368a2f121e29bc4e58b5a86af09942b141e194d628bc5368a5113ae243c092817d17b6282a05fca6b017e29dc5348a71145e29b450585c908c6016c2f085df0e661bbc05dc70709c20292056cee7055101ae13c8ad11979018627885ba80bb160c625405b8bea29b200bc5830f15003631484ba800f01ac3e38829002e211c00387f10fc21f6c3f28e430e661cec37787050ee2029408a83b500c2017402d81e0800f005c42380071072210c05686b70de61c1400681250f4d003641c846300c2016c23a864f076a128420484530972072c00640ad800e203441c8c430f4d001e05680071c8502b63fd89290f19001e00b87ef0e661ac400380bb165e02b4109821d0b92171c40087b1100902ee40889290f2102b639986b10fe6211c02e805b1d060454567816e802f0ca405680170ed61dd43c189290ec9005e02e890c800f02ec00b81890bb2001c030805d185e3a4211ac301046a0d5c18d425b984e2ba41268c16817b198461f4007800e02f4192423b8a0e35b20f9c2fd1a91003602e805b002e003402f41f1897e331a0f0c16f03c2102205ec05d00b6005c00681f300bf04d40b74007815a07c43ba8847017a07c4003806100ba016c244805f171e12840e581150fc21fec2e482fd0aaa1fa435b852b0e0a102c22984b8817b07c405e883883e302f40f887f1108e07c4056825b03e202b411d876a88770d341c4423b80c201742448b8f0942045411d425b8396017c3b541f1815a07c408a8b8f0f0107c605e880f10b102b60a6805d00b6005c00680ac82eb314464a40ad82662fe202fc05d00b605d2003c05d00b6001c0ba8c710ee5001e05d80ad03e2001c3fc81cb00ba016c0b98115017a20bc2e4881d00be016c3bd82fd0fd21f2c12d87b6817b20a473180bd0bde150440e80bb06fe017c404885d109e1f1c1aa843a9a67134c2c188249663095c5984ce184fa0d22620c36d162a33821cccc0307312e3e02d805d02e52e262b08567059e31ba5b9c2cd171d2b061e184f8927f14b471e41ff89a207fc27d493d869a310449f8d3a88932b042248560926324c449e422f96e608ba0c9cb89032606446064b8996d6063c5cd4b73971206540c78b72817f02fc29ac53514e214ec4b740bf94ee02fc4bb4d278c160e020c2c04103fe06144c14afb834606bc6994a6581022bea1fbc35b1459061617c83f7030929363d5891687ef0be402083f6896732bc2598c7a89eb2894532834d149906160c281ff008208c4265891687ef07fc778418588063e9c0ff82f907ee010411884f5030929560208230948b012452a84fc92af32f422581ac9203011c118426b83f60ae4135427789b609dc2b1444784f20aa2121c3fd148a147401284470162090a2c8c08b0b21239e0df833d12ad239647288e71201322e6938e6e97f7015402b8c8a93072fec03c4943926a250c10d821d130521be343886f024a22423dfc4370f7d0a261448b6a8d1b1834346860e955f03c422f4aab95562aba3b7c27918ad10be10e876f0a5a10ba6adc2f1078615226a7c5cb094a3ae2673c34d180b339c1c449cb83a630124e2c5f50bee2712158c34d056230f24e1c9cb11a605f44e14d4d9a522acc61e44e98b7e13a26a5c1c103152f6e2aa8eb51a5100165ed80049a9317243f44d478bb20e9419083e29a8b183c3828d3f89422ffa40dc0e71f4112f625e881a9a77171c29885de9a73049450647b18a7e1ec269bc3b50a8934c62618b7c9a5f0f0c2a2490d801a005c02d890c9a4f256c3d54b5d82fa2d74741404d809a13dc78848e591ce2392486c13502e5239e693890d06b6239a381c0cb0e0534ae4e18721136d075621f82b7034e07547694a17869a285a691c34f1a450ce636383389a530d3419b4d27869e0d3447940fd843a03f24f4c9e911b6075c4e64d2386aa2802690ca371a3f23f409289c89a3b286c2b58a229a2f049456148b1915a15ac45849fd93fa29624aac18f12a92a8e39089be93ff247c4f68a8112522a8a4cdc99b13fd2e3e2d985b9171d0c86256832099f7172c67d483f820220fa133c56d04cd103e21c840e8a43134c2904c0b86e6302a004c3e7001103f62b580fc8e170eac385479f821e1e7a3bcc56b0ef12d361168f710461287650e8b4d1c390ba61748dfe9a2b0b441234d0b8d7e0c6a43ec5cf18810d061a0887d161d04de25281369a1304e42484d0383ae1f0a680c5b1091933fe25f8b7c969b2d347124aab954e15d45554cfd8bb6123267dc4c30aea142a67cc219043627b203ac58300e929a62df85c114d133de085830a99eb159c2b082cf0b3133ce0418f3299e303fc0244cef994e025a676c24705a20d0a674c27d04210c4617f831087330e643074ce79d820c6a671c5c90bc133861b6839915f9337e1098e3c8e1b087427547078bee0c0439445fb8e0e2df2275c5c30e4e17ec38686b909d532962b782210e121ac4275cca509d5337673a832692070474090890299b314641694cd7878613fa1ccc399072e1a343064cd5882e10b2669c5d70c1d20fe0ae863318fa052a145c085051506e60dc81ef01620dda083c107107d32866208ca116f9333e08181889997159c21082aa998f08746608312998b010476641818bee) (q (ReplayFast.packedGroup 6 0x56673c815880170e8c005840e8b13162c2c480c693b71dd43b249d98dc21af461e49938d9a0a0a2c7c36f0b1d25862c189558252326a49fc21b0dd9240e6ad85449177091425d81fe912717d42fb89928e1f1c3c1cd488d84f2240a444c3c709f91f465bf8bf116d51eee3dd87d083171a3c79b860e820f062c0df81c10c1d040601381070202122a438c289182916762ce86ec8fff1ffc2b7817d13491f764fe87dc8d231d743484865868628e41bf456187a63c842b0485b83de20623ffc56f11951fd6062886482eb31c40ba47e795121f9c54247dd9482285c52d46038b9a180c68587568f67216c501834f06aa27ea3d4ce19168e0fb4707476192b631aa376c5bf111105d65e6817511251b8e2ec85891725105620a85668d932a641dc8a7c89ab1054430400f801e1352160c2c116791ab645683b9114d0b1616287988cdb0704244463786b621c225ec4bd0ed1135626984d489c708dc43641918e961da41f48b7f16d6138c0c88bee89ab1f7426a80268c531d8462683e918a50bde17b8af489c7301c1f48c0889932b8c1258ae4897b08bc1268828897704a466c8c56887710ec53a42238c6e088a255ccab0ac511d611b882888b311642718b2504a235ba22ccd931662358205ec45904a202f222ccc3302a23222160cc831bb50ae615c82c1057e36ea0f5c0b1018207aa14ec29d160900b62208aae805700b40158b6a87830f046f7444f8a7a39b221dc7f514f10b261648594886b2aac44643c196820fa46f943538d26098a1a8c0bf13b109b612b844e847f2f7c4aa8e82823304644df8119108d066645d812512c1059604386c881771bbc05d41198232172429a89f505fa1ffc3f441238b4e11d208cc1190b9217cc29a85e10ada1ecc4c041198a6a24fc25e8119024605944f588df0f5227220b2c5c90bbe1cf436f87330d8e1ac439785550426207c68f41238b92177c39e86df13b6244c21d8a36823306642e485df0e7a1b7c39d87050e661bbc33687310be616f40b2823f13d61fac46f8bff03ae057c1c4838d09760d4c1a880dd086a193422c86fd0956118c3b8826d024604641db8ee509920c0c311423f8b92177c39986b10e5e310c109823f122906662e485df0e7a1b7c399866d14fa244c4f081d70e5e3aec376821306960b64156808f013606640bc83450c5216dc1e084fc897b1ab42e485350bbe1ccc35884bd0dc6310c32246ad8a6a17cc3568ce28877075c21d49db8b92177c39e86df0e661b1c4ed8a3313fe1cba55ec08b010e0aaa49fc5350b92177c39986b1127d2aee261857516f929a659d848893ff084c40f48a58b6631d447a860c8f6717cc452856d0f66232a4e1c03d00de0ab24bec34d1a52063c0ec493f9216273c6218a5292070d2451c8cce897b17242f985e0847f118c13684bd047d233e10e895090932b6c4674165909205943d148a183a224f2421c53f10852156155885505591f663ec8903114124be2f9865c90df24bc428821b12f91a1e4378687114d22360698e028eeb12bc3ba4375911a0dd211cc4c30af208e249ec90b03b6246a0c3c01d030d171e2e3893c8b47166c2d142998a7e0a62486c5d9064123d619d8b7291b3170c56a485d8b9e3282227c0531da10a2e02c828a875f113c1d747bf856e1efa163c087058d21660608c0a875b15bc1d645a38bf2168a3a0c5c31575042658a81088e1717543854707962a1c1a1bac74111b10dce1ba837309c11ff603884ad0cc11fee74885b10b7514d63fd87fd0a69213e542892912491ece5a5856d024a1ecc4c54847908e28323fdc7c70a6f14dc3fd44458886111469347fd83f21ff43fd4847925223c2421c3df0536132c5ac829890730bf4500482f86aa24da0c3c02300221c1c3148271030e031a414cb5f16ea2d9c65c481d938634aa40dc02308d62eaa408c5b10911203600a809c8533176c14c45358a6a14ba23bc12508ed156e0e0855a8a6b14d4265852b1646203426584fb04261e1c505480d8a5613ec109853b0f0e252a404c6af0d763a5a402c9e30f0e283a400c5f10be62ab23fec531124227c44948a828ff71fcc4b147f99c8224ca3f9c941125222f2297c52f12ba14c4539452f8a7614bc4b947f1838e12c227cc1e909f11fbe2db87ee82ab2d0462281551a591fbe58184fa82e705cc40d817083df02cc06181ee8fcb02bc05984b08fc30b643efc2a512020aa23edc5c5094a2d423e5cb2f09463d8a28fc3df0a3d1f1e2ee89fe89ab11ac26a47b784262b123d3c3291c0102ee23180ba8f2312943e1478d82522ec23c5c5850b0e031a3c1cc770c191e062eb87728ef702c472f46118bae160c3084775895a031a387c0f30cc11a667d582a48ab716c40c483090ab5112610d83ef05c21c3c34c893e800f001c2244591800e16421ccc00707311dce0038c408d1b001c3464341800e0d02083c007020d0956003825489ab001c26a42c7800e0b1a0f4c00703d11dae00387de8ecb001c5ca4707800e2cd2335c007183919860038c028c9f001c5d64647800e2c3a314c007163917be003864689c3001c3354117800e045a25cc00711e9031e00380c6804f001c01340bf94d602fc534805b14e2243c4eb81250bde12e4270805d14da29cc2318abd141517be092805b0e3a3a8c2aa8a0a89e313645b044e18ad629d225cc56f1339) (ReplayFast.packedGroup 6 0x2cba11ac5cf046e02fc41588270e9a1ad435787111d561aec43e823506960d64306860f0ae61284257850f16fa34c453685a714ea125c4fe8c5908720324310474d908a29aa334c6ef0d6219a45c8461b86b621f2133c21904ce186c5e746278c4e297239fc0e700d908fe36f86b90d9608fa39ec229044e009a101c20319ed1cde2dd84f307ad1cd6129897684d709ac42889cd0432265a390c7e509111bd62018b128daf24f40e988a114b1192e52e864b123d181e23c874c89cf13343b782790f4a1054383864705aa0aec51c84e70222181a368c52d097e1432241c47b090639e223fc47f08f239e2097c0b1025d1a9639987310df239143684651928a251a314c0c51f15138e271886685a734541698eac82a3303458b815118f10fb63b485a107da1d2a313c96f05c226aa2e0c59d078d16860c98cc903261cfc5fa43c78a8a215204dc01304520f1c04d854517e51676268822709f9166e2528ebf0ee116261cf8ebd0ee115be6398b6a8acb133425545378b82170c4f045218b82170c4ee44d981a62aac6f144c184f21f7a0e6c56f0399111e04c80f288270b844c043c987923be449943c9843608844a043118ade24ca144cb6b05120a4c61b42b3856621cc10e888083670f241888213055a0a940478265033a06cc3a943c98d5e1adc78f86710ea60674132808f05510bde31482f686e7011c65d42c789b2322a0e6c5f103990ace1108874839b08842df81cc84d7137c43742178f16158a0ecc4c113e9075602183c8839b1c7437a86ec82f707040de848a82bf08744fa415b8ade24fa053c537014d02ee64781290a41029e053811902be056c05d817b0e5e084c0cc85c90bbe1ccc35885a115d5056e0bd85c90bbe1ccc363815b017607cc09280a714a625f4690415b8176029c2d081190a9a05ec397821d042e17242ef87330d8e172448588fd1c7e0d340ec8ca90c4d02ee0bd85c9014e177c39e8733023216fc05d88df02b61cdc4f3415b8dbe137c2b789cf130209e40ad89ea833309e4661809b0132105404386470e0e28e41b98589082615920bdc847137d057e053811902f606640e6815f0e5e084c159893482bf029c08c817b033207342e480a70bbe1cc435d82fd0efa168439e86df1c8a1ccc35881190e5e233c10982b304d626643ea862f172e20f40ea815e856709e40688cc3082a021c04d86470e0e1fd4163426b8b42232a0e6c9f90b92177c39e86df0e62391426f81cd139e2e5c41e82d90ae603442238277120107362e485df0e6617c456589808333289c053817b137e16844788a0702323d24399873d0d621b7c4c58d39061e0c4c17d82130dad05ee053811903320a142cd859d0b920bf439781f30bbe087439987310e7a1b1c72286bb0dbe19440bd897d149e17243be8b97107a057c3178e9701b20acc21f81cd102a3b4a0bdc5c90bbe1ccc39886bb03e628b453386c70d621a9417e85c90a9a0d6c19a8721167e0c74135817b100e1a7a328c0a70b92177c39e86df0e661b1c39782131216207c47e459d8b3616747a48a268b3b16744788a011532289a2cec0a7140d166e05386510bbe1ccc36389bf0b3627246948a6911bd066605381990bbe1ccc39e86b10d8e1b7c2ce85a10e6a07cc4cc88cb188625f44c84735931a230c4c3823f1309167605381990bbe1ccc36389bf0b36272469487ff0e69056e0eb815b071a0c1c3f0459b903a2742273c27910c906662e285c911261942053c535014e15ac49740a78b3a24ec0538a230b921cbc3e0821d0331029e58789c5014e139c2cd865c89cf029c2df85df0e661b842fa85f711ee24a451840a7814e172442340a78bbe1fa43998d210d622cbc10e84e715aa029a47bc5f511ed2c3e5928a89125224aa49dc59d13ea24ec05d89c586da133a05dc0bb138a197205dc5bf13c226fc4e485c90bbe1ccc05d89e692772c944fc4935912624d4397459d8b3a1684587459d930215bc2ce865d043617d449d4b0f9342167c46548938b42263239ac5bf0dc21cd44e2822111251b460a18b0f0da1255e13c81ab12ae13943274b259e921cec38287330df21bbc3588b2510f2233c56a487991be279c4f089eb0ee2129443c818f096d2c9647889bf0b3e28322c3c2791896161c432483985fe20e226dc30709b52a66399873d0d621b1c36f823e8c97075c54c4095812a027c32546d783561b5c0684669824a0c4c2738668964714b467f44db89b633a2452c20d114908e62e78238882b136420a46a78b861a9a229c5c308a529960d48a64868302241a042c781c60b1a58ec66b0549133e13c89bb099d1c062508d088bc30dec2d1c9bf06b627222cec5a30b3a1782277c70109dd116e15b845a961f15cc6234b058aa227d2510c5df1e922882522cbc914892c0e2a484fa95db013c01340a7941a029c5094683968a27822cfc1250b3e1a0c2ef46a9824a1aa46214aeb9342310c4654ad592c6310c45e4ad181d20ab2567c5f50cb91fa63f487c105fe2802562c1e503ce27f247bc5f711ed29a60be89e68e0709e466546098c121c0a42bc46d0bb22edc42b4a5b8bb61daa520caf1144528ce6148aed049a306228ac5150f55285e5eb82c317cd0e8e1d184fa9407160c62b49fd934e16224fdc0750a912096088882309151ed65348486881f134c2c185211cfa20921d1c7b50a91))) (q (q (ReplayFast.packedGroup 6 0x5ae0b5896316c61f144b78541129625cc25f85cf117a25044b385f5068114862aa894a82d7258c4a085030e9e1484731894b05fa05aa23bc75b0aa905ae4a0895912da016c45e872b024a11dc42d816b18c20fc457b45219282140c3a7895912c625b44bc838b917a075c092838b1295140e43f896312ce25045b4894a89f306942c341ff99b207fa27ac11f0a4113c617c8b48858f134c163444581861112082c105009113660a289f6873b16146004175873a05d2136c55b1a9500be017826c8807100c4e14445818a11121f9cb5512950a56149829515ad09ce2cf8a7c80bb160c647805d04e6112a0ecc5830bae0fcc0ec449d994e13c221aca7d07721dfa1a9c21d05c232941a944318fb2234a205c5751576319c41e435796ca13ea19bc36b073508864bd8937125a08844a442b3928625c44d6821913dd061e159818685eb089449881d704d50a8e2698356823b047c08e89b8849f26fc11b894083b3160c2c780170bae07620c0c5dd120505160a2813d1392279c4f088df02fa0bd439986c70df217644df8b4f16a60cda0a2c14513f214d409e85e0828b27e40a289f50b8a04f44e4824f0a9e06020a2c14513f1093e4fc813d1392279c4f088df02fa04fc37d86cb154505161fd84cd13ce27844f58399049d04f646f83fb027a27d426689e113ce118c4f582f50e660e6437786f913f21dc43418687076a14d42a282a3139e0db424e840d05222184562839b0542051421642a38bb20a8a09ec13d0a6a27844f384630bea0fec2de85e50e661ce4398873b0dde1be43888705081621e44fc836d093a153c2a989bf128234c42e489f10c46132c2eb8cd305f61fea205c9e70a6a2b3a203c27106d20d1a1fdc0a713d90e6623186a485eb390c4df42a788262502151c1d70f2a17941a58d450e75078611b8d9883b3280c20581e0828f3e4c0a34187910a223c10c887a82cb13ac0ec414785ea19845da4133960e33341288cd08227091c2eb8798816b06d4412401d99ae0f0c00e40738ffa3cfa00ec18505320074020801f01160a9c0b289170b6e2fac000401d803a010427c401d8786061405a86890266044c0398147003a11b414c8e7505462ddc2ec80ff091636643ba8e0102322a9c2818e0305aa061c27a8de6854739d40c28299016a1a240998119086904ce0898073028e00840c280b50d1211b414c8e75122e16bc3d5897f07f604cc29a8e00826703fc00e8021122e16bc1cc8aab01a606146cc8cad1c0a0a8c39a8dca82271a240118041174e3bac05980eb19a902d673a80b5028e0ca205ac11307ba3e74236801d1cea04cc24580b5095e0c9c19480ff0cd601cc330839a816b11b4099848b02260fec1ee8f9d0d1203d4011801d0042061414c80411cea0f9406980ff064e0ca448b814d00e605a405a80c71cee19ac15784070a6a2fec71d8cb31c5a35546ef8e33034602143df440781a62aac2038dab0e6a3782203caab01a613647188cb51ab238e406c8085034610c2099c0210b5e245a089c0210082101c0758eeb028e293201fc03f02d204ca05ac0b50382044c013458781b23e5a2abc451018d139617e88090aa907fe0ff8fa48897174455a8c8d0c190fbe2ab83ee80170164042800a882b16644fe85948683118c09286a680d706ac13c8c3900d626ec20a85b3068e13942258765091e0d02290c1d30b11048e37981228a2304843a344d5890e122423680a8822716d42db8112857b16fc2904289851221c2096c0130259020e04182bc86c7287402d42db9f0e1ef211ac1c70bdd016e02d890e827b153408c405b93ae016c53b892914d5019626687a504f206b465e84d50e0e191c44a89570b0d016e02d88a300ca29e45378a6b121e074c08f858914d9016e505874f14a225744eb8a6f00b629c40328a79043a2e1c2528a6c827713343818544817f173418d8bcb0c09016e34e842714e6282c4ae8237017e26740328a79027a08a4113813b0d5e1aec30d8a2f00b615cc3b7843a80b7282c0328a790b9a275c17e86af0d760c6c1a58e45017e26742ea842714e620b402d82350c0229d425084cd00d61c2c3b5413b8276228c505874d13ad04f609d842714e6282c4ae8237114602fc4ce85d513ae019453c805b027a29d421d874d046b130c2e682fd0d6a1abc3888e450d761d042888ac9063e11841e58700827b13342a2874d0d5e1aec30d8703145d04ee05f899d084e29cc4eb8a0b05fa019453c832312ba29445e286bd0c561afc35886c70eba1b6c186883d042615cc21d881f0ede28ba05fca0b13ae019453c80bf11460c8c4ae8a5105c2086433e40bf9416275c17e8a6b0ece29b2032c9d71cea174411a8a2f0bd629441b6860d0ae61dcc19188a312ba282c17e80bf0bfa20ac413852b0a7a29cc032899d0c421d32032c2370b9e0bf456d821919261ad435784c5098e1a5c35d8bd104be0c7c18d82db00ca04f409d83630da6187a2f5ca0b017e17ac4ce87c50a5614f4539895d0efb08dc21c45eb87061df466e85ea8efb08d451780bf14d6282c17e85d10a5614f4539895d0c42310c48746218b9e08dc35a86af0e221aec18d834b0c1a133c2b98d3114e9125e267878288732b6c1708c96846b282c05f87c50a7a29cc295895d13ae174411a88a30e9e294461e834d0d7a1afc4a786b10d8e1b6c4ce835993fe) (ReplayFast.packedGroup 6 0x102422187f0830f0a1412d80d1174e1bd420283fd01a616f43758149849630fa08ec69d013a100473a85d5064608b408e8391071e096c5d383fd0292051e0de814682932dac1168c21044a25ec11b8b7a823b1a74200822d013a39d42ea8323162a04740278345037a0b6c096825b07fa051e6808488825b1a741168323072a3e4c1618a3b0d0204860c38c20809f16e42db8309060e2eac1fe83f507b6096c3b58677009d047634e8323068e0d0c0de810f0c7a31aa035cb1500d504264fa80d30d36093c61a409d8492190467640978baa0db426788590f050056026801480f7222c08e88e902422342026c69d06461a1a00ac5d50d3a0c8c00a82490c82091468a82f9048e0fac0098021004a04b41a180b101820314766814b07c6123424484610942012c2788289009a396c340404d9122227c4318b5d1105012e152809c802b17542f4869d0646180400a81310096013403d8109175612340858096821317542f485b902121a74191813108520bdc02d407b809a1a7419185d50262012c12d807b175616d42f48547085613f203dc0e3010e1754008846d18ca0274243814905da12e42158362809b17542f485470d3a0c8c2ea8131009601ec026838f072a051c17782ed0556071c14f80c308be071425e88230cd907162718681038a1a8416541c78042319408581c7037a13345f341478d3a0c8c2ea8131009601ec026838f0b5e0e547c98f87053e11b40e38487099a051c258429f9756052c0888681097a138a026c69d071e16bc1ca83230baa04c440d85e90a8e13cc0e38bab0e7a3e1c0a581110099071e2368bba80f71a7419185d50262012c2f4825b00f60b040e38489090e16e414f41c78d3a1754191813105ca071c07f8bab0d1e16c402641c78baa17a427984f70d3a0c8c40d876d0b3a08a4154839b0e7a1dac16681c710ae0e02172c5d50eed0b062ea869d0646396c26a404d8d02013214fc5d50bd21a74191809708da02a40f1cf370735025e39b8baa80f704c412d80af00f6052c236810b0e6d01ee057825b091a16e4088810900f6016c04b84e2821313dc1d3409785ee03bc0c8404b8a4a1e7403e8ecd198a02bc07380111756052c088804b009b006c271404b8aaa092c61040158d3a0c8c09885eb009618042ea85e90d3a0c8c02681bd08fa0b9c00a808f03c60b0404b889109c60e3c7ab829f14660d1c44f8e830d6e19c40cd83311875005634e85e905ce0c8c172801507a60cdc0108023021616ec2a384f3078e096c1c78108866f1a74191814b0186117c21642e786460b9c0a580a901860f8c19b8cee85cf008c07f83e31f26096a172c0af0166357c0a542c18d3a0c8c00a847d0baa17a40f182c1013a038c04b401580220054594814a85831a7419181e308fa12042ea85e9012e0e3c7ab82ed053e1c542a3856518ee2bdc12680670876308a04bc25b073639e40238f370462042c173404d8c021a740268681072a01ee264825115ed013602583d30c021a74191889109c601341ca825b04260c4c35b867100c210b4220881880c3072c55b404d8d3a0c8c448860109c6012c2ea804d00f6008c23583e1012e122c17d830f0d6e19c4160808f05ca0d841c7806086c30e6c3c787f085cb05e40cd42c18d3a0c8c271863d003501ee34e83230baa012c271804d00b601ec1f1895b0ec2030c245811106920d141c7825b05820a841288768809b0f4c026808f19de01ec216406181c60d141a38761053e2032026c891113e3a0c35b8671033605f44548237112d012e2ea85e90d3a0c8c6a382e5074a02e4061844d009601840a5848b18d60444026825b072a0e3c1a286811466227c080842b0979040631b886680c311b4245810b00c20d82025c12d00960402300c69d064604c461945eb80fa3b340598ab882af074c0ab45e1843a059219bcf87066d171617e85cf0d761bfc3a0831f0a1a118409c86c28b7b30c45b58c2d001230aa2d7cb150155169601080111d421daa0a3c38f028e02c43c14589855a01045a645878ae6158a2c2c1ad14010cb61968196899302f459e425b84b6132412b82511825088e5f28adf04a22fa2099c133161a092c5844069844601a22adceb71c7915566928c91029e30fa23aca01148e11d447e455385fa2e1c1aa87cf049602fa290cb2f147d139e28e82f887e70bf46dc855487df12fc467821d0a5a1d0a1c5c52d05c2086c1f74341824a048e10e8313198e048c35b431180ca0aee4e284e6833b1dd438a41978f5e05ae0cb894102d604544b185530261065e45e896d02d604544ac81d705760fcc18887f90682065c0ce8179011e0e2c35886d9071a0e2416c834b055a04141a24341928205ac08a866f1d461482188c3f302d60d044bc8311111a04140cc431192c6259c23182bb0bf225b445e895903ae25040b58115126633c418888d912de34dc33143f3928225644b688bd03ae05ac08a89531d061ac436c8389069a252a15dc94102d6045415d883112a50aee0b5811512820aec4ba85f307e50aee4a088bd02d604544b6895903ae16940ce808f032e05e42ad893304f20aec661834705f6084c58f455b82d625044ac896d117a075c08a88d90bea259a2a9c80f0e9e25da1c5c16b022a14844a0416b92c605ac3f9897682d705ac3a7850282d705ac4bc834192c625044b6838b12b1)) (q (ReplayFast.packedGroup 6 0x33140588013184209040a48c32805700a42e985e90a82016c34e8323026200ac0338af680571a7419185d30bd214f445640298ba617a429e869d06461e4a011c0090ba617a429e854100521a74191852b00b61a1c011821d0f5a197c1dc891302ae1b22014c69d064614ac02d8687004608740148511122500a610e87ad0cbe055c18986b70de610d2011c8a70d5a048a00ac34b07e50026026801508021a7419181310052011c0de8023174e018400a8e7500460ff4202869d06461bd45d38047037a00a4098804d0a56100400440238d3a0c8c02381bd0052013c098804d002a10042ea810d005608b412d838f1f0e28cc0a580210022008c07a846d02162f642dd8c3309ba02d42a681fb00d61d2456984bc80d72b7c1268be280571a7419185d5008e0134098810d037a00a402780ab002a1004035838f05de0bb40ce802b0cee3d5c0478a33186602f405080b506622fda05ec0bd0196287c1ad8aa881973a0c35b8671046e283450d88f1039208741988c14817b291c11b8a0080571a740558323080204c4035838f05de0bb40ce85d5021a06f40158474814326d44e3402b8d3a0c8c200813100d60e3c2ea810d037a00ac619824f11ba27cc38b89bc812f093c4f8402b8d3a0c8c0988b6b080201ac1c785d5021a06f473a852b1d061ad434b8097043a0284029802b019630841eb818b0296030c0cf848f043a3a0c35a869705b20974177828514be0ae405e8a1f15521c5c49040bd96d608dc51388f10dca15f445a406b873601ac79b40a195c6098c1eb82d903c5025e0988c33153e025611b8a1a808f00a434e804f01560c8c098804d002a39d429584010baa0f9404a86811122227c74186b50d5e1a5c78f8183012e0a140238b6b09e202f41fa83f907ba02844558899046e21dc57240a196d6087443b8add15c2098c0d182d9085a02841cd870f112902f65b58681028e21dc572876909c5011e34e832302621a04214869d0646224417f85f7026202f434e8401008e08c410282a106462244211856711622c2a05ec08f0d3a0c8c4488e830d6e19c40c3838f07d619dc519842b08120f743358c7d0202066c1988c25016b2b9c1268c14812f1a041168120812b00a434e83230262013400a8e750a5610042ea8ba70dea10141fe814700120186116801b023900265b5828509e216f4004812d046e23c2014c69d064604c402680151cea17541ca802907fa3e7426a81bb02b100a600a804d0d3a10041918131072a00a411680968053013c34e8015080201341918131072a01ac62f817b016a0f940c382f9044601845b58285169a00a405e8ae515d22b7411b80cf012902f605e887681432b940d98ae880c31a74200832302620e540358c5f030e0be4111808102f602d41c883e5008e0a840708429084608c41608e5b040a0f740f587150142159c2cc810900c206d4271889f020230a20dac4c9186609440d9c05715f21efc57a41098e2a04220bdc0a91cd201aa05ac69d072a0c8c09884011cea175405a80c10376091c245848907fa096c109817b04590186109875f00c102d634e8395064604c420080b5045a05666428096816b02d40ac418784b6092415241598d3a0e542008323058239fc64280e108120f145a682ac816b1a7419185d51cea1004098839507220ff41fa83f907b60f74035809704260be411680b504620c2c023817b02b216ec154855f085905ee34e832302620e541c881cb08f21c540d9846102f622444f289c713be272c4f5417b830e05ec51a41b390da23bc49188fb06b625320c3c3130d6e1bcc239417b982206cc548835b142102d6100820508fe1c5405a82a90846159a05ac0d305ae070204bc25b03d6091a035c02107ae091412d404f8d3a0c8c098804d002a100473a85d5012e02d4027818707ea0fe41ed83dd02f60e4458a806b0b4a02a40da8189080e070608b8cac836b06ec0da8c6b068905ee34e83230262013c0c383dd07b639d41fc83f507fa10042ea81c5162a01ac1cd85a50cd605ec0e041c58d3a0e3c1b583690eda111c0634187812e1a7404e84011cea1754191881b030e0e3c3b681c501a2096c2d28ba70dea101479b8bab085a0ec424441878baa1a741918b1500d6071a096c063123a237410e87ad0d26098c16c858880131d2c3e880090b41013e34e809d064604c42008e750baa08b40278391071e096c5d383fd025a051c00d412d845a04761128c20809f1a74200822d013a0c8c0988b15009e0d141a181bd05b604b41cd8c8504b5013e58a869d080208b41918131012e027473a852b0baa16e4184804f17560d1c1fe81bd04b60e543408891115e22ac0e68886812f1a7404e84011cea1754191836d15fa025c58a8ead045a09b41a3804f1d2102d634e809d064604c402680151cea10042ea811d030e2c5403580b5038e0ff41fa83db07ba096c2d2866b03830a241a38343037a0704635428984ea19dc57641c7903616940e340b58802175434e832307ae02d40e3cbab0b720d144118810816b01ac73a84010baa1a7419183f507f20f740bd839b038e16e423c80b50689071e73c8231008e32b20bdcb150cd60a7451c83470b7205ea0c3c015080239d4026869d064604c408e809d0baa0e441c7876d030e07141fe83f907ba111c32741c587ae3cdc5d584890b623a542d682310082) (ReplayFast.packedGroup 6 0x12e1838ce08077258414c402b965e3484189402980020462011c72f1419007622985f907dd001e11b816a8003071c03a807d000e008c028801d00020ff401484cd0056127442b873c8047001c2ec807d038e01d42ee803d0076012c2a4829b0202008a025c03b038e01d4003803d00fa163c26587a500f20bbc05682ac807714d403e81eb0057071c0c0819d0a8900a603e81c700ea00ac04d8abd0bb202f42da84d113260a9417680290f0500ae00385d900fa071c03a822704520614141802b053200741fe800109e6215c1858b61004d00ae01e82eb055100a6177837106de19ac3ba83210f69001e0038535042601f40f140078096176403e800700ea0dc40e38abd0cd6111419081070052177420485268053071c03a842b07860aac01d8029017a06042688a16800f012c03e81c700ea001c15282ad0856034a003c075038e1db42ee8007009e00ac223842508ba106c4fd8688809f01d40e382270eda012c03e8bd70552013c04c8660809f01d40e3822704521db42ec8088800f14d42ec807d009601d40e382270eda0dc41b7800717ae0aa408b83210452089c04340078bb201f402581cb00ea071c109876d06e20dbc26680071d0239fc02781170552128424e80170c161cf4119842d08da07b41e185610921001e0e384cd06de079c56280070c1502261908087895a1ed2025c5d900fa071c03a85dd0c1e18342508087072e0e6c19481cb03ce07942c8853501360aa40258213009f073402785e4810f01d417782ed0bb2183430781c9038e01f463e8775082a16440448087011a0ccc40b80ab157a210c65f8aaf09ee10b205ec5dd074501f603e807583b202f44c485350bba179439986b1037a19743fc84d90382086403a41bd8a6a06f432e41ed840625a20ecc0bd0bb20db457e8b0104da183205ec1c703b2269c2ec85dd03da0db457e860d04da3a441a385b9017a00ac3f78903054213dc2a4845d085907b60e381ed03b20602102c59f014a24520f6c1c7099a07640ef81eb8426078e02686b90fed01362ee804c83bf14ac560852e839b1ee425b41c98c1e114430641c7814e1f1a03ec5d900fa1dcc2ee8328838b247c0a2859f150101360268144838315b45758af0837b177426c8787148106ee2ee87a6836b0b842ad8b38836705bc19641b1880600f42e041a595b6128c7b2419f899a06b4396844a82ab069415a84f90cf60522080c2eb0f9213fa03ac8c90b3e267a037ccc5162613f2028c53f003900ee2eb803b072603b4346860d157a196201dc5d70996291427e841f00ea0b641da84fb0a56081c2c7806f00a20e3c30785af020200ea037c5d70996291427e842509f601bc0838207033e0ebc306838f0e49014603782d90bae041c1da852b070631146758d2d00762ee46b98155007206841428050833f0fb402d403b9312067c32e85e515e600ec5a5419f919a238447f892704ce22fa014c009005216dc5814029840e16dc27e819d0b1e2af42d985b90226067c0d888a511ea1e0457e832903660e6c0f38028836716dc27e819d036222942d98afd0b1e2af408041b18b6e13f40ce85b90b1e044c0cf858d157a16cc15282ef13b5067e55e85b70b661834294860b11ea0dc42268b1c833b107c03a407f80fe18720cdc07f08b500be03f802e81b701fc06d418b80fe0c520c3c07f1dc9028e03f80a2812701fc049414180fe05020c1c07f036105ee03f8c1e82b701fc31a415980fe185a0abc07f0c25054603f864c829301fc324414780fe3daa098c07f0c8504b603f861e824701fc30c411d80fe3b4a069c59d0a8a2f5a039c3f714cd00560398a97023a2a344b38a13002a295c191844f01a62a3a00aca7b152e279c509811d151a17443e284270a562a3c4b385cf046e10e44d28123147a245442c8125002a125a091cc3d0d7a1afc35886c70db60d6208ec11d024614e40b5412393ce29ec08e83b9122a0d040b5411d952e043454a811d00b504862e286ae823b04745b18a8c823b0474549856b1706279c3e2852b0bc2259a08ec11d13ce2a3c25f85d11cea14ac4b3821d14260bf4467823716de1abc2fc85c4823b150428f404f8e661ac4027410d93ce2454084c92914f50406177877481eb04941f940d385a60782067c3d30521032e1808ce6817b0b3c2ae8280812301fc0d180f7006218d432b8f010c7619e404882dd03bd02e61f3805a810b01dc52a404d9072013203fc8410fda1e8c03f883681030c44069407f8102021403f813f0dee072205bc08b011a02dc05c8b8c816b1ea402d40a18f760542035c32b03da01ac3e98725113e21a43168866811f24944788b8511bd01f62ec88b306da12bc2568b1510b219ac3ba81e70f1d01de7b882ac80e7002432a406b8f3a2b4403b406793d622441ba81d311a501861e489aa809f14844f5404d861a1362023c4bf0a5a056a015c6e30bb21d94039858b0ee900a60dd855680470a0c154401189de2702004c16b0d3a0c8c00485d30bd2150401180290a4a1e7403e87851d9a33145b680af002600440a5851500560e6c15685bb06160cec3cf828700362302015c1110036237a014c69d13d600a419188910ba617a429e8541005623541a8889113a613d44ea402b80ce1a1c57b40298d3a0c8c09840238012174c2f485410d3a0c8c01180290056149403e87851d9a)))) (q (q (ReplayFast.packedGroup 6 0x16e1e7805a823b0f4402d4119879a016a08bc45500b5043e1f4805a821714cc02d4101877a016a06ec3b700b5036e1dd805a81a719d430340ad81ba02b2063c5cf1d6103064d382ba817b0584742407f80aa01fa056c437033500be06a802e8157269c1884087810e2b2c349407991f6237448480790cb5029e67783e2810b33bc3cd40798d8e1ac459787b70ea501d60eb810a800300043cb404f80022a1a016c0011449008e19f837c801701d454f40018016071c03c8d2f005a269c00084cd06222b042958213028a008c0274079804617742a4816b00b614ec00581c7028a00b401182f104260004037804f94421ccc358802a809b03640aa403b807a0bac0424039894a0052016c145004605ac053802d007214c448e892914fd00e601680a7038900b60008535004605ac01682190e5e288447887330d6234e4189402d8016008c0b58181135e232c1098d3b02121f8a014c2e1140d008e014800b0046134c02780b1018209ec10b40238046029c056800b09a6012c120828f0a560712014c023014e02b41ef85db001600042698aa50052392c09485870bc500a6521835b1435008e0b585dd03f2016c29d8023064e00b426c40238046002c34483b502d607e402d853b0bca1cc472287330dde01e42b980bd001607e40b5805b0a76179439986b10052084c4d38038804705ac0fc805b0a76179439986b1001600a410989a7004600e6188804c8047002c1ce816b03f2016c29d85e50e661ac401d80290426269c269802303ca079c10b80c704f60132011c00b09a600a410981f900b6005406d8cf1073a03fc27b816b0a76179439986f90d6202ac01c82a11eda0104011851705221034069817910521f443b4825107e216845578b8b031e15ba069c13f093629f425280d28047016c0c88189015e008a06dc16b0a7600042f287330d62002c08080db0732244a06dc5e50e661ac406d4101820223ca01cc1f9001600a4678839d01fe13dc0b5805b0a76084c62b85730a2e008c05781890072006c00081e3068e0d241a582fb06f6204c471403986e63ce4052402388be3e84052400b8bba13640e3800b0052084c29a802280531ec401c400b805214d400540298a6a00a451087390e2205ac3f38a0d150a34c4541410d84f2012c3ef410b8216236456b410b852e200c33786711d461b741898295071904264c081251341041e22c816a816f05a43c240a5943a102402d408d9a2632dc2498d0e805b00e4056802d09ee3802016c02d0072084c05685dd00b602340528e011bde13cc1f385491be6146c23e886b0b75029601c803b04262f740b9408d85d23802016c05b015a00e470084f707822d0433f8441158e00ec0a685e5005a117c40c8733016203940bb86c51772045451486cf0c1100ee02d85030a7606ec01d85dd015a00e4281805b0652331427b867f078200b42738a288077177401c8329198a2d0201cc0ad0a6a02942ee84d9007200045d185df0e661bbc2a283b50a6a00ec102891280cb2b6c0b5403b8a6a0bf43588001134e167c5448181011a258c51b8aef00ca268201cc03b1419002e0148b330bbe1ce438887330e36177426c88010b3e2494478892112561e8417e872f03e6130c11c857519f61d8c01c811b0a12144c0fb846508c6048c32e800b0d3e15b41348558814b02b405b85dd0a4e0ed429a85e50e661bbc05280148203212447140b7941a14d402d80290bba04042f985c90bbe1cec38287311c8a1ccc37c86b109b22a2441982fd061e29f433280b70029040642789f481b727ac4a8827311d5034e00089e312a2283a05ec001002a029453e8143017a25944d1821913c502f600080a514fa050c40240bb81b2047205bc4a5090a12945f681430fb60e7c1af835d096a115c06d81490dd23bcc355826f0932153c2348410815b0fec02d80a7015a257c29d81c4815b029c494891e815707fc4aa409f85fa0d54359409b945605aa04cc0590a1902367a487330d8e144c046833481170ee402d401581322a2c4f38915002a042454a401593ce28f40458a57122a075c00a8b81024a29ea04cca8b013200545098099122a022c2e68a5713ce05ac0eb835505fa30143598237043a2a3c2138a8c8133245454a8109027902362b982a2811700240868a948113075c56c408784362c62025c02104fa0c1c44e804a80fb1b5438f81510306015c18c407b81b2069c08e407989a61e342b140318062027c3184075954215d4552406f816e0c42035c69519bd014611f869080030004014400f95fe125a000c051014e2a040288001014e05142ee800f064e24a4476891d120e22e42e382370a6210e40f088f9118e345412282090355014600784cd0302077c109814500471cbc011803b8b3e23c2007c0010bba17640e384cb0052160c2b48a030522291401d8145190e0eac007827d14b622241ab82130a5612ec193872f10260bec339840f00f611f40b9400f838e00a42c185d91406321c01d800f0996291400085dd0b260bcc19380510d1609fc308877b090205c4037817480a3004c62e820d09ae0804308847d037204bc03c81b2801f00a42c18277038e132c3d2876f0bb200ec0008145140609942ee8a45052215a424e83270176003c013852b05f6042c0878813042613f40d88421055a0b643a2816d00d5013e045808d0acd) (q (ReplayFast.packedGroup 6 0x2bc00b83e3015200840b6818d084a0382015c5a313f100a62a38017805205e405480210056005c23e851d00ee023c08f808d01e60454022816e811f00940598017015201dc014823d02f2148c0588277088e07fc66a407781e2039403b8029015205e4015801708fa1474078808d0042004c09a820c811b08b40cb4017805205e429180a501e2039403b80a501ca03c4015802902f202c400b81cd02aa02340fc81d9011e08b422c408f82521074143408d8b7205e400f802100260954058822d011a20ec09481ec811b02cc058851909b6165a00bc0a501ca00ac01480a9016602bc0ba8179045a14ac0128021002604d4106847b002a044400b841702c20894047808c805700a40bc852b003e008400981b9015202bc058802501ce05d426b81131cf2077c3238d3319fa0054291883f0bea063405280f101ca0ab40b08225136200aa047c16b011e0812073c0250026007c0108255037207342dd86471cf2082c01481790a46039c052815501e211640fc40e7804a004c00f802104aa06e405985bb0c8e39e4366802902f214ac05480af016208f464d8135033e03b424080e680570af438e8ea302ca00ac11788da81cf26c407340ed841a05b2073c2bd14961c747518021031a009420b8015027a02340b2802b03c503860e680af0e4202940aa814b01ca07840ae81608153060c059802501520f8c07080ed01ce14740bc8077045a041a054c18303a6070c07780e7014a148c27b87210042039c07680b1048e02a40cb41d381de039c05281790a45070e07780e70386074c0bc81df0a4602920efc0b30162009400f8013047a080c79f864701a5074e07780e7016600941f180a50386151c27b80ed03e6041a0dfc1d30116077a014c1b9037d00260048028827b002409e419f80121a6203cc00900f10006004819f000101ce004807280bb0004004805c841b00245fe420980122e62103c0090c4d0816004864a84070024225800083ff00247d441fb801218a20fcc0090ca107de0048f8083e70b4c00041ef80121f720f6c00910c907ae00486d683cf00240f741e580121dea002c0090009078e00489e883c3002447241df8012266a0ecc009131d074e00487b2839b00245cf41cb8d4600020e4cb790001071e5938000838b00241ec41c38f8a00020e0c009094d06fe2f48000837b179c00041bb8baa00020dcc5d3000106ce2e880008363002448241ab8012294a0d4c009121506960048378833b002452e419b80120dda0c9c00914c5063e0048a6082f314f400041498a82000209bc009140904ae0048a06823f0024179411580120c92082c5430001040e2f6800081f700244cc40bd80122962050c009141101b60048a6680d300245164043800201b405880431306091c29e852280cf1004000404f82e22442011c171122500360068e188033340c4df400d804627ac00681c3104200240b685fd173e02f41bc832f02560b5416882af0fea070c2f78b99002a17f425284b11a0e354c6318ddd1b52371471b81a101b2063c35580f900ae07ec3338ef30af60522006c009001a008c4f5816d02ee00644488e8500ce234c1ba868718190066004800111ce06fc2fe814d173e0dfc5cc8e59055e0b542ea811102de376c6578d5118c238d42dd801901b2068c07b82c702b615ec4fa4019800200242fe837911ce175402783fd0bd100364f5800d001217f45cf8e5906f20cbc3fa814d0696060400c88d11a0a14142598ab119620bec11a83488033075c1c48cc918f21b7400c87051cd500361a5802313d605b4742800c80cf074c08f8c0c809300240bc400d801222440508067174e30346648193001a10c200cc1a90031008e00481050bfa05b40c8889106f20cbc3fa8b9f02ce05a4319811513d604dc6578b571aa2068c00c8d05067a040c01181bf09c201240228dc317320b446c28bd3051a376c0348da680333cd407d8018832300240c84105801204140c8c14d02f30c940b641378b3626e40bc85cd026d041600489eb02da22440b4815d02ce064470c819b16ae32bc0ce89b7062e369c09483430b7216cc08282c51b0a095c6ed419d9aa20d540eb88d08337002441789388323168c70c418580121a120c1ce750001060600489ce82f300245298355137105de0b888d682eb398c000403b807608b20b9c00105fa075c4a886b30d6e0d2c3828d3f0e2905c60b88a81001200040b585d514a628344f08173151229f40eb81a5134205d41a5834d0c1e18345bc8a37094226ec016821312a21adc3828bfe805b000410382c9005a31da0bac0090002294c17e83890d661b6c10986bf040e031c54141738012283417e8a5306aa05cc3a887cd0496180a0b9c009141a294c17e8355145626842fe857302e62a0c3f38237178a315c037814309ca1af41328a37031e0ce20b9c427000105c653e81710012294c0eb80090002294c54489e1141a05ac3e281a505fa087429589a10ef21acc542834b069a133c51b41718012294c0eb8a0d00721f0a0b6c69d000105863e8874b021e1da20abc4e913e90026004800082ab3824707810f168d013e244848d175e04441ec402d84e20a92000c4d9005a0004027814588ee00520a1c2fd0b9a301209fc021060e3a54100889c827b09ac49882b304420bd43c840dd81ba055c31c412f821605aa091c3e507a9) (ReplayFast.packedGroup 6 0x1b7c3ac8387071218bc17181a7012605440a781db0dfa12a43b88a7c802f04e429583cb0912128400a87c30f9e18bc0d1809305c61d543ab81d102a6051c37c869504be3ba410f817f0516127a006c5bf097e001c0058305060608dc2958355000615d42be857f0b96140435e86c10c561afc38487110eba1b6c368862f070e0e2417181a702a233cc37380151a9e02b4006801700b6061c10f810109d9005e2958123080a0ffc1d084ed04ae2cb41248b368017172c2f887290d7a2f12003c4bf008a0d542be857f0b9611842d58007046e2f1405f86c109421c4464e86d0800f16ac29583550b96001c18e86c100be1c4402b8098800f1184022805502723d1403b40038afa15fc2e585f10b860bf400184bf0016060c2958045000e0d540268057046e017c1b3813900ee018425086d90e52118424540078006001c00e816a800f11840c180450016000c17e85750b9617f42b980070796141c2468139063e18ac3ae80170071001e29584bf05fa172c2fe80070a1a1c643158017063500e605e80390c0900be6608950802f0d2c0c980fb187201ca005c3ad0007005c0ce8017001615d42b981930522103403286af1d561aec0b580c7035617fc0018014802f0d5400582fd0135002e17e85750afa15fc28085fd0ae605ac11b8049029a01a41aa8553178a050c35e86bf034e1ac436386db12a20e1c109821505c600bc12c8017040e002c425807f1485002e2b980790015005e17182d90aa60d540a181a709ca128400b81091195005e03d832f0276027442982a5055a051c77486ab01120cfc099801719b5022659580171b3901ee2fe81a500f6214c524807f99e60cd203dc049099a22ec1788545165604142b08033091101a62fe819d032603ec62b806f04ca01cc03487531566031a03cc0d1187206b413c82090b6e28e2030c38900c20e1a03bc7c30f9e01860d180ba80bf18ac35f875d0db63ae41c4807b070d013625f82fd06aa172c0a1831b017e069c35e86c10d7e1ac438886db119e14341c380590175012e0b4816c808b06f40b6404382ce05b201fc171118900de478812b02d626fc10e803714020d3c391817d002900de4df84df1a3a23c409585f104f2012c50687df0cd2285416c8088806b00c44d480311316232c0848ac280630b840b5402983f60b22013c90d07c5009667c806080433e8424a8ecb01fe01040098026803f07dc1044017820a00f2009c01701d602a40098d51002e0114009801f015e0084018401f802e03ac00980df17a5004e0578017004200a401f80250026007c3238183016608f40698f3f00bd0086010814b006706ec0b181028053013403b801701d6004c06f80e9019207d401a8079039a00a47668033029a02e46518bc718aa015401b80f70c6203743294033993e2f0470e8dd30866313c0198195029e024201ac04d00ee00840578017007e0094009801f0c8e060c06f80e9019202cc05881f503aa13dc26f81e902f23b34021814d09b608442ca8275026a023403f8bc7006a35fa046cc3f1ba22ecc64881950c62070431f8ce480ff10cc03f8bd5174a2ea45b885070346028a03fc0351b0e3584610850718b500d614980350496232c0848c3280ef060c00b80df01d202a40fa80251a8634945ce80b91a7a075427b804309be344468d824b006901360268183002e037c07480a9019200946a18d2518f62e7402c80b908660ad40d78d3d0262075427b86390c2a3442026c0210026005c0548135030603a406f8077017203ac06481eb011e010c0264077978e31546eb8195070a06a201fc183002e037c07480a9019202bc05880250026066c01f81750052080c11e8cd91d9a05340b1807700fe0294026c04d17c22dc4651808d1921013602a80b71b2630cc5d4804d1b4502de18b80b7178e189462a40b788660502052cd431a4a303c63d8d1b08660ad40d780f7062e05ea03fc01700263b340a680df01d602a406481f518c2029463c8d191736350457d80f7057e00cc0ad811900fd029600b80df01d62f4c018c01701d6318400b80eb006232ba03bc017007e05d40098ecd02c602c401480af0336037c05480e0807f02bc058819b0306005c06f80e901d602a406480250042004c766816d007e058c03b817903aa029412180b701c332646248bbd006234d205bc14d037e07bc7108d3d193e367c08b8140814b053403c81bf011f38846278e1d1ba634f45e0808d80b201362198195009901e67078e190172382203bc01700263b340b68163016600941f18720805302dc0ba401b9ba600a459e40178306005c2a38021003e004c0f4807709fa04fc00d4077830613dc03b80170162091c08340778306006c0598025002e0f8c07880e3014a148c27b8acd023d017e0128013003e191c05780210312071200dc01b030500a60878dd6803702bc058819b002e02a401080130052006c0d98049036e1e0c03b80f101ca017c009801f004207a423d8483055a13f420c8b8880ef00a400d80b1015e066c00b81b30f0606dc0ba8013003e00840f4802501660f8c05480a5008a083423d86cd083e159a022c021002604d200dc0290166009400b83e3008a0294009801f004207a405780b1033614ac054818d026a107c2158cf5096203cc00d82d9023e078403c8b11153a246445b81b1081623aa022c0250166))) (q (q (ReplayFast.packedGroup 6 0x5c409285cf046e310c27283f30d5e217c0038311155a200426185c4801f060c295801b02e20494280800f0696007400c830e803b05c42d58a1503ae1bc41c4400f830601140b8812500320c3c74182fb001e280200cc171024a006200ac4630029006e0b881250b9e08dc62183f30d6a1adc1a587110de601c42b9850b0b4e11ca006c1830a5605c4005812502d60024009801b001a286c2e7823718860fcc35a834b069a1c4403885731a622a842678a428037004c0c1852b02d6005c50d400d80262a92004c16b001206a400d81830a56002c3be88f10013006c0058219030614ac0098171024a0c4c35a86970012081c04a8bd08013002c00d821902e2049418986b50d2e060c2958067001a0b8471e8009144e17c403a8a14801b002c00d8171024a007400681450011003600680a0803b086409283130d6a1c440c1852b0b96000c09582fd046e324c2a5850f0b4e043c354401b9196002c01f8125028a262a004c00b0432060c08f80130a02002450d80671ade13dc0108ecb004e006a006c1830a56140400640138046002c00e8125002623c200ec00b02d6087418980198d6e1bcc3b880148027002c024814d02d612fc296821d005e00742328467046e087429685cf05fa12fc1df846f109a152c3d686af00a61a4c35e871304ba031c636831f03162c8c36880d51e0206bc0fe843d0105002e0b5800b0306004c0bc89f0801727ac005857300560094280818113f207cc04b801900520004153811f1b2500a60c18abf0ae601c41a58537008a060401483a911bd00a64fa857300e215442a78d8d1b4a0cec0e383b3082d00660128501005627e40f98097157e26fc005857300e214dc0c0820313920b344ec8c57160a3632005c02b0306011400c810b0302140401489e10fd627e44df8097139207cc00585cf069a0ac41808d4d187a217405382df05c630140d086bd0b4e13142638da30dde11c4239811d01b603e40c34029804a00ac28089f9012e07cc6d580291b2601340c080ab11be075c68d81e703ca1652014c11f018200a2015c1810032042c4df8017800608dc00b40258032140400fc5470305005e1aa80168033019c0094017907a180c3ab85a90bf5004e4f68013023e137c1168181054e00946b740138026060400a88df13d6129400c401393f2060c009814909be005c4fa86450be627ac0c1852b0b7e06044df88df13e21c9c1d48711069634c42b98070802f27ac26f8181012e26fc46f89f10b9e075c00b82d9021a032c4e44017937e060c295818105620e344e486db00d60662009c013011605da009c4df0306151c29589f900ba055a006c06d15521df44d94007800e348c5df400b818a030c0cd81c8800f01cc0954005843a1d441aa800305fa233c10e85530d5e027c33e843f0d76069c15b80d91d2e01f412980fd0b01000e0018007000a041450d8575144604ac0b5800b0bfa15cc4df821d001a2804009898b023e08b4004823b0715004e13b8279002e30e2006c21d085e1f2c01b8034800b002c0068063000e000c2ba85010bfa15cc015812b144605ac25d84cd0026116400f811f000a30e45e180b480570d94003400b8ae614042ba8003000e00ac29585f102d6002c50d400d800e14ac00185750a0215cc006802b02d6286c4df812b0be208741a9898b006e13aa015c105019e288a006c16b006600c400380030aea14040068547007a084c51189bf0a8a08643e482ad131500360188213000e000c2ba85fd001a04ac51184bb137e08644c5813b034a28041a78046801b00c40018575001a00c410980030a0217f42b9802b026e088413b8079048a06944ca8046805700c410980030bfa087411085010ae609dc03c8245034a00ac02340338062001c001810502d6286c10e89be8063000c00380330062041450d84bf02d614ac09585f1010e262c01b86ec806315cc28085750006001c009c013025605ac2a38a2309e613dc62b8265030a0804018801b04520b844c540138bfa3e8401d80410162004c279812b144612ac132803080670644003852b000615d42be857f0a0217f42b9889b009604140b5812b137e288c50d8353131609dc03c8245034a280401c87cb0f121f5c1a7803301b2299463f404b8a02151c51184bb0a8a00e439f804b006600f402a85071ac1015660d8d0d19022e8407b80cd034605ea026c4130301011e5a18507165500e658d8507164100360af8a18800f000c0b5800d0216001c5068a1b011626fc0f8812511e1001e00380030aea15cc5118c57099a0bc4132820f06ae00c610989bf045620d42c2400d80ce05ac018852d001900c60018a1a801b05ac00185f10017011c4c589bf006e1c32003c12b0007001c0018180800f000c2ba850106aa001c14289f5001600c40b58097023e04bc1c38449036a1b6c4f682130d2a22ec130806308b1002e003800300ce05ac22489ec800f000c2ba8573000e27d41aa898104ee00344f6800b02d500361aa85010bfa137c0b58097048a14b46ce801f09820692003c0030aea15cc003816b06aa27d44f6800b98ae13344c08265035a272443e8ab30669001e0b584bf0a560d542e58237000e015402c896a800f001c11b8355001a002c18c4017803e1f7a005c5bf097e002c1808305060608dc29583550afa15fc2e580170a1a1c4c38c87110dde) (ReplayFast.packedGroup 4 0x1c0c181790002287a004c007030605e40008a1f0012001c0c181790002063c003818302f2002c00080231242345c54d4009800e060c0bc80011551001e003800b1436247c02781250289001e0c1852b0016000c00f816b0046022c1a088f1000a00445c2892b119601744924003801606740b58003030606ac295814901160d040d44003831e0006003816b0012000c0058001001a003c2f88183008a14ac11b801300de06ac0d481931886130c0904013846e173c0d581a900e603d2007c00d000201b2006c00302d6060c29580010016006c0d44007802600040ce40038256000600188f10a020124005800902d6000c003800d125607cc11b82fd030601142958067029a0a1400985c30f42008c48d8abf001e15342668001148a15cc6198127023600541e98cbd0109005655f8da300b600542e780d7098e04b40c586bd0ae21b82007c0230f420bf40c1852b0b86249400784c3046e173c17e85c30ae615dc2bc80710696031c1f98c050d7a049c08d81dd039e1ac4394814712a2119410a8158801f130c11b85cf002a035a006c1830a56005c47840078006004c48f4003809205c4005812502d60024280800d001e0064513880b0006001c040801d1429001e5138003000e0144500401d83ae355c0218c688033003c0c180450a56)) (q (ReplayFast.packedGroup 2 0x260338007800e060c0bc800115360024003818302f200040c7800d0d621b641c481d7124100360038001030605e4005800d1506310c4904009801a0024003818302f20114005816b00020d2c30784a1031e0d34523800f0d6e1c145ff8920801f060c0bc81c900e201144a88adb042626bc0cc802c801b) (ReplayFast.packedGroup 1 0x703960024000800d00160014001400d800200240058003001a2aa40b5821d1536287c0b98920801b002454f4005801205ac54f8005143d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25215 : (runProg 6 (evenMask 217) (s25215,get4 s25215 0) p25215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h84 h90 h91 h102 h107 h108 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have good : Claims4 f s25215 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4346 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,Z7071,Z1857,Z1857⟩,⟨(R Z3232 u64 64),(R (R (R Z7764 u28 28) u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4768 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R (R (R Z5776 u56 56) u106 106) u120 120),Z1072,Z1072⟩,⟨(R u107 Z2233 107),Z7208,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3489⟩,⟨⟨(R u65 Z415 65),(R Z4978 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z6759,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2613,Z7386,Z2613,Z2613⟩,Z3759⟩,⟨⟨Z621,(R (R (R Z5205 u56 56) u90 90) u120 120),Z621,Z621⟩,⟨(R Z1605 u91 91),Z6925,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2848 u56 56),Z7552,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z5502 u91 91),Z882,Z882⟩,⟨(R u102 Z1957 102),(R (R Z7091 u44 44) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3326,(R (R Z7808 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z304 7),(R Z4828 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R (R Z5857 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2401,Z7273,Z2401,Z2401⟩,Z3522⟩,⟨⟨Z456,(R (R (R Z5048 u56 56) u78 78) u120 120),Z456,Z456⟩,⟨(R Z1366 u28 28),Z6799,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2661,Z7437,Z2661,Z2661⟩,Z3824⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5274 u56 56) u106 106) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z6952,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2941 57),Z7613,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4109 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5571 u112 112),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2010 71),(R Z7128 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3378⟩,⟨⟨(R u71 Z330 71),(R (R Z4921 u78 78) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z6469,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2512 57),Z7298,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3577⟩,⟨⟨(R Z515 u43 43),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1490,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1490,Z1490⟩,⟨Z2700,Z7469,Z2700,Z2700⟩,Z3868⟩,⟨⟨(R u71 Z746 71),(R (R Z5326 u90 90) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1744 102),(R (R Z7012 u44 44) u108 108),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7674 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4733 u78 78) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z995 u28 28),(R (R Z5644 u56 56) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2083,(R (R Z7163 u44 44) u108 108),Z2083,Z2083⟩,Z3441⟩,⟨⟨(R u71 Z362 71),(R (R Z4950 u78 78) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1193,Z6733,Z1193,Z1193⟩,⟨Z2566,Z7337,Z2566,Z2566⟩,Z3620⟩,⟨⟨Z578,(R (R Z5153 u84 84) u106 106),Z578,Z578⟩,⟨Z1574,Z6889,Z1574,Z1574⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7497 u44 44) u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z3903 u84 84)⟩,⟨⟨Z780,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),Z780,Z780⟩,⟨(R u107 Z1802 107),(R (R Z7049 u44 44) u108 108),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7729 u44 44) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z5442 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u108 108),Z7075,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3257,(R (R Z7772 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4781 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R (R Z5787 u56 56) u106 106) u120 120),Z1079,Z1079⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z7223 u44 44) u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3500⟩,⟨⟨(R u65 Z424 65),(R Z4986 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z6766,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2634,(R (R Z7394 u44 44) u108 108),Z2634,Z2634⟩,Z3776⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5216 u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6932,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2865,Z7567,Z2865,Z2865⟩,(R (R Z4058 u78 78) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4502 u56 56) u120 120),Z35,Z35⟩,⟨Z909,(R Z5511 u106 106),Z909,Z909⟩,⟨(R u110 (R u102 Z1965 102) 110),Z7098,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z3337,(R (R Z7833 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z317 7),(R Z4878 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5867 u56 56) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2423 u43 43),Z7280,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3546⟩,⟨⟨Z461,(R (R (R Z5054 u56 56) u78 78) u120 120),Z461,Z461⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z6808 u28 28),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2665,(R Z7446 u28 28),Z2665,Z2665⟩,Z3835⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R Z6967 u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2946 57),Z7624,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4663 u56 56) u112 112) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z969 u91 91),(R (R Z5581 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2018 71),(R (R Z7141 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386⟩,⟨⟨Z334,(R Z4933 u78 78),Z334,Z334⟩,⟨(R u71 Z1165 71),Z6577,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2525 57),Z7302,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3593⟩,⟨⟨(R u107 Z532 107),(R (R Z5096 u84 84) u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z6859 u44 44) u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7475 u44 44) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3876⟩,⟨⟨Z754,(R (R (R Z5337 u56 56) u90 90) u120 120),Z754,Z754⟩,⟨(R Z1762 u106 106),Z7022,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z3022 57),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z162,(R Z4738 u78 78),Z162,Z162⟩,⟨Z1044,(R Z5666 u106 106),Z1044,Z1044⟩,⟨(R u57 Z2100 57),(R (R Z7169 u44 44) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3447⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4956 u78 78) u91 91) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u56 56),Z6737,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2581,(R Z7356 u28 28),Z2581,Z2581⟩,Z3670⟩,⟨⟨Z586,(R (R Z5171 u84 84) u109 109),Z586,Z586⟩,⟨Z1581,Z6895,Z1581,Z1581⟩,⟨(R Z2771 u125 125),(R (R Z7508 u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3978 u84 84)⟩,⟨⟨(R Z805 u78 78),(R (R Z5397 u90 90) u112 112),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1822,Z7057,Z1822,Z1822⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7739 u28 28),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩,(R Z4300 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4382 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R (R Z5483 u91 91) u109 109),Z859,Z859⟩,⟨(R Z1894 u38 38),Z7081,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3263 u125 125),Z7782,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z268,(R (R (R Z4796 u56 56) u90 90) u120 120),Z268,Z268⟩,⟨Z1086,(R Z5831 u109 109),Z1086,Z1086⟩,⟨(R u107 Z2241 107),(R (R Z7244 u44 44) u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3506⟩,⟨⟨(R u65 Z431 65),(R (R Z5015 u78 78) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),Z6781,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2639,(R (R Z7407 u44 44) u108 108),Z2639,Z2639⟩,Z3784⟩,⟨⟨Z654,(R Z5225 u106 106),Z654,Z654⟩,⟨Z1638,(R Z6936 u28 28),Z1638,Z1638⟩,⟨(R Z2872 u120 120),Z7582,(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R Z4066 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4576 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5543 u106 106) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z7102,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3352,Z7842,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4898 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z6005,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2451 u109 109) u112 112),Z7284,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3564⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z5066 u84 84) u112 112),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1461,(R (R Z6814 u44 44) u108 108),Z1461,Z1461⟩,⟨Z2675,Z7455,Z2675,Z2675⟩,Z3858⟩,⟨⟨(R u7 Z723 7),(R (R Z5307 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z6986,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),(R (R Z7639 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z4700 u56 56) u120 120),Z88,Z88⟩,⟨Z976,(R (R Z5595 u56 56) u120 120),Z976,Z976⟩,⟨(R u71 Z2023 71),Z7152,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3413⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4937 u78 78) u90 90) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),Z6713,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2542 121),Z7309,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨Z548,(R Z5111 u84 84),Z548,Z548⟩,⟨Z1558,(R (R Z6870 u44 44) u108 108),Z1558,Z1558⟩,⟨Z2723,(R (R Z7479 u44 44) u108 108),Z2723,Z2723⟩,Z3880⟩,⟨⟨Z770,(R Z5351 u90 90),Z770,Z770⟩,⟨Z1771,Z7026,Z1771,Z1771⟩,⟨(R u121 Z3045 121),(R (R Z7701 u44 44) u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨Z166,(R Z4750 u78 78),Z166,Z166⟩,⟨Z1051,(R (R Z5695 u56 56) u120 120),Z1051,Z1051⟩,⟨(R (R Z2157 u44 44) u46 46),Z7185,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3456⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z4963 u56 56) u78 78) u91 91) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),Z6741,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2589,Z7367,Z2589,Z2589⟩,Z3710⟩,⟨⟨(R Z595 u108 108),(R Z5182 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1589,(R (R Z6913 u44 44) u108 108),Z1589,Z1589⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z7525 u28 28),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3996⟩,⟨⟨(R Z809 u112 112),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1831,Z7061,Z1831,Z1831⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7748 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,(R Z5495 u91 91),Z875,Z875⟩,⟨(R u102 Z1951 102),Z7086,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3321,(R (R Z7787 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u102 Z289 102),(R Z4807 u91 91),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1095,(R (R (R Z5840 u56 56) u112 112) u120 120),Z1095,Z1095⟩,⟨(R Z2318 u46 46),(R (R Z7261 u44 44) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3515⟩,⟨⟨Z447,(R (R Z5038 u78 78) u112 112),Z447,Z447⟩,⟨(R Z1362 u28 28),(R (R Z6789 u44 44) u108 108),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2646,Z7418,Z2646,Z2646⟩,Z3792⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5244 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6940,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2876 u120 120),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4582 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,(R Z5550 u106 106),Z935,Z935⟩,⟨(R u7 Z1990 7),Z7112,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,Z7848,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4915 u78 78) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z6377,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7294,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3570⟩,⟨⟨Z493,(R (R Z5075 u84 84) u90 90),Z493,Z493⟩,⟨(R Z1472 u30 30),(R (R Z6825 u44 44) u108 108),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2682,Z7462,Z2682,Z2682⟩,Z3862⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1726,Z1726⟩,⟨(R u121 Z2963 121),Z7654,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4722 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R (R (R Z5635 u56 56) u112 112) u120 120),Z983,Z983⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z7159 u44 44) u108 108),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3425⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4945 u78 78) u90 90) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z6725,Z1182,Z1182⟩,⟨(R u121 Z2550 121),Z7326,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3615⟩,⟨⟨Z573,(R (R (R Z5124 u56 56) u84 84) u120 120),Z573,Z573⟩,⟨Z1565,(R (R Z6879 u44 44) u108 108),Z1565,Z1565⟩,⟨Z2745,Z7488,Z2745,Z2745⟩,Z3884⟩,⟨⟨Z775,(R Z5362 u90 90),Z775,Z775⟩,⟨(R Z1790 u43 43),Z7038,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7719 u44 44) u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4248⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4755 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1058,(R (R Z5706 u56 56) u120 120),Z1058,Z1058⟩,⟨(R u107 Z2226 107),Z7197,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3471⟩,⟨⟨(R u1 Z392 1),(R Z4973 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6747,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7378,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3735⟩,⟨⟨Z599,(R (R (R Z5191 u56 56) u84 84) u120 120),Z599,Z599⟩,⟨(R Z1601 u91 91),Z6921,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2838,Z7540,Z2838,Z2838⟩,(R Z4020 u109 109)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,Z7067,Z1850,Z1850⟩,⟨(R u62 Z3181 62),(R Z7756 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4348 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z5433 u91 91) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1860,(R Z7072 u28 28),Z1860,Z1860⟩,⟨(R Z3233 u64 64),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4776 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R (R (R Z5780 u56 56) u106 106) u120 120),Z1075,Z1075⟩,⟨(R u107 Z2234 107),Z7209,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3491⟩,⟨⟨(R u65 Z418 65),(R (R Z4981 u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),(R (R Z6760 u44 44) u108 108),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2620,Z7387,Z2620,Z2620⟩,Z3760⟩,⟨⟨Z623,(R Z5207 u90 90),Z623,Z623⟩,⟨Z1606,Z6926,Z1606,Z1606⟩,⟨Z2862,(R (R Z7553 u44 44) u108 108),Z2862,Z2862⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4486 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R (R (R Z5503 u56 56) u91 91) u120 120),Z885,Z885⟩,⟨(R u110 (R u102 Z1959 102) 110),Z7094,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z3327,(R (R Z7819 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4846 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R (R Z5860 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2403,(R (R Z7274 u44 44) u108 108),Z2403,Z2403⟩,Z3524⟩,⟨⟨Z458,(R Z5050 u78 78),Z458,Z458⟩,⟨Z1439,Z6800,Z1439,Z1439⟩,⟨Z2662,Z7438,Z2662,Z2662⟩,Z3825⟩,⟨⟨(R u7 Z710 7),(R Z5276 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z6953,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2942 57),(R (R Z7614 u44 44) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4642 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z5574 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),(R Z7131 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382⟩,⟨⟨(R u71 Z331 71),(R (R Z4922 u78 78) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z6471,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2518 57),Z7299,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨(R Z518 u43 43),(R (R Z5087 u84 84) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6849,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2706,(R (R Z7470 u44 44) u108 108),Z2706,Z2706⟩,Z3873⟩,⟨⟨(R u71 Z748 71),(R Z5327 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1750 102),Z7016,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7678 u44 44) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4734 u78 78),Z141,Z141⟩,⟨(R Z996 u28 28),(R (R Z5647 u56 56) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2089 57),Z7164,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨(R u71 Z363 71),(R (R Z4951 u78 78) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1199,Z6734,Z1199,Z1199⟩,⟨Z2570,Z7347,Z2570,Z2570⟩,Z3645⟩,⟨⟨Z580,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),Z580,Z580⟩,⟨Z1577,(R Z6891 u28 28),Z1577,Z1577⟩,⟨(R (R Z2767 u118 118) u125 125),Z7501,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z3915 u91 91)⟩,⟨⟨Z782,(R (R Z5381 u90 90) u106 106),Z782,Z782⟩,⟨Z1814,Z7054,Z1814,Z1814⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7732,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u108 108),Z7076,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7776,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4784 u90 90) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1080,(R (R (R (R Z5820 u56 56) u109 109) u112 112) u120 120),Z1080,Z1080⟩,⟨(R (R u107 Z2238 107) u108 108),Z7225,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3501⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6767,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2635,Z7399,Z2635,Z2635⟩,Z3778⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6933,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2866,Z7572,Z2866,Z2866⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4503 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5515,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7099,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z3339,(R (R Z7837 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z318 71),Z4889,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5869 u56 56) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2427 u43 43),Z7281,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3547⟩,⟨⟨Z462,(R (R (R Z5055 u56 56) u78 78) u120 120),Z462,Z462⟩,⟨(R (R Z1445 u84 84) u91 91),Z6809,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2666,(R Z7447 u28 28),Z2666,Z2666⟩,Z3839⟩,⟨⟨(R u7 Z719 7),(R (R Z5300 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z6972 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2947 57),(R (R Z7629 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4120 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4681 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z5583,Z971,Z971⟩,⟨(R u71 Z2019 71),Z7145,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3388⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z6579,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2535 121),(R (R Z7303 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3596⟩,⟨⟨(R Z540 u91 91),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1553,Z6863,Z1553,Z1553⟩,⟨(R (R Z2718 u84 84) u120 120),Z7476,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3877⟩,⟨⟨Z758,(R (R Z5344 u90 90) u109 109),Z758,Z758⟩,⟨Z1765,(R (R Z7023 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u57 Z3029 57),(R Z7696 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z4745 u78 78),Z163,Z163⟩,⟨Z1046,(R (R (R Z5669 u56 56) u106 106) u120 120),Z1046,Z1046⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7176,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3451⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4959 u78 78) u91 91) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1207 u56 56),(R Z6738 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2582,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2582,Z2582⟩,Z3689⟩,⟨⟨Z589,(R (R Z5172 u84 84) u112 112),Z589,Z589⟩,⟨Z1582,(R (R Z6897 u44 44) u108 108),Z1582,Z1582⟩,⟨(R u62 Z2777 62),(R Z7512 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3986 u90 90)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1824,(R Z7058 u28 28),Z1824,Z1824⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7740 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4396 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),Z864,Z864⟩,⟨(R u102 Z1900 102),Z7082,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3317,(R (R Z7783 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z269 u38 38),(R Z4800 u91 91),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1088,(R (R (R Z5832 u56 56) u109 109) u120 120),Z1088,Z1088⟩,⟨Z2310,(R Z7251 u28 28),Z2310,Z2310⟩,Z3509⟩,⟨⟨Z436,(R (R (R (R Z5018 u56 56) u78 78) u106 106) u120 120),Z436,Z436⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6783 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2640,Z7408,Z2640,Z2640⟩,Z3786⟩,⟨⟨Z657,(R Z5227 u109 109),Z657,Z657⟩,⟨Z1640,Z6937,Z1640,Z1640⟩,⟨(R Z2873 u120 120),(R (R Z7584 u44 44) u108 108),(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4577 u56 56) u106 106) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5544 u106 106) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z7103 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3353,(R (R Z7844 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4904 u78 78) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z6007,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2463,(R (R Z7288 u44 44) u108 108),Z2463,Z2463⟩,Z3566⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1464,Z6818,Z1464,Z1464⟩,⟨Z2676,Z7456,Z2676,Z2676⟩,Z3859⟩,⟨⟨(R u7 Z725 7),(R (R Z5311 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R (R Z6988 u44 44) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2957 121),(R Z7643 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4132 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4709 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,(R (R (R Z5614 u56 56) u106 106) u120 120),Z977,Z977⟩,⟨Z2030,Z7153,Z2030,Z2030⟩,Z3415⟩,⟨⟨(R u7 Z339 7),(R (R Z4939 u78 78) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z6715,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2544 121),Z7313,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3611⟩,⟨⟨Z551,(R (R (R Z5112 u56 56) u84 84) u120 120),Z551,Z551⟩,⟨Z1559,Z6871,Z1559,Z1559⟩,⟨Z2725,Z7480,Z2725,Z2725⟩,Z3881⟩,⟨⟨Z771,(R (R Z5353 u90 90) u106 106),Z771,Z771⟩,⟨Z1777,(R (R Z7027 u44 44) u108 108),Z1777,Z1777⟩,⟨(R u121 Z3046 121),(R (R Z7708 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨Z185,(R Z4751 u84 84),Z185,Z185⟩,⟨Z1053,(R (R Z5699 u56 56) u120 120),Z1053,Z1053⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7192 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3458⟩,⟨⟨Z386,(R (R Z4965 u78 78) u91 91),Z386,Z386⟩,⟨(R (R Z1230 u84 84) u120 120),Z6742,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2590,Z7370,Z2590,Z2590⟩,Z3713⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1594,Z6918,Z1594,Z1594⟩,⟨Z2825,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2825,Z2825⟩,Z4002⟩,⟨⟨(R (R Z810 u78 78) u112 112),(R Z5411 u90 90),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z1837,Z7062,Z1837,Z1837⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4440 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R (R (R Z5496 u56 56) u91 91) u120 120),Z877,Z877⟩,⟨(R u110 (R u102 Z1952 102) 110),Z7088,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z3322,(R (R Z7791 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1098 u30 30),(R (R (R Z5844 u56 56) u112 112) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2319 u46 46),Z7262,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3517⟩,⟨⟨Z450,(R (R (R (R Z5039 u56 56) u78 78) u112 112) u120 120),Z450,Z450⟩,⟨(R Z1363 u28 28),Z6793,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2647,(R (R Z7419 u44 44) u108 108),Z2647,Z2647⟩,Z3803⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5246,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6941,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2938 57),Z7599,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4092 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4624 u109 109) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R Z5562 u109 109),Z938,Z938⟩,⟨(R u7 Z1995 7),(R (R Z7114 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3373,(R (R Z7851 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4917 u78 78) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z6379,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7295,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3572⟩,⟨⟨Z496,(R (R (R Z5080 u84 84) u90 90) u109 109),Z496,Z496⟩,⟨Z1484,(R Z6829 u28 28),Z1484,Z1484⟩,⟨Z2686,Z7463,Z2686,Z2686⟩,Z3863⟩,⟨⟨(R u71 Z740 71),(R (R Z5321 u90 90) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1727,Z7003,Z1727,Z1727⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7659,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4152 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4724 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z5637 u112 112),Z989,Z989⟩,⟨(R (R Z2054 u38 38) u56 56),Z7160,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3427⟩,⟨⟨(R u7 Z343 7),(R (R Z4946 u78 78) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1183,(R (R Z6727 u44 44) u108 108),Z1183,Z1183⟩,⟨(R u121 Z2551 121),Z7330,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3616⟩,⟨⟨Z574,(R Z5126 u84 84),Z574,Z574⟩,⟨Z1566,Z6884,Z1566,Z1566⟩,⟨Z2758,Z7489,Z2758,Z2758⟩,Z3885⟩,⟨⟨Z777,(R (R (R Z5375 u90 90) u106 106) u112 112),Z777,Z777⟩,⟨(R u107 Z1793 107),(R Z7043 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7723 u44 44) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4254 u90 90) u91 91)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4762 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1064,(R (R (R (R Z5765 u56 56) u106 106) u109 109) u120 120),Z1064,Z1064⟩,⟨(R u107 Z2228 107),(R (R Z7198 u44 44) u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3472⟩,⟨⟨(R u1 Z398 1),(R Z4974 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z6752,Z1235,Z1235⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7379 u44 44) u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3741⟩,⟨⟨Z602,(R (R Z5193 u90 90) u91 91),Z602,Z602⟩,⟨(R Z1602 u91 91),(R Z6922 u28 28),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2839,Z7546,Z2839,Z2839⟩,(R Z4022 u112 112)⟩,⟨⟨(R u1 Z823 1),(R (R Z5421 u91 91) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,Z7068,Z1851,Z1851⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7757 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4330 u91 91) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4350 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z5437 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1863,Z7073,Z1863,Z1863⟩,⟨(R Z3234 u64 64),(R Z7768 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4778,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R (R Z5783 u56 56) u106 106) u120 120),Z1076,Z1076⟩,⟨(R u107 Z2235 107),(R (R Z7211 u44 44) u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3495⟩,⟨⟨(R u65 Z421 65),(R (R Z4984 u78 78) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1251 57),Z6764,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2623,(R (R Z7388 u44 44) u108 108),Z2623,Z2623⟩,Z3762⟩,⟨⟨Z625,(R Z5208 u91 91),Z625,Z625⟩,⟨Z1614,Z6927,Z1614,Z1614⟩,⟨Z2863,(R (R Z7557 u44 44) u108 108),Z2863,Z2863⟩,(R (R Z4052 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4494,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,(R (R (R Z5506 u56 56) u91 91) u120 120),Z887,Z887⟩,⟨(R u110 (R u102 Z1961 102) 110),Z7095,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z3328,(R (R Z7823 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z306 7),(R Z4862 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5861 u56 56) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2404,Z7278,Z2404,Z2404⟩,Z3531⟩,⟨⟨Z459,(R (R (R Z5051 u56 56) u78 78) u120 120),Z459,Z459⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z6802 u44 44) u108 108),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2663,(R (R Z7440 u44 44) u108 108),Z2663,Z2663⟩,Z3830⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R (R Z6955 u44 44) u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2944 57),(R (R Z7619 u44 44) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4112 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4644 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z5576,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2013 71),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384⟩,⟨⟨(R u71 Z332 71),(R (R Z4927 u78 78) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R Z6545 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2521 57),Z7300,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3589⟩,⟨⟨(R Z519 u43 43),(R (R Z5088 u84 84) u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6850,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2713 u120 120),Z7472,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3874⟩,⟨⟨(R u71 Z749 71),(R (R Z5332 u90 90) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1751 102),Z7017,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u57 Z3019 57),Z7679,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z155,(R (R Z4735 u78 78) u90 90),Z155,Z155⟩,⟨Z1023,(R (R Z5650 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u57 Z2091 57),Z7165,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3445⟩,⟨⟨(R u71 Z364 71),(R (R Z4952 u78 78) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1203,Z6735,Z1203,Z1203⟩,⟨Z2576,(R (R Z7349 u44 44) u108 108),Z2576,Z2576⟩,Z3649⟩,⟨⟨Z583,(R (R Z5156 u84 84) u106 106),Z583,Z583⟩,⟨Z1578,Z6892,Z1578,Z1578⟩,⟨(R (R Z2769 u118 118) u125 125),Z7503,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z3974 u78 78)⟩,⟨⟨Z790,(R (R Z5392 u90 90) u109 109),Z790,Z790⟩,⟨Z1818,Z7055,Z1818,Z1818⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7735 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R Z4282 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4362 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5470 u56 56) u91 91) u106 106) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z7077,Z1871,Z1871⟩,⟨(R (R Z3259 u125 125) u128 128),Z7777,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4792 u90 90) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1082,Z1082⟩,⟨(R (R u107 Z2239 107) u108 108),Z7232,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3503⟩,⟨⟨(R u65 Z428 65),(R Z4990 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6768,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2637,Z7404,Z2637,Z2637⟩,Z3780⟩,⟨⟨(R Z651 u109 109),(R Z5221 u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6934,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2868,(R (R Z7574 u44 44) u108 108),Z2868,Z2868⟩,(R (R Z4062 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4504 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5518 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u102 Z1973 102) u118 118),Z7100,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z3341,(R (R Z7838 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4891 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5870 u56 56) u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u107 Z2444 107),Z7282,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3550⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5058 u84 84) u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6810,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2670,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2670,Z2670⟩,Z3841⟩,⟨⟨(R u7 Z720 7),Z5302,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z6976,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2948 57),Z7636,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4684 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,(R (R Z5584 u56 56) u120 120),Z973,Z973⟩,⟨(R u71 Z2021 71),Z7147,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3390⟩,⟨⟨(R u7 Z336 7),(R Z4935 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z6653,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2538 121),Z7307,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3608⟩,⟨⟨Z546,(R (R Z5101 u84 84) u91 91),Z546,Z546⟩,⟨Z1554,(R (R Z6865 u44 44) u108 108),Z1554,Z1554⟩,⟨Z2719,Z7477,Z2719,Z2719⟩,Z3878⟩,⟨⟨Z761,(R Z5346 u90 90),Z761,Z761⟩,⟨Z1766,Z7024,Z1766,Z1766⟩,⟨(R u57 Z3031 57),Z7698,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4746 u78 78),Z164,Z164⟩,⟨Z1047,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1047,Z1047⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7179,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3452⟩,⟨⟨(R u71 Z368 71),(R (R Z4960 u78 78) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,Z6739,Z1210,Z1210⟩,⟨Z2584,(R Z7360 u28 28),Z2584,Z2584⟩,Z3696⟩,⟨⟨Z593,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),Z593,Z593⟩,⟨Z1583,Z6900,Z1583,Z1583⟩,⟨(R u62 Z2781 62),Z7515,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3988 u90 90)⟩,⟨⟨(R (R Z807 u78 78) u112 112),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z807 u78 78) u112 112),(R (R Z807 u78 78) u112 112)⟩,⟨Z1825,Z7059,Z1825,Z1825⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7742 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4411 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,(R (R (R (R Z5491 u56 56) u91 91) u112 112) u120 120),Z866,Z866⟩,⟨(R u102 Z1903 102),Z7083,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z3318,Z7784,Z3318,Z3318⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4803 u91 91) u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1089,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1089,Z1089⟩,⟨Z2313,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2313,Z2313⟩,Z3510⟩,⟨⟨Z440,(R (R (R (R Z5033 u56 56) u78 78) u109 109) u120 120),Z440,Z440⟩,⟨Z1355,Z6787,Z1355,Z1355⟩,⟨Z2642,Z7416,Z2642,Z2642⟩,Z3787⟩,⟨⟨Z663,Z5234,Z663,Z663⟩,⟨Z1649,Z6938,Z1649,Z1649⟩,⟨(R Z2874 u120 120),(R Z7588 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4578 u56 56) u106 106) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R Z5546 u106 106),Z922,Z922⟩,⟨(R u7 Z1986 7),Z7106,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3355,(R (R Z7845 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z6269,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7292,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3568⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5072 u84 84),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1469 u30 30),Z6820,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2680,(R (R Z7457 u44 44) u108 108),Z2680,Z2680⟩,Z3860⟩,⟨⟨(R u71 Z733 71),(R (R Z5313 u90 90) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z6992 u28 28),Z1712,Z1712⟩,⟨(R u121 Z2961 121),(R Z7646 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4712 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R Z5616 u106 106),Z980,Z980⟩,⟨Z2035,(R (R Z7154 u44 44) u108 108),Z2035,Z2035⟩,Z3422⟩,⟨⟨(R u7 Z340 7),(R (R Z4940 u78 78) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z6716,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2547 121),Z7314,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨Z557,(R Z5114 u84 84),Z557,Z557⟩,⟨Z1560,Z6873,Z1560,Z1560⟩,⟨Z2729,(R (R Z7484 u44 44) u108 108),Z2729,Z2729⟩,Z3882⟩,⟨⟨Z772,(R (R Z5355 u90 90) u109 109),Z772,Z772⟩,⟨(R Z1787 u43 43),(R (R Z7033 u44 44) u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7713,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4752 u84 84) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1054,(R (R Z5702 u56 56) u120 120),Z1054,Z1054⟩,⟨(R Z2161 u46 46),Z7195,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3469⟩,⟨⟨Z387,(R Z4966 u78 78),Z387,Z387⟩,⟨(R (R Z1231 u84 84) u120 120),Z6743,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2596,Z7371,Z2596,Z2596⟩,Z3715⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1595,Z6919,Z1595,Z1595⟩,⟨Z2836,Z7532,Z2836,Z2836⟩,(R Z4010 u106 106)⟩,⟨⟨Z811,(R (R (R Z5412 u56 56) u90 90) u120 120),Z811,Z811⟩,⟨Z1847,Z7063,Z1847,Z1847⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7754 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4458 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z879,(R Z5498 u91 91),Z879,Z879⟩,⟨(R u102 Z1954 102),Z7089,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3323,(R (R Z7799 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z294 u78 78),Z4822,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1103,(R (R (R Z5851 u56 56) u112 112) u120 120),Z1103,Z1103⟩,⟨(R Z2320 u46 46),Z7266,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3519⟩,⟨⟨Z452,(R Z5042 u78 78),Z452,Z452⟩,⟨(R Z1364 u28 28),Z6794,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2649,Z7427,Z2649,Z2649⟩,Z3816⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5255 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1657 u128 128),(R (R Z6942 u44 44) u108 108),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2939 57),Z7603,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4636 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R (R (R Z5563 u56 56) u109 109) u120 120),Z940,Z940⟩,⟨(R u7 Z1996 7),Z7122,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R (R Z6433 u44 44) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2507,Z7296,Z2507,Z2507⟩,Z3574⟩,⟨⟨Z499,(R (R (R Z5081 u84 84) u90 90) u112 112),Z499,Z499⟩,⟨Z1485,(R (R Z6835 u44 44) u108 108),Z1485,Z1485⟩,⟨Z2694,(R (R Z7464 u44 44) u108 108),Z2694,Z2694⟩,Z3864⟩,⟨⟨(R u71 Z742 71),(R (R Z5322 u90 90) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1728,(R (R Z7005 u44 44) u108 108),Z1728,Z1728⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7668,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4726 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z5640 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z2069 102),Z7161,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3428⟩,⟨⟨(R u7 Z344 7),(R (R Z4947 u78 78) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,Z6731,Z1184,Z1184⟩,⟨Z2556,Z7332,Z2556,Z2556⟩,Z3618⟩,⟨⟨Z575,(R (R (R Z5135 u56 56) u84 84) u120 120),Z575,Z575⟩,⟨Z1571,Z6887,Z1571,Z1571⟩,⟨Z2761,(R Z7491 u28 28),Z2761,Z2761⟩,Z3886⟩,⟨⟨Z778,(R (R Z5376 u90 90) u106 106),Z778,Z778⟩,⟨(R u107 Z1796 107),Z7047,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z3071,Z7724,Z3071,Z3071⟩,(R (R Z4256 u90 90) u91 91)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4764 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1067,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),Z1067,Z1067⟩,⟨(R u107 Z2230 107),Z7203,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3473⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z6754 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7383,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3756⟩,⟨⟨Z609,(R Z5195 u90 90),Z609,Z609⟩,⟨Z1603,Z6923,Z1603,Z1603⟩,⟨Z2842,Z7547,Z2842,Z2842⟩,Z4026⟩,⟨⟨Z833,(R (R Z5424 u91 91) u112 112),Z833,Z833⟩,⟨Z1854,Z7069,Z1854,Z1854⟩,⟨Z3211,(R Z7758 u28 28),Z3211,Z3211⟩,(R (R Z4332 u91 91) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4356 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1865 u108 108),Z7074,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3255,Z7770,Z3255,Z3255⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4779,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R (R Z5786 u56 56) u106 106) u120 120),Z1077,Z1077⟩,⟨(R (R u107 Z2236 107) u108 108),Z7221,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3498⟩,⟨⟨(R u65 Z422 65),(R Z4985 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z6765,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2632,Z7389,Z2632,Z2632⟩,Z3763⟩,⟨⟨Z637,(R Z5209 u91 91),Z637,Z637⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6928 u44 44) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2864,(R (R Z7563 u44 44) u108 108),Z2864,Z2864⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4501 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R (R (R Z5507 u56 56) u91 91) u120 120),Z897,Z897⟩,⟨(R u102 Z1963 102),Z7096,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3333,(R (R Z7828 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4865 u56 56) u106 106) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),(R (R Z5866 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2415,(R (R Z7279 u44 44) u108 108),Z2415,Z2415⟩,Z3545⟩,⟨⟨Z460,(R Z5052 u78 78),Z460,Z460⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6806,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2664,(R Z7444 u28 28),Z2664,Z2664⟩,Z3833⟩,⟨⟨(R u7 Z714 7),(R Z5292 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z6965,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2945 57),(R (R Z7623 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5578 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),Z7139,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385⟩,⟨⟨(R u71 Z333 71),(R Z4931 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z6555 u28 28) u44 44) u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2522 57),Z7301,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3591⟩,⟨⟨(R u107 Z523 107),(R (R Z5089 u84 84) u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z6852 u44 44) u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7474,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3875⟩,⟨⟨(R u71 Z751 71),(R Z5335 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1757 102),(R (R Z7018 u44 44) u108 108),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z3020 57),(R Z7691 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R Z4736 u78 78) u91 91),Z161,Z161⟩,⟨Z1032,(R (R Z5651 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u57 Z2093 57),(R (R Z7167 u44 44) u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3446⟩,⟨⟨(R u71 Z365 71),(R (R Z4953 u78 78) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u56 56),Z6736,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2579,(R Z7353 u28 28),Z2579,Z2579⟩,Z3651⟩,⟨⟨Z584,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z584,Z584⟩,⟨Z1579,Z6894,Z1579,Z1579⟩,⟨(R (R Z2770 u118 118) u125 125),Z7505,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z3976 u78 78)⟩,⟨⟨Z801,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z801,Z801⟩,⟨Z1819,Z7056,Z1819,Z1819⟩,⟨Z3106,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3106,Z3106⟩,(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4364 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z5472 u91 91) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u38 38),(R (R Z7078 u44 44) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7778 u44 44) u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z247,(R Z4793 u90 90),Z247,Z247⟩,⟨Z1083,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1083,Z1083⟩,⟨(R (R u107 Z2240 107) u108 108),Z7242,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3505⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6773,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2638,Z7405,Z2638,Z2638⟩,Z3783⟩,⟨⟨Z653,Z5222,Z653,Z653⟩,⟨Z1637,Z6935,Z1637,Z1637⟩,⟨Z2869,(R Z7578 u28 28),Z2869,Z2869⟩,(R (R Z4064 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z5529 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z7101,Z1977,Z1977⟩,⟨Z3351,(R (R Z7839 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z320 71),Z4897,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z5872 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u107 Z2446 107),(R (R Z7283 u44 44) u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3563⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5060 u84 84),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1447,Z6812,Z1447,Z1447⟩,⟨Z2674,Z7454,Z2674,Z2674⟩,Z3854⟩,⟨⟨(R u7 Z722 7),(R (R Z5304 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R (R Z6978 u44 44) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),Z7637,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z4698 u56 56) u120 120),Z87,Z87⟩,⟨Z974,(R (R Z5585 u56 56) u120 120),Z974,Z974⟩,⟨(R u71 Z2022 71),(R (R Z7148 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3412⟩,⟨⟨(R u7 Z337 7),(R Z4936 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z6655,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2541 121),Z7308,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩,⟨⟨Z547,(R Z5102 u84 84),Z547,Z547⟩,⟨Z1557,Z6869,Z1557,Z1557⟩,⟨Z2722,Z7478,Z2722,Z2722⟩,Z3879⟩,⟨⟨Z768,(R (R (R Z5349 u56 56) u90 90) u120 120),Z768,Z768⟩,⟨Z1768,Z7025,Z1768,Z1768⟩,⟨(R u57 Z3033 57),Z7699,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4748 u56 56) u78 78) u120 120),Z165,Z165⟩,⟨Z1049,(R (R (R Z5690 u56 56) u112 112) u120 120),Z1049,Z1049⟩,⟨Z2145,Z7182,Z2145,Z2145⟩,Z3454⟩,⟨⟨(R u71 Z369 71),(R (R Z4961 u78 78) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z6740,Z1222,Z1222⟩,⟨Z2586,Z7364,Z2586,Z2586⟩,Z3708⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1588,Z6911,Z1588,Z1588⟩,⟨(R u62 Z2790 62),(R (R Z7518 u44 44) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3990 u91 91)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z5407 u90 90),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1828,Z7060,Z1828,Z1828⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4412 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R (R Z5493 u91 91) u112 112),Z873,Z873⟩,⟨(R Z1923 u109 109),Z7084,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3319,Z7786,Z3319,Z3319⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4805 u91 91) u109 109),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1092,(R (R (R Z5836 u56 56) u109 109) u120 120),Z1092,Z1092⟩,⟨(R Z2316 u46 46),Z7259,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3512⟩,⟨⟨Z441,(R (R Z5037 u78 78) u112 112),Z441,Z441⟩,⟨Z1358,Z6788,Z1358,Z1358⟩,⟨Z2645,Z7417,Z2645,Z2645⟩,Z3789⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5241,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6939,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2875 u120 120),(R Z7591 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R (R Z4082 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4579 u56 56) u106 106) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R (R Z5548 u56 56) u106 106) u120 120),Z926,Z926⟩,⟨(R u7 Z1987 7),Z7107,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3357,Z7847,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4914 u78 78) u84 84) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z6271,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7293,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3569⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1470 u30 30),Z6821,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2681,Z7461,Z2681,Z2681⟩,Z3861⟩,⟨⟨(R u71 Z736 71),(R (R Z5314 u90 90) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1714,(R Z6995 u28 28),Z1714,Z1714⟩,⟨(R u121 Z2962 121),(R Z7650 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4720,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R (R (R Z5629 u56 56) u109 109) u120 120),Z982,Z982⟩,⟨Z2048,Z7158,Z2048,Z2048⟩,Z3424⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4942 u78 78) u90 90) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1177,Z6719,Z1177,Z1177⟩,⟨(R u121 Z2548 121),Z7320,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3614⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5121 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1564,(R (R Z6874 u44 44) u108 108),Z1564,Z1564⟩,⟨Z2735,(R (R Z7485 u44 44) u108 108),Z2735,Z2735⟩,Z3883⟩,⟨⟨Z774,(R (R (R Z5360 u56 56) u90 90) u120 120),Z774,Z774⟩,⟨Z1788,Z7037,Z1788,Z1788⟩,⟨(R u121 Z3055 121),(R (R Z7714 u44 44) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨Z189,(R Z4754 u84 84),Z189,Z189⟩,⟨Z1056,(R (R Z5705 u56 56) u120 120),Z1056,Z1056⟩,⟨(R (R Z2162 u44 44) u46 46),Z7196,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3470⟩,⟨⟨(R u1 Z389 1),(R (R Z4971 u78 78) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z6744 u44 44) u108 108),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2602,Z7377,Z2602,Z2602⟩,Z3733⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1600 u91 91),Z6920,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2837,Z7533,Z2837,Z2837⟩,(R Z4012 u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,(R (R Z7064 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4320 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4460 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z880,(R (R (R Z5500 u56 56) u91 91) u120 120),Z880,Z880⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7090,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z3325,(R (R Z7804 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4823 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,(R (R Z5854 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2321,(R (R Z7268 u44 44) u108 108),Z2321,Z2321⟩,Z3521⟩,⟨⟨Z453,(R (R (R Z5044 u56 56) u78 78) u120 120),Z453,Z453⟩,⟨(R Z1365 u28 28),(R Z6796 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2660,Z7428,Z2660,Z2660⟩,Z3823⟩,⟨⟨Z705,(R Z5273 u106 106),Z705,Z705⟩,⟨Z1659,Z6947,Z1659,Z1659⟩,⟨(R u57 Z2940 57),(R (R Z7608 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4638 u56 56) u109 109) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R (R Z5569 u56 56) u112 112) u120 120),Z943,Z943⟩,⟨(R u7 Z1997 7),(R (R Z7124 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3376⟩,⟨⟨(R u71 Z329 71),(R (R Z4919 u78 78) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R Z6435 u44 44) u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2509 57),(R Z7297 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3575⟩,⟨⟨Z514,(R (R Z5084 u84 84) u90 90),Z514,Z514⟩,⟨Z1487,(R Z6842 u28 28),Z1487,Z1487⟩,⟨Z2695,Z7468,Z2695,Z2695⟩,Z3866⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,Z7010,Z1732,Z1732⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7669 u44 44) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4728 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u28 28),Z5642,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7162,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3433⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1187,Z6732,Z1187,Z1187⟩,⟨Z2560,Z7334,Z2560,Z2560⟩,Z3619⟩,⟨⟨Z577,(R (R Z5151 u84 84) u106 106),Z577,Z577⟩,⟨Z1572,Z6888,Z1572,Z1572⟩,⟨Z2764,Z7495,Z2764,Z2764⟩,Z3895⟩,⟨⟨Z779,(R (R Z5377 u90 90) u106 106),Z779,Z779⟩,⟨(R u107 Z1799 107),Z7048,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7728 u44 44) u108 108),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R Z5774 u106 106),Z1070,Z1070⟩,⟨(R u107 Z2232 107),Z7206,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3477⟩,⟨⟨(R u1 Z405 1),(R Z4977 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),Z6758,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7384 u44 44) u108 108),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3757⟩,⟨⟨Z620,(R (R Z5201 u90 90) u112 112),Z620,Z620⟩,⟨(R Z1604 u91 91),Z6924,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2843,(R (R Z7548 u44 44) u108 108),Z2843,Z2843⟩,Z4030⟩,⟨⟨(R u65 Z840 65),(R Z5425 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1856,Z7070,Z1856,Z1856⟩,⟨Z3231,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3231,Z3231⟩,(R (R Z4340 u91 91) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25215 ok25215)
