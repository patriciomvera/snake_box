import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35807 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457357) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 1130522264061280282) (lf 50032947060803) (lf 50032947060803)) (node (lf 15369789605) (lf 8781623046772594769956) (lf 15369789605) (lf 15369789605))) (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 123157785346106) (lf 3959873587) (lf 3959873587)) (node (lf 16175079569) (lf 1130525565012131902) (lf 16175079569) (lf 16175079569)) (lf 16175177933)) (node (node (lf 10404224882845128286226) (lf 112160655638556) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362575901) (lf 8265123241897275113548) (lf 4362575901) (lf 4362575901)) (node (lf 66526426882133) (lf 7969885227341442498568) (lf 66526426882133) (lf 66526426882133)) (lf 16712130743)) (node (node (lf 87046201075363972919820304) (lf 119860458373196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 1130493675550572552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832853197) (lf 101166210138132) (lf 14832853197) (lf 14832853197)) (lf 3227927))) (node (node (node (lf 1409359877) (lf 3293535) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 1130525562998865952) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911047) (lf 972878685991010346) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187981) (lf 7084324429206577840156) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 8486457142587358347328) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 5682227753418909384712) (lf 14430134467) (lf 14430134467)) (lf 1080995317645164718)) (node (node (lf 981886983818403986) (lf 123155772080156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 864796144299327646) (lf 8265123246295321624660) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8120967257) (lf 972854491231715340) (lf 8120967257) (lf 8120967257)) (lf 2056411)) (node (node (lf 2886000675) (lf 1785946) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 1130491476795719692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025195727) (lf 828750302432985110) (lf 123710025195727) (lf 123710025195727)) (lf 3195173))) (node (node (node (lf 4899020805) (lf 3457383) (lf 4899020805) (lf 4899020805)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 1130512369261789222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16711999689) (lf 999903583229689918) (lf 16711999689) (lf 16711999689))) (node (node (lf 14161240211) (lf 8264961085922410414108) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 131954281152576) (lf 135802102669463) (lf 135802102669463)) (node (lf 120960776315076) (lf 5903633718300100444168) (lf 120960776315076) (lf 120960776315076)) (lf 16175177905)) (node (node (lf 120957017759898) (lf 131952938975276) (lf 120957017759898) (lf 120957017759898)) (node (lf 106115691323553) (lf 123159664394326) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117015867454554312) (lf 7231844329804901122060) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 17248952545)) (node (node (lf 11611185315) (lf 8486340038001930223660) (lf 11611185315) (lf 11611185315)) (node (lf 127007486173379) (lf 138000118136852) (lf 127007486173379) (lf 127007486173379)) (node (lf 12986944728738600517664) (lf 7969849206241004863510) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178801))) (node (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 105565599039546) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 1130511270421233712) (lf 16040714439) (lf 16040714439)) (node (lf 6644391979) (lf 8191327255104513048646) (lf 6644391979) (lf 6644391979))) (node (node (lf 5972877333) (lf 8043645193033766928412) (lf 5972877333) (lf 5972877333)) (node (lf 34638576115739) (lf 9150593976835685220424) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441649815) (lf 7305658325498614562824) (lf 119311441649815) (lf 119311441649815)) (lf 1859795)) (node (node (lf 10805829783) (lf 125356808634426) (lf 10805829783) (lf 10805829783)) (node (lf 6644392003) (lf 136354877866086) (lf 6644392003) (lf 6644392003)) (node (lf 9224371956933029609626) (lf 855766396733407252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178761)) (node (node (lf 126455515504802) (lf 109962706092076) (lf 126455515504802) (lf 126455515504802)) (node (lf 14564270279) (lf 1130511268676403222) (lf 14564270279) (lf 14564270279)) (node (lf 1859683) (lf 7969885237237047148570) (lf 1859683) (lf 1859683)) (lf 3522881)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500821782594) (lf 1130494776672829472) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15369543845) (lf 855785095410728998) (lf 15369543845) (lf 15369543845))) (node (node (lf 1695919) (lf 100066027552796) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 136351925076026) (lf 1466515) (lf 1466515)) (node (lf 1080987069697327248) (lf 1130522266879852612) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 15906480301)) (node (node (lf 87421711769747) (lf 8412670146501176623132) (lf 87421711769747) (lf 87421711769747)) (node (lf 96111964126363120197550110) (lf 119860458373196) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288983) (lf 675616911396077580) (lf 6510288983) (lf 6510288983)) (lf 2039929)) (node (node (lf 106113677893777) (lf 117661971955796) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 138001058430984) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101304989) (lf 104465953177620) (lf 15101304989) (lf 15101304989)) (lf 3162395))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 7822338321638029361206) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13758980293) (lf 1130500274499485732) (lf 13758980293) (lf 13758980293)) (node (lf 15503777959) (lf 7969885246033140170794) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879587985) (lf 7895981168451274506268) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 8265105220901695832128) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 6493884492663606050824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1974385)) (node (node (lf 18143888236557) (lf 136349911810076) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 136903762043093) (lf 6051207673089068548108) (lf 136903762043093) (lf 136903762043093)) (lf 761917)) (node (node (lf 11476967587) (lf 136354743648356) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 1130500272888872972) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 122610245099727) (lf 828753600967917590) (lf 122610245099727) (lf 122610245099727)) (lf 3227943))) (node (node (node (lf 109960827576452) (lf 3457387) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 1130534359494672422) (lf 7449731147) (lf 7449731147)) (node (lf 16712081609) (lf 999910180299456586) (lf 16712081609) (lf 16712081609))) (node (node (lf 5838725143) (lf 7084387479601361141788) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651925158) (lf 9150503904843137646664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 7453160220494521352200) (lf 48934106488855) (lf 48934106488855)) (lf 17248952497)) (node (node (lf 1302559) (lf 109963377180726) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 131955757547606) (lf 141300197695649) (lf 141300197695649)) (node (lf 51133398212635) (lf 828753600296828940) (lf 51133398212635) (lf 51133398212635)) (lf 3187075)) (node (node (lf 15369347237) (lf 7527136367765052981292) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177416278210) (lf 138001997414420) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 123710025212065) (lf 7969903249436533407766) (lf 123710025212065) (lf 123710025212065)) (lf 3309873))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 109963645616186) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174932173) (lf 1130525564072607792) (lf 16174932173) (lf 16174932173)) (lf 1941613)) (node (node (lf 2214764553) (lf 7527172387765978988572) (lf 2214764553) (lf 2214764553)) (node (lf 105015911276715) (lf 131954818023496) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976533143) (lf 7305703361494888349704) (lf 122609976533143) (lf 122609976533143)) (lf 991349)) (node (node (lf 12819095707) (lf 112163071557696) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 137999045009434) (lf 15235326147) (lf 15235326147)) (node (lf 6510321755) (lf 101165404733460) (lf 6510321755) (lf 6510321755)) (lf 3326217)) (node (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1130525562327777302) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504023779) (lf 972878685319921696) (lf 15504023779) (lf 15504023779)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 7084387493895012302902) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 981897982156300482) (lf 138001058627616) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 61029808365607) (lf 972878685722574886) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 2214731789) (lf 116558702215196) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 109964048269376) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1130525565549002822) (lf 5839167571) (lf 5839167571)) (lf 7584211023)) (node (node (lf 120407060603027) (lf 8265105201110486532124) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405495) (lf 125358016593996) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287332425) (lf 747674506507747340) (lf 53332287332425) (lf 53332287332425)) (lf 206716307144792)) (node (node (lf 864779649745649808) (lf 131955623329876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840344261) (lf 1130514566271811592) (lf 125907840344261) (lf 125907840344261)) (node (lf 8265136760400524181660) (lf 1071961172301299732) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3293467))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 8412670160794827784246) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1130514568150859812) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407143297191) (lf 7305793455477668479024) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 8855211860285916020764) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 8265123235300205346880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400518164) (lf 720650709317615624) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 202317723697200)) (node (node (lf 33537051025421) (lf 109962706092076) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806208975238779502624) (lf 131955623329876) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123709622493385) (lf 828747003226963980) (lf 123709622493385) (lf 123709622493385)) (lf 2056413)) (node (node (lf 12013854883) (lf 1966192) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512367419458) (lf 1130514566540247052) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1008928926708973726) (lf 7969759134248457289750) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195179))) (node (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 7527136375461634375738) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 1130511270018580522) (lf 1695947) (lf 1695947)) (node (lf 136355549855944) (lf 7305793463174249873470) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 118209782210711) (lf 8043618171436002656284) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 8265096218100487585864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 828747002958528520) (lf 52232641372183) (lf 52232641372183)) (lf 13651122103079349665842)) (node (node (lf 6375612447) (lf 126456051843126) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231119008) (lf 125358956118106) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 50033349713947) (lf 972878683977744396) (lf 50033349713947) (lf 50033349713947)) (lf 3252619)) (node (node (lf 56628540137507) (lf 8412580083304722071596) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 1130488178931875862) (lf 1646665) (lf 1646665)) (node (lf 15101321377) (lf 7010483408616565243930) (lf 15101321377) (lf 15101321377)) (lf 3391803))) (node (node (node (lf 918828892453732493) (lf 3539321) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030833297) (lf 8265096210403906191418) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174915785) (lf 138002266783818) (lf 16174915785) (lf 16174915785)) (lf 892973)) (node (node (lf 1261056276323024916) (lf 8412616103305648078876) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1126004372998078618) (lf 8412670172889455689804) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8191327264458147414166) (lf 999900281473581064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147495)) (node (node (lf 14966841503) (lf 136352327729216) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 138001460928574) (lf 14161633475) (lf 14161633475)) (node (lf 6510321749) (lf 972862187813158932) (lf 6510321749) (lf 6510321749)) (lf 3293453)) (node (node (lf 102816082665643) (lf 8412670155297269645356) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490495625) (lf 1130494776270176282) (lf 13490495625) (lf 13490495625)) (node (lf 15504007331) (lf 8191210140623480274976) (lf 15504007331) (lf 15504007331)) (lf 3260743)))) (node (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 130304007577771) (lf 102266795671606) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860593516738) (lf 1130512368859136032) (lf 119860593516738) (lf 119860593516738)) (node (lf 16040911075) (lf 7969876236634862157862) (lf 16040911075) (lf 16040911075))) (node (node (lf 3288604689) (lf 131951865233436) (lf 3288604689) (lf 3288604689)) (node (lf 1507506) (lf 8412634137495366893632) (lf 1507506) (lf 1507506)) (node (lf 14698586323) (lf 1130534361910591562) (lf 14698586323) (lf 14698586323)) (lf 132507192058063)) (node (node (lf 120409073868947) (lf 8412697168098940895260) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 8265105231896812109908) (lf 105015911309487) (lf 105015911309487)) (node (lf 5973385289) (lf 855760899175251980) (lf 5973385289) (lf 5973385289)) (lf 17249018073)) (node (node (lf 1008911880453062800) (lf 131955757547606) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377247941) (lf 76973665845260) (lf 125908377247941) (lf 125908377247941)) (node (lf 12913153249393756454942) (lf 999917870841004052) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178785))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 8412679167994082541622) (lf 7449485359) (lf 7449485359)) (node (lf 13758931085) (lf 1130500274633703462) (lf 13758931085) (lf 13758931085)) (node (lf 16711999717) (lf 882809992917844030) (lf 16711999717) (lf 16711999717))) (node (node (lf 10403111059) (lf 7527091322972686172188) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 8412724209487914467392) (lf 105015777091751) (lf 105015777091751)) (node (lf 990910679573217476) (lf 882780298318872584) (lf 990910679573217476) (lf 990910679573217476)) (lf 16175194289)) (node (node (lf 88521223397517) (lf 119858310889516) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187618913386528) (lf 119861129461846) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008925627905638600) (lf 7969687071156861091852) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 140754267504860)) (node (node (lf 8338730055520019054755) (lf 100067101294636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511682) (lf 137999044263956) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1843297) (lf 882806692101259286) (lf 1843297) (lf 1843297)) (lf 3375405))) (node (node (node (lf 9887797112474236461060) (lf 3482023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16040583343) (lf 8265006138411358617658) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 1130525563669954602) (lf 13893198023) (lf 13893198023)) (node (lf 7315480619) (lf 8191327250706466537534) (lf 7315480619) (lf 7315480619))) (node (node (lf 117659959279767) (lf 7379562406379015110684) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711688377) (lf 9150548940839411433544) (lf 16711688377) (lf 16711688377)) (node (lf 119311441748119) (lf 6272631650169745866760) (lf 119311441748119) (lf 119311441748119)) (lf 2023603)) (node (node (lf 4228112407) (lf 112162668904506) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 122610245066907) (lf 720658405899026452) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 10847144912193109418018) (lf 7527172396562072010796) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166948361) (lf 1130496975025029142) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248821465) (lf 828753601236353050) (lf 17248821465) (lf 17248821465)) (lf 3350935))) (node (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 8265105217603160948794) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174915729) (lf 1130511271360757822) (lf 16174915729) (lf 16174915729)) (lf 7315693645)) (node (node (lf 50029725442067) (lf 8043699236229295472668) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362575931) (lf 8265105227498765598796) (lf 4362575931) (lf 4362575931)) (node (lf 9076798001593970114710) (lf 8191210127429340741640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986798647)) (node (node (lf 6509830173) (lf 117661166649416) (lf 6509830173) (lf 6509830173)) (node (lf 46734412161093) (lf 137997836255240) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 882793492458504212) (lf 6241820701) (lf 6241820701)) (lf 3260687)) (node (node (lf 102266259734699) (lf 117659287601196) (lf 102266259734699) (lf 102266259734699)) (node (lf 14564270217) (lf 1130507970409906202) (lf 14564270217) (lf 14564270217)) (node (lf 13134604257418382426148) (lf 828753601907441700) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (node (lf 33538393350187) (lf 8412724198492798189612) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107537483) (lf 1130525562596212762) (lf 6107537483) (lf 6107537483)) (node (lf 125909316706469) (lf 828755801064947750) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695889) (lf 3539325) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 125356808634426) (lf 1499315) (lf 1499315)) (node (lf 1080987069697327304) (lf 1130534361105285182) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 16175177901)) (node (node (lf 10404368998033204142098) (lf 7896161312436369653788) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094009373) (lf 8412697194487219961932) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 7969903241739952013320) (lf 5973401685) (lf 5973401685)) (lf 16577781975)) (node (node (lf 106113677910173) (lf 125358016593996) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 1130494775062216712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853149) (lf 972868784883023892) (lf 14832853149) (lf 14832853149)) (lf 3277079))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 7896107283534492270646) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285601153092) (lf 1130534359092019232) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911015) (lf 1071957877793341482) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805715081) (lf 7379472334386467536924) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680295) (lf 8855392024062220468288) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134419) (lf 5903588682303826657288) (lf 14430134419) (lf 14430134419)) (lf 131957436039342)) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864796144299262110) (lf 9150566961834990714964) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8120901705) (lf 999876089398591500) (lf 8120901705) (lf 8120901705)) (lf 2056379)) (node (node (lf 3422871587) (lf 125359358771296) (lf 3422871587) (lf 3422871587)) (node (lf 7822338331541218279556) (lf 1130493675819008012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025195679) (lf 7969714098252183502870) (lf 123710025195679) (lf 123710025195679)) (lf 3227941))) (node (node (node (lf 4899086345) (lf 3359083) (lf 4899086345) (lf 4899086345)) (node (lf 7449468967) (lf 8412724203990356328502) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 1130514568285077542) (lf 1695823) (lf 1695823)) (node (lf 16712081637) (lf 1071961177267748926) (lf 16712081637) (lf 16712081637))) (node (node (lf 945853788618670227) (lf 8412535038512355262492) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015642841255) (lf 136352327729216) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 6272568599774962565128) (lf 1761367) (lf 1761367)) (lf 2105585)) (node (node (lf 990879889489084556) (lf 136350985551916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197744801) (lf 8855464093750886432854) (lf 141300197744801) (lf 141300197744801)) (node (lf 1794139) (lf 7305631306099873546252) (lf 1794139) (lf 1794139)) (lf 17248952513)) (node (node (lf 125905692565667) (lf 8855274919476792344620) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 138000520839188) (lf 127008023044291) (lf 127008023044291)) (node (lf 1585320401457315872) (lf 8191210135125922136086) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211569))) (node (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 7822320309438543102010) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845519) (lf 1130512369932877872) (lf 16040845519) (lf 16040845519)) (node (lf 1630363545496207434) (lf 8781623065464292442182) (lf 1630363545496207434) (lf 1630363545496207434))) (node (node (lf 2214780937) (lf 8265006121918684200988) (lf 2214780937) (lf 2214780937)) (node (lf 34638576050203) (lf 123158724870216) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631495) (lf 7969741112153366380552) (lf 122609976631495) (lf 122609976631495)) (lf 1859763)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 136355548954736) (lf 13356277955) (lf 13356277955)) (node (lf 9224362949183415074970) (lf 909809593067159572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211529)) (node (node (lf 126456052375714) (lf 7822338316140471222316) (lf 126456052375714) (lf 126456052375714)) (node (lf 1646791) (lf 1130512368188047382) (lf 1646791) (lf 1646791)) (node (lf 6913040483) (lf 828753601639006240) (lf 6913040483) (lf 6913040483)) (lf 3547567)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 33538393350181) (lf 126455380754476) (lf 33538393350181) (lf 33538393350181)) (node (lf 113813212455107) (lf 1130496975696117792) (lf 113813212455107) (lf 113813212455107)) (node (lf 130307497435301) (lf 882806693175001126) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 113261375897744) (lf 102265050841116) (lf 113261375897744) (lf 113261375897744)) (node (lf 12550856883) (lf 7822320312737077985344) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069697294480) (lf 1130525565414785092) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 1080994217999302828)) (node (node (lf 102815008792731) (lf 8486457122796149047324) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 8412724216084984234060) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526426882121) (lf 693631310173995020) (lf 66526426882121) (lf 66526426882121)) (lf 1693419988264583256)) (node (node (lf 123705863938193) (lf 119860995244116) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 1130507969201946632) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832804045) (lf 118759604551700) (lf 14832804045) (lf 14832804045)) (lf 3195163))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 7896125297933001785398) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832738507) (lf 138001058660388) (lf 14832738507) (lf 14832738507)) (node (lf 131407143526599) (lf 855785096081817648) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1319057) (lf 8043555121041219354652) (lf 1319057) (lf 1319057)) (node (lf 65425170161703) (lf 8412679173491640680512) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972254741) (lf 7305541231908302716936) (lf 48933972254741) (lf 48933972254741)) (lf 62129856946225)) (node (node (lf 33537319477275) (lf 100067101294636) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738356260913) (lf 9150611997831264501844) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709622509769) (lf 6272568601973985820684) (lf 123709622509769) (lf 123709622509769)) (lf 1711431637323710524)) (node (node (lf 12013838499) (lf 1867876) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1130507969470382092) (lf 1630279) (lf 1630279)) (node (lf 122610245099679) (lf 7969741119849947774998) (lf 122610245099679) (lf 122610245099679)) (lf 3260711))) (node (node (node (lf 109960827576452) (lf 3285391) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 1130500274902138922) (lf 6375989319) (lf 6375989319)) (node (lf 136355549855972) (lf 999917876880851032) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 5838921751) (lf 7527109337371195686940) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 112163608428616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470535) (lf 7969669054559328321544) (lf 52232641470535) (lf 52232641470535)) (lf 974947)) (node (node (lf 2214846491) (lf 112162400469046) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 136353804124246) (lf 141300197630113) (lf 141300197630113)) (node (lf 52232909905995) (lf 7969759128750899150860) (lf 52232909905995) (lf 52232909905995)) (lf 3195139)) (node (node (lf 125905692565637) (lf 7822284272944942678060) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575462789314) (lf 138002265882644) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101321433) (lf 8191327228716233981974) (lf 15101321433) (lf 15101321433)) (lf 3359031))) (node (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607919) (lf 8412634134196832010298) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101190345) (lf 1130534360165761072) (lf 15101190345) (lf 15101190345)) (lf 925805)) (node (node (lf 5972959253) (lf 7822320292945868685340) (lf 5972959253) (lf 5972959253)) (node (lf 105015911276699) (lf 136352864600136) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653068439) (lf 7969786148149640167432) (lf 135804653068439) (lf 135804653068439)) (lf 958565)) (node (node (lf 14966579355) (lf 119859653066816) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 137999850315814) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 855768595756695572) (lf 6241869909) (lf 6241869909)) (lf 3178765)) (node (node (lf 3959791659) (lf 8412634126500250615852) (lf 3959791659) (lf 3959791659)) (node (lf 13490512009) (lf 1130534358420930582) (lf 13490512009) (lf 13490512009)) (node (lf 15369789635) (lf 999900283084193824) (lf 15369789635) (lf 15369789635)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 8043618185729653817398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113263389532354) (lf 855771897982861344) (lf 113263389532354) (lf 113263389532354)) (node (lf 65428391780391) (lf 999900283486847014) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 3288473613) (lf 117658213859356) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 7822338327135587500096) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1130534361642156102) (lf 6107603027) (lf 6107603027)) (lf 7584210991)) (node (node (lf 120409073885339) (lf 8412679153700431380508) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 126457528238156) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526963769429) (lf 765688905285664780) (lf 66526963769429) (lf 66526963769429)) (lf 141303956299993)) (node (node (lf 1008894837821505680) (lf 136353669906516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377215173) (lf 1130522262853320712) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826911) (lf 972885277557686292) (lf 1826911) (lf 1826911)) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 1130525563267301412) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805189808295) (lf 7969876242132420296752) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 9150359765465805717532) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 8412697187890150195264) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307530437) (lf 765686706262409224) (lf 119311307530437) (lf 119311307530437)) (lf 16175194349)) (node (node (lf 18143888187405) (lf 112161729380396) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047702576) (lf 136353669906516) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904298930389) (lf 7010456379322219577356) (lf 136904298930389) (lf 136904298930389)) (lf 2105581)) (node (node (lf 15235080355) (lf 2031736) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347394) (lf 1130525561656688652) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1008928926708908190) (lf 7453277321781414592534) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244331))) (node (node (node (lf 24740152582149) (lf 3408241) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040452267) (lf 7822284280641524072506) (lf 16040452267) (lf 16040452267)) (node (lf 1695943) (lf 1130512369530224682) (lf 1695943) (lf 1695943)) (node (lf 136355549839560) (lf 7969876249829001691198) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 100066162565266) (lf 8264979100320919928860) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953526455) (lf 9150539933640156676168) (lf 12953526455) (lf 12953526455)) (node (lf 65427317907479) (lf 828750301493461000) (lf 65427317907479) (lf 65427317907479)) (lf 2056439)) (node (node (lf 2080595991) (lf 131953610063926) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231053472) (lf 126458467762266) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12765570287955625001034) (lf 7969849200743446724620) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260675)) (node (node (lf 1324087980348203042) (lf 8486367059599694495788) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 48933166964805) (lf 1130491477466808342) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101305049) (lf 7231844337501482516506) (lf 15101305049) (lf 15101305049)) (lf 3244351))) (node (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132504104607889) (lf 8412670162993851039802) (lf 132504104607889) (lf 132504104607889)) (node (lf 13758963857) (lf 138003206307928) (lf 13758963857) (lf 13758963857)) (lf 7584194661)) (node (node (lf 1269787) (lf 9150485866255372320796) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 8486457149184428113996) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076798002144061571222) (lf 7231979435594699227144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121147479)) (node (node (lf 8191210140627843104918) (lf 1572928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 138002266234954) (lf 15235375299) (lf 15235375299)) (node (lf 6510321741) (lf 765699900402040852) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 102815948431523) (lf 116559775957036) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270277) (lf 1130496975293464602) (lf 14564270277) (lf 14564270277)) (node (lf 1035953273856082082) (lf 7969876233336327274528) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3293511)))) (node (node (node (node (lf 106663500726404) (lf 3490139) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119232770189) (lf 7379562420672666271798) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 909815093511405600) (lf 1679437) (lf 1679437)) (node (lf 15504007367) (lf 7969885243834116915238) (lf 15504007367) (lf 15504007367))) (node (node (lf 9731940489) (lf 1277980) (lf 9731940489) (lf 9731940489)) (node (lf 12349489316) (lf 112163071557696) (lf 12349489316) (lf 12349489316)) (node (lf 14295916739) (lf 1130534362850115672) (lf 14295916739) (lf 14295916739)) (lf 132507192058031)) (node (node (lf 837756402579759250) (lf 8486484144393913319452) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911309471) (lf 8412679184486756958292) (lf 105015911309471) (lf 105015911309471)) (node (lf 8120901717) (lf 882782497342128140) (lf 8120901717) (lf 8120901717)) (lf 17249018041)) (node (node (lf 1335331) (lf 1753174) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 137998104690700) (lf 117111747289221) (lf 117111747289221)) (node (lf 12913153249393488019486) (lf 1071975465952673812) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244321))) (node (node (node (lf 882795696314450053) (lf 3506533) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3154468903) (lf 8486466144289054965814) (lf 3154468903) (lf 3154468903)) (node (lf 14832738445) (lf 138001058676774) (lf 14832738445) (lf 14832738445)) (node (lf 15504023753) (lf 891817192172601406) (lf 15504023753) (lf 15504023753))) (node (node (lf 12013723795) (lf 7822239228152575868956) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 123158187999296) (lf 105015777091735) (lf 105015777091735)) (node (lf 120960776315090) (lf 909801896485748744) (lf 120960776315090) (lf 120960776315090)) (lf 16175194289)) (node (node (lf 121506840682651) (lf 123156845821996) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389105) (lf 8412724221582542372950) (lf 106115691389105) (lf 106115691389105)) (node (lf 1117015867454570708) (lf 6125039685380314759180) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 17249018097)) (node (node (lf 1351717) (lf 7084387488397454164012) (lf 1351717) (lf 1351717)) (node (lf 118210990497987) (lf 137999446966292) (lf 118210990497987) (lf 118210990497987)) (node (lf 53332690051105) (lf 891813891356016662) (lf 53332690051105) (lf 53332690051105)) (lf 3440941))) (node (node (node (lf 9887797121270329483268) (lf 3539313) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715651750) (lf 8412580091001303466042) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 1130534359763107882) (lf 14966972619) (lf 14966972619)) (node (lf 7449894987) (lf 8781623061066245931070) (lf 7449894987) (lf 7449894987))) (node (node (lf 963870386419851410) (lf 7527136358968959959068) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 136352328261814) (lf 117661166649416) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610110881991) (lf 6493992579054663139336) (lf 122610110881991) (lf 122610110881991)) (lf 2056419)) (node (node (lf 6375596055) (lf 116560715481146) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 122610245001371) (lf 765694402843820052) (lf 122610245001371) (lf 122610245001371)) (lf 3482023)) (node (node (lf 127005875298467) (lf 7822320301741961707564) (lf 127005875298467) (lf 127005875298467)) (node (lf 1477229061188665412) (lf 1130500273559961622) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15101272225) (lf 855785094605422618) (lf 15101272225) (lf 15101272225)) (lf 3408193))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 1080969475564880016) (lf 8412679170193105797178) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16175079625) (lf 1130512370872401982) (lf 16175079625) (lf 16175079625)) (lf 7315693613)) (node (node (lf 50031738724379) (lf 8265060165114212745244) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 8412679180088710447180) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 7305793433487435923464) (lf 1777753) (lf 1777753)) (lf 7986667575)) (node (node (lf 53330676293661) (lf 125357748158536) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 1130485978969063432) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241755165) (lf 891800691847462932) (lf 6241755165) (lf 6241755165)) (lf 3293455)) (node (node (lf 102266125508770) (lf 8265123224305089069100) (lf 102266125508770) (lf 102266125508770)) (node (lf 1646729) (lf 1130511268944838682) (lf 1646729) (lf 1646729)) (node (lf 13134604253569890156580) (lf 7969759141945038684196) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107553867) (lf 1130534358689366042) (lf 6107553867) (lf 6107553867)) (node (lf 15906676933) (lf 7453250308979743342630) (lf 15906676933) (lf 15906676933))) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 1532083) (lf 126456320278586) (lf 1532083) (lf 1532083)) (node (lf 1008919579920498832) (lf 1130512371275055172) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 15906676941)) (node (node (lf 10404369013426501156891) (lf 8043735265026314502172) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564735) (lf 8855419052257054507084) (lf 1564735) (lf 1564735)) (node (lf 53332287348809) (lf 8191327221019652587528) (lf 53332287348809) (lf 53332287348809)) (lf 16577781943)) (node (node (lf 123705863954589) (lf 136353133035596) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853827) (lf 1130496974085505032) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101305045) (lf 972870983906312212) (lf 15101305045) (lf 15101305045)) (lf 3293463))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 8265042165009354391606) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153036) (lf 1130494776941264932) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781959) (lf 7453340383171314171946) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879456905) (lf 7527046286976412385308) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680279) (lf 116561118134336) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698569923) (lf 6051162634893771505672) (lf 14698569923) (lf 14698569923)) (lf 1080995317645164718)) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 119860995244116) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709622509781) (lf 1071933684510261260) (lf 123709622509781) (lf 123709622509781)) (lf 893021)) (node (node (lf 6644097059) (lf 1835104) (lf 6644097059) (lf 6644097059)) (node (lf 8412634141899923931268) (lf 1130494775330652172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025162959) (lf 6272631657866327261206) (lf 123710025162959) (lf 123710025162959)) (lf 3162407))) (node (node (node (lf 1188989885118226436) (lf 3391851) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7449600047) (lf 123157516910646) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 1130522264866586662) (lf 5302214727) (lf 5302214727)) (node (lf 16175112393) (lf 972886383511928902) (lf 16175112393) (lf 16175112393))) (node (node (lf 5704491029) (lf 8486322014807327686684) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 7822338331533634011208) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 828744803935240200) (lf 52232775721031) (lf 52232775721031)) (lf 17248952497)) (node (node (lf 120956816408716) (lf 1409068) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115288670369) (lf 125358687682646) (lf 106115288670369) (lf 106115288670369)) (node (lf 52233044189259) (lf 7969714092754625363980) (lf 52233044189259) (lf 52233044189259)) (lf 17248821441)) (node (node (lf 15369281699) (lf 102266124582956) (lf 15369281699) (lf 15369281699)) (node (lf 127008023109831) (lf 16845832212) (lf 127008023109831) (lf 127008023109831)) (node (lf 1585320401323098144) (lf 7969876227838769135638) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3244337))) (node (node (node (lf 112710479093893) (lf 3375481) (lf 112710479093893) (lf 112710479093893)) (node (lf 91882494649641645491191824) (lf 8265042167208377647162) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 13893214409) (lf 1130514568956166192) (lf 13893214409) (lf 13893214409)) (node (lf 1630363545496207402) (lf 8191327257303536304202) (lf 1630363545496207402) (lf 1630363545496207402))) (node (node (lf 5972959255) (lf 8412580074508629049372) (lf 5972959255) (lf 5972959255)) (node (lf 11584834534455804051498) (lf 125357748158536) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122609976631447) (lf 6494019600652427411464) (lf 122609976631447) (lf 122609976631447)) (lf 1728691)) (node (node (lf 14966595743) (lf 131953878499386) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 137998105485324) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956382669815962) (lf 972859988789870612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227913)) (node (node (lf 126456052433063) (lf 7896125292435443646508) (lf 126456052433063) (lf 126456052433063)) (node (lf 13490512009) (lf 1130514567211335702) (lf 13490512009) (lf 13490512009)) (node (lf 827491) (lf 855785095008075808) (lf 827491) (lf 827491)) (lf 3178821)))) (node (node (node (node (lf 1161964990027153412) (lf 3490133) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 26941055082509) (lf 131952938975276) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 792721503199559712) (lf 120410416455883) (lf 120410416455883)) (node (lf 1062975421309026468) (lf 891813892429758502) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 7896107289032050409536) (lf 12282388643) (lf 12282388643)) (node (lf 1080987069563076752) (lf 1130534361507938372) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 1957999)) (node (node (lf 120407194837147) (lf 9150539909450900865052) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 123158993305676) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 5973401673) (lf 720652908340871180) (lf 5973401673) (lf 5973401673)) (lf 206716307161204)) (node (node (lf 123708011454621) (lf 125358553464916) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 1130511267736879112) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832803997) (lf 972881979022753812) (lf 14832803997) (lf 14832803997)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 8265060179407863906358) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480331) (lf 1130507971080994852) (lf 15906480331) (lf 15906480331)) (node (lf 127008828350631) (lf 972878686393663536) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1450129) (lf 8264916049926136627228) (lf 1450129) (lf 1450129)) (node (lf 65425170161687) (lf 8855401031261475225664) (lf 65425170161687) (lf 65425170161687)) (node (lf 102762974726248130400632900) (lf 675614712372822024) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 202317723713644)) (node (node (lf 51129505521691) (lf 102266124582956) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356260897) (lf 125358553464916) (lf 35738356260897) (lf 35738356260897)) (node (lf 136904298930391) (lf 6493929530858903093260) (lf 136904298930391) (lf 136904298930391)) (lf 2105595)) (node (node (lf 15235063971) (lf 1884262) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 1130511268005314572) (lf 56630151028807) (lf 56630151028807)) (node (lf 1008928926708973774) (lf 6494019608349008805910) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309863))) (node (node (node (lf 13422895236) (lf 3309935) (lf 13422895236) (lf 13422895236)) (node (lf 16040468655) (lf 136351656640566) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 138001058709546) (lf 7449731143) (lf 7449731143)) (node (lf 131956832239816) (lf 1071975470918910040) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 10256777044239291965458) (lf 7822257242551085383708) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9076626847213796245654) (lf 7896161336625625464904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470487) (lf 8781325793804024987656) (lf 52232641470487) (lf 52232641470487)) (lf 974931)) (node (node (lf 2214846487) (lf 116560447045686) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 8855446081551400173658) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 52232909905947) (lf 7969786150348663422988) (lf 52232909905947) (lf 52232909905947)) (lf 3219847)) (node (node (lf 15369281669) (lf 7896071249239915102252) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575865450695) (lf 138003608223764) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 123710025179297) (lf 8781623039076013375510) (lf 123710025179297) (lf 123710025179297)) (lf 3522871))) (node (node (node (lf 918820095555379332) (lf 3473785) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751766673) (lf 112162668904506) (lf 106114751766673) (lf 106114751766673)) (node (lf 16175079631) (lf 138001461477438) (lf 16175079631) (lf 16175079631)) (lf 893029)) (node (node (lf 5972860937) (lf 7896107269240841109532) (lf 5972860937) (lf 5972860937)) (node (lf 105015911211163) (lf 8043735291414593568844) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804116066455) (lf 855785093397463048) (lf 135804116066455) (lf 135804116066455)) (lf 958549)) (node (node (lf 12819095703) (lf 123158187999296) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 138000118751274) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 882790193923571732) (lf 6241869901) (lf 6241869901)) (lf 3195149)) (node (node (lf 32438747488291) (lf 8855355984270085161004) (lf 32438747488291) (lf 32438747488291)) (node (lf 14564270277) (lf 1130491477735243802) (lf 14564270277) (lf 14564270277)) (node (lf 15369789603) (lf 1071957877122252832) (lf 15369789603) (lf 15369789603)) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 8412553067204515938358) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860593524939) (lf 1130507970812559392) (lf 119860593524939) (lf 119860593524939)) (node (lf 61029808136231) (lf 1071957877524906022) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731785) (lf 119857237147676) (lf 2214731785) (lf 2214731785)) (node (lf 12416606373) (lf 7896125303430559924288) (lf 12416606373) (lf 12416606373)) (node (lf 6107619411) (lf 1130522267282505802) (lf 6107619411) (lf 6107619411)) (lf 7449927759)) (node (node (lf 102815008776339) (lf 117658213859356) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405471) (lf 131955086458956) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510288981) (lf 792710503452540940) (lf 6510288981) (lf 6510288981)) (lf 141303956299961)) (node (node (lf 1008911880453079196) (lf 1736788) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111478853765) (lf 1130525561388253192) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690034775) (lf 972886377069330452) (lf 53332690034775) (lf 53332690034775)) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 8043744286519220420662) (lf 3288719399) (lf 3288719399)) (node (lf 14832738501) (lf 1130534359360454692) (lf 14832738501) (lf 14832738501)) (node (lf 9076870067985174806694) (lf 7969885249331675054128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 9150566950839874437184) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785989) (lf 101164196724744) (lf 121510330785989) (lf 121510330785989)) (lf 17248952559)) (node (node (lf 33537319477261) (lf 116559775957036) (lf 33537319477261) (lf 33537319477261)) (node (lf 1441187619047702560) (lf 8265123247394833252438) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136903762026697) (lf 7231817308207136849932) (lf 136903762026697) (lf 136903762026697)) (lf 2105565)) (node (node (lf 12013887651) (lf 6863008545114027376684) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504451858498) (lf 1130534357749841932) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1008928926440472734) (lf 8781442895090918227990) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260715))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 7896071256936496496698) (lf 12819226791) (lf 12819226791)) (node (lf 1827023) (lf 1130514568553513002) (lf 1827023) (lf 1827023)) (node (lf 7449976907) (lf 8781532989073698357310) (lf 7449976907) (lf 7449976907))) (node (node (lf 117658348609682) (lf 8412553052910864777244) (lf 117658348609682) (lf 117658348609682)) (node (lf 16711622839) (lf 116561655005256) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151126) (lf 7231844327605877866504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023651)) (node (node (lf 4228112411) (lf 136351656640566) (lf 4228112411) (lf 4228112411)) (node (lf 1153027619828400288) (lf 131956025983066) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12765570287955625000986) (lf 7969885229540465754124) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293443)) (node (node (lf 1324114368627269666) (lf 8855301941074556616748) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 40136939708425) (lf 1130493676490096662) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709890961569) (lf 7305631313796454940698) (lf 123709890961569) (lf 123709890961569)) (lf 3277119))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 116560715481146) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16175079629) (lf 138003608961118) (lf 16175079629) (lf 16175079629)) (lf 7584194637)) (node (node (lf 50029859676187) (lf 109961632350236) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126002723126591642) (lf 9150539935839179931724) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076770979996205891734) (lf 7305766411889671651336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121147447)) (node (node (lf 1318945) (lf 112163608428616) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 138003608412254) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321693) (lf 101165807435796) (lf 6510321693) (lf 6510321693)) (lf 3211535)) (node (node (lf 837765199746654370) (lf 8265105209906579554348) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119310502109321) (lf 1130500273828397082) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 7453376406470775062560) (lf 1876069) (lf 1876069)) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 7896071254737473241142) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 1130514567882424352) (lf 42336231399437) (lf 42336231399437)) (node (lf 15504007335) (lf 8781623047872106397734) (lf 15504007335) (lf 15504007335))) (node (node (lf 10805715085) (lf 6715389547731715719196) (lf 10805715085) (lf 10805715085)) (node (lf 1458340) (lf 7896161332227578953792) (lf 1458340) (lf 1458340)) (node (lf 14295916691) (lf 1130534363252768862) (lf 14295916691) (lf 14295916691)) (lf 131957436235982)) (node (node (lf 981871590655615122) (lf 119857237147676) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7084410014100092207262) (lf 9150548947436481200212) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 66526963769417) (lf 891789696731086860) (lf 66526963769417) (lf 66526963769417)) (lf 16711884985)) (node (node (lf 2617548835) (lf 131956025983066) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1130485979237498892) (lf 125907840311429) (lf 125907840311429)) (node (lf 12913148743045081579550) (lf 7010456384819777716246) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 8855401025763917086774) (lf 4228243499) (lf 4228243499)) (node (lf 15906480269) (lf 1130507971215212582) (lf 15906480269) (lf 15906480269)) (node (lf 16712081639) (lf 909831590682116158) (lf 16712081639) (lf 16712081639))) (node (node (lf 14161207443) (lf 7896026204447548293148) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 125357211287616) (lf 135802505339063) (lf 135802505339063)) (node (lf 118761551708356) (lf 972852292208459784) (lf 118761551708356) (lf 118761551708356)) (lf 1974509)) (node (node (lf 121506840682637) (lf 125355869110316) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 8855446079352376918102) (lf 106115691389089) (lf 106115691389089)) (node (lf 1117012018962530504) (lf 828750301761896460) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 17249018081)) (node (node (lf 1315075282931302404) (lf 8043618180232095678508) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 127007083520195) (lf 137999715434516) (lf 127007083520195) (lf 127007083520195)) (node (lf 53332690018337) (lf 972878684648833046) (lf 53332690018337) (lf 53332690018337)) (lf 3457325))) (node (node (node (lf 9887797121271134814221) (lf 3359091) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1450033) (lf 8486367067296275890234) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 138001058758704) (lf 16040714443) (lf 16040714443)) (node (lf 7449894955) (lf 7969885260326791331908) (lf 7449894955) (lf 7449894955))) (node (node (lf 2214780949) (lf 7822284264148849655836) (lf 2214780949) (lf 2214780949)) (node (lf 1531963) (lf 9150566955237920948296) (lf 1531963) (lf 1531963)) (node (lf 122610110881943) (lf 828753600028393480) (lf 122610110881943) (lf 122610110881943)) (lf 2056403)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 9224371956933029675210) (lf 792716001010696212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 127005875364007) (lf 8265042159511796252716) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 138001058545686) (lf 13490512069) (lf 13490512069)) (node (lf 17248821409) (lf 7969849208440028119066) (lf 17248821409) (lf 17248821409)) (lf 3440961))) (node (node (node (lf 1216014783430770704) (lf 3441021) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1080969475564863632) (lf 117660227125306) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101141137) (lf 1130514569895690302) (lf 15101141137) (lf 15101141137)) (lf 7315497005)) (node (node (lf 50031738740763) (lf 8412634117704157593628) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 9150548943038434689100) (lf 4094124061) (lf 4094124061)) (node (lf 53332287348821) (lf 7969876220142187741192) (lf 53332287348821) (lf 53332287348821)) (lf 16712130791)) (node (node (lf 4362346513) (lf 1638472) (lf 4362346513) (lf 4362346513)) (node (lf 55531042054213) (lf 1130488177992351752) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305051) (lf 972865486348091412) (lf 15101305051) (lf 15101305051)) (lf 3326223)) (node (node (lf 102266259726498) (lf 8855419034664868462636) (lf 102266259726498) (lf 102266259726498)) (node (lf 14564270217) (lf 1130512368456482842) (lf 14564270217) (lf 14564270217)) (node (lf 13134604257418382180388) (lf 7969786163542802956324) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375437))))) (node (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 33538124898341) (lf 8855464070661142249516) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107521091) (lf 1130493677161185312) (lf 6107521091) (lf 6107521091)) (node (lf 15906676901) (lf 828759099599880230) (lf 15906676901) (lf 15906676901))) (node (node (lf 1695903) (lf 94568469331996) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 131953878499386) (lf 1466531) (lf 1466531)) (node (lf 1080977173958426768) (lf 1130514570298343492) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 15906676909)) (node (node (lf 10404369013426501148690) (lf 8265096193911231774748) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738356244535) (lf 9150566957436944203852) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769431) (lf 8781623031379431981064) (lf 66526963769431) (lf 66526963769431)) (lf 16577650871)) (node (node (lf 123708011454623) (lf 1671244) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 1130500272620437512) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101305037) (lf 972874282441244692) (lf 15101305037) (lf 15101305037)) (lf 3522841))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 109963377180726) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939107644646129676) (lf 1130496975964553252) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781927) (lf 7969876238833885413418) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187977) (lf 7822194192156302082076) (lf 1187977) (lf 1187977)) (node (lf 30239992635415) (lf 8043744292016778559552) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 6272523563778688778248) (lf 14698569875) (lf 14698569875)) (lf 131407076245678)) (node (node (lf 18143888236565) (lf 131951865233436) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 9150593983432754987092) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 119311441764553) (lf 5903633720499123699724) (lf 119311441764553) (lf 119311441764553)) (lf 892989)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 1130496974353940492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025162911) (lf 6493992586751244533782) (lf 123710025162911) (lf 123710025162911)) (lf 3211559))) (node (node (node (lf 9664798852) (lf 3441003) (lf 9664798852) (lf 9664798852)) (node (lf 11879702699) (lf 125356540198966) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 1130525563401519142) (lf 6375989323) (lf 6375989323)) (node (lf 16711983305) (lf 999907981276201030) (lf 16711983305) (lf 16711983305))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8265060189303468556360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 7010438362724686807048) (lf 52232775720983) (lf 52232775720983)) (lf 1974449)) (node (node (lf 120957017759884) (lf 102266795671606) (lf 120957017759884) (lf 120957017759884)) (node (lf 141300197695665) (lf 126458199326806) (lf 141300197695665) (lf 141300197695665)) (node (lf 52233044189211) (lf 7969732107153134878732) (lf 52233044189211) (lf 52233044189211)) (lf 1157561459784024256)) (node (node (lf 11611185285) (lf 7379562415175108132908) (lf 11611185285) (lf 11611185285)) (node (lf 963883583378350274) (lf 138001460477972) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15101321437) (lf 7969885235038023893014) (lf 15101321437) (lf 15101321437)) (lf 3260721))) (node (node (node (lf 112711552835717) (lf 3408249) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678096) (lf 9150485882748046737466) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101190349) (lf 1130522265537675312) (lf 15101190349) (lf 15101190349)) (node (lf 1630362445313294378) (lf 8781623067663315697738) (lf 1630362445313294378) (lf 1630362445313294378))) (node (node (lf 5972877321) (lf 105563585773596) (lf 5972877321) (lf 5972877321)) (node (lf 11584825526706189451290) (lf 126457259802696) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 118211661586583) (lf 7969759126551875895304) (lf 118211661586583) (lf 118211661586583)) (lf 1126035161941164210)) (node (node (lf 10671579287) (lf 1523770) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 137998776573974) (lf 14161584323) (lf 14161584323)) (node (lf 1810525) (lf 1071939182068416532) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 1035927981531652258) (lf 8043699245025388494892) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564270279) (lf 1130522263792844822) (lf 14564270279) (lf 14564270279)) (node (lf 843875) (lf 891813892027105312) (lf 843875) (lf 843875)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 136350985551916) (lf 59926672416805) (lf 59926672416805)) (node (lf 120410282221763) (lf 1130500274231050272) (lf 120410282221763) (lf 120410282221763)) (node (lf 1892455) (lf 909828290939273254) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 112160655638556) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8265042170506912530496) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1130514570432561222) (lf 1728595) (lf 1728595)) (lf 7584211047)) (node (node (lf 102814874558611) (lf 116558702215196) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 8855464088253328293964) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120901719) (lf 738667307118788620) (lf 8120901719) (lf 8120901719)) (lf 1693419988264583256)) (node (node (lf 123708011454609) (lf 126458065109076) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747322053) (lf 1130512367248523272) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 999903577189629972) (lf 14832738461) (lf 14832738461)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 112162400469046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758980237) (lf 1130512369127571492) (lf 13758980237) (lf 13758980237)) (node (lf 135805726941383) (lf 7969849220534656024624) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 8412490002516081475612) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 693629111150739464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1657386792662171696)) (node (node (lf 15944730714125) (lf 105564659515436) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 126458065109076) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762043081) (lf 7969669056758351577100) (lf 136903762043081) (lf 136903762043081)) (lf 2056429)) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 1130512367516958732) (lf 56630687899719) (lf 56630687899719)) (node (lf 8265145767599913156766) (lf 7453250300183650320406) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326247))) (node (node (node (lf 13422952585) (lf 3342703) (lf 13422952585) (lf 13422952585)) (node (lf 11745452199) (lf 7379562422871689527354) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 1130507971483648042) (lf 7449862223) (lf 7449862223)) (node (lf 136354878750920) (lf 1071978769453793374) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 118209782145171) (lf 7896044218846057807900) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 8043735289215570313288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907527) (lf 5903651732698609958920) (lf 65427317907527) (lf 65427317907527)) (lf 811091)) (node (node (lf 4228128799) (lf 117659958689846) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231119024) (lf 123159932829786) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 52232909840411) (lf 855785093665898508) (lf 52232909840411) (lf 52232909840411)) (lf 3227907)) (node (node (lf 1026915284114751620) (lf 8265006130714777223212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575865442498) (lf 138004682096660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 17248821471) (lf 828750302701420570) (lf 17248821471) (lf 17248821471)) (lf 3359035))) (node (node (node (lf 918828891648401540) (lf 3506553) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607917) (lf 8043735281518988918842) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101173961) (lf 138001998348358) (lf 15101173961) (lf 15101173961)) (lf 893005)) (node (node (lf 5972959241) (lf 8265042150715703230492) (lf 5972959241) (lf 5972959241)) (node (lf 1126004372998078634) (lf 8265096220299510841420) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076798002144061571270) (lf 972878683709308936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023543)) (node (node (lf 14966579351) (lf 131954281152576) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 138000521404464) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 891797393312530452) (lf 6241869853) (lf 6241869853)) (lf 3244301)) (node (node (lf 10994520702001000833058) (lf 112161729380396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1646789) (lf 1130493676758532122) (lf 1646789) (lf 1646789)) (node (lf 15504007363) (lf 7969849211738563002400) (lf 15504007363) (lf 15504007363)) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 8486340043499488362550) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860459299010) (lf 1130511269347491872) (lf 119860459299010) (lf 119860459299010)) (node (lf 13208400242012121219142) (lf 7305793449980110340134) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 3288473609) (lf 125354795368476) (lf 3288473609) (lf 3288473609)) (node (lf 12349489316) (lf 8265060184905422045248) (lf 12349489316) (lf 12349489316)) (node (lf 14430150867) (lf 1130525565817438282) (lf 14430150867) (lf 14430150867)) (lf 13503521126143398363182)) (node (node (lf 120409073901723) (lf 8265123215508996046876) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691372719) (lf 136353133035596) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526426865737) (lf 101164465160204) (lf 66526426865737) (lf 66526426865737)) (lf 16712130745)) (node (node (lf 1008911880453079184) (lf 126458199326806) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907571875973) (lf 1130534357481406472) (lf 125907571875973) (lf 125907571875973)) (node (lf 105784551419033653416149022) (lf 972888576092618772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 8265105215404137693238) (lf 4228259887) (lf 4228259887)) (node (lf 15906480325) (lf 1130496976098770982) (lf 15906480325) (lf 15906480325)) (node (lf 16175128805) (lf 8781623053369664536624) (lf 16175128805) (lf 16175128805))) (node (node (lf 5570256915) (lf 6863008536317934354460) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 119859653066816) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237829) (lf 855758700151996424) (lf 121510599237829) (lf 121510599237829)) (lf 1974511)) (node (node (lf 85837127663781805736280084) (lf 117659287601196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779502624) (lf 9150566962934502342742) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 136904298930377) (lf 7305604284502109274124) (lf 136904298930377) (lf 136904298930377)) (lf 1941725)) (node (node (lf 15235113123) (lf 8043600165833586163756) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854519879) (lf 137998775795732) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1004422578034032798) (lf 855785094336987158) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309867))) (node (node (node (lf 9887652997286160605188) (lf 3457393) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040452263) (lf 8043645209526441345082) (lf 16040452263) (lf 16040452263)) (node (lf 1958095) (lf 1130522265135022122) (lf 1958095) (lf 1958095)) (node (lf 7449976875) (lf 7969885257028256448574) (lf 7449976875) (lf 7449976875))) (node (node (lf 117659959222418) (lf 102265050841116) (lf 117659959222418) (lf 117659959222418)) (node (lf 136902151184567) (lf 8265105225299742343240) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311441748167) (lf 7969714090555602108424) (lf 119311441748167) (lf 119311441748167)) (lf 2023635)) (node (node (lf 6375596059) (lf 1490998) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 136354072559706) (lf 1597507) (lf 1597507)) (node (lf 12765561280206010400794) (lf 8781623033578455236620) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3318163)) (node (node (lf 1324114369164197927) (lf 105564659515436) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 48933166964745) (lf 1130494776001740822) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101304993) (lf 7969714100451206758426) (lf 15101304993) (lf 15101304993)) (lf 3309887))) (node (node (node (lf 647185) (lf 3375485) (lf 647185) (lf 647185)) (node (lf 1080969475564880044) (lf 8043744288718243676218) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101173905) (lf 138004682702958) (lf 15101173905) (lf 15101173905)) (lf 7584194605)) (node (node (lf 32437539397651) (lf 7822338307344378200092) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227823600260169882) (lf 116561923440716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002144061472918) (lf 7969849198544423469064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798679)) (node (node (lf 4362346525) (lf 116561655005256) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 1130480481410842632) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 855771894291628052) (lf 6241820749) (lf 6241820749)) (lf 3244303)) (node (node (lf 95669055742114) (lf 8412679162496524402732) (lf 95669055742114) (lf 95669055742114)) (node (lf 1777865) (lf 138001058578458) (lf 1777865) (lf 1777865)) (node (lf 13134604257418382426180) (lf 7969885240535582031904) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490121)))) (node (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 8265006136212335362102) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688525) (lf 1130522264463933472) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577847527) (lf 7969786166841337839658) (lf 16577847527) (lf 16577847527))) (node (node (lf 11879456909) (lf 6862963500321660567580) (lf 11879456909) (lf 11879456909)) (node (lf 1507492) (lf 8412670166292385923136) (lf 1507492) (lf 1507492)) (node (lf 14698602707) (lf 630578715964833800) (lf 14698602707) (lf 14698602707)) (lf 131957436235950)) (node (node (lf 981886983952629915) (lf 8412724189696705167388) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864796144299327662) (lf 117661971955796) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510288969) (lf 909804095509004300) (lf 6510288969) (lf 6510288969)) (lf 1153058410315055288)) (node (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1130488178260787212) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025195735) (lf 8191048005539336503318) (lf 123710025195735) (lf 123710025195735)) (lf 3178789))) (node (node (node (lf 1140924421) (lf 3359079) (lf 1140924421) (lf 1140924421)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 1130511269750145062) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175128777) (lf 972881985465417790) (lf 16175128777) (lf 16175128777))) (node (node (lf 12013756563) (lf 8043600157037493141532) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 126456722931776) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960574963908) (lf 1071931485487005704) (lf 120960574963908) (lf 120960574963908)) (lf 16175177905)) (node (node (lf 87971467575436) (lf 126455380754476) (lf 87971467575436) (lf 87971467575436)) (node (lf 141300197744825) (lf 9150593984532266614870) (lf 141300197744825) (lf 141300197744825)) (node (lf 1117015867454570696) (lf 7010483400919983849484) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 17249018049)) (node (node (lf 10773348923200854310916) (lf 8412553061706957799468) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023060679) (lf 137999849668628) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401457348696) (lf 1071957876451164182) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522861))) (node (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 8855301948771138011194) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 1130507971886301232) (lf 14966972615) (lf 14966972615)) (node (lf 7449698347) (lf 7969903275824812474438) (lf 7449698347) (lf 7449698347))) (node (node (lf 1543675913) (lf 7896071240443822080028) (lf 1543675913) (lf 1543675913)) (node (lf 34638710399003) (lf 119860189937736) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804250415303) (lf 7231871349203642138632) (lf 135804250415303) (lf 135804250415303)) (lf 2056371)) (node (node (lf 10805829787) (lf 119859250413626) (lf 10805829787) (lf 10805829787)) (node (lf 5570650179) (lf 131956697071716) (lf 5570650179) (lf 5570650179)) (node (lf 9224371956933029675162) (lf 101165136265236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 100067236438178) (lf 8412616112101741101100) (lf 100067236438178) (lf 100067236438178)) (node (lf 119310502125765) (lf 1130507970141470742) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445746397716005191840) (lf 8191210137324945391642) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3506497))) (node (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 16174882961) (lf 1130522266477199422) (lf 16174882961) (lf 16174882961)) (lf 16175177957)) (node (node (lf 50031738707987) (lf 8486421093999130017820) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362575917) (lf 117661435084876) (lf 4362575917) (lf 4362575917)) (node (lf 48934106603593) (lf 7453376393276635529224) (lf 48934106603593) (lf 48934106603593)) (lf 16712130775)) (node (node (lf 6510092321) (lf 116561923440716) (lf 6510092321) (lf 6510092321)) (node (lf 55531042086981) (lf 1130491476527284232) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853205) (lf 792723697592205332) (lf 14832853205) (lf 14832853205)) (lf 3211543)) (node (node (lf 1417261) (lf 9150566939844758159404) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1130514567479771162) (lf 1663051) (lf 1663051)) (node (lf 15369789637) (lf 855785095276511268) (lf 15369789637) (lf 15369789637)) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p35807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f427ccc15302ae2fa27cbc00507653e5611c8f329f27197c5f24f8b97e6054c5ec4f539ea6095436f8f8b03bd3e4626880cc9f1f09547c6c2b903bd1e3e425878e9ea73ce436f8f531f170ae414b4f158e5a1c8c03f809d1e293df639181eb12cd3d4e00a8f5d0032004439782551ea208a43918721063e3c94193832900d6021c0a4817102da058c09284191ea62f6c5ec8bd317d22f5411c8f7c9ea73d4c7c4c65f047e31946188c1d192e3df61008099089e3cca7a9cc0b18962fcc62c8c55013208e405a844f1ef93d463918f8a9e731cbc3918f531ea23ce412a8f8904523e2e0d781fc9f133ce47bf8c769f0f183c1dc4f7f8e460cec7a7c2b9063d3ce67a88c35189206747a981ff0e5e1c8c7a7807500f2052479c8c231ece31ac1148251064e0c8c7bbc2a106523e0a7a7cf51186a31240ce8f7f1eee3d4c3918f8718d6092c10b8c5b04763e247a783270542074c3d488630eee022c221807c9e9f3d4c7bf821718b608ec3918171193a3cac03e87770ea21ea479b82a11e9d3e267bf8f8718d63d9c6118f77012a3d1c5cb4f4f9e9e0c7a7c3cf51186a31240ce8f5303fe1cbc12e822904a23e1c7c2809918463d8463b4f8784a23ddc2218f2b011605c464e4f85846a1c8c03e8f330eee0ca43a8831f0f520a840e94f3d8e423ccc7958f3c9ea33d447c28b97179e31dc06f82bb17d53d6e09c8f649ea33d6c61187231ea20c7a7adcf5b172e3e167bf80351eee011a7c1c2611da6074a7c0c8730f493dfe7a98f791ece308c7bf816d17d603745e74f7f9ea63de412587231e9e0c8a7bec54f1ed93dee43a878a9ef31cbc391822b045e09447b94f779ea61cbc391807f01020c8c13680a104563dd61178f73835207f27b8c8730fd53dbe43a87749edb040c7b5c78b0e9a3da63ba807c9ecf058c391824b06820c8a7a9cf5318ed3c5e39687231e2d3d963918721023d3d8e03f82749ec31c8c0b1833d06453d7e0718bea9ebb05a47864f5b81d22f3a7acc7831eab212c3d54f539eaa3d4c16989451e9a316c3988723064601fc0b4816304ea31ac1008205186a2ed401a8f57828201aa7aacf5305762fac4a28f4d18b602041258c6b0402081461a8bb5006a2f3c02380df172d3d4e4a28f4d18b61c8c18f8f25067a0cec6118c6b0402081461a8bb5006a2f3c02380e9172d3d4619e8c769e9f0cec63b4f4d8e463cfa7a5c42f08293d263ab87ac9e8f00bc023484590f621127a2c2bb01a53d0e3d6807d0eae1dea7a0c7230e423cd279fc25103f13cf67508c9c9e771c8c15d833d063d0fd61fa804c9e7305243918721029605346028f3517d53cde0d081d29e6b02e40914f3384c23cc603e8f2f8f8221cc3b94f2d824e2f3a795c7210896111c794cc931db23262793cf1d18693c963918f2380fe3c8604083269e3f095478ec1a703bd3c6e12a8f19834e078242bc6af0eb71d6c42b4f178102029478ac35506453c4e39786db006200cc3064f1180663a6a787c09b00953c36391872102450c8636e86d307920f2c22f84f2863f0c84042831e9e171c8c12c86a71e13021c1914f07871e1f362c584b88ebf1d7c3e6475d8a521c7a0d9c1b103661b9a387c4af101a1c3c3ae886e9e0b1bc43854ef381f604da3e7cef30f9d3c0e14182989e031c0416a871e85af1c0439f82d70e3d3bfe0d48035039d3bf624b852909753bee24b8ef98b1a12ea3e5c8850f953bde2c087389deb032c158486190c21b423cac795101321ac4044805900a205644288149de722144324811910a2042179c72305e20bcc14881f69de309cc135808a9ddf1acc39c4eed8b1e01840c581429dd71bec28480cb09a93ba612881f49dcf093c0fb448d8e1616fc434886b1055120e241808309193b9637684ff092212b2771c00f002e0e8a0d5c1ab03520bd2770c2f105ea06a476fc25103ed138e27484e301853b76052804687fb0ff40264edb8e6a161c0ca819302c60d3a27bc36b09ed3b6622c836b08313b5e39e87410ca53b561318ed38f4a21cc3e042f58e460bd2768c083010e064a767c7f110961e0a766c3c91d97186c31286e69d930a1414b4ec78e5620dc435887c835b06ac0d686e69d8b11641e34ec388b61062760c71d0a813afe0558ebd87f2012275dc0a302c2064275cc46301153ade22a81650b5d3ad60518eb382c2064a0ccc0a3008d06560cc807f03293ac61fd804a9d5f1a2439c4ead8ba211542454eab814a012a754c0a9068a09ea27bc459082113c627b86d709e117762ee85d70e71173e2e785c70e713a9e22a848b00fe16ca752cb910a9e2e5274cc3651d313a8e22985b187ba0d8c1e445ad8b62021c2d64ea182ca174474fc4550b653a761f283c89d37029c1f8c3f100913a66214845108213a5e22983e5078d3a5625084a30dca3a4414b4e938e560ccc43c887b0fb53a460e681c500353a3e37a85210e1d3a363448e8b8dba3a262c787389d0f15b4201866f0aa63a1639588151d07221443b4e818dd21c342fc8e7f90ce20d643d88348f7b084439587bd10b221fa73ec6891cf7161c39c4e798ada100c2ab4e778dca0a6273ac0c1028111ae235847d011539ce060811c9ce31ba437a870e9cdf126c24e801a8d271a44349807c9cdb19dc12f86b085cb0a0418382f905c939ae2b48595092a154a734c25f0cee0842385c6e90e15) (ReplayFast.packedGroup 6 0x31f42248c82a08b1c8c822504782d20c9a822c1fb03f200540428f0ca087057c7ad4f4182ce3d02820c0e301be2eec7ad8b9aa07f096481ec45720771adc351503997e6197c5ff4f1780fe028c78b503780624032752cea516f940d63908ea0a067115c0455031846608d461b502f88c616ca7d4cc5918a63ea47c8c15b1f21400e2258447200540b6391816d05760c9a815d02b205a2e6c0938b9ea05b04cc0948bb8a0572eec5f6812f174140a604c8ba09e8b05b47a25027983a05345f24ff39fe62f440a58bd29fe30524605814b029a2fcc7a08bd880ef097403b4f6f80fa3dbc3d8407780ee409c01780311ef23d344a28c27984e3fc45d3502780ee1c8c023807f01023c941698322a04b00c41fe502388a21062810c5b70b66407e2e584f4a03b029c80dc3e5009d3e8e226844908863fdc7cb8bb107ca3c3e0178f0e80ef01dc79c8ffb1e763e8c80d8449089a401a80dcf391ff63cec03b8fa301321d243a68b849f4702643918fa304a207e40fe8f7900321d2439084430892113c20c8c97014205c40454fa39f46112422690152033038c5f250158e423b64807c0e317c540263908c551db2314a7d1c0990e9a3e160718bd88e9b06847be8f8480ef3fec79c88ab0e421b6c3698fa300ee3e2c3a68c1d1db218d460c8ffd8c2a26b23a6c4490cbe302c3a4c2510e4607e40fe81ff03363e1203bcfa31e7608e4391872102c63d8419e80810112094418f81910542049403b874d1ef201a47ad84150e92403c04b865f17091d265c88097201d01de39080770892113c2268fab200e40243a4876b0ea23a8464b47518e4210547fb841b003e01623a6c723067a0c7c1508f6104a208e4390874d1db23ff403e87770ea21ea480a5017834218540ec50159e6e075c30a8c528e9b1c8c19e831f05423d8412882390e9a2e4462a809700fa3e9479b4ff590c61ea23a6c1250e460cf418f82a11ec2094404481631e7608e480a8f5b0cbe2f647d48ff50e99405611c901100fa1ddc3a887a9202608e479b501397b22f0406f8b84a023025c0498b76a01f01f43bb87510f523cdc5ec8fa90e9a3152613c20d040a309a7d1cfa302c60cf40518191008e3f4c0078f0c9f473e8c806c0a7008d3e8e398800f005e00c47ae8f791742050c6038bbb17da04bc10688869e771c8c0b682bb1e763c94193808904a23e8c60580d3001e011c5e080e917091d9643187649f471c84069800f002e011c20c900b1f46197c5e5500b8cbe30727d1c0e91f45402611c87730f4a01f434a8fc0a00f1c845c88ed9171d3fee79c88ab0e463fec0b682bb064e02241288c3701a61c8400b8419200d3fee4558bd70e463fec61b825103f207f47f78f79002230240718b831d63026c7584ffb91562f5c7fd8c0901ba2efa802c72108921134801cc431db231027fdc8ab1ff63ce411c87230e42058c7b0833d0102022418f82a1200a400c8048fa7089e3a8462350098e42056c62385b30b9a2efc0708c449f4f01f47d380cca0071c848018c411db2401e32f8c42a00b025c0498b831e8e2e927fdc0af016a3fea801c721098613442db8c46a00302ac7ffc5db032d3ff604b80931e962dda7fdcf5d17e13fe604383269fef1c8476c8415085e2eba7c5c099012e2dfa3a6c7211f162fcc03e87750eee1d343a8878b0f02040c066854f098616dc62c4ff59e9a023404c80970126302c5c28ba702c60cf4017804900de11bc0cb4ff3829a054c5f64ff184022e8a7f7c7230dbe1b4c0b18f61059a0c9a7f6cc430c2a323a3e1c7c300b53cc679882629fd70a8479b4fe98e422fc45ff86151db22ff2741c6d10e563a0c42e4fe7975e3ecc5d94fe5806a01aa7f1c3e51fa93f8643a87b09f4b3e943d44fdf831a0d527d9c45f1f653b566218b911f82025c76a4fdd829604a403e80591fb71dcc439876a9fb300bc0354fd78e462a127eac0491fa71cc401781449e9711447a54f978892113464747598fea01f43ac877c8eaf1e943d687490eae1d843f98f969fa31d447e7c77700f93f3603e87730eee1d243a887610fde3e5e7cb80449f97218c3f74fc9843607e27e3c7ad10461fca7e2c19b03f93f0e6108f3b18e93f060d081d49f7f318c7dec61506ba0ee27a5c7211e953eee1ae84d107713ece3908fb29f7300540fe4fb784a207f27dacf5b181d3ece27485b69f631c84224844d18ca3b646314faf840a024c7ca4fad9db232427d5c721089e3a8462c4fa9815e02d47ae8bf29e2b2ff476c8bfe91573ce478a88ab1f113e860f589649f3b00c47584f8d9f4201f25dec04700622ef27c4c6df05313d4e02b82610f871db443a87c29ea3114404548ab9ef23d3412a87310e461c8415c8f61063e0c9c0ef8329010e05240b881690032069c0a184191ea2303c5fa8ba91852312c6348c650252153c10488aa9ea33e2439881430e422e9c6138bf31816315462c820d0252153c4554f1584aa3d4c0d38f8d1ea6095478a8f5102da058c7ce8035008d3e9e3c08fa590c61dda7cecbdd1712038c6084f5184aa3c547a981a7006a3d4479c872d0e460c8c193808b06aa0a841628f5b03c23e745fb8c5d0472110c314804717ba02d47d2809700fa31bc3bb87510f020334268845518e93e965c284511f47197c5c84fa18ef609947cfc7570f913e765ee815317ed3e6e7cc8c0302b6)) (q (ReplayFast.packedGroup 6 0x113c7d790bb219e07543d688230ef61fcc03e8361011e31f45d582170cbe313a867c7210c2a31ec76c8c7d1fcb153c4b54faf8486025c03e87730eee21cc43187c10f52099c34781d49eab414c0a4807f010a1c8c0c183452176025c11a8b711906113c79981ff03f2313c7d7820117563f946164b71846a021c04286a70d46183c35481d50eab3b4c133435f810a031c0718331222a0a9c8018bbb010e3fbc5f68f5506be08d411d8243181e302c6118f4d04de1a8a1afc149010e02143918c110676303c04b835f18461a9c351860f0d52099c3e288630f5207547e090d286bf303c22787490e9a302a153c0e3018e2eec04290cf06620a9c5fc8fef17d90cc60b2817118290a9e04280c701c6433c88a83292006021c36f86d31eaa0b4485182a7046a090c87a90ba855f0f241e88044854f30548518c6d055e0a9c82980b5018e0d7c0ea87ad10461fcc1b08c7d088e153c1984361810e1c8476c841918f60d5c268844b07710d7e04380850e621b4c36e860f0d4e320c30a8c7b07c63a8c1e684f30bb612fc760433196e205243bd87550f2201f40818097024a0c0487f8331001a1f6c1af836110bf21ec42f86d0a147414c05a81490e42428c0e987ad10461e1406684d118f63b6463e854f1481428e0438085046a090c87a8c5e9eab400c07180c7010e02143918fef063e0a8401f8235048643ac607403f816a3d5460e854f088e031c0a48087007a43543d688230ef61d543c2879100fa03340818f8b007e2f9c26184d1024a306485183e1033a0f1c1ab800c9eab052404380850e421c8c76c84191832006426881fd019a302c3c1823b1eaa3cda88acc811fde3082867d003018e1b7c36983050552433a889c2a90482031c01e816517ce059405a81490e42172c2d684c3019a1e0c42587ab21a94446601816517d9443643187a903a544263918a18a007038c0638bbb010e021439086df0da61c8c36e8bf118123fbc0b282d1187a311c80190cd0a9e310c76c8419188213e400c84d103fa30dc1718a7ca19b1c8439190cd060e29fa801c0e3181205946239003010a031c7f78c3d17762fc40a480870e421c8c8848c490d461aa48868c3703fa07e400c81ff0832310c2a7910f04de30e404b82371f19443e3908ab6a21b038c6048085018e3fbc61e8bbb17e21c8c1718a61010a031c0718c091fde30f411e80872212312435186a902ca311c8018183221a30e41a28c3aa21b052403f80971f1a07fc1028201174a3f94612510981c630240b28c47010a031c7f78c3d0dbe1b4c1688bbb17e21c8439186dd221230dc1718a1914fe153c62180cb22173b6427c8a7ca213038c6048165188e02140638fef187a09148018bbb17e2052404387210e4607f40fc801903fe1064621854f156e30ec1a28c39012e3cca883c54f112944161718308a207049c5df50ff80fe007400f8025175643fc63c5053810a1c8c0cd81a120a544060938bc6a1ff10e403650fb803e43ea87ec60f0d4d43ee0948056a1f33d2c62a508fa0ce312a5ddcbbb211d43de11e823318bd43d68338c82a1e7038c61050f1810e0214222844919223274877c6310d4d400e3909002a1db091462d50eba0ce308a874c32f04cd3e1e04380850e4231f476c841918f600641ab84d11f0e079a873c0e3183943962688a7ca1c7021478e4f278542021479350e181c6308a86fc087010a1c8476c841917c600641ab836503ce2f8430790dd87aa0eca86dc60f03c14366194827aa1af021c0428fc58c461a9a7c7c0850e463cdc0e98fc517b12eee0af8f411f1e038c5dd50d5810a1c8c79b81d321a73f1460550d1889e3caa867c2d112ad3e967d281d6a19b1c8452050cb983a3b6460c50c980fa0c343bc90c790961f52862c6c704f1430e8338beaa11f3d040af908ea183085c5ce50bf8e42111c2258be51db22f8a85ec0e3182942ee62f82a917b542e6391824b208d42de3bd81ef0f6f208c3db50b58e4630a47b98c4aa0c70aec83150afa15e3012846c1a9211942ce0b784dd01a942c63638ea8a15f0b8c62d47e990c61fa2856c6b91d5142ae171830e8feb1f643fa42178e46085c0fc50a990461e427edcfdb00f9429e62582e318bd3d3e3918f4ea11b1c8c10a81fa9f1f037c8464c1f834e3e3a5f3cc1f17cd42961718100978b037c5e250a3812a023c6078c07210a2e82850c7650edd427e17181ee8aab15a424a85950aa9427639181692137092c1915099a0d201f284bc72f0e464256117822d2127091c0fe50918e4641f23e8c87b0fa141063908723023e1cc40a380511e824104847cbb7211b03a45e9508b81d242260718bb6a10f1b1c13d5085813e087c7f250839ece2fd2840c8690fb941fe0dd829ca0fb06bc12781fca0f70f545fd50798dbe41de1698298a0eb09240ef50738e1a41c6395886710f621e2837c04700620a72836c00f005e41ae0a38120a0d3212c3bc4c1f983e2f4c0778b7a983f039c0728b7e97cf2f9c60f80e31725419e35d86a28e1f1ba4249851b0ad61c3a832c2491e39418e391833b063d418636f829c9ff73fec61c481790f6205a82fc17f0b8921a64358868a0bb1dec03e505b97f23d045ef50599ece3de282bcbdd20ab3d045fb480790f6201a829c1fd189d41463918f3703a63f145f9504f86762fda826c18d06a5412e7fb8c7ca093) (ReplayFast.packedGroup 6 0x1f41978f2f04cd000604380852076000201fc721088e112c63e8ed918f5000601f816d00020a9e1538243048a30f2153cc490482320a000c35f007e05840b682a70292021439182af1846320c64e8f2b00fa1dcc439879f0002316c0fe81f9033606a40ff8c351f5f008c0de4001977630140a48f2b00fa1dd443a878b010e1c841718f2d02020414000854f1932105420d8fdd09973d2c5da42af86be0a9c39084cb188e0abc224844d1f5b3eb464b42af855e31640a480870e4201f43bb88630fde197c64b8ed9083232441ab83650c2a1a4e86e8c8a855f052404380850e421c8c0fe8019033606a420c8c33192e008c2248f4300fa183c30a8773192221cc15744cb86be00fc0b0816d02921c84396844f09960d4c34990d300fa1ddc43187ef21823ebc6048c3d188643d461c50b5865e2ada7d7cfaf0e5a05b40b08353010a1c84391819b033a414c0fe90b51816315487ac32f1fc93ebe227814900fa1de4425881f0eee218c3d4872d02da05841a98f4303a6185415090fb21ea3ebc60e854f219943ee307844f0292021c042872318fa31ec627854f03fa00641e784c30b3943d67d7832f21aa43327d7c44f0e422adc7d790d58a9e3192869c03f02da05842278bbb029202143918bf117f22fb45fa8bf3065e07f40cd8fae8d2700fc0b681610996113c5dd81490d262fc45fc8bed17ea06841978fae8997113c1af8bbb0292021c39084cb17e2434c5f9903900fa197c76c84190eee3fa45fe835706ca218c5fd87ef21b9434e5dd8149010e021439181fd042e00640cd8b9f003e01f47a187730c1e18544398bfd055f1d8415744cb889e0d7c01f816102920214391807d0eee1de4431884b0fde1ea440f86932182132c6048c1d1816153c0fe859d002a435426182a101ad132e227835f029201f43bb88630fde1a4c86087791096207c3b988730ed6021439184cb21a6153c62a81f9042e07fc87d8bb0a1a700fc0b08149010e01fc2cc85b90b7a434c6298c5707c243ae363848aa1a72eec04287310e42085c0a18b6b82f22472265c44f06be052403e877710c61fbc34990c10ef2212c40f803f02da1c8436d86d30e460eac31a90d316d630f4621854f14fe16742cc8b530bce195417082df099e132c2dd8e82a1a7113c0a4807d0eee218c3d480850e46185486190cb83fa066c0ea50c38e4231542a78b52a183021c04287210e460ffc20c801906ae0d940fe8c51186e42fc8044693889e0d7c0a4807d0ef2212c3ea877710c61ea43f7877310e61dac01f816102da021c39086931db2105420c841b06ae0d947a590c12192430c5d781290ea1432661f8ba5004a04a402c50c38c2a3f02860cc091832305c85fc61521b91a4e0a4900b0d26428e32f8c7c8d271c8439182e3061629fc187832d0a9e15342a3865d0cae310c5b9836185560a8c741435f807e05840428095012e023c6118c0f1742085c7a5900b181500fe153803f029202143918bd717d20d8485f835f17b207f400c869317d6090c8518f43012e023c8608bdaa147021c36986dd0c1e18545f19015879e0f241f384f28d2700fc1538be9010e02145eb90bf06c2052435386a30c1e400c7a182350d253d0e7a181d486bf00fc1538be9217e2f5c1b08149010e021411d835f17d61a9c351860f03aa1eb4411877b00fa400e04b86938d762f6a1afc03f17ae0a9c5f490bf1f260d845dd8bd1010e1c8476c841917c60d5c1b2861517c200941ea83b30fda21d43a5800d01662eda153c03f02de2f5c0b88bdf02ca2f4c36f86d305a2021c04282a7065e43345ed90c306c2090404a814906be1eb4411877b00fa1014226901517c90d7e120872303a60c1c4b342a7807e05bc5eb836102e22f7c120816517a602540a48087010a1c8415381d50c1e1a4c3538bdb17d618545f18ed917ca112403e877310e61dac1af8f8f8cbe2f62349c36117a602540a48b7117d61a547d74361810a1c8c0cd81a103fa2f62153c03f02de05c45ef8bbb17a22f5c0b28bd3012a0a9c1208149010e02143d687a5104621cc3bd87c106c242ec13386a90d261a8c5f5436182de00fc5dd8bd117ae05c45ef824102921eb441187a910c61f4c3b8835f17b20b8c185435f977605bc5e8816517a60254042872303f2085c0ff90fb17390a9e1208149010e021439087231f1e1eb43d287a9104621cc431877b0f821f4c03e830905c62f640fe81f9003207fc20c826117ca2f6c22490c2807f1b7c36980c701c6400c153835f060a0b4401f8360a0a305247aa4361855241441208305018e2eec0a490a302e60d840ce8f5503a53cf63908449089a432a01fc0e320060a9c1af82a9018e1b7c369830505a2414412080970eaa00fc8518f3d1939428e154911320a13cf612087231e7a30ac62c4f3d8292021c04287210e4607f40fc801903fe10647998449192d00fe12082a9012e1d548288bbb0292021401f91091e7a113c8644f3d8e463cf485781ff03f11d5604380850d4e1a8c30786a90eaa075a828c2411776052404290511eab1ea443187d3061930ae1718a1886c3021488482e3216a0d841a28a2086c331348468c2a86bf2eec1af8bf901c630548019053018e1b7c36982d1010a0cc488a82a7214631b47aa83611906433c85d809716e1433e043808520cd0d865dd8bf920a6031c0a480850486))) (q (q (ReplayFast.packedGroup 6 0x424483d8149016e3eac6418c4f047e01f404380850e421064867836518f100fe05b8fab0002424407b869302ea05840b18fa117be313c641823f007d305e11f8bdd97b231642688b388d271a4c0b682ad00023dfc5e0cc1101c62f72349c0b70cab440460a45bba0f63eac0008bbb010e021439091070832433c1b28bfa899f106c20a40b78002424483d81491f562eb403e87791096207c3ba88750f161c843918693220e436462d8b6d18aa305c6058bc121da31642a7859914fe040c2ce865b0caa16ec17082df016e133c7414bc1800242440938bc0a1b33eac34991070002424483d8149175a01f43ba88750f620b8c86c81ef03fe446a86ccfab0d26441c1718001212241ec0a48bad00fa1de442587d5055a01fc042819b21222eb40ef82a10d8e4364184511b855a01fc04290c4a2270ca413a510b8dba164c36983ab09f21c843918a7f14fa153c2688be4a20f00048488bbb21eb40e460250ed800242440b78f84a1af1c848834c17829205840b28bd918b213442a7859c975b08f48764693a0f63eac00090910292021c042872107fe105420c84291e96106c3498c5b18a20914867807c8d27006483d8bbb00020524042823d00fa1a4c8678bfb175a0b8c00f90d71fba058460b50d78b260eac36987230dba13e48728be0a19f1ddc43187ef06ae00641ea90db07651a4e000907b029208f403e877710c61fbc04290cf02ca436c34950cf977641ec0a4823d00fa1dcc439876b219e305c5d0802520560162867c23d20f62eec86b816f1806322c8678bb2a1af08f483d8bbb01c62f845ce8bd1219f00947ee507b9f5611342258c9d02ca05bc7afcf5f18453eae86782ac9f430cc4640816318413e1e7bf8c7489a73dfc5ee42ad855a134c62f816302da3e1c60744d380020ab42698fb121ae31aa269c00121220ab46258087010a1c842698c631db231948778f278cbe31aa269c00121220ab4625823d029201f43bc884b0faa2eec1568bf50002424462582e30292021c04284d3181e3c9c634816f1f0f038c5ed4f27a122312c11e82e30e421c8c53f830f0a9e0a84632841918ef00640ef44d387561b4c39186dd02c205945ed84f921ca31a2156c00121ae31dc5dd8001212222ac87f8f87055a000484888ab21fe31dc5dd872d0e46134c6038f2717da302c1a98f9585c62982603c449180d3c9e5dd8001212222ac87f814900fa1de442587d502c20ab41858f2717b20b8c5e84f278002424445590ff029201f43bc884b0faa0ab41858c7709a63c9c795c0df17813c9e0a481eb1f29134e5dd8001212205246118c5b215e059464e8f2b00fa1dcc3bc887310961f043ea83091e4e080413042ad8002424445590ff18ee2eec0a480870e423e841568c05184642bc0b0816517d6327405a8f2b00fa1dd43bb887510c61e2c3f781070a9e326476c841919260d5c1b284d107620f5464642ad9776000463b88ab212243fc7d0832b0292021c39084d30cae197c32e8c0700fa1ddc43187ef055a2fb48888bff02c23b6420c8bd117fa0d5c1b284d120f60ec2349c0870e42325c76c841919220d5c1b28692980f1c8479e844f21e90ab617187230e4229fc63b800102921b4c36e807d0eea1ddc3bc887510c6212c3c587ef0faa0c3c1508fab180e05840b282ad016a04042b782a50a9a12548858c96980f4244397872321c6301c11490df84022712156c00121be2f92152c2ad054a3a0a7d5c0870e421b6c39787230dd62dcc54190e3082a10641c5860c89a7052439086d30e461b746058bf316da3eac0b0816500fa2f6462c87750eee1de405a887510c6212c3c58781103e133462a90091db2134427c80cd060e29f2266c0b50a9e196c32a8107020616642ce82e10aea134c2668e82a1eb11340b28faca1173b6464b4fa1a1223e1e1988c1517f2320c6278c8102c22f7c05a803f8cbe052401f807d0eee218c3f7872118fa3e1c76c82a118f613447d34c778002424404380850e42422c35188ab18ee0cbc6418c4f18da3e8400c841921453e86000808503be0afc88b4c77a116000404380850d4622ac396817506a63e84825909121fe2eec3978723222643d46028c5b222a08a40d38001010a077c63b82bf1ebd43d60a490f4a227052464190f58d223cca825c25f12e53e8639681750002021c042908b0d4622ac1a9904b15824244391832f1f42313a825c0012122021c042908b0d4622ac87f872d02ea0d4c5dd87310e5e2b04197904b17f201440948143045622c2825c087065e320c87a8449089a412a87ac1491e61422e0ba800121220524042872d0e5e1aa488990f511560d4c87f908b03fe08a411581a71e9607843148f971f1a0cbc88c4f979f2e324c2228c98a117000484880e301d244845e0908b22354486640816f17bd447e094832f11cd422e100908aa2131dcc03e508b8002422c0b78c33221231d288ecf4b18f9446e197892ea23332040b7911781c62f7a88ac32f05c626ea889c0012226113c86b8f2aa227164c3548175177600048488149010a43d4455817321fe01f43b988730f82424487d90e9034e077c15f8c6ca2130afc87150ffa1ee08dc62750fb80fa3cc43b988730f8243a46278201185943d686b8000a1bb066c7a150d397e643060d08f429e2b1c84223844b1e293cbe04b86bb181d0d7e0bc8598855f) (ReplayFast.packedGroup 6 0x28411744d38e46094c0fe80190e42117420c44cd85c6153c07d80fd00021c8422584cd0156115c0828c550b761054047801f0116106c02c82311fb51336225854f0e42115c0828c55181616ec20a8095003e106c7ee8231046e423a082c45704a640ea01fc7770eca0112000c085010e2eec01f8097011e00045fa8b9f1e96419c8834001899a1c843918a7f14ee02140438001007e025c2698655011e3fdc082816305c62f068518c8294ef021c00084d3099a04140b2816121221c846298bd918b229dc59c84c718ae0f8431483cc94ef000401f84d3212204140b2816118a6133439086d30dba13cc1f0804315bd195635190ef0d76318a266c03f011e021c2698ff7020a05940b181610002424436987230dba03dc05b865505c6133464b8a7709e632542638a7c94ef134c0828087007e025c0478ff7099a323c632807f07c2176c87544cd89a604140b28085010e000401f8097011e133460390910cbe02da266c4cd0d45134e082816502c6058401f808f00024244390872309a629dc5e08f2d17b9304664e84d117d52f766418bab1e96428a5e0c6dd0da60eac27c872117b929de36e810502ca1b4c0b083ab09f2058c01f808f000242442dd86550d260b8c5e08a7716d92f065e08be19e962eca5e0c72321c92db68858c9694ef0004848803f011e04140b285bb09a6153c32f8c9c8d2732045d5854f2239195663b8f4b173916ee62c8ba70a9e43e2269c6dd020a05943698161075613e40b1803f012e00048488087010a1c8439186a32006134c35d90a718d2134453b44d3807e025c04380850d4604140b2808f099b1aec5d48c691e964352198c6bb1895041601f8095011e2e847a58c1d000242446058105055b197c6114105807e025404380851e5e1a8a01fc0011776021c0428721007e04145fe8ed921de441a082c03f055a00048488149010e0214198865502c2058c0b290190b7601f43ba877910ea212c3c5881f178243bc2668103020a134a266c72117823b6426686931f2602d408382e321451a4e5f58693190513365b68c4f20122f6462c8c5b016a041c17e84cc97832f8c6298c7b0d2702d417181068cab0cc401f80010292021c04287210e4619540b8816f20323eac3498c111db241ec082878b10ea1dd47bf807c820b040c08280b505c62f7a349cfab0caa05c4198803f010e1c843918bc117c21a4c76c8f7f9e5a4122349cc190d263e5a5f0cbc11f5602140438001007e19540b8901902de0cc40a4872100fa1dd443a878b17c2403c76c8f93016a041c17190bc978341ec32ac001212219547d58085010e00fc80c8f39047e0ab47bf8c4c8cab3eac00082ad007e16ec1989091029201f432a8f7f02da2f0232ac7791096207c3ba88750f160524043807f0e421954082810300121fec1718c7b19063b6485147fb8ef2212c40f877510ea1fec629900918163164204841b0b3216e42de8c5707c2121232ac14906be1954845c7210e463cb61718a7e97c33cb4611435f98160d7c62c477d8efa01f2198c03f055a00048488149010e0214390833102c2058c0b280f7203202dc2dd82e300fa1dd43bc887510961e2c3ea8fab17c23b646038c77211602d4080508b85c615bc32f8c9716e61534185830f0cae197418082a498ef2fa42a78be4980f32742a7817297c3424405b82e30e4232442a78c8f061e10641508c76866300fc0008087010a1c84198817102de40645f08c111db243bc84480e3180d42265f5844917c930460b78c10a033406411e823f18f643bc6415019a122313c62990ef17592f865f0833102de05c401f80012122052404380850e4201f43ba88750f16406476c90ef20f6422408080b51f262faa844c33120f605c42c982e32232305283dc001212243b4605501997c6314c63d80b52149301e6038c229e53218c3a74be1866205bc5f0803f0e423ca48078ed92032402e8058c22a03305bc0939088a01f30640938bc89e5300048488f8497c300fc0008087010a43bc5f0433186623ca48798be89e530cc4390854f18223b6460bd0191839304601f8be1a01e3062349c1291fed0cc600082ad007e16ec84880b7029205b407b82e3047a01f4198877510ea1e2c3d88101000e07bc0ff814900fa1de442587d5055a01fc0429113061516ee04380850e42419c8688c9121e2422a198c001212200fc05b816d01ee08f40a4807d0ef2212c3ea8fab066230840938bcc866303dc11e82e30e42153c0b9830b02ee306476c900a82e71c8479440f78e4231ec6408ed90a9e31f205bd0090a9e316201fcbbb000242440a48fab20f600fc6028bf30b7608fc03e403f8e4203dc01f872314fe1a4c05b817302e2445c198417381ee1a4c83d8fab029205cc86c807c89a702d45ec417397c203de05b8fab000242440b180f6807f00fc34980b720f63eac5dd80012122052460884d300fa44041d587210da61b7427c8173182e3ce2269c693016e0ab400081490eea21d43c58103016a134c5ef4c118d2602dc83d8fab000242440a48c1100fa4364880c171189e08fc64150d9800242445dd81731e7208fc7c2cf851815304605b8be10b2605c488c833097c31a4c1568001177605cc7bf8c1101c61a4c83d8001010e02143908be90a9e2f9420c90cf06ca2f82349c0b71f560004848816d01ef313c64190a30002)) (q (ReplayFast.packedGroup 6 0x8c41288247083203dc61e8c5f06ca185404b87c918f116ee15280ff0e421c8c3e2454d9e72320a152c05d0e4203fc76c81ed21a2055c62d8c37189e090c2a687d31fa20a922a6c1ed18b630dc12180ff0e42022420c83651efd0a963c080010e460c9c1508fa917b240b4626405d81fe07b486881570e421cbc15280890462105420c841b0032004c1ab836500ba424412480b718a2312c01283d5012e16ec03e80510ee608ac439876b0fca016c1c18c270bea073a02ec0ff0e420a940448419003208c43918657048e07ec02e85479e96406202ec1ff03da1b4c39080ff1db21b6c31a841906ca005c20a85470a9a43440ab80010e461b7403e87730ef221cc42587610faa2db47a5805d061e2a14150868f150e11d4540859514fa1d4606984f880bb01f43b988730ed61c8420a841b01f60b8416f805d0ea22e945b28ba90c2a06925b6cc93191a00941ea80448caf07b462d8657011e16ea152c0ff03da43440ab87210fa60a9484880b7175a01f474c845118a2433c20c47d3800202347a842a583da0c14153872101fe43440ab872300fa1dcc439876b054a195c3e2c1fd0032408a3d8c01f00b5197634789248caf07b48688157060a0a9c03e877310e61dac369872101fe3b6436d86350e4602dc61b8615150a03ec2dd8451003e133c02c42a58e421c8c62d81f903fa07fc00c81a9082e30d420d842f0046016c5da40ff8a9e07b486881570f8a03fc62a82a518fa09541258f2f214d0a962a780ff18aa1f14118808103da32645b985470a9a43440ab800105c6195c32e87b10492319404b807d0ef2212c3ea881f061e0c2c1508329065e0cac60e82a518ee03640cb84c30b72166a3d8c1ed0a9e03fc62a82e30f8a08c40ab8001188642940d087b105420aa463b80d909c232540768bca8f630c3c88687d286c3153c62181a105c6197432b8b730a8e15340ab87750ef221d442587b10faa07bc187830b05fe0d820e8c4c301b103fe3e28231010207b42a790d102ae00041289091048e31f46218c65012e01f43ba877910ea212c3c587d501fe0c3c18582a105520ca41978c77183a06440698125015e040207fc1ed21a2055c3e282310a9e091c632809700fa1dd443a874b0ee621cc3b09091188632641288c7d01122dcc2a3854d01fe0b8416f81a50c1e3fb47518c8707c600941e683c9008a130c1ab83d9001a32540e884e11f4e31da0d2c07d0ef6208c426877710c61ea47a181d70d2e069415586ab1d051f160f6854f1932151c2a690d102ae000439187c518aa08fc5b68c7118fa0c9c797807d0eea1ddc3bc887510c6212c3d887a90faa428c8244f2f812a025c7c98c1c98e3022c0568f2e96db07b42a78c990f8a315411f90d102ae020c5b6807d012a025c60e8c650d8e09ec1a28c7096db07b42a78c990f8a315411f80010e461ddc43187a916da31f419382a11e6e310c851d0a311552db63bc884b0faa114c6478083193208fc0ab86d30dba0b8c187830b16da0a8419490bd18ca0cbc60e80d9032e176c27750bd8106421a852cc990db61b4c39190a48f8b153c3e28097011e319410b8bb0a14f310c3a68c64a14b18d47f68a84a1470b147b390e718ed412611f80010e46310c8248c7d1fd73fac19350499886068411f8b7302ae0b8c0f7830b061e19c417f865d06c11f160f6854f193243440ab80010e4642440fe8c43002a066c121807d0eee218c3d481d30542034c1938c77055231f20f6c0010e4207b43e290491db211742698419192231641b28c8b004a0f547a58bb3011e423c118824d04ae31a46238205034207bc02287650f65423e22e907b97ba1a8a824c7c5192e40f4118824d04ae09641298c69188e320462c80970342055420284571f57400c7a14ed384ce3b4c79b47c58e42055c2a787c5011208c4126825704b2094c7d58c4f01ee31f462f84150852106404b8357207e400e30786b70d393eae3e2825304ae093411880890a9e055c0f6872120063b6420a8f4b085210641ab8f7f20321adc34e860f207e31047d58c62a07f112c7e8900ea033025c0478ba8a01f1fbc3d483b307aa3f0461f4f7f8a9e055c2dd900918a2023c00f844b1efd400e1298257049a08c40448c5518ca310c35b8fab83421c8c34e860f03aa1ea44318a870f661f4c0f7825f06153dfe1ea803f807e01f23e4c3d51f991f162a7815700021c8c7bf84570d461a9c35486bb0c1e19545ee8c7d18aa3194191809704660ca413387c50f92218c41187a90ef63f0403e8c43089643bc6474f939ece31927bfc54f0002115c3518bdd0002115c35186bb0caa022c797cc6518aa0c14396872f0e4602ac0508c1d06a62ec41158c75840a44525eec72117b91956397872303f207f404581a90ca91d3e1d884cd898603520f6c74f03da31d412c84cd190131d65f484cd1902038c6108f6118e92f765dd841494ef08044a2474f83da13346408259205a31d2266c0010e5e1c8c1718c5904a607e40fe81a908ae29da0f6c4cd03da40fc07b41ed899a153c07f80fb01fa1c842258bdd08ae40fc3498c7d011e007c20a841908360d5c02c876f0eda218c43a874f0eea00340f6807c97bb00043908457020a3154627841504b21a8c5ddc479011513362a780010e5e1c8c17184cd016e094c0fc81fd0352134c647845314ef1a8c04586bb0cab) (q (ReplayFast.packedGroup 6 0x1c84000845b0b6e130c20c836506ae006476c83050e46068c84884d303fa0a9c123807d0ee61ddc43988630ec21fbc5b681a50f3e31020d2c3b107720f5430a8c3e83471c84000845b08320d5c1ff900903461fbc431877700fa08c48478bac81ef017400087210662100407b8f9708923ecc8448ea121cd03de200824502aa0174000872100fa1ddc43187ef01ee424462a81a518a63ecc22f8bd90b6e136c0738c56834b42441ae84550347000439085b70b66130c1d883d7061503e6194830c81ef1004122815500ba000439087b101ee03e40d281a3191e3ecc22f84cf17c9068e02e8155034a15442a481a2834b00043908c411f66117c5eb85b709b6039c62241a3848a01f43bb88630f521dcc43987c100021c843918655011216dc3cf8fb309b62d943e481fb03fe0984131832b0d1e3d0c0eb81a305522d9c0d247c98eee218c3d4877310e61d8400c819b035207540e9860f05520c845ea83d10f912d9663380e717b51e7e3bb88630f521dcc43987c1048a00043918c630d5607fc0fd80150336074c15082a901a62f8a355c2450e4209841978ea118311956000872303f207f40ff819b03521aac22f86548d571dcc439879f1f5e30ba07cc24502aa01f43bb88630f521fbc00083ab01f2310c7f681d503ae002c15082a9077207445f240f980fa1ddc43187ef00021c841ae80f90d5602242db85b309860ec41eb8a878b963112355c77310e61e7c39181f903fa07fc0cd81a91f5e309207cc35d00fa1ddc43187ef00021c8435540f780fa01740008723048e423410b81f903fa07fc0cd80f70fa603e464747d388be16ea07cc77510ea1d2c3b988730ed630bc5d7802301f103de03e877510ea1d2c3b988730ed61f4c011830f18862e941ae80f68fa71dd443a874b0ee621cc3b58c3117460d7400f80f781ee015a3d8c24502aa01f43bb88630fde00043908c55186e1ec46298fb308be133c5ec47b180021c841ae86ab8c2a0ee4261869388aa16da200c05d066200043908c9908023e5c7d98beb1d424382200cc5b2122312418282a702aa0004390807d0ee61ddc43988630ec21fbc2008c931f66117c5f584cf8b6e02d415484c31f4d1006000872106ba10041eb8c9b08aa172c2d9440180021c8439183b1008a130c00f80230b6e2ed461a80891f910cc60aa8463099e424412b90ef0d46314c17084010fde218c3bb807d046e0cc2267c7210002118c2db82df0c26133c1708fb309b6184462b80e717b10b86170810518a50b8622282e08c2708dc1208c38899f000416f846302aa01f43bb88630fde1ea4200861318a6133c32dc25321f9184e39084630b6e130c0aa8fb30c2230dc0f68bd88c23094c32a44cf8e463104629825321951006390800108c616dc26185b305c20d741dc83b10c1e0f5c35382530617172c62b42e1820a315216fc4630557093483341ed816a03fe1548fa680bb1c840f6805d01fe3b6464882ab06160b8464082df1f32052c7e142df993a0b7c11f844d03420c3e30a8f4285c30c2c0aa82e08617023c5f042e1993a08fc3908ed91922113403e877310e61dac1708c691e9611442678bb285c31c8476c82e1193a3244226823f00fa1ddc43187ef0f522d9464e823f192211340008c47034218540ec83b705420aa426180d917d10aae0f6805d193a1c8407f8ed91922113462c9091188e090c30a830f055632040aa830a861f017462c80ff012e1f4c1238c6886170b843908ed91f9a3242170c7211db232441ea8e99191503fe0f6805d193a325c07f8097011e31a45d9820f042f091c10b40ff83da017464e8c97089203fc64082ab041d0b7e6238f8711550aae0008723212209447a68c4703fa0c9c19181ff0486066c150832903a61eb43d2882310e61dec3e0807d04c2052c6348f67184103fe0f6805d193a03fc848820e81ff07b402e8c9d01fe083e32f8c5881ff017462381ed193a11240aa824500fa1de442587d50a9215445ba80ff18d2083c35582df061e0c2c15582a30656196c74142df8d56055412282e105be069430986111d05083e122807d0eee218c3d4877310e61f045ba872304ce3cc419581ff03f6066c0d48f4303a630cc30986110546083c74140ff8eea21d43a5877310e61dac02e8723048e085c0fc81fd176607fc0cd801f01f31ec402b840101ef03e4006405d83da000407f805d01ee0a94543808f0d26095432b88aa950f01740f680ff01ee0a942a6823f21a2055c390807d0ee621cc3b58b731156317c5438692899f08142674b7381fe03dc5b2c0010492195a543c20508a2133e26787b08f93008c0224547810609ea07bc05d01fe1f2415280f7011e1a4c125854681ef07b407f805d0f920a942a68721011210641b2835704623b64868815700fa1ddc43187ef01ee092c5b2903f0c2a2dca07bc1ed0a9a03dc61e90bf18f11f2607f80010f92195c2a347c980ba07b43e4854d047e1c8407f8ed921a2055c000807d0ee61ddc43988630ed62a1c5b28f4b1d32114420a841908360d5c045900f015618548648c0896e73fec61d4b6598f631043a68c62950f03fc00086568f930174152c2e305491f162288bdc8caf11442ddc0ad01150a96391896680bb07b4000872300ba0a948488c4f04aa0c9c45582c51ece3e12152c1ed00ba153407f90d102ae1c8415285bb0112) (ReplayFast.packedGroup 6 0x145ff80fd061e00145fa80010e421fcc2d98bdd0b9630025eec721000a3a840778bec8fe700145f8903b04a62fcc0d08445046e025c64d8faa8f8743dc87f8c4a861f001400087210e463cec1878bf90a9a048c00b87c30cbe408c63e47c3861e3cbc1238c4e861f3cec000830f0f8642441248c1717b91f0e187800500021c8439187f30f863b6420c8bfd002e048a3e1c7f31e760a9c18780010f86305c1238f879e821f4c5e58f5f9e82197c7d747d39e823ec23e1c00500022ff46028bf117fe195c224908d042e091c3e187d317de2e7c64d819d011e3d0c647c68f13611fce79d82a7061e001400087210e46323c2db84c31ebe0ffc20c8019002e0d5c7868c0517e23fa422683b90fe6208c3d69093000a3f045f94f5f861e1c840008c8f0b6e130c2d983ab1e760a9c36986dd1ebe3d0480f4f5f87563e5c0028c0517e22ffc32b861506ba42341dc8bef0fe6067441187ad03a9323e79d82a7061e001400087211936323c1ff8419002e0d5c1b28f0d17f630147f483d5089a0ecc3f788630eee01f40478f4b173d323e3698f3b0db60eac31a82a7061e000436f86dd1f2e323c7a08c1705a213e41238fa51822197c7f68c971f862f92608c7210e46000409180af1e82001464d8beb182231241548fa7012a023c7d64c8f80022db432b4c178e623e1a32bc00521e90c3e18780891e7642445ee8f410e421c8c0008123002a1b7c36990750596195c04486c71d523e147af865f182d2f760028001180a195c81c430f800a115404480010e421c8c1878bdd1f8a048c00a81fd175e197c32b8453191d3f162298bfc861f02240008657061d3f0e2688b46861f001464d8f3b054e022400087210e460c3c7a08123002a3ee60fe8fb89f4b1b4c36d83ab0c6a3ea47d2430f888602240028723180a2fc481c821703fa2e7c0cd808f061d3ee67d78fb10cbe2f2e5f280df17953ec65f58bcf81be2f3a7d7c03d20253e667cc8be49f5b308c7ad8bb49f53316c30a8c369f4b30dc5ec8f99855229227c9c241186d3e1e7b2808b013e02a40a34f8387623dfe7b887609e77115c1554f2f800a0004390872317f2313c7dc8122993705640ae8be91e82300a649c2592065216e42d87e30fc20ce2648cf7b0fd932361978a56991708144de4c89a19a443a643c32f221d32163908fac99071c84396854d193a3a841a990b5184531fe7d88c6a98e3110c3084c6f9e6e1e9443987c104ce1aa4631c4570d4531460508070989b130c2db4c4583f607fc79841a382aa052c0d18bac987f0b8c1548a12986707e46274c2f98d213445ed4be781121c8c0fe81f9033607fc7c14be1a06208ec61c4bdd88ae114c6494baf88a6314a5d6c15502ae32025d1cfa500f92dd611d8f3696e70aa45204b6d815a2a1a5b2c12921ad05ce39086db0da60eac0b94a87848e022a3f5c07d0ee621cc3b0804500063d0a3e1c72303f209c40454005800a1e7e39089a08cab30dc10b8ba482e718d407bc61516a501765d58217189d0016000805d01ee00140468095012e068c32a824b01eb11540454005800a1c8402e800102e616cc2db803d0f3e03d475085cb0f863ecc5f347c38da61b7427a8f3b18dd1e7e02e817301ee153415580f50d57153412c80010e460c8c39085b3007a1cb475085cb06aa40b45f340f5800a0174390800102e616dc07b8c7b1f66136c5ef80e718fd001602e8721000205cc2d980f701ea001407e88ab0f9203bc0d140fd84ae3f12002c0f5075605cc07b805d0e421b6c3698723000a153431a844d0f861e7c3f788630eee01f40a580fd1d42302430a896283471c8435540058e42017400081730b6603dc3f58005088a2a1c1eb81a30f92096483d4a8782e603d43f58005088a017439080010b6603dc07987310e5e40ec12c825318be31f46278f4b1d4210545d5822b028630542378129040a228a3f5c2312075001602e8721000205cc2d980f7000a0f5c3e4825920751f262e58c7e800b0174390800102e616dc26187c900fa1dcc3bb887310c61d843f783b1000a01123e4c0f700ba1c840a5903b04b21aae7508c1481eb05cc07a8001015a1ec207ac17301ee017400082ab0a9a11343e487c30fde218c3bb807d029603d481a8c1d182a1526125865681eb03dc0b982ab0a9a113400087c900ba1f0c3f788630eee01f407a814b0fd621cc3b583ff0d56152400f840300b11f0e22683ab0e4200042db84c30b661f0c1ab835d11b23fb40d183b691b31c8420c47c9846216ea3e1c44d0e4200042db84c30b660ec41dc83d70c2a2a1a3cfc239048630e207bc05d01ee0254047879f012e19542a481731e961aaa3d8c24901151e7e3908ea117411aae39082ab1d42402a32ac7211d42303a2a4c7211d42302c10b8ba0899f095c84744cb87ae0f54644440184ae43ba198c2a914310cae75083528617183c7a142a599263ecc5f541ed82aa07b20d2c45f08c6324a0d1c3d70b9632520b9c45500b903de152815500ba1c8439180f707fe3b6422d84150832106c00c83650346069426981fd03f6091c0ff830b02e6318c64280251fee1f0c355430b8e423b642268c8d09962db401290a100b50696390845b08320d9400085b3082a0ffc18280f30e621cb48048c51089a0f5462d8f4b211e3a842378ba70286093460583530252312c19788d88347))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c12c845d06460c9c351832905421aa476942a381fa000439087230546048c00a8fb7054600047a0830f01fa0d5c79c830b099e3d6c7bc89450fe6197c1028bb0899f00f47f8865f204d0d5e07e8f41061e0c1434682591fde0cac23186aa86573d0401e832b01c6056c610432b97a605445f442a3861e00f403a807901fa0014000872317e22fd41518f4d04a207f40ff8323064e066c7bb42a3800a00f403a807901fa0004391865717e60964191832706520a84637403d81fa000401e832b05460d5c26788aa86af1964000803d01fa0cac2a582a2865703f4000832b0a92305a151c03d00021c8439182a30246005c20c808906ad0a8e01e830f0e423b6407e800517e22ff45fa823505463ce422686150e92434a01ec03d01fa1986000872304aa0c9c15c8bc501fa00043918255064e0ae400290568cb3000407e8f672081152e3918255064e0ae40028bf6807b03f436f86d3007a0cac7a08c170997427485c833b05990cae04b809501fa00148418bec807b03f400087210dbe1b4c391803d04620c8c193832b1e82048c7f782cd002a0cec0fe8be11f090cae39180fd000208c4191800517e208d48278bf4807b03f400087210e460cac09180151f6e132c18780fd007a1c8c2a58f390616113422486950d2240244b381eb1da9152e2658443065600047b280fd04b2152a265c30f01fa0cac1ab825104b20c2c79c87f30cbe1d34621435780023d0407e8fef20810cae18780fd060a00145fa8bff17e20cac221844708921aac601432b800a03f4000872300fa1d243bb865717e6218c12c87a91fd50c3e07e800500021b7c369872304960c8c193833b20aa0b3207ec00501fa416c06f8bc681fb0c3c00280010e4203f476c832b21221f0c26784cb0e423b6400280010e460d5c32c8bfc86af1c8400087230cc2196400280010e422fd45e88c05012e113403e877710c61fbc22888d906ae0d945fd83d50762130c26885b71805198600280011e822fd46028097089a01f43bb88630fde114446c801706ae0d945fd83d50e9d0cae39080fd1db20014000832b099701d403d8c9b08b616dc46c8fab09860d5c1b28f4109ba2fec5fe84cb004a3e0c022432b8e4203f476c800506562ff47a08b6886570c3c07e872100021c8c19586598246166e00b90228657184c15183ff000a30145fa8bf11fd2113404b845111b20d945fd83d50fd50a8e3908ed9000a000422e84d311b2005c1b28f0d17f62fd45fe8bf117e600941ea8097008a1d8443987a520063f0207ec0fd0546424432b8f41179603f415190910cae3d04848865885470a8c07e830f000a1c84153859b1e820cac18780fd05460a9c2cd8f41179603f4153830f0546166c7a086df0da60b443e9866118fe111c2248405190519868228c171e823ec43308bbf00fa1ddc43187a90ee621cc3e0876b03fe098c799868f219a3d0c0eb840300060674154805b17aa086c5ce47d39ebe1f4a2cdc0050002301432b8bf517fe2ff45f884490b36056464d8fb317a1166e04b80050e4601f43b987770ef221cc431884b0ec21f043d4881f0b362f441548ba303a61a3c0cd8c448b37025c00280010e46166c00a81fb03fa2ee40ff808104c203a4076832917da3ffc600459b800a00047d98c0301a6035415084c309c2074c2cd8c010006147c02242a381fa0a8c8488f870cad19663088f2b0cbe2f3a308cf8f17d50c2e6328f2718950a8e1d580fd000a0a8c7a0830b193611547d5430b81fa0a8c39087230002048c00a86d31e820eac36e830b204203f41518f41177e03f418782a705463d0439087230002048c05786df0da60b4460b83ab1f2e184432c904503fe0eac36986db0c6a304479986151fae0c1c5d14659a1762f6c6178fa68c230a8c7a08c1707563e5c5db8fa50fa606847f68f4286171c8c0448fb885470eac36986db0c6a00146028ffd17e103f6002800108ae03f4151825708022ff42a58f64854703f422b830f000a1c841518f4106160cae0ac814f19363a845e9430b861e115c07e82a31e822efc22b8721000219642d9830f01fa0a8c7a087230246005c185869d16d211ec1e4430b88ae1c8400086590b6e130c18780fd05463d047b28c170e46048c3088253015e184c3078faf1f8206843d6830b10461e141958be517930aa4066432b8dbe1b4c168830f0e421cb4202832b191119865ed80df17851966187845701fa0a8c7a08bbf061e115c07e82a31e8200047b28c170e421c8c091861104a6005c3098faf16d2198432c8bca96d32f8c06f8bc88cc31b4c36e90148cb30684185844717d2037c5e646118002152e04587311f690a8e309800500021c845ff8bfd17e20a8c2db84e909b62f440738c0085470014000861117e6068432c866117ea025c5b487210e46326c6018f151e8601f418587770d3a218c35487a91e623cdc10181eb0df20a8c53f854b0a8a3a0a07ec45700021cc407e8f651f5a095c0458fb5815602840a34fad88ae0eac07e8f411f560c3c60b903b04a62edc5e54fab800a000439086d30dba05640a78c9b17a616dc2d98f2f8b9a13d260bc001012a025c7da9018976f0d7422286131e8201f43ba877710ea218c3a587a90fe62edc5dfcbd701be2efa5dbc7210e46000409180af1e8206840068021176e2f761548f368fe73d047d740fd88ae) (ReplayFast.packedGroup 6 0x308463a8bb28e971c843918a57137a0cbc1028ba08e931c843918c0f175231a4094854f11a119863908c4b174e302c62c8129065e153c470465780021c843918b85170e2dfc75282e31919195601781988a931cbc11587210e462ea45d9854f137a0d5e613800d80620662004c0010dbe1b4c39186dd001202140a4800d17f22ffc5be8bf104823cec87a8c05211a085c0fc81fd08922fbc5cf81ff002200a41ab8053012244445f6859302c23afc1688bd1180213cc15484c7147d0d5e0008b7d083a3a6c5fd400d801200340008b8b00fe1b7c837433180623b7205bc02f1db9003605b800d000240745c840b79e760a9c0068009010a1cc436f86d30e460cc416880b702ca0d5c846821703fa050c3a480010e422e0c5bd8b9716fe2e045bb82a9089200a409480911fba100c45f4357801202dc0b283311e76003403f83e907ca0d8436f86d305a21cc40a1835705c6197c3918c4918462ed45f582a9080f04a445b4357986e2e9c5ec8c0b055204a446340b78dbe1b4c19882d11e7600341d58009010a1c8c05b81fd0e920696000872117062dec7528b72816f02dc17181a50a9102de61b8bd9055202da198cf3b001a0eac004807f010a1c8c0b0816f06620f947ea8407002200bc0fe8356880f01fc025435786ae101c84545498e421c8c50984078cbe301a1abcba718162d9462c433180021cc47528b9516fe422c5c2821702862d945bb430f85521c8c61540f780fe00047a38b8480bb0004752908b170900360048149010e0aac7cb82a701ee31f461e854d18f6414c1ae8615061e2f7c05a865f189e01748468c2d005200343a588750eea1fb403e8fbb01223e82187cc3d010e0aac2a68c7b0c2a1b4c36d86350e621c840638161224230542a7865f189e017410b81290286246a07bc6d30012021c15586db0c6a1b7c07b8c4319323fb432b8087055632647f686d30db618d4398872102c242945a982e301f631544928217028503de004808705560a9c36986db0c6a3e5c0a4807f010a1cc436f8723080e0b4407b8165061e0d5c0f4908d042e07e40fe814303fe066c2a4866118822f5c6048655184a0d7405a812900520244006833100ad19861548be317a62e7430a80911e85152600086610a922e0a330c54900022e3c5bb8b7f0c2a04a4462435786ae198432f8c36861f1b4c36d8635000215245cb40f78012021c155807f010a1c8c18780f700f20b7c0fe465785a23e621abc65f06ad0fa600083e91709101e004808705560214391816f01ee0c3c203807980f23162004c009048e1aac32b4749814a00441f5804a8d5702b434ac4530115101e20381fc8caf1c8c004824703fa3cec20380f7099f02b407a4407814a0b7a07bc6d30db618d4000872117062e5c5c78ea501ed0cc6794876e85bf004402340539fb6016a004c00900a643d40aa8c7d0a96313a029c05317f20b7c64d405385be2eb2004c0091e7643d4267869517821b7c36982d10e460b8c0298c4306622f92029c6df0da60b4400283ab07d2029402986570552197c5f541a5a116153c63b82a9188d014e17187210e46284c202854f0c22197c20380b5189232740d281a10b6e130c0f680cd0f061e0442588630ea61ed43c6800d03de040400e805303fe04940358bb48d2b133c79d8bc10da63cec36d8635099e43d436f800905a21c8c171869518862f9464c8fed0552285a34ac4cf1e7643d4004830f07d2115405287210da61b742d985b709ea14ac02746618552184232bc65f18910fa600083e8899f3cec87a86df0da60024168800500021c845c28c4f18aa30dc5ec8c5b014a0aa42248357075602dc22f85b7098607b475083e5181602445d38361805e012a05bc721016e29021abc6db0da6314c31a8fa9149105ce36f86d305a20004390872317062dec5c58ea5187d00260048f3b099e029432b817306ae3f8c75d417380123cec32b84cf000a2f047d983ab21ea198432f8c1d190a4344845836107ca01f40b98091176119867d983ab180e422a32cc35f1d750d5e36f86d306ad195e26786d30db618d40528548861f197c1878c9c8a97197c2a645498d8e0fec3268f130095133e0008b9107d3197c5cb4357868a0b241ab80d286bf3f4c0cc4357801e0662195c54f00021c843918f2d17150c3e2a7908a80131c8479d80091d4200045c280a517e6316480d807881fb315462d84490e421ddc3bc886310961fbc40f830f01fa3162187c001170a315462d844917e6153c03c85990b3a16e42848eb518ae0fa47ea42a398b2114c03cc6db0da6314c31a8fa92185002662a8f3b18b611240008b85014a2fcc0028c0b00f2002403e80911e8e2e9a0b9c02f1d55002662d84490e421ddc43187ef001203f67d985b718a6130c1ae8fa9077100263bc884b103e1dd443a878b18b611240008b85014a30dc62c854f06be040c0b980090ff501e636d86d3175e11542298fa918b218d4861403d805e3ac2002c005047a08ec61e40059f26313a000c0fd0cc203f400087210e460a8c0028f410246005c20c808908b63fbc195400585460c3c01e807500f203f400280010e421c8c5f88bf506ae2fcc1288323064e07f419482a100322f9c20c4357861e00145fa8bf10e420a8c76c83ff01fa1b6c36983571e7218d47f48f7d127e3d2c7bc4357807a01d403c80fd0002)) (q (ReplayFast.packedGroup 6 0xab46218c65183a0cbc04c809b192e05bc168835f17c90ab615280850e5a00241a980f70dbe1b4c391830f0b2605bc16882ad03f20d5c1858c0917a60aa44ab430b83fe1b7c36982d11912184c0aa830b065e02642028f3286171b7c36982d1191215443918c3916de42ec510832d1d0e286464480fb118e01a451742ad8dbe1b4c168872d06a6184c185832b055a302a195cc8902aa0cbc04c84050c2201f43bc884b0faa0cac32f8c3706bf0aa4510432b82aa312462d82a922090c3e396800906a603dc2038c0f18fe0cac63442a58e5a00241a980f70c2605540008721054a2e446328c99183a0cbc04c809b192e0c3c02884550b661d2c3ce884b0ef23e8c03e430f983a1cc45d8814302e5026e0008b91183a055439887210e46434403e8ab714c21dcc07d887311ce1e647e981430302026c2de8ebd19290a96396800906a603dc187835f080e19841528001007a2dfa152c61302aa0004390832f01320a946248b83200a11542d9874b21321e72152c099065e055439082a5089201f43b988730f321d3422a874b0b651d360aa8099089201f43bb88630fde000439084550b6e130c0f68b7b1f663ef45c742a581320cbc0aa80010e422e5c22a85b30b6e130c3a5879b0f3a218c42587810ef201f422282a5016a2f223a5c5b9013600bc0c081250fa601b2330c5930c260554398872102860d5c04485b30b6e16e426186611812308c79e8ba1012601f40f6877717a6218c7d987ef1f7a3062330c155065e02643a58ba5025219823a5c1550cc204a45da844903da01f45ce87771fce218c1ae86150fde0ee2330c7210e99101e396800906a603dc203803d00021c845bf8ea52169101e39683530e62050c20387310286308481590d6880f0cbc2038449065605cc5d944078e4232745da854f025223821afc72d06a6184c61c8c0f18fe31ac1958c690ea605543908ba9012201f43bb88630fde0d5c04485b7098607b45ed8fb31f7d0d5e39787231eea07e2195c61302aa1c842a78ab702fe05f42cc807d20d2207a187c00901ee096c33083e9061e026c07a430f801203dc396835306161cc439787230456050c18787550cc21cb400483530c261c8422a85b30b721d2a187cc0b223e2e9a0b9c12911cd03de187872f001203dc129872303f207f40d4822f02e602740cd86130dbe1b4c04381610d4e1a8c168860f080e05940b0800117063a945bd90cd03aa0aa4828430f8e5e002407b82530e4607e40fe81a9045e05cc04e903282e7002407b82530e4607f40cd801102e601fc04386a70d460c3c1af800117062dfc7c5832f16e10c3e008800106be2e1a0b9c72f04a61c8c0fc81fd035208bc00881ff18e2184c0aa81731d6200045bf8f8b065e3cca0b9c001170e026c81940f780121b7c369832b01ee310c62a817302c20b441878be482e731540d08c65183a0cbc04c8b7081ef0cac04380850d461a9c03f80090dbe1b4c07b816102ca0b440f78357080e05ca1abc16502c2183c3098c3718b22f642a782a9219a41440eb41ef801207bc2a4804883df1cbc11586df0da60b440008721170a312c61b8c5917b2153c1548357136d03de1958087010a1a8c353807f00121b7c369872d06a619840b782d103de03dc171840700021c8c5c18b8716fe2dec19782a91421101e017835e83df1cb400483530dbe1b4c1958087010a1a9c330816f05a23224307861302aa1cc439787230456050c3a782e3080e07bc3aacc0918ea2e920f7cfc103421eb43d4882310c61dec3d981ef080a0814814807c880f1b7c36982d10e4630e460790bb080e2ea23a7c613189630dc6058bd9065e0264154875486bf18fc025432b801200041958b9118aa0b8c1af865518aa3194397872304562ec410289c486bf31541718c650e5a0d4c60e832f0e462982195c0090e421d3c750835f0092152432a87211d4200041958b948a930b8c004861302aa1c84397872304561e0c2a48205012626f42a78405188e01f40d090b68f07000439087231d4a322c5bb404985c602ac3908ea100021cbc39186dd170e31a42a7800d045230a44de8209175200bc03780491d363afc7838bc318c2319c2558a6e86bf1c84750861302aa00045c28c4b18b2111c2a7865500022e143908ea118b202ac5d3809300fa1de4425881f06be064c2dc85db0b2e315c26184c7098a2f6462980d5002e3a5a3a7c4570012184c0aa87210e5a1c8c1a9874f186e30e460482e3065e026452b84050a9e01f462387730b6621cc2dc8799220606023a7c72d00120d4c22b86130e4219842d985b70b72130c3a5874f05c61e0c01e87b48fa711bc02547b58b960004390872316fe2e4c7c5832f14ae100c2028a5103da10e42378b7b171a293c7d983d3171d1e0e00486610c261cb41a984570e4216cc2dc874b0ea7000401e8b868e9f000401e8b848e970554398872f0456050c3a782e303421d4c3a587831742081404981ef080a3dba3c1c78305c61d2c398872f0e460cbc88a8c27080600c4528878b9d3611023c1c0010e462dfc63a8b768ea70b8c00087210e462e1c6078ba9014e0244094889f11a2082420184051fba009c5de474f82aa1c846258ba7181604a4049832f0e9b0604470879d080a42623a4c77900f91986396800906a6195c01e87310e5e1c8c11581430cc20b8c3a4874b0a9e) (q (ReplayFast.packedGroup 6 0x5c45e88c7716ce3d9c5e9825d060a1cc43908217041e050c5ce80110252009c47088d111f20be4210841f1d2500be79d8610804f1cc4397878a801300bc00480010e421c8c024815f0246003c0cc8b911716057c7b281251eb63d040008721170e2dec8088b7716f208dc0ac802700f2015c3b688750eea01f42238ea1172901e600081ff040a41145c240498012012404d8731008e3ac403f807880933d040008b7b16fe03745bc402f805e09240048f410e421b7c36987230092057c0548123002a41d41658345210d012605b80a50092002205bc02f212202da017c0090e421c8c017815f02460054082820f8e46424a082c009005e1c84391815f0246003c08241a580022e22082c0a9008e02de0008b9100bb2e1432f8f3b172d00be004802f000201745c5409b8e621c84391906c80f3051c7b2402f80123d0436f86d305a200bc02ec0a500931cc43908723008e3d1c007906a805f3d04000872117062e445bf8b7b0482053c1548f3b172e112432f8b85208a423410b81ff17022ddc048802900a6100c5204009801242440248bff21ea01e45fe8445013601745fa8bf917ee00045be80a321222fcc11e800d008e2fbc007801d005e00cc1008173173e2fec5e88093083a0564029405d97f22fb45fa832f0e5a0d4c0008b7d206e2fd48488bf30e5e2fbc1148201125d012602e8009016e012462f80011716028c8488c4f18fa1cc4397800d008e30b4114802f1fa600cc1008bc71756041463c404980022e2c05190910e5e012202ec0b700ba1b7c006829c82e7058415f80d280bb02dc00490910e423a8402e4105888204bc20e88a48093003402480a9049209e4082801103c218fc02741058152011a05bc009212202dc63e8c4f0a96095c81e40b78e5a026c1a9800921221c8c05b8c65183a31541978f94816f002404d872d06a602dc08281a502e507be0d381ce82e7029c396835321221f0c6258c5b18160cbc0f783e506c205cc60541efa122312c605832f03de316422a80990892029c0aa87210da61b7403e877310e61e64107802f0e9616b42d9816f1d7a13d2107cc4b18160cbc0b9c731028605cc5d341ef8e423f92082c00901361cb41a980b702aa42443e1825700f2115c35186a9020a0696171900d0e621c843978723005e3f4c019902b0882234420188ca820b312c60582e101320aba05bd0910cae0fa412b84632075026e0048001016e026c5c840b79e76002404d80b681fb0efc27a40b7a1220fa204dc0a5049242443978331016e08b4862407988c21002024cf470459002603c804900122fd40008b7d0e5e00341078bef17e608a453b407980922fc45ff800917f2184c5fa872d0e460d4c5f6814f065e026403c90f5180a112403e877310e61f0479990e903fe1a3c86e81fa80f32fe45f88079080a321a03cc099029e026c3548078813702640a782ae80f3115c351869d04a6183c869404980121c840248c7d00f23a84640854f00022e2c006820f18be30b4390872f189e08a4100893880f301240048c7d00f215340008b8b0cbe313c053872f0e460fec7ce804b002200bc11781fa80f3317c60a8099187a08d40008b8b0e4601e423180a707f603dc616819d0136111463d81050d5203f404286a70c1e07543d288730f82098c0ff82011865026e0008b8b014e03dc616819d08c602640a582351e86196c04d40fd8e4203f42d9410588c61c843518ea7010a03f63e48fb301ca2f7a04dcc4f00022e2c0538099029608d403e809b013208d40008b8b21f603de018804a81371ddc43187a908c6026a03ccc1502963204223810518be026411a807d0eee218c3d486b7189e115c62f823500f1026e11a86a900f31a743078fc080931c8404d8ea10136002400080491722083c0008b91001a0692024c0fd013603dc0048001054a012403c81ef172a083e0518723001a0a8c02341ef8892184c0aa86df0da6153c64482d102c2196400081ef013a06440cb81250b722de42cc80b3104a040c3ec879283df0d5c808808100fa065c3bc85b91096207c2cc4079801203dc04d80fd054a083c04d80fd0dbe1b4c2a78c8900f20584168404983de0122152c61302aa000436f86d3172e312464e80a321a2153c644800d05420b4461a81611d7606740cb812503a616e43d688230f2220840818597015e133207ec09b01ee0024309815500020ca407e8b9118ca325c00690d118620a9401e8bb0834b30c4632872f0e46315411482e321bd03f63968009069e026c07b80fd055a0ca416f865505a606940b086df0e46034c00a81fb04360a7216fc44903de184c0aa872f0e460d5c04080850616003411782df03f50c2e0008ea5172a404403e877910961f5440f830d0b3a0a8426180d903490ab60f783290c2605540008b97193a003486882ad007a2ed2156cc35054b024c1068f3283df00043918b87014600340f782a3802200bc84b81fa83df00040238b8681fb01e4004809b0dbe1b4c397807f02c2060c16881ef034a00341148fd880f3002407b809b00920a9404d844900f2027407b800904b6022c32f82a280f3002404d804901ee184c0aa800103de15245d38b8500f2024c051845301fa01f2152c0010e421cbc3918b9718b642bc64e800d0a9e08a461a8201137901260248c4a813703dc00486130dbe1b4c3968353054a) (ReplayFast.packedGroup 6 0x25c61780590ede3fd407681d51b5530be0768d2e8813153c2044c2d849609d2615c7930cc130a6128808a984f09540ef40b1816202d46854c25817e048a611c039003530862f78c1d8e0a1b9a60cc23d03420aa47aa81d8982f1834342868700e530560b380b901b52fa622c8be8982305a417682510639303e1768ee89817088c13ec09f00dd09de13e808104ed3026188828b05dd301e2c78c0580d2051a601c24b064d300642e835497ff23341808a5297fb1cfc39c4bfb8b0a1ce25fcc585171d2fde2c284b897eb127c2af4bf38da61ce25f8c4991e0d2fbe0b18bed84a20c925f5c49909712fa61b583c897cf1e8c42343a98e761ce21d0c3a100260ea25f2c6570eb61ac25f1c0a100dd2f8601b843106ca0e8a5efc6e30c192f6e3c4866097b31cf439c4bd78ad217025eac57f093212ea367c807106a17dc36784ac97a7126425f4bd183920a725e7c28505392f3638384f897971c1c1654bc987262f1e24b84bc978b195c3bc86669787125c25d47b98eda1ee25e0c3990c192efe3a08738977b1d140c6835097730c14178477b8ef619825dbc8290b7d2ed6089855e90132024257432384a20c8a5d9c7430e712ec61cc84be975f17b42f5801a975b12642ae4b8d8ad62e325d5d08106692ea60c5818501152e9e838870a974b0a141774ba1835207da5cfc869108d2e762aa8819172f21a43854b9588aa2e4e240808a972317943334b8f8e8a1ce25c6c4930aad2e2e224879c971302740454b878b02158a1efc36307be0f1a5c2c03700d92e0e5c2815317052e165c28d9d02b6377a5c2c15902aa05746cf4b8382ae05546e14b8187663dfc0224b7f82ca02ac07a4b7d89a21efc76780cc96f708dc197905d00ba0c225bcc589028d2dde5bb8e3507b238c25bbc3d507ae38ca5b9c4570d412dc605c82a48b5316a424f855c96df059c05c811a96d31a2422045598ab239ca5b3c0bf050a046a1f8c0a500660fc25b2c16701a52d4e24f857d0b3e1572537c1cf050e0a62421c36309d2210a52bc2790112121a50bc3f9009d1aee0b885b48c5f093435d462b8c5618bc3734a138be61b9a0ccca1301be0662509cd6301ce365a508c58d0e7126f61b7836d0dcd26de21d813d00d924e61b383a292370d2c39c48e188a60f22468c49709710d1e1a38738918b0a0c14b48bf814a22961fd804e910b09e43a18350910702b4843488185ba0c9a43fc5d1032d21f60b780d290f7093435c827890f302140c846c98d921b0439c46bb8d7609ea43bc089090921d62a1810690e71a0439c486b8b161ce2431c2e302aa0402430c315011521761258171099d21663408e88909305c4424484f8a4e125c783484d82da324a425c367074d212612c8eb89087117c1e348419cce113c732483f8c021b9a41cc58b097520de38e82da9063114c1e3482f88a61212412c6c30d7a1ce2411c08100fe0c8a112c2250e7120861698326903f00641d2481b835a073a409c2590d49203626e80d890070b7418e47ed8fda034a400c35907651fee3cc86d08ff3058c0c847f787ca03da3f9c06f0b1e05023f7c25906451fb605d82988fcf028421c806e8fc70d8c1d347e18156064a3ecc6d10f320cd21b3c36906ce1b9a3ebc0ab09091f56249837909591f4e27082cf87ce0f32163c2c70db20b3a3e4cfc7076502460488fdc8f8708dc874459d889e16720f6c24103d91efe2238fba8f6b163c76d47b38e463b822fdc6eb0bf512c637684b0895f1bb4257470d8dd21c32388c6e90e2112b637684ac8f5b0bfc73445fd8dd617f22fbc6eb0bed17e637585f88f5321ac43047a590d6204a3d1c86b106d196e43d865a8f43218c3d1479d90e644223cdc8730ff11e663f187e08f2f1f8c3df47878fc61e1a3c9c831105d1e2e418881a8f1320c440647839062200a3c0c8310fed1dee41887968ef32164424477790b221023bac85910011dce42c88388c7f221431f476d910a210a3aec885107d1d563ec884e8ea7208c426474f9096207a3a6c84b0f391d2e43a87e68e5721d43d046d191061caa330c8810e55196e43c872a8cb321dc395465790fe1caa32ac87d0e5518fe42e86d08c270b8c0aa823d061118462c68efc8b2f1bfc3ae456581563ab2178c72305e1157e390855e8ac31c842b045638e42158a2aec7210ab90bde39182f685df1c8c17745518e421592013c3ff004d15360aa8c9a8a970004803454986d63b12265c0311d5510860008b96883f00045ca440780022e4a202c001172110060008b8e87d300045c6436180022e1a1afc00117090d5e0008b82866300045c0432d80022dfa195c00116f50c3e0008b78861700045bb42e180022df216fc00117150abe21e85dc855b1d1473d42a582c2034a151c6890451098611b8099065e098210bc5d11d6d083e2ed8194833303b46e441058d6e040e2ed848a816f05942e68192813717440ca407d8b9a065203cc0ab090d017641187d6809342a43d6402f8e6a0d3a013c0090dbe1b4c0138f410995009e7c4802700121c8c125833b064605c403f8f6720c63fcc017908d042e3d3410781ff0022011c0008b7d16fe3a945c08b77016a00a4094809100ae040c3b588730f1100be391800904960cec191807f005e09d47a3872f066208b2017c00100b9009e0049063005e0004004906316f61c8c125833b0646)))) (q (q (ReplayFast.packedGroup 6 0x3f761be8ee49fb718d432083c69fb318d43284fd7872218327eac39d039618327e9c15f01153f460bd8c2a9f932f9c2fc4fc5848e09ea56cc8670e1504de0bd813689fb144428984fd15b12f1633685e517893f0e2838ba69b0f14846c34f5381263d4a60cc1591831316622a8c5896fb056c5be4fc1847a42aa6eec66d1bb93bce17e8ef280b700a402d4d9b82ae366a6b1c66d1ac531260568c488b9b05942e64fbf815a43127dec23d213d1f0e04c87c28b3b05742ce423f847e405a649c58519253ebe2c18fae856b06c415a4e6582d639927ddc24d2159391e3a18e469f73058406a4d2f8cd634ba5dac58317692d9605c8b64936f02744db4fb58e421c8c0908017023e021c20c816900113a3e3748e8e99671cf4659455982d615627d9c415082612641b284be9f6318543ab4faf822615827d6c45f09b60f7a7d5c2ed06a53ea614582c89f4b14cc38f4fa38a4e12e27d0c24903c90ad615a81e29f33069c0f14b9f973e1c2a010c33d0041393e14282f08eaf393c3ab4f9788c63e560b885b29b2f06846cb4bff97fe0be417e88dc9f27245417e8a7c9a7315ac69c4ddd86fe17f26ebc66b0cde19b45874d398af215dc47c4c7998f23772634cd3918d2375a7c7c58509753e2e383870507953e1e3478ae692eb0dfc1be89749f0b067412081d29f0706a40e74f7f8afa12642af4ef38ade3bca7bec5f100353dde1b188309eeb18846d74ee7835e3b9a7b7c0a3142d399622d8e649ecb16243a08ea48d3f05b4192469d8d3a022434f4f5f849207827adc72b0f4d3d5601b806a9e8f140c284850f164d3cf633c85f69e6f19e47404db58c2a36d23d0c58f028d1dbe3b787a1037d3cc63048f2d85060a72795c58b097d3ca62b5849309593b86433856b09263b82793c19d1b913c5638e8652985730ac2e24f138b96150c2d74f078b9616d277ac33b06493ba621d88249dc3201c2564d398266049c69c4edd8d0a3a2276dc6d70dca0b422e9c5d90ba61ce276ac25f05fe0ce2769c70705a13b3e37084be9d8b150429f8ebd8b163aee24b84be9d73181c3294eb79d16163c25f405b841a016a75ac86d0e213ac62e988249d5b07ac1724eab8de61c2a753c23b1f813a96341873894ef29dc1af4e9b804e101274bc70b0c7f18fc4324e938bca19b42fc4e878dc21b5427a4e838ca619442f4860c9cd31d0c6bb4dd58b162f0a69bcd371baa04bc6a14d378266049c69b4e67892e162c5d84e658ab616ca667c33d032d32be2c684be994715fc39c4ca1994232c464f8129195d32866508ca3025e333a650c133024e3282727c00b00062e02723c26f06a938ce34387389c6312442564e2599de03946624e0581ba33126bacd7501c603a46af4d759aea037c6d04ddf9c8e18547274dd18d0e07246e6cbdf052d372611a8f428eaf1d5c0ea4dc3833a36d612181d487eb00cc1fa4db3802600646d8ce6f097936be23083c89b57021c04181969b3f020c04086a69b3b06cc0ef4d9b8a9e041a05ac153016a03321b9c3730dcd365e11d81d89b0f05fc6c2cbab0e21360e06a82d09aef1c8c39c4d6b892e35a638386e69acf126c1d24d6386fa35762f285f69ab7058c6144d538ce615c4288837d0d9d351639b81409a7f108c3c1883a9a670a2414e4d2f8d1e179c3314d038d1201a41154ccd870e0e5c00d4cc9806e01ca661ce031c1e197c70a4c818af2031464046f98df2179c7414cbf8a5e31d265dcc2b0b8132ce2968c74993b1e242564c9b8cfe1ce264cc4031cd5325e3c985c4992b35d46b481291a2d324e29884b8991b05e429085c499171cdc11540fd8e0603f261cc5851871321e34b875320b93216372829c990717942fc46fb8df63bd2640c4910a0612ba63fc1eb080638946d782a91c0931f632b875b0d5931ee3b985f690af215c32b4c6f8dc60a72635cc6b18dd31de37a8c7698f336340978d5298d731ac6bb812f1a7d31be6378dd098ef0ac4385875f8ebe21c263ac6ff0e3d2026404865497b72f6c2564c718dd22e9a637cd6b026634ca635c12702523462634c12f1a89319e12781af03c131961248f18931b00dc03741b7931a25fc1bd8976836b06d40db86e698c31b9c0db82f498bf39ac283859518b7205c41485c0846708cc82e4c598b6a01fc24445cd8b9a16d213ac0a9068a09d262bc4491f79315620984190b022fd2629c1630115313e2ed8538989711841e64c498d8e114c2434c47848e0854622c1a903e9310e2fe8c419cfe1c3261fc2ff06692ed624f8bb4987b162461cc525178530de01c884a8043008416d4c358dd230ce73882ff20e12fbe17f825f1d25008618f828517de0c7c3918163032e064429682f50272044c08782a5064a022411882550496096401085d109e106660cc8c3301be03b46e6865f1b6130ce61980e71ab6197c6b34c339b0a197c6cd4c319a42039c6844021854a065c39e81910b121ce437f852d024a174441283e309e6121c76c84a1083610dc1e4860f009e00846188cb3197e197c65d4c31985e03846618ccd0cbe3322617cd0719ce197c6814021804230bc06f8dad1b6a197c6d94c2f9aba039c6c34021812e00846178c311a3634446908d231a3e0f640ad84470fd530c604b801f00b21dbc7fa80e71b063f046c24c2f9ab6359c32f8d628043037c01080ed1b5606846d840218042) (ReplayFast.packedGroup 6 0x26cc88189e7161a2b8c594840306f2145c79488050f1203cc4379055169b39c452249e7a1b2440c577897d130e446c4ca46c393f6279c86687470d8643324f3d10313ce2ca44f389e913f62d745028abb05fe443a4f3d10315de27ec5a6910315de27ec69789e716122d5c55b8adf14020de428e82ff222231c2697c6ed22062bbc4fd90d91a5e446c54d8b1713de0bfc80b4d2f8dda2bac895901697cb03cc5f24b4d93c62ccc4f98ad5154a1ba417f905a93f727ec597c28515630b6414c49fb850a27ec866871b053127ee8818b2f16522cbc32190d322062bbc3768d2f13f62ac45a682ff0a1534be8818b2f1fc603cc586910d224e2b8a597c643220618e4697912120262cba697d1031fc603cc57786430c721bb46979123222934be37690d3225a44a458a89ef15360bfc697512f85aa3c0a896c6ed225644527f1c2851c9e1ecc7f1911d9d920b5488e51278a32449a895ca9105fe2782894c3790a22449e2018804a24b073414e5123956e0bfc5004e6da23200dc0a24d2f8cb21db432d88532246100c6978e6d127d448e7368932a2432a944f98e6d1661447e77382b905dd2cbe57b8b25165e2cc42018d2ea23b2fb40b18d44a22b434c330878b0cb6214c88e911f224239b488a51219536444c55b511f962a444c5aa511da23a27ca5f6c2f517da0bc288ec65b10a62cbc5528b310d1e214612f86ae8ebb1d74428506b88b6104a7f1c2f505e209447f14aefa0d62bba88dc493080614441bc84ad08461dd4405433984be0ce24f1c66f0ce2278a5f2cbe50f663b7c30680110e6e44660a08145013a01ba88bcb8d08062c5a88ac9ef1402444e2498e789fc73f8c0fb8b21802200641d14aef95de15cc2b48aec95df2bbc2b68b20a2231b345e25017a0d6436480b4c1d8bd2307280bc65b221e219c80b510fa0d62b8c5a7910d0a2e41ea4f3c66f0ce2279a4f4c66f0ce227a2886cb0d06f22b8a31fc6e90de2179c31f8f04a2173b6427751099652147456a51078a422ca27f5c5ed0bd643ba5f2c6e30bda3b7a593c45b0b69142e12f8be48a0b12445e244fd8a1613f47f58504900b15ac4024ae1a1d20bba285c50b220e2b82285cb19164e142c56851078a02145c56b4ae195c213fc59f4505963a141456951058dea1bc452442c7a0aa0c4408580d5058d440e87d839f071a0a1414e81c521dd44062aa8595176d43fe2f3868f0cc943f624e8e90a1f7163425f86e509361274748829ca1f33b7c0a081450022062403750f7a1ca0bc487ac163028143ce04f8278a1e343a417850efa1d2006c876c10f1dbd43ae287852315ad43a614882930035439e044808304f1406e76c8415203613e2872c141028a02740cb5023a0461102199c25f0665438632c88151cf143761b28412a1b319bc33889eea1af19c43358a0ca1ab16545db8e6aa1a719bc338866b13d9416e28f905aa1a306241a950cf892e14a425c42f3810a05c417950cd8d0a421a6c1c70105161f7617782f11dce042c0878d828f771eec3ee833306720c140ba82ef028e07a40288212866f0c140ba8336a1970d9420b41378aea04da85dc7232175432638285f10dcd430e77382eea1731b8436b90b8a17f0bfc82d4edf85ea3b7c17850bda17a15a42b98b089cd31a042c58e68a17b2c342b68b4ea15f147485785f8a1770a2c6b550b983b618d285bc377097d42d61bb8c40a15f39fc38550ad8dea3cda855c1f3045942a63788b12a14f1c0c37350a58cda19c445750678cda419a851c28b06320bba585cb0b0ae615d447e50a1a1422a5c2bd88e2a14315cc2ba88da96172c2c2bd891ea13f427c586857b1241427e2b98575120142762bf8499213300e425f4bb981e62ee284bcb250ada2bda7f1cfe303ed31063368c411ab9424e33d865aa1230df4847cc9d1ab942361be8d63193b327441d508b88a210527f1c5ed1fc5422633c837f1789421e3918e88a0d3114483450838ad615dc584508180720e9a83dc493178941be1bf86cea0db0bfc330506b8ad615dc2b88b00a0d311d420a50678ce22742831c1e917214106820883aa0b705fc6154bdb8e0a0b325e2c6ed17b51e0e01a8072884f0dfc33786ed0cc219545e287830f46109c1048ddc86e70dc41b950538cda414a82bc7a31bb94156145831105e1414e338866f13d5241e829905511ee15cc48350558aea15ec57750538aee15c42bc88faa0a300d4036417b82f61f62827c66f0cda2c2a824c0a100d94116337866d11f941063c484b0a07f1144209503d86d61164209503b956e39ac557503985160c6c1774ffd89263ff281ac5e50cda40c676385f8a0531c0c31a50279cde12ea810c17911c9407604383248737162c1cd84bea037021c0694fc38de63f0a804c085010e40225dbc817176d40663398ffaa02f144c388501588e6022a5c8c66d1721404e3b68850a01f122c05581429ffb179c378885f1ff9402e3c4883aa01307f400c8418973f1bc45cf8d2ea00f1b8436a84eea00b059c05c811ca00702ac2454fff88ba1a8a7fec8670e193fee32d8ff790ce1c427f9c8451fe3214c3564fed815a09ea7f5c5070a3a2b327f4c4a30dcd20162498b8d100a12b25e6c4a3019e2f327f3c6cf10cd170e2e18827902a209a387c0c50e1d3f960428196908f1a3c59747a9875e185a333c7a9108e199a7f1c1a90c19)) (q (ReplayFast.packedGroup 6 0x10342d181851f5e050c1ff805117221ee410942039562080a219c2d906a1080e10184330ad62652219c20b0b121c8c101872920aa207410585890e462f64219905514022c9455b8b5504be11bc56f8d630f461eea219c11308660bc418c831b0819080e59787230416162482a881d0a12080c4ca84a988de2b045068ae905fe4052101c9950926082c84884a90dfa080c65dc46f13c1080e101846f15cd12a64ca8543041612a4079846f092642444f08493212211bc24986eb15222e343c58c998aae41fc3684509965e1422591c0830b6d168608982f106260c5420645098e46082c2c49055103a16846c1830506320c6c2068ab7140214245aa45a184161c8c2c48bd90866168455b4b0789222ce22d0ca0105fe1bac14e81bb2069103610581131dda022c20685a11f5d2bd6583856b0ada2bd2583cb230aee2c1a282cb370a0a2c1a19bc2f1066e0502101c68f04052cee23b846701151eb62878b3a8417082c3d64c5b8e46044c24f83331dbe0bd438381b4987f1ba47e1420b850a082a604c6c320352fbe3a18ef106a92f0e2b690e096bf1c0c37385ef8bde3df25a4d0c900352bbe1c484be8417082c4d246ef892e2f0c25f85270ccb00e41d286118032073a2fcc6650bf10cce0898bb50b562fb2105c61106660a743d980f30226082c4d089fb03761634391866d1336125c25f83770072073c0d686ef188527ee28389fa956b149c5e14a4b8072206a4ffcab505fe27fa308c66d132a082c2898772858f0a142a982c68623044c72787b314963b22105c20b13650b1e604831105a63b9c3088707058d214e3a1885a8a170bfc33d86eb0a151e6e3cd876a8ee72f3c357c1bb15dd19963b98eb48cb306ec3584207a0fe2d22101c67b0dd6080c32d8659206a214c3b686af04021992101c20310a620d44228c83040e1992577caef0e212d263758cba95df39fc6414a098e16219c4fcc83520fe320a42dc681210d201616d82988ff70bfc3fd8c3e8d630b6c76446118516430c7d4420b841626922e0c66d06fa14648474553802a43b2284c6eb17dd109e16a829885270a4c76f43398b1e4152105cb2f066626ac10583330d62414c19c88050a12261c308828513f218442b486eb05fe26c4324905b15aa100c21345098dd6154c2b4817f1336165428485c11052205c64c45538ad22bfc4f785950aa5206683f8ddc900b216c4d0455382fe14244024339850a1ac442d8c5b06721ac442d828515362abc20184950b2a40ec14c881905aa1e947758a208673216c55b420b8dd60ccc358905310b6154c105861115de184414286eb06722d7c4f789f9941227ca105c3330d62414c42d90bd1d0a082c4f789f90806142486a420b8d520bfc5a480f30416393a742cb3914020bfc0bf85091855154e142855318b7184454d8ab7154a282628a87788aa72a6c5578ab7092a100c2ca85090aa51ac635887ad866626aa358c58f0e46415435889b084170c145f742038bca1abc101820b1f921992368c2ff0dd61b443cb87ad0cbe215a358c85b0b1e0ccc3919055103a1ac44b98a09128a15a43758b5f85fe196c3ed906c94131bac19cca0102fe0bfc3088b250ae2196c3ed8338903b19ac338866d140d1ac680b80f30e46163c82a885b06661ac455e8b5f14122d145a882ff0aaa20743cc906c8d63405c079885b0d6227e450089d70a1215a42aa859502fe316a358c6eb0e46163c82a90631d0a2d242b48b5502fe097c3584b498cb619643ed8815169241b60bf833896932d542aa8b489d0b2adc55785691d0a1552831c72905fe2adc55785092201405e1429016a0af10f439c50558d020ea280bc58f21ed19962f2866498c31c8c6308ede9d8f3b1c6ae485b8b06044c14290f68867160c08982851c9e2fb417981630ac210cc0a146b190b61ac280ac37d20f53fc605181469aa7354c7f8501388ca4052805c403084532ee82b8654900b0bfc65d477988060dfc7948805101603cc3bc906305e93fae2c684c1053a00e41b383a49fc71444848450586fe1412254c7231dbe0bd400a8019095206d25f2d00b0bf92e761bf908e972f13cc27a845f0b652b3628f850915992b5e28c850315ad2e36338906c86670ccc0898285176d292e2c18113067e0cf46a28d7693f71bcc5ce4855810e12122dfc4a11d21122605e80d68777021c2444333934a16fc4fd847113f616fc86683330e12440c3a389a1132a435c342863b07220eec28989ad0de21a3c5cb88550d590eee14291251fd6292c30688190f66071407990ef0aaa2e345a483ff09420eec1ba49fb8b7e19144d0910315de0ccc2df899513f62f944c3851308062e7c31d89ac97cb0a1458a8a4b1032444c0798bb78f660a72525c8691d1e41dc52549fb8a26434c14286e913f6261c28986e908062e7c31d8abf217e282a4fdd0d3162a283456082ff0cb241ec40a837717ca444a199c3331341215e12f82ff10ad279e12f896a8667269419989b28aa715a45db855286672cbc2df8333219a191c2388746866715a42df910321b2279c5618a0f16660bfc37686590da220543cc911701e6393c322830506662d8a4f3c6470b7d1b0e22d84148b7f26844fd86c31366279c4d290cd0e8625f428e86510e220a148928feb0ad21c8c43787930b7e165414e899b038a1c0c8778d2f89421b9a4f3c9fb0d86) (q (ReplayFast.packedGroup 6 0xbfc5304ee19b060a62769c705176a1b9a75ac363003530ce1b18d82943307ac37481ff21b228645408b2518653a164ab8967060e25ca73fc52121d5298e28e8a629cd30b346eec0bd0dcd372e0f58a889b832e443f34d998e0e3fa2505c9c5141e27cc5008a0b13720a043748ffc9b070a1c144801a99770e345a34c99938a281450789d721b20be45928c838dd244145d34bb5851a2ed23f3c0370fcd316e04383c8977f13643734bb78b4214425dac28f00352e4e22a8484972307245604b6384ae07825aacf0b001112b636684ac969f15cc2e24b479a660a74143801a965f2c342018b4e964b15c42b98af6960b19bc88d4afd8e0e128c14786e695eb16348134ad38b122efa566c5110a364422561cf970b6616b40b78ed295830a7c14e828305b52ac60e4822e953b2a4454d8379154914465758b330a222d72506cac3157e2a9455b8ee11e0928266e080df19ed27fe28a8acc93fb04f439c49e785f20b9a4f0ca6914fa3b9453a49db8b122f6243ec28f059121860b285b490b7048c09f483d817613d2419c6f313352066253855e81a3169c06884f88ff719d463847b98de61bc45a3479783921832284c31310c1109e2c48b8e84db017c136822a83d3109c28c81e8884f2a742868a8a85e7420c84b41e98a062a320c2c18503d2082c2c484fb0e8a06342ef82f30416063423b84750e8a109c1a98ba5048e09e2213c313167507a61058509041611bc0f4828b084e194a368c51b132907a6105850903d1168628d852313b51516291851b15a90cde1be8ec683d307a4368876c84230a1414c41e9830a16843dc87dd04160a1414e8337174a07a40dd8545103a061410889e10a3227ca108c6eb190620f43d18797132a084432a851922551eee3fd87ba8fbb1f743fdc5190a062b6a3eecad50a1a2c7a3ddcb1d0a1a2b4a3dcc46f04151ea65d08ba48ee713d443e84ee8aa7020403f832486230d8c1e542c788da2e4a101c5e50cc506160c2820b0b121c8c142829d058e06343a28739028e080c0c68e690f51080e101868a858f082c163874110b60c4482987728623061410582c70e82216c391828506223e3c36b847b1fd50c461428185058e0c44105874110b6414c14e85890a62154c33284be8aa7082c61e8285053a1ecc089874110b61ea421386d70fba0c142a98ac28f5316240a380350b121de65f181468aa71bac0ba8b57141e2c5c2b687fa86231c8c105874110b60a1414c85531f1e1b5c7f5864905b50b1e163820b030a30f4142829d0f66042c2d0872306221de47c786d70fba3fac18c846a8ef3082c2988ed68bb3100c57e43118416061461e85a1050a0a743d9810b06223e3c36b87dd06322cea188c20b0bb20b1e391820b0b12061439c868b06220b1c142829d0f66042c80045a18416168439e876d850a20122d0c20b0b121c8c39c868b06220a1414c820b0aa714cc16d4311886e1302163c203028d081e882870a830b0a141058207062206144ca89a10ef21d1442d8986830b0c44103820b0b121c8c3a28739030a1a2c4ca82c70416154c520856b092619b4848846f144d154e33686f514110c4618882068953032c6de4207850a12a44ca820b0e82216c4b985530f5219b417f82070b4215ac83d837d08f62b2a2d0c2ff1612081e3368577040d142e41a8818895320740c2855309521684841876d0a161ee43bc8b148f732c144fe82ff040d142e28587a994021de44f7476d956e1de454d45a18952425c2d044a9932a12a42b589a0895325cc3b6820b09522d523b6c20b0a16280424990911975168e0dd840c8b4327cc5528b3105fe1bac80c455382262eda0c2c2850309080e2c4905683171a3c3d44185840606140c58553041615142d04553830a062c59945458b3e2ed20c5c20b0b121c8c5ec88250d150616101818b030a082c2c487230e8a1ce40c68504830b082c2848b3318b62d5c24981848a131d0442d418b965e082c65982d50a12316c105852d0e46162482a881d0aa61b44152818b053a06ec641883b0f02174423784f1075627841be83da8317082c65986ff0a5a1c8c2c49055103a154c0c58021054a0bbc0f4829d0376320c41e87970ba211bc279848f0a8a0846394856b0422279c5aa45458dd640d484782ff06fa2a42284c20b19660b5462d820b0a5a1c8c2c49055103a154c59285a30a120bbc36881e9054a0a740dd800d190620cc3b685d1172215146e58d0501be36622d1c20b0e46142417785a313e51b4610585890e4614145ec45a383d2162482a881d053a06ec64188330eda2e4459886d11549142610587230b122f6419b8505887a1e8219bc18b00420a62101c203066e142428285a18b422d5a282c20b0406414c19b85050b12044c87c450984060cdc59945059666142457a85050b431de458b450593fe1412284c1130416162476f801122310cde19b820b0b121c8c5ec868b031a1cf416c86c906a90cde19b8113134226543bc8986866f082c2c4872317b21ecc88e82f08407080c19b42f382160bca19bc3370b42082c3368b4b16662d5c248856b212211bc57542138e82084a206c2db052d0cde105872316962ccc24881850e822162109c5891aed06165078ac305fe19b4375820b0b122d8c12f818516ae15ac5c6865b0f161f6c19b80f319310616105858902260bc417a81e904a2) (ReplayFast.packedGroup 6 0x351e06782cc9a5f2ed46cc4cbb8dae1b640614c9988a212120e5c39f1975000600081c903962b0261fc573187d2d5634d81fc964b02047f247d582be048a362c28f0245166e20a80088a2321542d944cb8e0e34ba1d1c1cd1dc1000631b800084270a0c6104001874613ec3ea867f000212ec36e8ad3164900060008475193100063ea81cb0b3619fc64c821315a61b7c3908001224a422c02686c516aa0024202830b0f7a1084265865f0a22339264ccacd074531fe16086e6985b167c5fa4bef9aea334c7028cb487470e8c23a867f0746084c3ea81cb0b362b4c390908b0d8a002441184cb01ee28661b085110615282e84580088d8b19fc56986db0c1a084c3628a0b15a50e8e1d181cb0faa166c33f8145028e057c50c839f197607148008af4964b19fc3ea8a190732278c2cd8147028a072c5924a19897e1b8450c4b2582be0e7c65d81c51dc23a447378af518fe02e416d853f1b561c1c1e485b309f128664f184bf21fa18324f1c38d093612fa362c6c50996002439c43a3874626ca40cc7031fd1065e0b18823032d0e8e3ea83a30b36278a1d1c3a304161b1c3ea859b0cfe2064220882514173c4450548198e221f542cd881902ea051a1d1c7d50b36278c1d149e78dbe20924f1c541028e003427749e1964a2ca42bb8b0c8747072c31b8be90e2221bc3c98867100e1f4410587d50b3619fc14e86e3050e0a24141860d141e0e7464c83a3028e05d450c89e289df101c41243a386ca0ddc1d19125053e05140a386e504fe1b640798e6502ea3b0427789e313ce27825dbc17105e12ec6087814494c715c44ca4a0d941a387c6a682091bf9278653a8a810ae22782506ca0d040208346a54a0d9a8e08146fd4a0b86c2002453b8330903321bc3c988191349278e55d8819964a1712088c1111031216e24f8d6890a700cc02647d58b121634566858f0b1216342c1856710a618dc0e5871110ce201c374858310b6163c2c68567141a43643ea82f91ff5215603f885490ef059c06a485b8b12082a3e2c28910b515360428f628997208c61641cb8b36072c15ac589031a051a0e5c7430652166c33f86a9056a16346bb87390e42132c0ff826f0f2e3de411581cb038600240fe84d3009a0ffc8048451046210841b082df0a9616cc22690110a9a3e32265c7430cfe163439c87210dba051c0c48183009e0c2c26583610a2200245d8908a8a233d344a2820506bd132e1358f670f8a002215ac7430b3619fc15a85111aee1ce40e4814703061504265800d080e0d841858bb7040a0d7c3dec1a903f5132e39086d30dba132c139826b1ece00242038ed9011613f422d84ee8a230ad42cd867f0b1e278c0c48bef0a2209bc0e1822b10ee07f2288cbef13c6060c0c4858f0b06159c3a185110f7a0d3c7818877064d1ef631b82d3141514465f789e30a820ad400681830b1e159c1a2851105323c0c1448da28a232edc288851b0f7a298a6d1c0d3197b33bc6c580df1b792fbe4f1813b04222c1619e8e4e93c72b3458247bd85f61ba40dd825d13c607ac3de4a6394c629c2582cb05056a1d0c2cd81cd009a2fbc1a8835504d604fc781904697df1504169813f16ca20825f0c08110ed2cde0b48122960b0ad40e4820a8bb3176459b42b58e86166c33f8797056a35dc39c814703121504027840706160cc45db820d04120d841af826b03f1283e1b2801a856b19fc2cd87970c6e159c2c1858f160a060c2a08bcf053a0a7c37286d90dc60a1c1448283056a0cf430682a5172e13f486581fb10a61ba45074b058b361d0c58286c706a92c165e782d30cfe160c2c785670f2e18dc505cacd1415298e2898a629417214c3748a0a90a72ccc5828b5c9043368c6be8cbd01c635923cbc26f045d166e3cb874310a620842cd858917c200d40e48fae904319fc2c687390dba1b7c25f9125053a0e647fe459b90a61e5c3a18f0f0cfe405401a81c9104206240c1813d0a8201bc39c84071d161b4c36f872120f213f414c8b97067a0a942cd80089043072401a87430cfe208439c832d0a82101c3a1867f0e7203ac18748218e86163c037808100fe020c04f8bef10420d4a80ac8530f2e19fc5f0813d053a1b8c143860d149a1f9a429c797050a214c892829d1ffb07245f14da39fd6332c0748da29fd7037406f8cd69f9337cc7e1ccfd174f03a46c94b0595d62c5c5828b56949b1d0c13782291f6e0d4a507ca0b149a283a505d0d9220a1c2c43388070faa282c17d8ba697c319fc3a18f0f0e721b6c0d283310c1a2f84004833b067a0d847e1814094ef3cfc53b4fc397c200247ae8dc11dc601a40fd8a768fab29d453f8a690faa29b26e0c019002a1c840918f5d010e2a7646c800886e30dc420847978cfe37043cb858d097e130436e849715a614fa2dfcee51b3216fa3cbc67f0f2e2a7456986df224a3eba591c07f16453ebe23a8be2964f2c9c2b14fa984b21a9a7bec45f07910426084814102c2030a54ecacd1efa163c7878a9c9b97372c5074f7d9efa00d43cb8be29efb19fc6e08f0b98de1832776c6e91ff53b9e2c188249dcb0a0c6b44a9d904a15042034a0d953a28323cbc7970dc62f4263fc58318fd1e5e33f8dc10f2d31fe253811118fe41ac2b14c7f8b06157c088801a821b04342af4a8983922f3a504ca091b1929365268a89162e31fc5ab4a6185f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c468a515f82c6346412281651a46113c0af8d0b029202143a4877d218e1d548ae86970c1e079463382a11d833b04689515d810e01fc354914587ee040a50bc085228a077a3a9c2a103bd0ede23083ce847b34248a08d0d142e0394690423383be005406b41d98c1e093c68982491a2a095c692823101120204119823d0ea63f2c34b86a90cbe347c3148d1d076e0ee41e88359201a121a003c15905523f3c7d38ff5000e07626e4c1a11b91456e11882490496344468c81a1055202d60ec8f59016924c611382011261456668482c51a31377605d8ddc833f067c11d81d4a2af038c8aac0d31a11451e26184d1228d2dc60ad815702a234246858b711a19454e05580a707c2343464f80ef1a41336666c85b6a2a30f5c2e58d20847b08f47e74b6d846a08ec68a8b6d1a253c1e22b8f0698470d9c611514f82b2453668b914b857e34228a4c4630d45451e06d8d08a28b069c0d8829c9aa7112c6a98d22a2873aa468b51418146229289fc3451a2d44f61ac8d1aa27711546915139857e345a89bc2b91a2d44d630a844d1f963fd41d9800b1b69420e2149082a01b10a468d4f2f8ab63b626d3c15d02aa348c2ad8d0a8acb2dfc34d856502ca117c1df8da18ba216d26acc0211a2d34b60b680d901a613740078d2107ae32568068c9e8043052464a8d0d054a02e406c8d0b02aa346419e8553004132560a58b651a152afe30a8359089a0ee2542cf2f09f1017e02f81468f2b23f45818af115321e54535413382663252524cabf150a0c1c5244a83948e2af41838a8293af137c26b86e69373275c4dc83071389334e6f48cd301ce3682694c0e701da03bc6ac42099a5208241008d2c9a5334a41028da6a2671c1c279410d8b060432898c6350c9d44b6227879c822f045c7274ce586023392177c2f502d20bba895c5d70fad44a6062889aa24f028421d8b92812300ac04851258dc60a54143828906ea00ec00d40bf817e046a481c1e105a123b689289030a3223b2892c50d0a0623aa891ca3314ea0c1c5524a7d94fa28fc1838aae9ae3004400c83a695e715e42bd8af28f9f124c257c0c5095d0b9673887cf05c92fee3a08bfa98d331a46b8512187263e8a7e8c5311f1d35fe10482051afd3d4e390857d0e7134f63448e889a6f37940718db699b7037c6c44ca9803e3d4a653cd371a7932966538cdb194a08046544cdb840a082466d4ce58aea3f4266cc5b50afa158a648c7bf1922366a653cca719b20834672511d893e1542767c68307512f062c583991d9e2f0288dc66f0af6196a83dc017094a2e1c83d855c9f573eac1155117845a027e04f806ca22b0c0c2ba865aa227028c07b511183e20bba621c6731885443e3638652a21b10bc0508451090d442e0c685dea21308d40ea510380160752763c0a108722e125d5c66d1d8d0e0637a8baa805b00b41c051018e0a0b4287cd029077e194a87bc68f0d5920f641e8772a1df136c2a450ed84aa3672734c2c9059a05b47348d6b01a91b3e3678ad885871b9c31a81b30585207e008881e8587095416181dea1d741d48328287052d43862c58399097134be697801a976f05ac5db4371893e0dc2651c721194543763798595091934c601a8be28edf2a741b280088e57118c712413382661dbc69841bd8f4e1cac0de4fa3892e3e8a6fdc2531bf504ce0998d309f6311347d850d5868a18ba866c08f0089430e12981fc879b114c1e64dd38b1613026bec37b1e79350605585de9a6b1bb42bc865a825f05bc2db41279a6a04bc0938d409a6b34d40998dd29a7b34f468e4d719a4235c40948d7c9adf35b40948d789a7b35ec0948d6e9a6334f40938d309b9f0f4c1ac81a1089a1f223b7c12f1b9d016e014820d0ede016a712c2590d4536f671280ef01c636f2656c0e5195942fe2a1811c86d30da41d250978e12194a849cfb505c14246056848687bb0f747bb508f80fe021c243508388a2437283bc00f20ed41ee0b5811aa0f305bc06c5077802e0e92836c0dd1a2d285e0538a16a0d705bc74f5063835e093c0ef4f8d9f1a079405e808501a5415e124827aa08f43940b0814090ef02e443b503b81b2035c03f800f0095116622c836b079d1d663ac83b3206b002c7a1501ba0362aec0bc88e6a03705fc0bb8920a0331a0c114501782da03625ebc59517ad40563758c710d9640c2808c6e50db213ca804c2d31e053ff62b78ffb85fa196a7f9c2d311893fa6137874306a53bde3908ef68cc73fcc3314ec39d86442a7f2c039141d3f560f8820a9f8f057c08d4fc18d021a2413b4f8d8366078a6a9c0a702e203d21a1c3430e710e061ac83d309560e023aec6731aa5185e3ae86169ecf025c02247e98fd20e0a7b1c5730cb53d3672186151c753bce226819d0f912d8e2bc8c708c6318c45b14137860204da62fc56918bd3b060aa8fc0840719b41014dc18d123f526aec66d1ab92f063428bc080b7024c02d4c4987c63122616c57d185904462c1811097d715fc5f544d38e463702002c3050012001426982a69d173b640044b7b829e2dea0ebc61518ae3f1c0eb47c98c2a1f246da4e1f8dd6424a702c56d0ca91e560bb87949bfb0a2414c4dfb815640ca6d1c1bb0bf92eae5d5870c8f2b15bc24980c5095e1e547794d99845e08b413481fc9aeb00dc09f4d69810a021c3514d4d819e352e27a8f7d09e5) (ReplayFast.packedGroup 6 0x3474274862682ab08040078c95025e06bc7e780210112005c05881551a3a185489a8ba307ae0a844068d2082ab13a41e783c70c1e0f443f5412f8042022404080b91a1602f405d81af002e01d40ab814b02aa348c6868d191092450412a8d25193e34440d98d1d1f620f441eb83d522a2348468d8b9309ba10a45c3812e83672e6c2748ecb079d0086058802101161a9c1978d1d0826349405880210116005c0d9844f1a4613a4418846b202611fc62c41b38172342c0a5845d0366347c0588021011602341198d11035e02bc00b80150e921e3c860823d1a2511761978d1d0042005c307844987c60f22197c1b31a3e104c69280b10042022c046832f1a3208cc68880b91a1602f40d780170c2a11340558d0d029611743a641b38826349422480b10042022c046832f1a3202e468580bb035e02bc3aa8d1d0366033c27183271a460b740ab8f6b1b3506ce3aa8d1d0826349422483ff01620084045808d065e34641198d110172342c05e81af015e005c1e7860f036633646914755882634941198d110c2a1d52209c0b10042022c1978d19017a02ec00b8b9b1f521a8c307862b1a3a1d5468f847908251d560588021011602341978d190466344405c8d0b035e02bc22281b31a4611740a586a78156343222ecba30eb20a8469641b382ae2e8c3a482a10f1e1d52010c1b30042344c2218083065e34641198d110172342c0d78453109a115468e8d251a4618540ab90c083670cbc68c82330162373c69284531a3a117464f8097012a34546868341200206cc690445da282343404c88bf1a2900861978d1908ba345c15d802088bb114405c8d0b035e110c3a4878f015e005468f81fd05ba366c89d432f8172342c05d80af002a0c145cc832f0f1e1a9c231845d1b5e348a353c32f0f1e2e646e780b91a160c141198d11017a02ec00a8b9b0d4e183c3158d1d18fe40ce0aa81af015e005c17190c11eff041c2228ea98a86106468f46a78d4e2e626d7cd1f1b360b8c63f474d8832104c2c0855e876f1d341db47c789d20eda197c017017602f45cc80b91a1605540d782331a22373c3a480b10886022c6d78d230f8e1eac18280150156133c6868d15065e099c35486a50c1e3a9c63f4daf9736112c68e862b22a636ba6e7c0b1011a40ca5ccc0b9060a02ec00a80b11a4a2e64046808b08a2347c32f8c7f96da344a5cccd250172342c0aa82331a2206bc5cc8c7f0e923f3c3a78fcb1b9e130c7548d1d0c2a3dd681a83b89d53130c05c8d0b002e02c42748d230b3a150c2a78d1f11c2404c27b4dcf8172342c0d781550466344463f905d1e92005c6e786150c4e34726e7c3050466344405d80b9002a02c45b68d131b2e0a8406c4c7f817602e4227844d0892348c68e8d1f09c611625ccc60f1a4a02e46858155060a08cc68880bb035e00545b68d130cbe347c86080bb0172005c0588443089e11342098d231a3a404c271883096db0bc40fe4233a27208ca319c62d0c661b9a50bc2dd03f922065cd80b101b21c0c30e86e690eb02ac05387d39a1a1dfe0718c9e83c300540f04233802a077a0d7c77f046200540ef877f0466349412281ae84671dfc118801504651dfe688824384863494058845716d91d564408d9a8e9b117462a469781620352318c0d51a11189e1f188308b330a3485c90c889b3090c268861501690fce0778d0c87bf091c1ef42cfa2863432130c28f017a31fa0f6c25901623bd20d9c6c71a22345c75482471a26373c32f8d1b0363420c68f41818cbe344a0b7c0a7009d04b67a48d96820b009468d40c78896031c68e40b1816207b464f40b1816206c2063c44f088e349468f836b1ee902c60828d0902c2343404a81671a1605bc69180b11a2209040a4808700fe2e6c5cc80c7036634941fb8d170d6e122c38e85b9059e347422587490f3a1d343e083f31a2a09843e1832f0cee0604096812b18f90fce35b83f7211e021c03f848b10f61a242e94105810e01fc06381b301c634941fb81051a190f7e10a8fbe836306c468c43b3836a07f211ec1fd08320b7443a41b182c605b40d88d0c8403026404b8d0d2282327a058c0b12272285a058c23d016106be89b8d18816302c469280c7193d02c66848085035e077c31882a11a3a08f464f80e31a1a345c0af816502c6342c0588d231a3208047c841af80fe004402381af193e06c60718d08835f069c0d78d13036201fc686815f02c6342c17b8d191a2e0b8c86a82759a26343c68a822721bd08063bf8fe10466066c0d381af1a1e344c7de81ff040209d468a42338c4607820f6c07f1149031e06381b39a4230c407781611a19031e0d980c71a1906ce0428b9b01c6342468b81ed1a220afc0f2823303be189c26c81b283db021c8b080e31a12345c38e82cf1a3a02540a4816d1a3209140b387490e9e3f3c7fa8fcb02de07b42cc84c307be0f441f9913d0765166688183b887bf348c6858149010e14fc29e85b91efe16642a78d1f083210541b2849b1e550b3e1f384e107be0f1c29f853d06da161425f41ed8c1e18543e98d1c818f4584042816102be05940b18d091a16348c68c80c71a2e34448ae90b1048a0524043877d03da1d5426184d10d2e347430782cea2c3113c8af8d2302de30c28afc44d089e112468e8d231a3e0f8487740c781c6343468b80c7186202148af90b1812e)) (q (ReplayFast.packedGroup 6 0x34740838d250c2a07440108d0902b613440d780af020a3e9a0f0c05d1a2a02e468e81071a4a18540e880b105423bd468b41d1817234740108d09015e091c1258d131a320aa40e88f90820f017468a80211a12056c05c8d1d09a2012468581af015e02c41268dcf1f4e041c15082a91a1a34641a080a9063a043c0c8410780ba34541268dcf004234240ad80b91a3a13440d780af1f4e41b415082a903da346202ec0211a12003c02e8c9f2282343407283fd1a41040630a807c80bb08040108d09035e056c68b80b91a3a13440578fa701c630c415082a91a1a346419e8836809302e468e80211a1206bc0a9805d1a22078468a823f0402183c0248d2309a2112c03ec77d0fea3dd2024c07d1a32078468a80490162094c04580210172347468481011aa608f2080c07d1a32078468a804901620804129808b004234240a980f3035e02bc00b800f1ed23dec17182a1064e0b7487481070186150c08042e380ba34440108d0902a6078468a8201047e183c0d78ba280fb078468a805d1a22008468482a900f907860f08d25016209342dd825383c2115c692423f83c2349422b80b103c2349468a80491b3e022a03ec0490402005411f83ad00fa285c689423f8042342405882f6847b02ac3e9404984020784692805d1a2200840798cbb1a12054c05c8d1d035e02bc058808904b2094c68c8d1305520b8c02483ad020e112c2a18d230b6e40bc251901e83c3017468880211a12054c05c8d1d035e185422681e1047e34541008309055208f468c423f83c2022405c8d1d00ba344430a80211a12054c05780b1048e092c6898d190342456c17182a909b2130c264823f1a4634843d38f7b1e26041a0f0c0b91a3a017468886150042342405780b103c20cbc0468201020a022c68a82a908aa114468c8d171a46347c19d880319210cbe05c8d1d089a01746888615004234240a981af20ba1df47a487f5061236d400580cb07710c2605c8d1d089a00846848153035e017468882cb8c2a2e8a0f0c0b91a3a113402e8d110c2a00846848153035e0a845d18105817234740108d09015e02c4046808b08aa11446918b7d1a3d017600a805d020a08047af8d14820b03cc02e82cb002a078412782550492344c68c8d15020a0eb20f0c05d03c10b2e05c8d1d004200540588443089a112c6928d2304ae079c045828f0186129c080c4a31645017600a805d04aa44dc0ef405d804203cc65d801500ba080468a9075049222fc441828f0596327c1a280951a1901763078d190c460cbc05c8d1d1a4a11340108d0902a606bc05780b120ba3e9c02e84d11a460e0c08084cf1a2904063078d190c46349419780b91a3a11341d68d1300fa0b7483e407d817234740108d0902a602bc0d78fa7099234842688d2320ba01747b48f7b16f60c240808d0d0652049403e43ad817234740108d0902a602bc0d78fa7099234842688d2320ba01747b48f7b10c60b8c309812516f60ca403e8d0c8707093c760432f81723474692844d004234240a981af015e005c00a80b10542055468a820103be418c7b4877d0112344c7bd87f505c6041c2a184191a3e0d746cd83b9189a348a17bc44304eb21d4045423d8496094468a8d1304024302119cd191852344a0e9c0211a1202c442e80ad1a321ec41548d108173114c00780b903a6013464f41d38172008468480b11736074c0718d171a1a02ac2ed9001091612140c9834910b1074e0108c308007011400181d2817300841f083e5017107467ac8d9682ab092400a8752825f3e9c082c2a103c502e66188c9e80931e347fa8bdc804306bc05780170172342c010812f02aa3494126825904a6345468c8d1304020b8c02481051a3a1f1c69183b71a3e366c2238f6a820b00840aa8d2504ae34440e882531a262dd415080b101b200840aa8d2504ae34441298d13034206bc007824d1a2a02e468582591a320b8c10080bb05ee04bc05e80af002a2e6c13a8105020e1e443c787b70e923ef422581ff1a46073c275883e820b003c010808102aa349412b8d11049a34541298d1303a206840d781d5008e327c100812f0a8608cc3b18f69088a0eb468f8f671d320412119c54300420554692824d04b202ec05c825305ee342c68c8d1305c6003c04082571a2209d40d08047193e022400b80151fc21d2c7de81ff039e10642fa86091a3e346c1ae840307aa00941c141d18042055469280b91a16096468c82531a260b8c1268d15040204bc04481af015e005c3d38ff51ef63dfc7e740498042055469282571a22094c68981a1049a345410082591a32022405c8d0b017a02ec0d78b9b0c1e18ac68e9033009207520aac02102aa345412382491a2634440e887a70466183c753423383a21e9c01081551a2a092468882471a2606841198db51a3908ce0108089002e11220e8c0b91a1600840aa8d15049634641238d1305c604bc04480af002e3dec083865f1d5105560aa8d111a2e02ec05e8015057e22040f14155840204bc0108089002e0554691844f03a2327c1198d1d047a183c74e423d8466347410080811e4e1fdc68742338402185479390371a1d074609781af1f9e3f2c82e8f49016208cc68e86151b6a2e8c00582a103a20ee2119c12f035e008404480bd0176005c5cd81b307a23b320d9c7eb007e183c01285b11a35055600b8155089a) (q (ReplayFast.packedGroup 6 0xfc30780231e32343a066c0cd02b6455202ec2a922a9012668a80b10092114c3d88d1100ba2a1c68981a10d8e0f8c2458075003a349462481af04f609dc7e0824b03fe34640cf87a70f563f843a7865f1f7a347c68585490986349476c8f2f0a861674691419f84ee2e6c0cf8d0f17b202e60e4865280bb1b1c024845307c6007469280b1150e344c03a805d189101265cd8049003a1b1c69281d303c2121c03a80b9048e344c02ec05d085a05520f0c12d193e0fdc0f08d2083b3121c03a848b0d122e3a0e9c6c703a6415c68841d38d8e012468e812d193e076468f81e31a360f5468e80490d8e076468f81e31a360d6400e81d31a49078e1f78429090d076600e8d250d8e09ec123818083a711343e48ef30342343c1ef8d12837f0a846ac8d08809334740448049110606bc0df8d11025a327c89f8d0d012a110c0448003016200742678451048634946918d1f02a23f3c7e58c570f7e130c31841bf837e09bc39b808903b2074c16741d9a0c6419411641d3825a031c64f41bf8112431202ecb9b00b901260248d1c80bb0d1c68b4049835e110c044812d193e02c45cd801d0d8e220c26784511a4a09e46918d1f009200940118d1b1a1e0fbc304822117fa194a024c8830d8e0124688805d1a1e0f7c0c0405d9b863d6c0df404986ba220c0968c9f03a60ee43f890c703b2017468480e300910766831818080bb033402e82c5048a34620e9c0030162074a0dfc35d03fe2e6c0ce8ef3037e0f442fa86530cbe2ff410c8d12835f0764688860f035e18bc69286151a3a0f8c5f486c718923a8c229827700ea2da20d7c6c703b2344430781af10f609e469280890c2a34742d883e30c9a2fa462480750d0a11020f0c0ef009106be0ec8d1104d202c400e8d250c2a06ba0ecc60f049231946338fa10d8e220c13c822d0d0e193432583f705ad074e68b84d12296451a0e8d14d228d06be3558d1c825f08e47e7412d87f605ba083c0030d2d04160a88d0c81f32dc4066c15b02ba4562063c0e3229902be011808d008901f61eb83d91a3a3a8c68d401d80fa029c64f80af1a2a345c00e8d0d000602c45cd80c70c32187c0668d2101c6455c68482b7177e0352066c07d014e327c0578d15019a345a063cd9f00fb115c05880c7015e345411a8d17003a343410086b708ae000c05880f91a420fdc38e848b0ca2172c30786211a463474010815100fa130c268863081f3345c0578d15114a327c066c01d07e5031e68882570115007607f8d2104021adc22b80cd003a344c3b080f91a22095c06340ff81561adc22b9144803b450464f80ab0d6e115c00180b1173613ec07f8045186200740128023054a035468d8d0f05820adc1f78609109630e424540ff87b20f5c68d8d1d0c4216c207cc0031f023a9c5ba860f05420a9468482a910263462066c0b11bf5031e31186a0815f1adc22b8b9b015a0934057848700ea02e668b80ad11060d1c3448278815f22fc64f83f71a42345c7dd83f280eb121c2c3848a80bb0a8436382c51fda03e468c4049a27e3432010c44b1a3a0f8c0634003802e008468480b91a3a012468580030886112c2228d231a3e156c2088ea11cca3434237816f0efd000e0108d09016201746918075000634942318274800702e468e81071a22185402e8d2300ea041400180211a1206bc03e814d16fe343203ac003020e344405c8d1d004234240d7812f00ea03fc6928615000e34641288d131d4e1ebc3fa8c57157e347c74c8d1a80eb022400181071a22017469180b91a3a008468480af00ea080468a81d3049a091c0668d251a261e1430a812c81ff000c0838d11004234240d780af01fd04be00181071a22008468481af015e04bc0e88d2501ff096468c815901fd074609780491a160174691855b1a3e000c0838d11017234740108d09035e18540038d190cbe0944689412f80ba348c1008d15049a091c097400380ba348c05c8d1d0042342405884c3099234840018201020a345404485cb049a091c2d7812f9a4a07446894003817234740108d0909923484261805d1a46000c0a68d0d16fe02242e64003804234240838d11025e0a840018d19017234742648d2100ba348c0ec81071a22012468581af002a43047a18d13033a0bb46078c111a1e311c0ff83291e6634520ecc4c3016218540ec412f817234740108d0909923484261805d1a4602c409781d99e0e3492001c0b91a3a008468484c91a42041c68881af05523f3c3b28ff503c20ebc7c2800303b2343a0f0c1af020e2e8c68841d9a04a327a097c1071a2202e468e81af0595041e083812f00ba348c1278d1304ae34941248d150402008468482551a3205640e88089016231340ec412f80ba348c083824f1a26095c69281af0492345410080211a12095468c815903a2022405780150162313409741d18092342c2ad81558cbe347a083c05d1a46008468480b116fe1154686808b014e1dfa082c0b1011a03d202ec01500ba344408382550ea60174688810704aa0084684815b0172347426881af015e3e9c00a8104820f017468880151a32041c0aa82011a2a0924082d0db0209055668c80b91a3a02bc0108d09020e056c26881af1f4d041e02e8d1102aa345410082a1004234240ad80b91a3a134400a81e303b2077a02ec0211a12017415481e11a31017602e8d150172) (ReplayFast.packedGroup 6 0x2bfc2938acb02622c442f2866d215e3ff40dd82308263162c2b381310caa04d486c4201880619bc2c2857f0b162cbc374856709f608045209009156e0c0482d8c3f046508062bf85670b0a162c59781791d1e325c437412b825616144d2412b913604ac100897d0a4e266a119cadf0a4e2ce2100c1790afe317c4d0412b8b1604ac100866d21b204d458842018b0a162c586856709f6080458885e5043242bc63881bb05fa08c65e78a6c843313ec37a8a2f1dda0c048048a9a8403162c2bf8b090dd2159c098866118e21e2c36686f50de642a42ab8a2f15fe17a407d90bb14d904c62c58303026a27ba095c6e90afe159c27d866f026204ac1008b51043205e461542198afe0c0c09a8a00826319bc09842018cde0802098c5850ace04c4211842506f601545ac8a05026b07240f641318dd21ffc3ba88690cae0c0455d9009169904ae2b384fb0cde1ba4095842502621b343858c7110de04d464b41318cde04c46158129178504c609a81310b8a209c73c412b8cde1ba43ff87fd0eea21a440a882d0cae1c2c2e2812b0d9a39e2100c37b0bca34fc6be41ed8e6e072c78541e3894e129474841e19b062a7437341d7802a003c0e74031806201320eac2fd18e1074e2c5905483a31a043a08e7a837f07345e741b3860e05dc1c041b186fe3cf20d7c1771b09067e1b284188303071c5e741738af20314404415b9e8e056c28d85211631056e7a38b3f1e8e145458e415985161b120aaccbd02aa357c0768cc482ab039c0708cb4825f09bc1a741078d061a2424341058e563ce2081c23b218104066de8cd281f3125c87040f58cd643fa064c38f1ba502c6343860c815f1b6436b8caf053a0ddc6d1409b8a7e12ea046c7f3027d01f61c7853e80f70bfc70f405d838242aa024c1c70539011600d8e6f071232ba01fc6890415008e39a873308820284035402184b2314a005c099025d001e39a81468007000c6848875000d000e00380ad020e000c68e84e11a4204b464f800701560fca001cd150046344411a81070986000c3b08f711f02008407a81d500160ed2010c0030ec234540118d11046a041c0968c9f07ae348426e80211a45000e00180b101a604b464f8d150046344408384c3000e02340018b9b0e0e00fc69184e509ba34841eb80af008a343c012809b035a308c68d403f846a001c225803f02a21a9a01fc007011a0402011c003016244e406940218896001c04680ab020a1e7200ec363078d001e00e80071a3e349401f8d1d08a602c401080c918520602010c03f1a3a114c01080490046344411a8201016201ec860805d046501ee02480231a2208d410080071a3e04b464f80211a4a2e2c3e0803f1a3a114c0d9807b0162183c1e6807d1a42138468480e301f2343202ec0210092008c68882350402000c0588ba305420172064cd1908a602c40ac815d029e34246918d0d09d2368203dc03f07c63472003c03f1a3a001c1f18be8800f008c01f8d1d009201ec68c84530042344411a812d193e0804307800707a206cc6d38ed8800f01ec68c803f1a3a152401080490402008c68882350986001c68484e706d6114c5cd8ecd0137000c05880d3056e345a03dc03f1a3a0dac2298021025a327c02480231a2208040588c291a260f8c3138be90c1e420c7538dc91a363e0401287611ece0f6469084e121de34240ad8d22804304b464f8021186200846848443007e34740968c9f0162457c692807b1a46111c68f83e11ea22fa4071869b0206343203dd15f1a4a0084684803f1a3a04b426d83e10fa615946254021807e347400180b101aa13a40108d22807f000c058803f00f6026a01fc00301620324150915502aa032401f8d19025a327c02480231a2208d407a82010eae02c40ad814d1a46343468b9151199d03260aa812d193e012410080231a2208d407a801d1a4a1d5c1ea8d1b0192075c0d840c9800602c426180c90c61055600180b10137026c266815481eb185407a415582e611142258d1f02aa348a0b9c0490046344411a82010203040407a415588aa04b464f815507a20f548a8900d0909055602480231a2208d40968c9f04023ec407ac01d1a49026e68480490046344411a8201003a349430a844d0202032c5d1403f82b206fa011c023009200fc11882571a4a093c68982551a3204b464f820107a2000c32f8d1f2106346c01280450ec21d9c7b88f9f01ea098c3e1826703fe07ac68b8d0d065205cc68481590f3a11342278d1d1a4640f42e8809b08e2082c4b240f587a21a4434783e31002347201fc023049e344c12b8d25007e34743148be902a900fe01f81b10046093c68982570cbe3492066d12f0c9d00fe0968c9f1a360f540668023049e344c024825d007e3e644988d0e807f04b464f8d1b07aa009401182571a4a113412a8d1904620124100812d193e453c01f40cd8046095c692844d049e0124100812d193e183c0668d1f2106346c012835907aa2e02066c1811a49031e14a8c22804702c47a88d1f018e008c68e40c781621a52011c0b1004603d46914023809204b464f80030162008c1eb801d1a423494066823906ba1114100800301623f3c7e580c70f7e07441dc40c7847208040968c9f17161f0400180b101f23434063915681f308e480083290d1e099a011c445009208040968c9f003a349411c80f91f9a)))) (q (q (ReplayFast.packedGroup 6 0x98e2298262958714842878b3c8f23033c3c84abf89422d7a55dc1631e42064a543c3770d5b14943564a778e4215f45c74a6f8606387a534c2fb1c3d293e27d887b1f1d2936034858f0285286643d84ba942f1d1c7444a118e8a413203ac08700e90ff60c683fd07bd090e5088a1b1422090c5274a1194d20c1c5134a01836a07ea4ffd00505a127e64de8ecc936b14840ea466783d6199a4d7c46b0415260e2ba82ea92f700e473740e780a2039c6524975892e2d7a4b8c1771da924c6061839b003523a625f8809093a126c311c1c70382006a30cc6230c3239a2464c16101b106460418087032122fe2c68bd5097612743eac7d5028922ae25f87a5092e14fa452c58d10021e947c780391acd22862b490dc910b21fc872488190ee411a43fc16921e921ee372880490f304740eb8bce876f0edc0c2487586fe23a2431c1bb1d25217615d901690b71a245fe44c98aee0dfc26486cb0d9a327479e43f387e62b62426c51b1099216634480690459214637a82ea8407100c101484d87e63fda41fc073006a2f3a3eac7d5028d20de0548fc4905b377406a482b85b20a7a413c0df1b0105ce17e81728317179c0c5481b8e7e205638f86d905310ab634282ac9027391470886151c9920363a28fde90131fac14e4803853a1b946574801853a1b9425d433f867e1ce23ffc68117651fee3fd829c8363146c06281b08ffb140c71847fb8dca3e3a3fbc57f17a51fce3a08c9a8fe31a3c33047eb8dca12fa3e9ccc101c232c23e7c0690d1208ba3e4c6710df1178e40586730bc518fe280863e899319e426445e38bc631ea3e3ce77195d1f0e37e871e8f8319b44fc47bf8cd643da3ddc03914dd1ede12885628f63022419347af936a0c0c45b47a788d22eea3d2c58d0981080e6ae8be704051e7645580088f2f04fc10581228f231c1c27a8e870dba1b943bf478f8dd61bb4595478d8de61a523c5c58509811e1673784be8eff132c697477d898a36ea3bdc7210dce129e25384a500351a8637086a08ecf26bc4a1825f12e11d962be873d093e1bfc2cf86c509e5041608280088acb15dc28085648ec710fc5c2476199b633b2175c6e920e502fe0b482eb017d1d6603f80870915024e04988d68b2b165456d454d810a01fc0b68161110a15323abc13f028e160c59b475584223c0c18f4753815a122a3a7c5131299025604a808f1a8504de09b85750ef506c62bb837f208206c23a6c6eb17551d2e1b18f7c8e9332dc0738d608a2f243c28b88f48df719d43398b108d9f033c06146c58bbe058435540938126239a356c49717ed1aae6a081910bbd05ee2ba817a8d4f0c1c3ec46a1818617ba34dc90f0aea2ca2049c307118d014e04980528d2f36246f280dd1b6d0ace159831e8ac71b6436f86e50765095e12b85628d2b1bd451f46918b1621ca330c67710a10ee62bf83b887e719e41f9465f8ad61f3a095c58d0255195e207907a8c63059443f41858bea0612204c58508110f7e3a283de84331d0c10c462f8d123bda315c21b1dfd187e2e391268c27058480045d18b162bba2e1cf79143116fe13790188b77007c86645b58a4e2f222d7c6830f2d16ae2bf8bac82cf059c79a459d8cbe0d7a2b2c6f10ff5156e3418a4c8ab3118c56145578cda2e72274c5711fc5139637e8fda89c703847f544db8e42216a26cc72314ed034638380d0899f15143dd44cd851a4322218c03706ca10c41d2415d82ba321a171c73f05c513262b9837f0a261b3a23fcfe70e2111ae3418a1088bb082c22dc689210d11262c68fa28867115403f85b4884b156427a44238cea1ab20dcc1db0371106613f885e88270a0437d44098a6612ea1fec74518022ef21f9c57720dd05ce376817287bf162488543b997d6420c5d643b78d1235da1dac3030cee19521d6c7210932427440d412f8e8604ba1c1cd41090d06f669b8cec805306741068029037904362d5810c86bb17c40fe43478a362c7a19bc9ff15ae2b442868b188413176c3eb405180a20824695432f8bd2429a12ac24b04f201fc60141e784aa079a18ed063174a0bd412a816906490c2616a88c485ef181432642e385b20b7614b86d90e3d0b5e38c8738859f0a0c2df42cb8502217a162c73f05b232fa160caeb15c6141c56d42b78cda0cda13dc73f086509d613a88a105f2227a13ac2ff05f62322133c3030602273a0cfc45b033d095e08d812102d615720dbc257036e260a028c051041236941068dac84c726f41e3425d810221e20dbc1b704ae0de44bd425792ea06da129c09d00e1093e3a28d7684870c1c548423f87c620ba11ec447081108ee01a814481eb07ac07a42338b4a114c278421384262d2210cc683194504c65d781c9016104ae2bf858b025604c4119821908062d5c2948b38843304ac4d9858b025604c4119866f113615fc2c285350a5244bc27d823b05b20a6414f828901ae409410c8bee84772d040bc8195155e33948458c1a84672c5c2948afe826304ac44d858b0afe161427d813116122c5c58684950b2a05e48978a2f1dd61e944158bd684630a2406b42199da244aa100c595134904c644d857f0b0a13ec4d281791342100c2ca85c31cd504ae374889b0b16159c27d812b040208c4388886902622c443368218846313ec38585850afe162c597820102f22c2437484fb10ce21bc434879317ae) (ReplayFast.packedGroup 6 0x296c20685670afa161c428866f0f2910363418739063e2a0c636433599b20fd420686f50e121c2c438879905b6247c1088a5b15060cd2206c6830dea1c243858867100e0b6c472840d0e821db454f865f15661c842be8ea48edb16145fd8a5319a631ca206c8e50dea1c2c4378793123e2bbc55c43f58dea1c2466c870b10ce1f4416d8d0b07ea343c3b68211100a1b7c2068c72900b28c456981d10cd2214452e82e513e215dc4f5476d841631ec501896087eb1c2416d83f5154234347b243f599b20fd4384876d05b62f4c1fb854087eb1c2416d858d100a1f1c43d821109761d5413f83f5150633b466d8c769a1f0a7c3dd87c69a1b1b7c206c1a5204a1032685ccd9157934262b1822899b31bd438482db0e16219c41a8e9303760a7a669c3f503492a8e2ba8eec954331cc7b24a5397f61b7425f40f593962a8c55080f514a5314e4878bd7167a314a56cc85107722462501c2e5060e361c50144238d1e108a54ac25d171129ee18082ff114d29be738886d0eb61efa52cc9f71d5a29ea4d7c6712229260683389cd11be2aac52c911514de446c554856f152a14c45f88aa691f3260447c41319a6604c405886e30091247e48f817720422ae24b8c6e512e1228639189ae8dab1b5456c44c98a2613221dbc58f076d1d9629687648f6f141c45041cb839643ea32bc58d100116062c086568c6302ac318478f8dd21e3a174c2e90f6d174624d85d0999f1b9489241b385f206ca331c66b0cc5155e2bb855689d319b4274418b8dee062a1d1c3a3053d247e472817f123d33166fe80d6997f0bf444e4a8b8a36148c54548db91b6143c52c426784ce238a52cc9cd0606237a528c8e305fa296246dc2ff0602143c45448cb9196294417e88da91970c0417c88ca997b248c1808abc993f1c0c3718c9f1b0504365a9903d02190efe37186d90dca0dd47ff863486671c0c1df84970a4e1dca179cb9b06660bca527c709149d32ee517857b118d32de032803a996b200c62b829c993f0f0c31a4c9d8e42127c5af4b51924615bc5a84c97837642dc2fe4c959ce62fb2648c8d70ade29fa0cfc0091db2067c27c4c878dca17444b84c7f90a2290a4b8c39b1b0522e6487897113e517de1bb838f0bee22e458586f518812f761ca8a399cde3f423d1c78d05d517de374865505d61e8c36586f30dea17dc51c49c585f625124a3c94705f624aa445cbdd138a222a632c1c50f0926fe63288d5060626fa632c2fb05fa22ba52dcc6511aa0c0452d47519ad245243a842cb89220b2c4334c7b841628c2633c91f06022ae2632c2f905fa239262fc58515691eb629087ac97eb07145ce4bd794ea2a9475689f297332d9462f4b71871e23a2579c39321f504362cf810c95db2eb413ec21f04f927565de824b17310ee62cf83b88d2b1ba432a88691d561a546384919923215ec4ea490b8ade2bb244ac90b112a223a4c0c56911f522562b68894921715ec2b7898091ff242c57988fe9693143c51c4a3d8a1e28f2578d11101152b862938bc68edb1c243b64a73974a0bbc1924a6b9c9e2e940858fd50115274e3418b710b7d045600b800f15c243c40f88115011527064e982ff05f2270252eca730aee29aa518cbd714b923f647e8af093e328c44f88ead153d28ee3788a3a95e32bc4484490b95e6242a4e8cb4913a22392227cc11089e2232149c1190525271618189c496df127c5fa855d16de317e81e84f098b302fc14c4c57872a0e146c1410d821a127c088875094c7298c4d2483d8dca20f23a7c74f148928b60b8816d09e122e645c85750af628b2629c5790af62bda47ec5790aee23f2227c2ff11690576227815c945302140fb8a28973b0a1c14e4a29862a2e9245cc8b90ae6230245dcb9d145215ec45d4b9d8af215dc45c4b9b973a15e45cd469b981e1a6a333c2810ccd28ee37986f5147531365b8822898970e7c1c6801a988f16344f1880121fa12ea4ecc6710cde27624efc66d0ce2277a61fc68910d530c6050822a960702848284a5f8b860d4a48cc9190ada23f24e8c30313a127562b78b029387275417c82ff138527564ea82fb14bd30ae3428ef6983735a41934c1186060c044974c0f8af215c449047a9810a0c543d44c0198d2226a5f3c67112892f7617e82fb110d2f5e17c82ff137d2f4e18f8a831c7d0b960f582e497872eb43bc4bbf897a1e145ddc5850a7d2dd63018b7482b321dc0ac82d0975b00d40a344a7894e15725d5c08300d52e8e0f58e22973b25fc2bd8890973715dc4474ab18d0e2ac25ccc0ad04f12e2e3388940970f2c640044b8591360c044b94b818a36441a5bec171172d2dee3838d4c96eb12cc37347ef82d21fba5b8d05104552d5e5068886969b33bc6c580e91bd117ae74885eb059d2c6e287851b16352d2617f8301115d2cf639181d091ff15dc47f4a5d93a20bec52d49d393a60bec52e4b398a421c2c437879302fe2bbe2ba85c4937719e47b1427584ea2bbc17e830313752cbe00c8013039d2bc62bd8af09657125c27c410d893e043258fc18902812c7637387310975126639084990dcd2c6674d85c2962f0c0488d4aff800635fc6b942cd95fe0b32586c3190636022a530ca6112892c2643b8e4e95ff0a0c15d829895df0c0413a4905a23638144824ad98dc218b427c4ad78a462b6a1a3c50f068d2b4628785211681)) (q (ReplayFast.packedGroup 6 0x288c179857b0ade28ac5f88a3485e70c045a4866d0f45099e0d7851b04ce039451940f9946e2ad451240e581f20bf40d7851b01ca0e045c089f30ce229ec37a82eb0e1a21c43cc88670fa2314c45c8b3081cb06bc28d852301f22b541c081af05fa03e428d86f50a4203941da83b913e619c417f82eb08de29d414282f2877303e440243b5841629c21c0c1af0a3603e455242b18732374a133c1af09f61c2415840f9835e0bf428785230a420e0413380e5149e1bd4386886709f61ba41da80f913d20ee44ee8a65158e0bfc105911b11dd0ee61c991210892159c428830105fe22b21dac4fb13ea39fc53c82ff0ce20e4c10582eb17d624442b78b3484cf0e040d785210a46143c17e86f509f6099c2c283b522422a421dac6f50e121ba44e68a8d07262fac5538645155a1c3443482b111be15bc1da4267939e197c33885670b1a099c1754381835e148c17e86f509f61c24374870d10ce20d4158840d07021ab41bb8d5d12fa274442790530772246432d4381881a1c240d784fb05621bd41c0870d10e21e6443385230a1e0bf446d84b108e225f2258c7d10dd227dc52c891302ee446c76a8afb167a2d0a238c709081a1bd4238440d8e1206bc27d82b10dea0e0438688670a42148c28782fd081a25f44279053096227445858c7e89631bd4386886718820ddc7d1856700f6214418088ac881b06bc27d89f51cfe1eb448888db0ce201ec2b785f717d62cd21c0c1af0a42148c28782fd0dea13ec38486e90e1a219c41a83810562103435683771aba2af2206c98115190e065478aa9109e3bec54b82672236238a101c37f04050bf625881c905fa06bc28d87950dea1c243868867081a03943588bff119a05dc8918380881b06bc38486e911ba2a2c206911b15260e4416d8dd0881b072420644b185fa06bc28d852315aa06bc2d180e50dea0bf43e5851b0f2a12c437a870d10ce1ba4180911b08de2bda258c709121212c446645a385fa1db40d7440d8d622ffa17ec7cb035e13ec17e81c90ff50bf60d7852312fa1bd417e870d10ce20d43e586e9081a0c0488d85a30d5a213c1bb8d5d1621168e0d7850f168a1f2c37a870908e319b42f284711d0209fc2d1440d8dea0bf43868867106a06bc07287cb0a1e1e5427d840d0cb21ab44278377208a357456c46598e12244c46784b18cda1962206c6f50e1a219c41a87cb0f2a223439381af0a1e1e5437a89130bca103474042fd835e148c17e885f15210bf60d7852312fa1bd43ca81af0a1e1f2c258870d10ce20d437482fd223621ec356884f06ee357454c487b8f9606bc28786f5155619b4238828110f50bf6258870d10ce20d439382fd10f6223635683771aba32f243dc70914aa196455544b191be12c447247cb835e2e040d785210a46143c3ca86f509f61ba43e580e50e1a219c43d81c91782217c5638b1711dd21ee57186f510f62234427904f10a2159c58590b51f45223638688670dd2244488d80c915f121ee38487270602319c32c88d28f9706bc29085230a1e1e5437a8aa9151e217c3e58ab890bf07241c981308f97213c8508a970cde0bac3e58a508f2b1c245c88794900b0d1c0d747958f2a06bc072851b0e1213ec1588a75165a1bd433687cb8bca3a040dd87090d6119662f286591d011e5638481af09f60ac43b6c51b15490ac62c68a1881cb1bd438688650f960be41408307056203941c0465f9552448454744b1950e3102238c70d10ce1ba42f28c4110be0ddc258425f990e0a620d7c1af12ad06ce2388000835f097c0d781b312d21bd438588710f32226c0bb8ed5128906ce0d7866b04be201437a870b10ce1f4438482db12d206cc3ca821111ce34d45eb41b38dea1c2c43388690dd2197c446892f18220ed443d856f0d0a0e644b587210ba62faa0d7c25f035e1c2416d876d042206ca3b6c1af12dd097e0d7896904ee25cc3b688d5100a1bd438588670fa21c2416d89410ca2097c7168c5d0a7a251475683a31d2a259c00b8013050a2d7a12fc25f1289250640289730eda25a431d86f50e1621b43ad89410fe226b24a0ca6f127d1db64b988d5035e1bd438588670fa225a4384899112822e2c7568c3512ca15ac35882850eda26724b4c9691009271e1e185410ee525b60188ac092d31c245c849618db2150441e491f83920a7a41bc7cf106e216246ac8050e120b6c44cc7c7071a0e8a43dc88d223625a20d9c89903662592402ccd913551db608987b28963123c649440d83761c2456043f580620a7a172c04f1e1e3fc20d7c70905ca10345c883f509621db437a870b10ce1ba4180911b0e8206cc0d788050ce221442b3856f1912326a402c933167a24b23b6c6f50e16219c3e88741100a0bfc3388ead10a2159c3b688d6900b1c245c888b48edb1c8c64d44b187ea1c241728b9109621bd438588670eda2ce449d476d8dd219c488a89a48963103444d43f58dea1c2c43388070e120b942068b9107ea197c473876d096219c438482db0f2a1bd45b18aa48963271c4e58579018a12c41bc847513911db638482db05ca10345c8865f0cfe1db23cac21104e9197e37a870b10ce1ba4446896d135e24ba206c2e50e1200041fac64505c90cd6322800085cb1c2416d8cd907ea0cd41088abd081a235417288ae881b06cc4b0433587ea1c2466c82db0d060cd43a0876d0422) (q (ReplayFast.packedGroup 6 0x1c7c29984830b1603e422042e999c20f4c66f417581ae20820aac85d161103c616c873f06a902760788155013a3c3c2d78b9d1fe61d0c1fa804f05b20a745e7807f04e6028c29e84cf16ce07ec1a98c69141a0c14459889d1152227c37a870b0ebe104a04ec155173a03c417488db013a1c8c51488ee813b236c1748155173a3fcc078874303f6175417184cf080e24141a281750cfe18dc64d82cb141a027414e876317bd05d6267840712fa05d45068ee904a524160aa829e91bb28344a24887a0ea309c1a942cb8596179c49f42cb928624dc496892b126a1ba451d82cb0e1505d649e888702ea24d215bc88b127a0adc49a42e982aa03c43a186830b5e241417482d90a7a133c2038ea51172177446e42e98b7e04bc1748296920b03c40aa8b9d179e156a0aac03111b61754078815511ca133c20386bd0d6e209405588ef0bba02140b088cd174206660cc8c2e91f7066446748f784220c9a477c6bd117123963a182d9102905562ea815511b603c40e081c70d06239426784071766239e2ee89b7015622e476888c1191612140af81fd160a1ed2472c0f10d0617540aa88db0e860b6438f834f0da6058c45cc5dd0fc1175662788da82ab236c07883450d7e22e40aa853d0a72175414c86df0751237621d885491b7236c16c84cf0a7a03c43a188dd06a6217441048e384360bd246fc6831f6e08ac774904891bb1b1c07848db91722fba360c4750d82174c390908b1d3523362158c9891870f34312c6250c4d21c630485f68e9b233467146558d0609bc6ad822b1dd23132308ca3b18e10d36461834c8bef18441d3443fa0ca3c7c1a7402fa0ca3c7c01740f182de03c204fc0b10d0e027c5c740f18e9a2f3c0788709099e21c416990970a7a101c2fb82ad0e9a19442f48bf5087e434c3c68b9b0e12133c38588690dd2222c32a48d58e8a177c3c3908f08aa0d4c7908486887f02c43438ec71b31099e1ce8266813f366401b843f0ec6027c49c80811a111d3607890970e1214f426784070c0e17dc2ee80f10e12133c438853d05a617dc3a688208bef17dc43882d301e21c2429e84cf0eb2234e06c8820919f339c6718ccb183233da466ce1907aa386a438c29f01e2425c384853d099e101c30388710bba17dc43848c181022302438c871042240241aa834d0e8a230e3ca87591e42122a438c0f10e1221c2460c085032522f6125908f064d22ee2e98b3b0d1522e67818cc4916f114c3a9488d8152064c042827890f726f400d46258c4a26f2438c65303923efc3c380890ea60ab429e84cf080d217e7f28365038a0e9a407c5db06a9201612c8c1a8b2b2b7c2ca8ae286830d0412a47cb80720a7a3e0cabb069d1ec616985850e8a194c1cc8605171e328c6bb90cb00123c943ca84868f0f02b452b47778b0a181c25f86dd171d1c060188853101119661c6839f0c122d1a07cc38901f1147e28f850d167d170601888530b470a7437284bc859b10dc435418b85b21cfc0c584fb0e3e1b5c36986fd0b4619620c5c2cd03150c5e7c38ae8859b0b642998c730b45062e39f82d9059a0b64108900905b2062a166c27b069e3b443a9418b8e7e1e543cc417985b23fcc1418701062e3c6416640f18fba05e4078853d03160b4c599874d1696255406585c08e9b1d1406c90172076021403f8087030e0d4c20381d904f117066b280c51251062e0bc80f10a7a194c5fa891f042207ec6e58e2082e72614201899e81e305cc56d82d904221d1416c817301e218e437e871f0f622b5424881a5031639f4565855715c9062e3a282d90e3e40243bb40f182e603c416c90090e8a1a747c38e4d0c9a247c108877682e70b6410882d9201203c43a2899503161bf431c871f198a05cc5a28175122905ce3d881a50cd61d1424887871cfa1d3406588bb0b8228540b988c28f0f1d143bbc5db04a9062e078899505b24024662869d0c9a2fd448f821103f6266c3bb80cb031622dc44e865d17451dde3bb865d1b7d1dde0628d5e831732044058777031625420bac579018a05d23a6c3a1036e36e2078c0f1133105d61be90411ac503c6493900916620b6464080c5101e1e1c07881750e991ec6812829e81e303c4065895282f305e416c89b282f31ec419b85390bee37a45ae817912511ec629c881a8f331d4c80183548f2b02247fc476d8e560b0a3a6c73f04f60d5414f8c59210a04ca393c7b109151ac61be8be51fb9197e09a86528cb3193487084828bef3b4480145a385b21cfc38f86fd0dae16145fb82f70e7109561aa825506a112c65d78bb51ad511c62b9856d0af6245a1dcc7290772242c47b44498ade15b447d407d97aa01f43fb4419946615e4463440d8dd21c2c43385e508321f021f8c57d0b3e2dbc2be8c2d16a6167c08c903d0bbe0a9427843b98cde24121dac9e310120e7c5a343819e1e0fc411742fd83822d1a09ac135039204c45e889e3073e360a133c685053a3a0c1c58d82835f1a1474140f992e20a62072c0e5035e146c5198267035e1484291850f01ca13ec07c82fd07020ed42c29121144d0ed65e48a248703148c28784fb117a288c180839317d628d42b78645147a19ac3d142fd943a286c50f82f38b0a448207cc267035e1484291850f01ca13ec51082f301f2317c51340f99486230407c83010ace1d341bb8bc685e7148c28784fb117a) (ReplayFast.packedGroup 6 0x7d404e440f867a05e67a28820826b1bd42464103959a040c030841506a5040e1d0833d07e903e61698007053a1b6414486e517aa12ec39a80f906a60a948088165172d03e636c86e51e8a2df4808409d98d22d5a030c743090500be7f98ec9064d001e017809d006201340278f0f179e003c0c480a5000e1d5c1a9402f813a00bc0308103026a0b6407c853910562ef4406824b02f2087c8794179813a0184081813505b203e429c880d0b1e2ef4125818d028605a459d40f981f21f1a09ac09d02060b640bc880d0b12063414f8aed0569040e04e80610a7a14fc15a810321f604d43f3406180c2099e16c881a842f1e8460387e6822704ec1d0881f0cae25ec25d406180c200bc32981130c12099a089c09d005e194c62380610c0a133c203842709050186081809d0f4a00bc030818d0b121d141fe83df05a611542678407055a38cc84784870142050c1ef8589031a16dc08988d480c3402404e87a509fa101c01784830b1e040c34287390eb20364207809d005e120c342858f00c237446e683a30c02082c10b8e7706e9103e1a4882080c3120c2a484530882018424542178eb2120c00b840f221a102c091900e83cf121c05082b482f300bc24141038ca600be0178103042e190c017809d0206085c16c87cb0c7a13bc29c83a1074e20345de833900320d9474d817903cd13be09d82d9053e03e414c86650dbe3b3a10bc09d0a7a14fc0c682b5000200dc10b826d8b1a05043a186910712301c26981cf168d085e2c6818d0282000483b82170cca3d947ae8fe8842f000415a8037031a207c5e7855b1f5d040e4728102827716342c783a0820700bc3a1809d0206000409d86570f6212ea09dc09d000200bc3a184cf0742101c4394103805e02742c6858f00020e82017c103005e027409d82d90c7a1f1c29c880d177a09ac0bc81e50d8104ee04e853d0a7e200c0c682b511d22eb47d74103820600bc04e87c707fa0cdc2774103805e027416c87a5099e13ba017c09d0b1a162429c802f013a010e3218000805f010c2e0809d0b1e1d0c7818299005e1b64371871f0c9e1d0c35b86c70eee18d41aa83c12255010e16c864f0b820a54398897d0c4a0b4c04e858f0b12215436382d90c9e17042c683370e6e1d0c02181c1038e040c09d90d106a612144db808903fa08aa09dc5890b1e1cdc7db826d0f2a1212081c2d311a604ec58240438b1e162442a80d90c1e163419b85830652075c698820b0f2e1ef4091833d2256085c5c1808908863c743a688cf008606dc0818e268b830a7c04e858d0b120cdc171c29d0dc61b6437282e30c9e162439887430d6e1b1c2e082c30316434446645c18b12163c2c6823f03120fd60db8fc883171b8c36c86e50e62333c161813d06a5027604e818b05b20fd42e08bbb0e01147e44388c103bd0fd61fa874303160b6404e85d50a3e1acc27d82c10b0a3e3c26087b18dba126c01c875f8d220e9228fc1c50c12073428f46b3831617541fa874305b20b4c04e86b30ebe1ec410c826f1d4a101c29f84750f77432c0048f791e4a41423d8c09d03160b641fa85d50d6600e4327874303ae2cbc33281ef0bde1a4436987768ebf00e439b87310b1612dc83b8665103e035c13788e710411ace04e818b05b2193c1fa875f0d6612fa3afc18b0baa0fd416c82d3013a161429f8db3097a1b5c3708777034f1cc43a190e3034e1d7a3bbc6b70c4f189c31a45d5813a062c16c85d509f61fec16045d58baa02741fa8777096e279c14e4777973a175404e8d3318960fd4203882503160b6432783f5013a1d0c20386910baa0b4c2c2829d0db21b8c1ee87638e861adc42a86350ebf23bc44346b38dba20922f6c67f0bda18322eac18b05b2175404e43f583160fd416c86b3038a194a359cb9d07e9197e16c87b087eb02740c583f505b2196432945d5990a175435943f587ea321432f86b3897a027232fc18b05b20fd404e85d58a7e1614404451f9cde2efa1fac18b05b2027432981cd0eee39bc29f84bc83170fd40c5829e89731acc8984413a1d643b41a743058e8a1b04407418b813a062c01c851f060a1eec0c5c09d031616143af418b83160a7a1a2c41506a9062e0c5809d0e86104c29f82c1080e1a4418283450072147c3324345813a104c29f8344882b3b443eb441383160c1432181d70c7a1d0c04e86c701e20d3c4608ed11f721f5c78d8fef03a5062e0c58651082a12e430485d48583104c160451f871a3b8225cc415068a0272182c305053d105629f818b831602721dfc85b0ca50c1604e81c9060a10543a283bf0d062fec3698fa50c9d10561df8e470f8604ba1dfc1c90c9a0c1604e8305077e105410c9068882b071c0e08ee106ca39bc5fb85330cbd0efe182809d038e3b841b2841504de0efa20ac09d0382071c77083651cde105428f873711d110565f584b90f9a105439a8ed106a90efe13481c1038e39bc2a490090fee0a647959075077e105a182c1c1013a0c143b186831c8e04bc3e18585049e063c7db847518991f0e0b187e08ec7072404e87630baa14cc3294763860a1d8c34484828ec702743b18f8917f11d8e0e081c90a3e17562ea86528ebf39dc25f45d58e7e1f0a28fc53f0e7e03c41a788c11da2058c5c4822b04223eda209ce7f0a3d0d1673b84bc860b421404e826f04420724329873f0dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x274327409f867a027c241874310aa014416c8007104a193c35b86bd0b0605e411f861b0142062c14a8819027e1d5c7d587968317001c0288efb05b22b34171848282f3120c19e874300a20b4c003818b053a3c7c8148e87200e2d9430f813e813f001c16982d900a2120c2288371104a193c2c18703082213dc00b877280a30b64169800700a20cec04f86dd0da61c840048ed9017e039c88784290db61b4c397860d20ca3b1423a8f3b1fb1039e76c8773002e3b0a05fcc09002e105a058c2491b39027e02882d9000e02c414a809f039a071419386c70ca102c602882d905a6001c04f829d026a02c41568541017e0c52058c2d900a2027c09a829d01ce150405886050ba502c6371860d016219fc3c340e780a20b4c14e86d9000e312441e40bf8db220f41448637017e0d8c2d88f7d010e034c80840bf8d7e3c2a04fc05105b2443a039c0390bed01ae6fb80e91b290146039805105b20b4c003809f039a07243048607017e1b7436987210e6201ac19e80091db2039c00b8a9d1756408a073c2a50ee62a14762406b8e5a0d4c1048f2500d502fe0038051052a027c0398e670c1207140e682d9055a0c9c76286510e86326c05f8ed111820cf43288acd08f210ac35b8eb31fa62db40cc40bf813e01cc16c800700a20a540e681c5064e19443a18c2b1cce0ab456686090ca21d0c1a98ec51dd211e4234850902f2005c4708a2d023e300204fc07305b20b4c003864f0ca61c0c3a186811dee027c36e8fb505c202fc19e800908a23b6446c8017054a3a8427c40bf86c21b743818353065a3c940a580770c420964424902d09f1027e16c864f0ca6027c19e807303a23b4446082d300a21d0c3408739034e1a4456685410c1e0ca423c842b0d6e3acc7e98b05017e07040e388e6817f1ef447d409f85b2194c3a1835300e607443488acd0a82014423c84690a1205e400a800f11be075a039c051017e01cc19e85d7013e181c5c787211415027e2ed8187067a1d1416c82d3000e194c1f88a0b11dd01ce0038051052a039c0e681c5039201cc104832705a602fc16c86090c0e2e3c2be86510e8a08241a98c39090211b475885cf0a1210545b28f45002e23844be83b500c2027c7e4441589e20f2400b812110420ed46948ca111d6146c479440f8f661ea443c43f587b23282073c051017e1d141a982d90ca60fd407380bf05b2194c028878304123ac2073c2d90ca6014405f874506a6039c1fac1c1090211b44e985091f6d039e02880bf0e8a0d4c07380bf000e0b6461c897d076b148c1b4c51913250c9e2f4809c84131cb452f40bf882a014414a82d905a6001c05f81cd038a072430082090a822b34203809d0ca21d0c64d83530b221dec10c8b651e8a13ac76f8017223a1e5462a4219959a1504410420980a202fc0e68609038a001c3c280f982562f1a05fc2d9017e150456683a107e9039e0eb8178817f001c16c864f0e06194c028829505a602fc83b8665103e308c10c87ba817f001c02882d9052a125c25f864f0e0604ac05f4061994e32841ea8127000601840948d6c817f12f458e803906d1027e4488379111d027640c8abf003501c642a8e9e80c335e41ea8d7a80a3018407c805120c20ab2028c0f900c20b64169800700e214945ce83b50ca21c0c2f4829d179e1b9436f8289013e07ec028833d031e061c1528a850c4218a41e2820880a32f3c003806101f201c416c83b50ca20a7437286df051214945ce87030bd2027c0fd874505a60d4c4438f45013a188464f80bf19922514652805101be038c57f40bf98a200ea04ec7030eda13e2038c0f900c21d1416c82d3000e103c32887030bd212345ce829d179e1b7c144883d0c4218a41e28071067a063c0c382a50116404412d85c91c6607ea038c061000e0a7414486df179e2e7407c874505b20b4c1a98f45017e40442d383270102094404f8071013a12dc57580e70b4112de29189b2891b001c32f86ac881f18dc33f8c6f0c1a0a7436c8ea3107903e616c865300c211d403080f9076b0a7436f8eb081f30b4c003829d0db220f414486df179e03e41d08b9d00c20b6432786210c52327c01d83b507b7061c47743b58e8a0d4c7a290110b4e0c9c040855b00e1082612d808a81f3018461c800680c30b6403080f9178215045668407062a1d0c1044315835e0e2c1ce8b4684131a1439c8c6f086a183207cc2d901f21d0c32940f985b2194c16c8061053a321c2a082d305121b7c0038681176603e41a988c1054a2dfc80840f9959a150407c41658cda19ac4d34103802e0e9a07cc4070f1e03e44be85671dd216bc79f8a0d056d03e618983150f4d018607c80611da20822030c2d901f2150409a8061020504d60f683b48207040c24182d901f21504169829d050e147c25b86df0e720ddc37186d9179e3a94445866912fa13ec25c83ab026a357441d878107b504d644b89a91546268a081c2d901f2150414e87f705a60d4c143851f0dc61b6436f80070c9e040c01d84830ec6028411f4103853a0a247a28b470db2327c1e18f97165503e614e828705122f3c16c82d3000e03e456689070206103c4608ed1054a40442c9816517122ac40fa8a0d125624ec09a8942881f001c16982d9053a0a2407c8acd081e2f3c14381030db220f437183530e6618346198037045e20840698b65010a) (ReplayFast.packedGroup 6 0x1b8c35041f583ea31145ce41e38dc2078c306431392ca258c2118958860f124c583430580923b8204dc1c5039a1e147378393013509ee3ea827b1cd90b8e699833285b319dc42b420986e61102011c2090045049e34286e31b060e743064003824e35bc00142b781d2037c6f988c91b890a9615286f111fd0a963748c710e1634e443388690771079e14f8b2303cd0a7e1c180870d55061e3658186852f076433089f284f700dc0fe42798dea0fca139c6e90a36124c74b426f89f613c4267426d810a07dc177426b9592100c56e416d96ca2fb40b682f084d315dc844425f974229ca12acc570979094639b8800849b2b0c62187ac84933ecc2d54229812615bc55b8c91060e2902113c0e91b19085e2ca8216844723ac43a88f0844313ec46882c0842f363c6f880e919f108261b9801a8287085c1048142842f394467983d71ca508261ec83d319e907f63ea806f00fe048a0f0c089203907664238b30834f445c114418f8e6a1c7a0c4c5751601061e37590308307215408e8bec828733dc1ea8e56825f2c9c2af4105820a19dc33a867313d504160828a070cfa2c3a082c6790cf627b2078c40b06e902fe36c83f707c620f205cc6df00a300c414e400782de001a021c3b3044d00be4de84f4800f40240178051000e010c0c683fd101a02e436f829720ca050c74d40b9805e010c0288bbd101a1d142138209017239f41108ec9117902e6406820913a9010e0288f89005e014402180b90e863a941378e47025e04f4645818304a223da05cc051042201440218105017203c405f4105853e071c77040f1805e062402180190906340c0ec808903f902fe028834c8173010c01780b90e6a0d2c6028482817334f42414043805e02e402180b9005e02fc39f8edd090502fe017805101720e8c0038e951132194400b8703138d02e605c8051017e1d0c1a7802f06aa08440c4879501e20ce424240f180a200bc05c80bf0e860d540c187ed000e0a6437286d91a1e15047738b96817f014414c8285017200bc02886530e7e03c41a7818303121c9a05cc6c7044502a63b08db6805f01447c49009005d027e21b8738805f027c3a28051005e0d541ed80a8805f027c054802f030e11b477840b18512034a017c0a904de027c0179065000e01443a2835105320a14601854d0b4e02e2017c00700a2027c054826f0e8a0d441358297005e1b9436c854d0b4e02c405cc305202102a604f8051000e32cc0d380b9034e027c3a28051000e02a41a78355031e061c3f6821105321b9436c86e3150a1e5405f82ad090d02fe3a28795087e2cbc1e4818f19661e5401090f881530144108809f0e8a0d0402882990dc61b6437281a7013e001c832874519660d44054818704f21fb41268a85017e43e408241a780a20a7a05fc2ad0f0d027e02881a52012078404f8051017e1ffc36380f108f21ed205fc051000e078439f8597017e247c0d387cb10e20a7a0d3c05103c21cfc05f8007123e3a5404f86850dfe373430081a70dcd02fe32680510532027c0f08051042e1a241428287017e071c0338d98817f001c37f873f0dca104c10b828505121b9437f873f1b06327c1e180bf1c4a1d44134834e842f1cfc14c81a7850a069c3e0825483c3402404f805104921d0c12f8355069e11e42348655013e09243a1825f00a2085c23c834f0ffe11a4284856703c22b345f3888b190626ca10bc007013e092402882170ffe159c0f083c30c6e0a7c108829912fa360c0e38acd0f1e222c15b826d0ce21b3463889b284db26544d284e91355097e3638249842e027c028824917d2114c751879909161ccc39a80a108810926124821700a2001c1e2821120060d32124c8b7042d08fe304864e842f0784028800712c20a620f0c09f00a2097a0d3c88d04a904168738b2f0791027e04f8482817f1e54768827a813f402404f827310aa064c04f88550e8601441a882111805027e3a1834500a3001c1698051013e02fc0d3818d08ea04140a6833b0012050e3908ed90e621b4c36e85cb1e9613e45b28142829b0634196814b0e4628441b0880500ed052e0a5814d05c23d0419541058e621c84369872d0dba177c073847708ce169c0828009080a30a42ce41a7817e027c02882d9000e069c2a081e11cce3c520f0c6dd195e0e241cd86db0da60b64000826d067a11a40f041a79df62b3420340bf813e1c8436987230dba014416c82d3000e02fc0048f250f2a069c61e848700020e840db83e8834f1c8436e86d3017e002439187951e4a121204fc09f00a2163c3ff82d9000e069c76e8349042e06bc14a81cd038a0c9c3284223a1ce1d4a0d3c2d9013e01442c787ff0ca5027e04f8051034e109c10482b504461e1a104c5890d91079e22a8486834f027c3638482813f027c02882d3000e079c0c685890e8a28440a08e3310fe069c5e7829d0db2043461241e780a2027c24182d90001027e0288007013e04ec08983a120ee1494003848310aa1d0c4508ea51cda1f9c8418123028e16a43eb409f85b2014404f8007033215042c48178834f34c415a4199892e32ba0c5cc9d166d027e0038051013e06342c487451422177c22a859f03ce05c4213818d172a3d946a28313166e003c7d782b482f32094329409f80a20b64169800709061d0c04f90d106a620bc5c9900709e20a9400a800f0512)) (q (ReplayFast.packedGroup 6 0x1c4443388350bfa0ddc08b858d0dde0d3c3fb8312822f039c3888867100e2654173898681cf1c2403382730706045c4338835000e0cec0d880e702b506c600381b101cf301c073834b10c61f3a073c0690d12163c69e8e8d0c5e2fcc82c800907ee039a0d8c383000e0cec034868903fe163c19481250a760fec2038c070e720d2448d83431aa233bc71681b11c7d0cee2c78b7084e7001c2378272862703cc4d289a113f6266a139c067022e219c41a800704e6218c65a4273822e219c033820b132a26944a289670ae229a20eacf2321a1045e388870d0dea045a0d8c2371951045e522874f0a3a141c513884f147d019e07281b1000e019c36686f50f1a231c4278419146611bc3a7871110ce201c257406783621c34433883518823a4c1bb81bb070e1c3443388351d2606ec5e781b106aa07543868867106a3a4c0dd80670cda0cec39485e50cda1c3443386eb06260e5c46b890f04e62472033c1170b021a245ce909500ce2d1a1cbcffb14fe1c3c53a438388de001a1aac1d506aa179433681b118823a041bb81bb07060e1e2c58808870719b42f28e8103760cec5e7888a86ab1bd44ab433b85d6303c487898316510c9e01a829c862728cc520851b06750756003846f0361045e142800708ca11cc284811715e106c62fa898703620c040dd81d50bca0c4a0eac1d514890c4e33c85210bf106c64c380e503621bd418081bb0bca3cda0d8c383000e19e418081bb1976061c18981c1038e28e40d843138d160c9c53b8285081d0c06384806315810bf62bd818685f711c447c42f180220bf20dcc5f103710b8e2b484488263072409842c38ba224c213cc7050c3104de1808136848b21e408f415d848a057212acc47114907562f290ac80c7001c0ea8cb500c63fcc05f89ab132a146c17d898683ab018c0038ff3017e1ba484f827903aa0b0c3868867179e095458a890114da1bec7fd4255979e02fc03181d51fe6001c161870d10de1e4c171909f0cf21ba47f9800705861c3443382f110de1e4c14e86e504aa315c27d85270fee1e8c7c98b4f0f6e2daa178c9211ff62a02171d09f124632345ac427980c60d5413c41d583aa018c84f8ff3179e261c33c81b1109a1bd4594890f136a29d20eacff300c6427c05f8a4712462d6437a870d10de1e4c646406384f2001c05f81d508f61c2403141d5800e0bc40ea42c3a20a0b8c3c641d586260e0c7f980bf179e26545cd82c3145e2c544808a6d0dea1bec28d81d485872e6c33c837f0da211fa031c007053a0ad437286df0db21b8c143828900c6109c00d8c0b01ea192c508872b0585095612a829c870b005c5a34355870a0d5414e43858b5e02842df806d179e0a7400885631182156a1aacbcf0b5e1d0c34186df050e27f42ad4187830e0baa173c57706fe12b41f942799fe61c241738278868b1d0c450427984f20c4c4ca89a50992261a189c0bf13550bee26483f30dea291213cc00705e202fc4ca89ab130e255c28d827885cf001c65a82e685e314c43fd42e7979e0e12165ca0f094d0ab62878ad6852f0224784428d83b60b42140c497071a2dec1cf838d096106e614681b884ff3ca448e420794fa090c1d78a4880b7067402d41eb8e0e1b9c27a82bb001102fe05f8297026104364ff82f0817f2f3c05f40f587ee0f7a05fcf2d017e039431d8006817f0ab438483350e120ab40e580bf1fe6043436880f4821b31bc1aa40f581ea04342bb8b150e2227bc436875b15361fc4589410da1a61c44436875b1dda270487b89c2817f0ab40e5870918de0d543688297055a072c3068737053a1b64869820710da1d6c05f81eb021a278418989c5190507ae384820710ce1f4413f90d301ca0d140c682cb028203cc4b382fb03d60b9a05fc99521a6039400389a10ad602fc14042979e5a0e1a07ac71110da1d6c433884501ea0a5c598438781ca001c1cb8387168d0e563a08f52855b3cb45e78709070a2f0407280070c76191488283550db60ab438688670dd2222c86b869b0cb506c64638a330362146c36583f2870b0e1444590531136261c4ab857b10a10e161c280e5000e18ec5cd888b132a436428d8c82870b0e1407285b5000d0e262be855e870b26cc1c2838920a60e541a3878d132a0fcc4c343958f1a26fc47e8b1b18e10e2614e83851582001c3728c57101212f42b384fb20a6222c34a4385853a03940038645070a2e6c869888b0f450e163718289050e001c666860d0e6e1faa1c1c47b000d0dd603f83ba867b0a7419e83ac83fb0d3c3ea803503f90dce1b3835286e3186c74343558d0a0d520bdc30102f50d567eb865086a706b450942c3877a0b0a1a7c23b22310d364748395070a0bf400d43459476056c385886d0eb62784189815b0c220bec165409b8b1a026c18387d5068201fc0918b1e868301bc4c6834084fb00d413e4341806a200a183c1d71a65026e00381cb0b1a311c293809a85031ba41a0834d068a252c4bf893305020c1c17d87c8869b265c49f898f0a020bec308434594761ba41a2834d12a6251c2b2894e869b0c1c140834f05f60d321a7c63f126d0d3637486f8868b24d44a6898b1312179c20184950ccd0d064b1895912ca256c4af895d080614045cf433d8396226462390fb052a2dd2139c28104e50cee249840c86671a3c2018662864f1ebc17d8cbe862b) (q (ReplayFast.packedGroup 6 0x1d40eb8b2f01ae420405285870e7220740ad81771f8e098c318842d0286158453e8a83224608a4358415b863e090c17b4075800e0b6c38d805100860a54018863d0dfa097405280d900ea1224042807f0e6e1b9c7f6835d1899029600381d902ed024e131814280872f3c00382db00a218f437e8639053a1b9437182870512024c0ca815b007a013c0268853010201fc04180a50026168c0ef80430236139419b81f50d1a31a450688a3114e22c4457875d1159056e0038093032a0a7414480d705b61c6c028863d02ee09444358482812704b400382db053a2f3c14480d70dca1c6c02886390c7a1bf4159809304ee25f450081830d1610f40ad4183800e09dc3fd828901ae2f3c39c858702ee094c0ad40938ff60a2406b86e50c722f3c31e800704ba0e844be81270e6e0a7c0f3863104ae024c2a4814282b70c7c173827305ed024e189882080eb41e4362405b8112151a028c00700b61b7c0288723063e00241ff82df040e152a02dc00705b6016c171873b02b6024c19c807508d6163433281d709821fdc29988a103f901d6171815b000e0b6c04980750a723d9413e407585c6056c00382db01260ce401882fb104a215419b80d900ea2082049c00705b61c74049815b052a001c16d82e30e76016c0ea81d317aa085c33290771d4a16140c1421782b607545ea800705b60b8c0e98093052a12f43c5885519290756049815502b600c400382b5012605540ad8031000e0b8c35e812682eb37cc6fb83d519ad024e00382db0e3a056c018800705b60b8c39d805b012605d40e98bd50cca41dc75280d70b0a085c0ca82e7068905d61d0810303a2093a049c15b0062001c16d82e302ea074c5ea84bd1b661e2c24e83cb032a048410b8b0303aa0c7c0498142842f090c18f821682eb056c018800702ea0cdc147819504860c7c6f7822719ed05d60ad8031000e0b8c02d81d1051e090c18f82e516ca036403f816120a205d463588ec82eb394c63c822282b7001c16d82e30e76016c0ad81750672200c235858d0cae34cc40f8bcf0a6609ec2c68249028e0d0401b8433059509266d585cd049105d60b7800705b61c740038323032a056c02d85a306760d1441c849d02e90d1683b81748677056c2d18bcf12fa001c02d83451072127419d4345a0ee0cee06b82e68647056c00382db0a661fea173c31f05ce0c4e2868a7c82b7001c16d82e302b60ce40518313066e14e442a80d910420c5e6d587d686270b8c0ad800705b60bee35e89da82b705bc0ad8539000e065414e828901ae05da0adc97d05c6016c0e8815a851f0f34147415b973626ac0ad899484e31a0c01e804f04e208ba17bca0905cf1d2407680e1198d085e0ca85ad042d0b964bb894912f206dc06585031b890b8e02d864c84fb276c2ed8b79087a34c2051c03d009e0b945e7829d00fe028c2c187c484bb1cf473e4103801e040a127c0d7056907660c8807880b7001c16d864300b501d66d5912a80b7016c0ec807483f736ac80141d9800e0b6c38d82f71dba276c241405b800e0b6c38e807500b62f440e48687173a0a14763909480b701d4429800705b6196402d860b03b210d45ec819503d31d6406c817683b3214c0038ee30906035c093c5dd02ed016e03a800710a60b6c32c8bcf04ee3b1c34e83770bea1c5c2ff87dd03d2106c1c581270dce123c12781d91c02387471b805b1aad07660fd81d8849f001c7c6825d03c907ee13a90d713622f142bc865c83d309dc59081fb11b901d600382db0e3a001c16d864300ea001c16d81e90e363b74241860713b507a6003807521f62f3c637829d063e1834144873701ae0b9413e83cd028629248918a7d075e14646808d9501be371a03ac00705b61c7400382db0c8607a40e681c51b620a54018800705b6093c1e687170e36180430386e70ef61ce41478c9500fe01d2147c31f051d0ad60ca8176849f1a74003813103d207340e28db1052a0c5c127803102da097e12f825d84ba05da127c31f049d07a600382db179e07a4321831f025a0f3413e828f8286024c524912314fa0ebc06285191b2909f634e831f062e090c72d8d911caa12ac4bb4273941a26e2127c2430fba396a0f6c6851cf507a60f684c082ef20840f48d2911da05dc3e9424d801e0a3c42542259c1a112c709421f8646426c11541b983e606e20eac00318d20f4c65341b5976a006c3bf8fb501cd03c61e080f0834f1c1c0d340e7851e039a0d8c6eb1375056e0ad899a834f0a3c6a3412f90ee04ba0c4c839074a12f20adc49109fe42320a6c5491eee110208bc1b5034d03ee07d8a66820b11c417d82e30311039e25186ce81371b7c69e406f81ca011e003804708f6011c3a1800700ce1c2408b84fb02b616341a28cb517aa01bc25d88bf01361b74112406f8e861a041c78eb6808f001c03380e700c601bc0e381050e8a16240d884fb07fa11f402382b5044a087c0a641b181ce018c2fa8dd70d5d0416073806300de071c0e081bb000e019c0ad858d1cde1e1455a83770f1a310c3868867106a041464b415b9702045e073806303761c4443388351d25041633c8b1480df039c03180670bea04142c4806f0d16093a037c589031a2eb43a282b500de09f40ea41058bea019c07380630376041427d8b810b1a1bbc3d2878d06ee0932082c0e70bea041403181bb00ce) (ReplayFast.packedGroup 6 0x398401680e31bc240146e3400b825204f472e8d551cc237dc7318e35004a0d6c20e815103b21fa4005413d8a362b3c2018ac4825f33fc6808cfb1956148c28d841d158904ae0958cff1a020da4135412b82e604a66fa80ef1cbd04360968401021904960038ac08187030c33f81250c1a1b6c5fd4125839a0494061858518c9049606185850bda1e12061c74101e2025c2c2863708f604941e68643025a11d430480bf01862d82092c5850a4a177a086c67f0ba503ee4798519121903c607884750d8605c400480fa81e303c434940ff85160432078c4750d86169433f874108f612042e386b70d8e03c42e740fb8b8e2092078c67f0c861b6c3ce8009000203c40b88b1918a207a46148c4c812f11d433f80fb012e191488980ff00a6177207fc67f072a41a207dc643012e068c58140978c86025a076c8e11d460dbc30640e187aa25f206fc01505250186852806113bd03263c2812b1b61030e33f87f3072a432c07d8401080a0ebc2ec40b78e7631d2059c75f2101029e5b290790912157a04fc0d5017a12f204bc0bf1365023e7698d9c80eb00543c8405982d6030c00d405785da3eda027c453009e20bc2438ad300d9013e21e810717c500f622983e31d9900b60948058803f00f466e81d5005a352401e8cdd0386378c05385db003e064c05b81611c2636a402b83d107c20fb470682251c1613441ac804f0761015e0e18de30bb6085c00fc1c31bc6176c0538c3b07ee007c0fd848b0906022422884570b1e330c04f8207077d007e092802d1a9200f466e801f011e070c6f186a901fe1b1c70a8e07047201d402b876b0ee23e7c1328329200218c40a4912d1c2501d60ff8205041a380c03a8df8809f1fd43b485ba807b0fec027402d8386378c61d8223027204f46c0821b007a106c032842f087a10e47078e0b06b6025c66e8f0f1d7e0f441f28e11019238340708445005a36a43f290471ee22ff47a383b0812f00f42178e0f087a086c0e18de3044604e46ec8d81016604f40928c3b01be03b46d48e110c26055c09783431236384c7048e07088e153c11b80971ed900f610d81c31bc6088c09e8c3b007a2094241403d9b0200f466e80ed07ee384210dc1c31bc636042ed8e1101da086a111c1c31bc6029c01e8cdd0446064c2ed81d583aa3842111c03d19ba070c6f18161104e36a210dc03d19b904be0b0812e82af070c6f1816102ae384c097d0b309ba02f409785ac842f001c0ca41c3838633746c080eb1c220fe4027c0a7009d08561f384df09ae27e20eac0ed1b01029e05380ab1bc633740e1c0e91b01068e23d800080a7002458c8c1f034900ae39887230366106c0ff821720fa07540e182150c12086c7db90c316d20a9c1ff90370a960fa4849836106161084226802b0346014a0eac723042e41f436f86db0da61b7434381d507220e0421c822f08523a6a10bc6db1b8206cc34381c9045a10e460b414b82960cb20d9cc070366081c0e488368367190c0d94207840e191c003420780d206cc34381c915622164637860d048e0e440038fec83f319d467241f583020a140878bb111c60e120f4c59b0e71079e162800683b3164c223884083ab183439786e683a7390471d84c51c7d044e37486450c6e044c4ec907080b30d6c20e823d0f360162061c6e10dc6030a035c06b1a0102366ba808c833b0b4c108402380360d9c01140fb8e421c8c3218add000223cc07d86db01e2424a0c2c1c9017d060e16a804282b71b9436b828c82770ab435685448227044c38641278b9e1442089c6f115cd044600382da81e319fc81b8f110c1900a60ce8029221100de01c80372129028e35a8eee813f082c0fc409399e2153c668407580ea1ef439186bd15a501d610587bc80bf41dc40f80c680a32084694805109c603ac66040519a5232b46584043800e0b6c38e800700861c8c18f86df0db61b7416d80510dfa2c7414e803105be101c12185192245010e00382db00a218e400382db0086017c2c6871b0e3a1ce432b8ef90f4a126c01c812680bf001c16d80510dfa017c14a8c37000e0b6c38e871b00a218f402f8295008601d4049845d0905024e00389db012607842a9848701370edc4d54093974a08743458185135501d637e8031000e0c7c03a83370126090c0ad907901ae396408885948127001c18f8e85012501d62c4807501ae0364244810880eb001c18f80310136098c03a409b8062056a02fc043000e0b6c38d871d00be04ec04f811280bf001c16d871b00a218f4021818300be114c24190030a0a3a2202fc00700862f3c051829d00a20b6c31e871b13b6060c31086290dc61b9437e82b300be32dc04d8fc11b062804078825b175210f45bc405f8b121a2c229807900be121a0c1c00705b61c74021829d0512035c0518bcf02b60acc03ac1431506448c173837d19fa0adc6c94043800e0b6c38e8043052a001c16d80510e3601d40c186390dfa074c01c8367059a0e920e9c63d1ba6120a0c1c00700ea065416d8051008600c431e81e880eb001c16d871b00a218e4021807508121e2c24d858500721ce4093c437074902966738e2907aa389a03ac00705b60144021829500ea055405280070062097a052c63d000e097405281e10aa6121a052c00700622e9410e812680eb001c16d871b00a218e40218295006206ec31e86fd063e)))) (q (q (ReplayFast.packedGroup 6 0x3e2c14181210156135c63081090a820b1c45d4121857607dc5d2403b814205bc01d411991c220c407c82830c5a275c15f80ab815605bc02840f99f162384418816f034a03e4003875481f30a0c5e580f9059103f60f086ba8093012473740fb8dc2127c31340f989ce18ca079c21d1f0503262298215118501d61c98135039a0714064406da11640fc252838880cf03ec1334065802e0c140eb4047850a0c72016c06f20121c24033802d00de01d433d81ff00ca219c41a820b008d019e036889a805b19ec0ff802d00ce0c0484f81bb030e113c0ce888a815f1484388402d934a01d433d81ff005a0ddc0328867106a17f44c381bb0362018c5e78a6080cb1c4427d8efb15a100b62fa8075134a163433d81ff0f4a200c0cc87f709f606ec0eb834f217a07f4388901501e6219c17f802d102e2adc2aa8aae808f16342fa8283015e2b0409081bb03ae1f542fe806506ee1e9402388aa81ef2984105844e80eb01bc804806f00ea0bfc4b940758506298c33d907f030d01b633d830300da2694038c5211dd901b62ba89a480b301b40dd89ab0cf201c402c830305f901664d5892100da06ec33c857300b101c64d588b50cf201b40dd857b00b3113c0c340579fde2a72022c3ef15c100de24b8707050600dc29380450db62c72022cf2d050601d401b8ae10e0e125c0d6852706e603f40678c22806f01d402280370c9d011679681c7050603dc6b587071e5a125c0d68071187e03e402c80cf05a21a242c581a7067e011401b8c39097e0c5402b8169025204643448439043d04a60b4811f21461e9c3a340458b160a0c0228af481f303dc141897480e3125c14180f7184201d41d284bf01ee0a0c24b8c2100ea0e9407c405981ee0a0c6b580590b1615fc2c28299057e01c436a4059892e12fc07b87071e5a125c0d680752132001c1418d6b18420e947578f2d092e42640ee8037050630e414c8747057e1b5402c87a681ef3cb403a8037092e1cc4094816b01ee12fa0b5cf2d092e1cc401881a502d60ae43b784be82d73cb424b873102520a0c01b807502d6005c01880190e421b6c39787230e0e18d415590c3045630e425f84310ab203fc595416b892e1cc484c86db02e603dc54e88d902d614940f5804a81ef1c8436d8707010603dc0d2817705720afc0cf41778c6a1a6432941738e623aea0b5c7210e0e2a7446c8f95179a2cac01880fe82531cc424b83c3097e125c7968731213201d41d287211db21b6c0e0885300a601a40da40578e0e033c073805705a104762f888e0822f1c8407f83651d8503fe0d28f45001101d61418bd08097069478b804a806f0a0c24b8529023a00dc1cc838d072601d439686db0e42165c31c90cb001207ac15d832080eb00dc08e85290506125c1978128806f3bf408e852905061c1c24b87370e6a1cc42c5858d0afe165c6b5836701fe13343208075006e062207fc5f306a6004408b40758e0e3b2c30e837100ea3d1407f411d8a52433c39a8f008213003c01c909d195e0472022c497180e0114084900081a7220c6184033898200cc81340bb817605ac83b881f01a502ee24b8773017613d20afcb65084a13c205dc0bb02bd034e0698eb482bf128c00b800f02be2f1a0b8c49f1ce505ae24b8bc709ea1d2c27941618c1230da069c00f0026316c069400380060fd4634415f963a17fc0c44159886e120a0abc74d05d20f641eb8e1682a31adc5b941498a5214d40c1413985f21a9a03ec07d0272064209ec58517ba130209dc7211e9e3a2a053c5330e7a161478089870af604ec4be800704aa225444487651126029c0c1850d095104ee4c3857b113604ce29983ef0f4901f60af807c80eb003c03a412f8b1a0d32089c56d022504ae25c865282530e4c140402f894200ba090c7210679044e337900a82230884566410d8072217a07dc537000d03c6296823281db43ec30481ca81c700c413840c3979e194c0e281bf050a0a6408887230ca2307430086090c0e078c0e4828505321c8c3bf8705179e09b488f87b302b2030418c887b18c618d204bc72320ee031a04ac05b212101f609c8a9480db106c1804047871e162c29885270a6a32d40f781d700fa3cac4408edb166e2212020ce9303763cb2016c19d008d002e33f839501c601b423a802d017e180406186370c8604b423d8097000e0724076827500161c94152400b812e11d423d812d0c86030c01680bf0c0201b4076800701ca0a0c0e48c51038a073400583ab01e2010404a8bcd0efe0484815409588ea00b423d8007017e07240368097025a190c31b80c30c02038c076827502260104374800b0f721c4404a886718e20ebc88d867113c903b600380e5050602fc0e481c5039a1c8c3d9877f200a14f40bb40e3805a02fc304847b02750256016863708ea0bac3378b1280db190c19a40418186190c19a890f0c860cd423a802d018618dc23d80410f1221bc49285171e090106020890106f223d2020c51704fd00b632189b28017002c23d863717d2030c321812d01e211d404b867f09020f3407688e10c02004c19a806d00a6174c5f48053094200b426586e7022213b45f7402da0220a548028133169a009628b80fa8017030c321812d08f603c423a80970bea1d0408685df20d21adc3638589025602fc3048b03025e04a404a800b0a4601040ba8e5d1aaa) (ReplayFast.packedGroup 6 0x16004800f017210041f4800507a6101a002c7310dba000478182d50012003c1f485cb0bb60cb400284bf0a790016200841f08961b4c36e80d1179a13e478680ff05760afc1708f4b00da0b7c185841b000a0242000cf0305aa002400086dd0e62004425f85408023002478182d500021cc4088816f080d000678182d50012004400082c1178e2b32000c011000e00040ca901b003100060088f0305aa00243d28acd000e003c00e803100420c5c00c84830002193c382860f104a160c35e86b717c22154150882120d60aec15f814302ae18d40a78241200e03540aa8f7303ae034c05284851b2e110c3d58ff5218e3f3c0be830c8043001c2c788250ca6181c50b401d80763c0a00cc009001e05bc0ba40119e060b54004800f050614fc2a080371ad6004414e4013835e194a008c53f0a8213ec0188ec5000e06640ca885503321fdc0828783000e18044d982450dd2016438880610f66232c83840099e620a0c007800900220a74382801d05aa0aec15f80130db605dc3b74013803a0b5432980390e0a0a0c1b3816100be004c2c581d10d6a16640e78019204d007601c870510a60a0c0d2836702c209e403285990035006601b853e802f292c14e4013807202ca008cf31019900267968f0305aa0024382823e80133c0c16a823f0072214c14186090012040c1d0884b021a10e402940098c123c0c0078853002207040048fe5085241da008c03905aa0a0c00381ef039e2cbc33282d10be2162c329812b0c6a096435a86b901463d846bb85c309a6208c03f40099e06182401c8853001e0a0c00381c10022025c83b8c230bde1cc4004805305723d74411829720a218d4010814080230a0c024800f000e0b0c00882b900261c8c36d87ef0c69004e16a8037107214fc76b8c3e8023174414191010012077430e808e801f004c008801d001e0d8c00c8853004e005a007c363106200641b18f8b0506001c0078089052e0f14481400f86c60064429802715fa003c14183c90bd2040c01b809d1a65009e7c58283000e069409d82d1052e0f241e384c3004d0076009801906c63e2c1418007006a00ac06780bd003a15243738297001100ae42983631f1600ac2738ee509c2045a01ac6db0bc21b840098843002200641b18f8b06ee0a0c0038035003a0c442a488770056022414b86330bd215445b6800f10fa040c83b818905aa13ec29f847500b60c1c68182a30376012c3888867106a17ec52d8b5102ca3bb2025c2d5136500d60098011019e1b6c1b180179f160a0c00380168023004c1b1811d002a214c1b18f8b0506004401584e709c2045c373402b803a021c06a4011802a004400c83631f160a0c003803500962c841d38e91118a0b5429e84db13ae3b6409d80091d360d8401584d90661012e7d6801506c612642598ed90dce0a64178813b00122e1c7ae8e9b06c23e6c411829700ee3d54046825900ad00d600c8363000e014401a804b0b1a3bec25d801d06220a5c0ad404b800e06440ca8c39078d00d600a801106c60e9c748830906c6005400883a71d22049200cc72306c63e2c1418007006a012c00c826d1dbe037c060810f0dce44bc56086030489012e22980110e460d8c14183c9078e13340ed849709ce2f6c1d382d50c6e030a01ac3631f16012c04183c9078e00d40e081b8806b00dc3918283000e006401a832f0499012e1b18f8b000e012c043831b207204540f9801880970d8c89787231f160a0c003804b05ea0a645608b9105e2031c0608ecb06e5012e0f8808b225e0d8c7c5828303e6001c00c8035001e1c8c1b1800715822e4431580f306e6040c1d283c50b16053201ac7230506001c024824d225e2e4200cc7230506005e61183091581004e14180350032005c009836b06da0dbc025800900f9012e01a836f06da004c00b80190506001c026804f009601f63bf82130799013e1b5801705060af415c82bb137a1c8c1958f5d1d36208c14b82e106c2054c03b830f00420374196403581f2001c229883111c205bc2618027006a0a0c765862909ce440201dc2d5024900d601d8453000e2c3407c88e102de20c42618027050600d4027807d02d20284055809d002a17c426d8b368157001c083821e8143001c07c82d5158101f607c803b006a114c0038b0d106201f40738757028a175c0cb407d809e03e401d8453000e0aec470816f1062130c01382830ff20c544eb82bb00a1013e00380f900760a0c22980351f1620c447082b905762c34027807d0ff205bc2618027042a014203ec29d047604fc2c7912a809f003c0b487ef166e046c2c180fb028e18c40cb85db226500d61418327106200d40b48453000e2c3403e82bb11c205bc261802705aa0a0c0278ebd085e2b040c58015013a01a408f8b530431027604e85e9039d00d616a800710620284073801b006a2b02050c453000e2c34470816f1062130c0138011009e10ec03f82af032d01fe1788f56804f183c1d582a10e4623642a5813b153a009c5c3835705760d84195823500fe0b840a980b500ee066c0d082590d462d541af407f8e46410c3f7814b00ed00ee0b78453014202b401d85c3153900ee41882830076128c01e403b91c220c4141803b0426135c27380aa80770464470883101f20a0c003803b00fe208c88084e7007901fe0e388310bd6004403f808105aa)) (q (ReplayFast.packedGroup 6 0x6c22c8267001a078419283cf02d2058c1b680490032392c7248deb07d603bc049402b800a099c00d860f03ca007c010800d1e9a1a7c07e802a805f183c017804f800a006c3248b72805f00bc1fb80050036183c0f2801f0042003413380fd008b0f8c7a6402f87c6006c30781e5003e00840068ddf16823d341fb8005003e099c40985bd064a058c6f386151bd900ae00f88131bbe131c3be401b803600dc015802f000900ae015801a806f001c00a831e803700140108037010a03646db801b0e7e0d44022876080370034592801a806f00140f3800d164a0214040801b063e3b2400a8f9d0a5e00dc080401b804204b400d4045800a3dbc1334021800a008401fc007005f0fdc1334021809a0844742400d800a0084006802f00020054742400d805e003201ecc8f135900be0338004801b0004006802b84220c7a006c0010019008639e853710290006002873d1e0214dc000400d800a00846598299046202a400686968043001439e80210a6e0b72010c001000e3b247428005000e05bc0008ec9063e32cc14d828901ae02a200cc2011335005600280150e3a084200ac285000e00040b68bcf002a001439b80450e460a1410880210e2e00bc38d800700020064015858700be1d64727815f02e200f2015c7230906423c2e78bed02e213ca00cc0050032421c2414015800a08440228723050a008438b802f0e361ce4303864d06e22064373802b0c4600fc0788015013601e45e1401580561c8c1428819002900fe003800100be120c3ac8e4f007e42fa022c6bd000a084438b80210e460a14017863d1a9600ac02284f10b9e2edc22a804e808b001431e88e0801301141fd800504ce16342c28195002e00242c580450c920dd404f8050801300142c680450c9212d40044045800a005c0c180050e6a2052004c585097a162c00b8045001201368978004808b00142c28267032a3c440284027804e005c64380210531010e30b87be806f02c40b6401d850a05ec5dc8136802b0a143d9801504da42fa00dcde519da03a46c44015802a0a440d581a905de42fa00bc0050a5230e46ea8045002e18f424140178a5237545e3801b0dfe005c05d401b8a5219645e34017803a1c1c01b84970506000455a8ae10e62005a007c043050a1c8c344858f00d2116c0c08bb10036003c026846508e629ac031808b1852092c681406382160bbc6ad8a4c809b000400387470dfe1c4c38a80d702de07ec080404388b61cec00240358076010c015852b006a2e6402640618c8626aa02fc55303c2122a02ec47b1361016e1eb897c80b30f644be40578a3225f2029c3af12f9013e2a185b2809b157c4d0404b8ac22682024c5511341010e2cf89a08083160c4d0403b8afa2682015c49f1341004e1f080c880170dec4be4005800a26ca004c37501b1001602480090b72002c10586e9128a226c33889af0606260c43386f5000a255a005c043001600242dc8013030a00ac013888b213e25144c3867d00e1002e01d89ab12ce06144e28185001216e45318995128a144c3388eec801301044d280e5008625cc00589b1030a012c00489ac80970014436875b0fe22512020c03b0082269400589aa808326940208049807606144d54041808200ec4d58013136202fc0e682f3128a265433b851b0e22219c024889b060634d2024c18d0b1211bc3bc404180260104013853100c6010c0e2813c80830d1c0204043807626aa020c0130e2221944088867100e266c4ca86f30922320444d90091336255c06584d50b2603d201dc06f000a219c41a8040803701740fa801a806b15744d0403186f225f2016c1c1173900ae5798012804f0e3c2c583f70981009674281bc804714d4097849d1df100860008042803b01d400040198b121c8c5ec4013800e000407240118bc638c2007c3670411001600288330e1900160088c39002200dc00780af00120012007c7110e1a1bc400740118da21c42007c52116b5002631d8000800b2d640168a04800726c48258944800325f400180050002174c781801d000a0b5439b860702f1000e78182d5000e25b478182d5024a000c35e8eb88007002400080050022000c67e8cb90bba03ac66a40039e060b540038ac1000200243c580130022003c0028f0305aa0084329846d104a1af41ca8127225616245818019004a09bc80280028033002400c40219e06004c0088009001e001400082d50016181c01085dd07ae00665d3801880270044004800500023c0c16a84750026194c30386010562177416784cf1f860062008c009001e00140008f0305aa00443c58125004611d432986070c02177416784cf00d5008e781800905aa0004007800500221e2c0928021001606da010c0070ca6025409886070bba00843b3852300d500865bb8ce8802711d4009401187a60f54004800500023c0c16a8283024a004423a85870ca6030c3288131039a0714303860103da1c142ee877b1042059c1308141004500467818009000a000416a8283002216244128653018619448478131039a071430386010e0a307488c85dd0ef639d409140119e06001416a82830022194c328908f039a071430386010e0a22e4410877f105900467818009001e001400082d50d52002c23686b70d8e209435e83950c9e049c8958d0719d6183c6828019013205740a182bb1041) (q (ReplayFast.packedGroup 5 0x19e409c8967050a011c0b6800b01ee251410587d91136065441f80551a760aa4693400b801a00144b98001134a15cc02689570dd605fc33c813912ce0a1400a800b0046265428a85c50a1620a2005c005001a25cc00089a50ae601344ab817f0272259c3918ecf13620a140b6889b032a00740fc80c509f600b4028803313290006002800d003226ac00d8013130e001c00080110016060c00a8037002e3a144ca83a100ae394a008c005001a004c4c38019135619e4375864100222654012813308f62e144d8803d18f900460028641135a004c00c89ab130e15dc1bf80211336140c008805c8043001432080010c9200d401e82028033001432380050c8618e44d68019132a005c4cd86f700a60082012c0050026029a010c9b1191e179c0214019801a001439e8639135a190c4d88013130e25cc3768577191e179c16c83330031006e002852d133614cc4ca849109f6004c4c3801b003f155c4d5401b801a001400989870a6626542bb852d133614dc01887fd10161dd43c486ed0e7a25cc5c68113003325143cf803b1c65004e2378005001a009c4ca8001000e1cf402b816f0306005401b852d1d0a101c73e80130d023f040018e2e802700140068001002a3a1400381830a5a00dc002816f00ae101c6c689db2251003601f8004800f0014897802b000a190400c802b006e00840038e39000a18f4010816f19da069400683dd0906056471d843500b60b5c71f4007800a0064015863d006e00840b78ced034a0054003800d00b2038471f8e3b0026114c3ac82892006036c0124019800a006c0158017004200dc0178e39008a007c31e8007003200347f68483087200a431c800500720084006863d090610e40ac84350eb2005c37e816f19da06940398c370fc61ce41158c9f1c761c646fd805b169900a60108d4f1c5600a46ff4045800a077c31c8d70805f0014015863d006e00840b78ced002a001c006805901c238fc71d84e1078a400c012402b935a006600d80210c1e079400f8019006e00bc1e6802b1e9900be00c80370036183c010802b1c8600f400280210036183c0f2801f003200dc0158f4d016e138439d8643002e05bc0d28015000e3a8c35e8e39036e0094744820e8057183c0a84019800a00640f387550c1e013c00d81e5003e00840224019800a183c00d8021005e0fdc133864900321a940f0846308c2074a00cc00507ee099c0178021001a00ac00c80fd08be218471f8de501de0fac6764019800a183c01783f700561164133801b0042006460a869f1bb638f4720854f0092012c36b818e803300bc1fb802b0c1e008400c8e3f1b6e131c7204019800a) (ReplayFast.packedGroup 4 0xc00289950dda0002002c005000e05240044001801a002c00780110002226c4b989a5018a0072007c00f0cda26aa007c0050c8619ac4d8400b800a000c2c78987001619d433c80611361002e0068003008216344ca84930002269428a858f130e25cc00582ff128a003c00f400b801a00144b98001134a000c2b3804d12ae16344ca86ed02fe04e44b380150082124c28a858f130e09a432389aa800700340028973000226940bf800b1356190c4d88013128a3b543ef8793000603b44ca8a630a2a417a001c005001a25cc00089a502fe002c4d586431362004c4a28ed50fb619dc17f82770006226c0ca8575181a196a009c005001626ac32189b1001e2a243358011801a00044d2889b0aea06544b9817f009a255c4b3831f1d0a304c09c400f800a190c00081b30c8e120a005c00d12e600044d2817f009a255c375800b130e009c5318011002619b409c800f12cd004e00680050022002c4c3868900022694013899514c625cc0bf889b170a0654062801313621924071832d0751004e00686eb02fe013433987d9003a3a12008c005001a00040058987004e298c3758973134a05fc0268957128a19ec09c89670e4641544d88ed500f61f6a005c00d0dd625cc00089a502fe01344ab841b0ae6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35807 : (runProg 6 (evenMask 217) (s35807,get4 s35807 0) p35807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h94 h104 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s35807 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R (R Z5291 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1876,Z6280,Z1876,Z1876⟩,⟨(R u116 Z2590 116),Z7563,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R (R Z5571 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2076 104),Z6592,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u126 Z2812 126)⟩,⟨⟨(R Z620 u5 5),(R (R Z5011 u63 63) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u62 Z1516 62),Z5725,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2245,Z6865,Z2245,Z2245⟩,(R u121 Z3048 121)⟩,⟨⟨Z782,(R (R Z5140 u20 20) u84 84),Z782,Z782⟩,⟨Z1734,Z5976,Z1734,Z1734⟩,⟨(R u126 Z2382 126),(R (R Z7097 u28 28) u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3755,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1115,(R (R Z5442 u63 63) u127 127),Z1115,Z1115⟩,⟨Z1934,Z6340,Z1934,Z1934⟩,⟨(R u116 Z2645 116),(R Z7648 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4924,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1341,Z5612,Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z6715,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2874 u117 117)⟩,⟨⟨(R Z650 u69 69),(R (R Z5041 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1602 u127 127),Z5761,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u12 Z2261 12),(R Z6897 u74 74),(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,Z6044,Z1759,Z1759⟩,⟨Z2429,(R Z7192 u28 28),Z2429,Z2429⟩,Z3489⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3789,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1146 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1975,Z6424,Z1975,Z1975⟩,⟨(R u116 Z2700 116),(R Z7738 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4959,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R (R Z5651 u63 63) u127 127),Z1377,Z1377⟩,⟨(R (R Z2188 u74 74) u122 122),Z6749,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R u104 Z2920 104)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5070 u20 20) u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1640,(R (R Z5801 u63 63) u127 127),Z1640,Z1640⟩,⟨(R Z2294 u76 76),Z6938,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u90 Z895 90),Z5230,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1803,(R Z6124 u74 74),Z1803,Z1803⟩,⟨(R Z2477 u64 64),Z7261,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3545⟩⟩,⟨⟨⟨Z288,Z3837,Z288,Z288⟩,⟨(R Z1203 u20 20),(R (R Z5520 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),Z6504,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u53 Z2738 53),Z7827,(R u53 Z2738 53),(R u53 Z2738 53)⟩⟩,⟨⟨(R u12 Z550 12),Z4983,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1459,Z5691,Z1459,Z1459⟩,⟨Z2224,Z6811,Z2224,Z2224⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z736 71),(R (R Z5109 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1678 1),(R (R Z5868 u63 63) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2345,(R Z7044 u74 74),Z2345,Z2345⟩,Z3351⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5257 u63 63) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u104 Z1849 104),Z6204,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2507,Z7379,Z2507,Z2507⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R (R Z5302 u63 63) u127 127),Z1082,Z1082⟩,⟨(R Z1893 u5 5),Z6300,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u116 Z2602 116),(R Z7588 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4906 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5586 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u104 Z2080 104),Z6616,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u126 Z2818 126)⟩,⟨⟨Z626,Z5015,Z626,Z626⟩,⟨Z1574,(R (R Z5731 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u12 Z2249 12),(R Z6884 u74 74),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3071⟩,⟨⟨Z798,(R (R Z5148 u20 20) u84 84),Z798,Z798⟩,⟨Z1743,(R Z5992 u28 28),Z1743,Z1743⟩,⟨(R u126 Z2390 126),(R (R Z7128 u28 28) u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),Z5454,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z1951 104),Z6360,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u116 Z2649 116),Z7669,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4928,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z5618,Z1358,Z1358⟩,⟨Z2131,Z6720,Z2131,Z2131⟩,Z2878⟩,⟨⟨Z654,(R (R Z5056 u63 63) u127 127),Z654,Z654⟩,⟨Z1606,(R (R Z5773 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2271,Z6903,Z2271,Z2271⟩,(R u62 Z3193 62)⟩,⟨⟨(R u65 Z843 65),(R (R Z5181 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z6060,Z1764,Z1764⟩,⟨Z2438,(R Z7217 u28 28),Z2438,Z2438⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3806,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1161 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6448,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2709 116),(R Z7756 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u12 Z500 12),Z4966,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1389,Z5661,Z1389,Z1389⟩,⟨Z2198,Z6758,Z2198,Z2198⟩,(R u104 Z2924 104)⟩,⟨⟨Z705,(R (R Z5090 u20 20) u84 84),Z705,Z705⟩,⟨Z1651,(R (R Z5815 u63 63) u127 127),Z1651,Z1651⟩,⟨Z2304,(R Z6961 u28 28),Z2304,Z2304⟩,Z3318⟩,⟨⟨(R u90 Z908 90),Z5236,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1814 u67 67),(R Z6144 u74 74),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2484,Z7279,Z2484,Z2484⟩,Z3550⟩⟩,⟨⟨⟨Z293,Z3860,Z293,Z293⟩,⟨Z1210,(R (R Z5531 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u104 Z2059 104),Z6524,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z2772⟩,⟨⟨(R u12 Z557 12),Z4991,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1484,(R (R Z5706 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2233,Z6832,Z2233,Z2233⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z745 71),(R (R Z5116 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5890,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2351 62),(R (R Z7058 u28 28) u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3359⟩,⟨⟨Z1023,Z5261,Z1023,Z1023⟩,⟨Z1853,Z6224,Z1853,Z1853⟩,⟨(R u121 Z2535 121),(R Z7449 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,Z5418,Z1098,Z1098⟩,⟨(R Z1919 u69 69),(R Z6312 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2626,(R Z7593 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4911 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R (R Z5597 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z6644,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u53 Z2828 53)⟩,⟨⟨Z632,Z5022,Z632,Z632⟩,⟨Z1580,(R (R Z5742 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2253,(R Z6888 u74 74),Z2253,Z2253⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R Z805 u76 76),(R (R Z5154 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1750,Z6008,Z1750,Z1750⟩,⟨Z2396,(R Z7144 u74 74),Z2396,Z2396⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,Z5467,Z1129,Z1129⟩,⟨Z1957,Z6380,Z1957,Z1957⟩,⟨Z2658,Z7705,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),Z4934,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),Z5625,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2162,(R Z6733 u74 74),Z2162,Z2162⟩,(R (R (R Z2904 u40 40) u52 52) u64 64)⟩,⟨⟨Z660,(R (R Z5061 u20 20) u84 84),Z660,Z660⟩,⟨(R Z1627 u28 28),(R (R Z5787 u63 63) u127 127),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2279,(R Z6922 u28 28),Z2279,Z2279⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u3 3),Z6080,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2450 u127 127),Z7234,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3519⟩⟩,⟨⟨⟨Z247,Z3826,Z247,Z247⟩,⟨(R u71 Z1169 71),Z5510,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6464,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z7769,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨Z538,Z4971,Z538,Z538⟩,⟨Z1393,Z5665,Z1393,Z1393⟩,⟨Z2207,(R Z6769 u28 28),Z2207,Z2207⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z714 7),(R (R Z5097 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u94 94),(R (R Z5827 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2313,(R Z6997 u28 28),Z2313,Z2313⟩,Z3322⟩,⟨⟨Z932,Z5241,Z932,Z932⟩,⟨Z1818,Z6172,Z1818,Z1818⟩,⟨(R u104 Z2489 104),Z7298,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3591⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3864,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1224,Z5544,Z1224,Z1224⟩,⟨(R u104 Z2068 104),(R Z6548 u28 28),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u62 (R u53 Z2781 53) 62)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4996,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1496 u94 94),Z5711,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2237,(R Z6845 u28 28),Z2237,Z2237⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z751 71),(R (R Z5125 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5918,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2360 62),(R Z7064 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3378⟩,⟨⟨Z1051,Z5271,Z1051,Z1051⟩,⟨(R u104 Z1857 104),Z6244,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2548 121),Z7458,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1106,(R (R Z5430 u63 63) u127 127),Z1106,Z1106⟩,⟨(R (R Z1923 u69 69) u117 117),Z6324,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 Z2640 116),Z7608,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4918 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5602,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),Z6672,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2857⟩,⟨⟨Z644,Z5030,Z644,Z644⟩,⟨Z1590,Z5754,Z1590,Z1590⟩,⟨(R u12 Z2257 12),(R Z6892 u74 74),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u116 Z3114 116)⟩,⟨⟨(R Z810 u76 76),(R (R Z5162 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1755,(R Z6029 u74 74),Z1755,Z1755⟩,⟨(R Z2425 u63 63),(R Z7167 u74 74),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5475,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1963 104),Z6408,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u116 Z2694 116),(R Z7733 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4955,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,Z5632,Z1372,Z1372⟩,⟨(R Z2183 u122 122),(R Z6740 u74 74),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u116 Z2911 116)⟩,⟨⟨Z680,(R (R Z5065 u20 20) u84 84),Z680,Z680⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5795 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2290 u76 76),Z6928,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z859,(R (R Z5221 u63 63) u127 127),Z859,Z859⟩,⟨(R Z1791 u3 3),(R Z6108 u74 74),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2454,(R Z7249 u28 28),Z2454,Z2454⟩,Z3527⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3830,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1175 71),Z5514,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6484,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u53 Z2729 53),Z7791,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4979,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u90 Z1433 90),Z5678,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2219,Z6794,Z2219,Z2219⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z722 7),(R (R Z5104 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R Z5842 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2334,(R Z7038 u74 74),Z2334,Z2334⟩,Z3328⟩,⟨⟨(R Z943 u3 3),Z5247,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1833,Z6188,Z1833,Z1833⟩,⟨(R u104 Z2497 104),(R Z7322 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3874,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),Z5552,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u104 Z2072 104),Z6572,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u62 Z2789 62)⟩,⟨⟨Z606,Z5004,Z606,Z606⟩,⟨(R u62 Z1504 62),Z5718,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2241,Z6853,Z2241,Z2241⟩,(R u57 Z3033 57)⟩,⟨⟨(R u12 Z771 12),(R (R Z5129 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1723,(R Z5960 u74 74),Z1723,Z1723⟩,⟨(R u62 Z2367 62),(R Z7074 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3386⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R (R Z5284 u63 63) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 Z1862 104),Z6260,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2582 u52 52),(R Z7491 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1078,Z5292,Z1078,Z1078⟩,⟨(R u53 Z1879 53),Z6284,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2596,(R Z7568 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z322 71),Z3879,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5576 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u104 Z2077 104),Z6600,(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u126 Z2813 126)⟩,⟨⟨(R Z621 u5 5),Z5012,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u62 Z1520 62),Z5726,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2246 12),Z6870,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u121 Z3058 121)⟩,⟨⟨Z787,(R (R Z5142 u20 20) u84 84),Z787,Z787⟩,⟨Z1735,Z5980,Z1735,Z1735⟩,⟨(R u126 Z2384 126),(R Z7103 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,Z5445,Z1118,Z1118⟩,⟨(R Z1945 u40 40),Z6348,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u116 Z2646 116),(R Z7651 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4925,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1352,Z5614,Z1352,Z1352⟩,⟨(R u121 Z2125 121),Z6716,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R Z651 u69 69),(R (R Z5046 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1603 u127 127),Z5766,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u12 Z2262 12),(R Z6898 u74 74),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u1 Z825 1),(R (R Z5172 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1760,Z6048,Z1760,Z1760⟩,⟨Z2431,Z7198,Z2431,Z2431⟩,Z3491⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3801,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1148 7),Z5488,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z6428,Z1977,Z1977⟩,⟨(R u116 Z2703 116),(R Z7740 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R Z436 u74 74),Z4960,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1378,(R (R Z5652 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2189,Z6752,Z2189,Z2189⟩,(R u116 (R u104 Z2921 104) 116)⟩,⟨⟨(R Z702 u94 94),(R (R Z5071 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1642,Z5804,Z1642,Z1642⟩,⟨Z2295,Z6939,Z2295,Z2295⟩,(R u126 Z3305 126)⟩,⟨⟨Z897,Z5232,Z897,Z897⟩,⟨Z1805,(R Z6128 u74 74),Z1805,Z1805⟩,⟨(R (R Z2479 u40 40) u64 64),Z7262,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨Z290,Z3854,Z290,Z290⟩,⟨(R Z1205 u20 20),Z5522,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2023 71),Z6508,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u53 Z2740 53) u61 61),Z7829,(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩⟩,⟨⟨(R u12 Z551 12),Z4984,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1461,(R (R Z5692 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2226,Z6814,Z2226,Z2226⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z739 71),(R (R Z5110 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2346,(R Z7047 u74 74),Z2346,Z2346⟩,Z3352⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5258,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6208,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u57 Z2509 57),(R Z7413 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1087,(R (R Z5306 u63 63) u127 127),Z1087,Z1087⟩,⟨Z1898,Z6304,Z1898,Z1898⟩,⟨Z2605,(R Z7589 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4907 u20 20) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u121 Z1274 121),Z5588,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2081 104),Z6620,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R Z2821 u117 117)⟩,⟨⟨Z628,Z5016,Z628,Z628⟩,⟨(R Z1577 u63 63),Z5732,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2250,(R Z6885 u74 74),Z2250,Z2250⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z799,(R (R Z5149 u20 20) u84 84),Z799,Z799⟩,⟨Z1744,Z5996,Z1744,Z1744⟩,⟨(R u126 Z2391 126),(R (R Z7133 u28 28) u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),Z5455,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z1952 104),(R Z6364 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2651,(R Z7688 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4929,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1359,Z5619,Z1359,Z1359⟩,⟨Z2151,Z6724,Z2151,Z2151⟩,Z2882⟩,⟨⟨Z655,(R (R Z5058 u20 20) u84 84),Z655,Z655⟩,⟨Z1608,Z5777,Z1608,Z1608⟩,⟨Z2273,Z6905,Z2273,Z2273⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨Z2440,Z7223,Z2440,Z2440⟩,Z3503⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3823,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z6452,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7763 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u12 Z503 12),Z4968,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1390,(R (R Z5662 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2200,Z6760,Z2200,Z2200⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z707 7),(R (R Z5091 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,(R (R Z5816 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2306,Z6978,Z2306,Z2306⟩,Z3319⟩,⟨⟨Z909,Z5237,Z909,Z909⟩,⟨(R Z1815 u67 67),(R Z6148 u74 74),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u104 Z2485 104),Z7287,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3572⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3861,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1217,Z5536,Z1217,Z1217⟩,⟨(R u104 Z2061 104),Z6532,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u62 (R u53 Z2774 53) 62)⟩,⟨⟨(R u12 Z559 12),Z4992,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1485,(R (R Z5707 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2234,Z6835,Z2234,Z2234⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z746 71),(R (R Z5119 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5902,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),(R Z7059 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3372⟩,⟨⟨(R u53 Z1032 53),Z5262,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u116 Z1854 116),Z6232,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2541 121),(R Z7450 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,Z5423,Z1100,Z1100⟩,⟨(R (R Z1920 u69 69) u117 117),Z6313,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2631,(R Z7594 u28 28),Z2631,Z2631⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4912 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5598,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z6652,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u53 Z2829 53)⟩,⟨⟨Z635,Z5023,Z635,Z635⟩,⟨Z1581,(R (R Z5746 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2254,(R Z6889 u74 74),Z2254,Z2254⟩,Z3103⟩,⟨⟨(R Z806 u76 76),(R (R Z5155 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1752,Z6016,Z1752,Z1752⟩,⟨Z2401,(R Z7148 u74 74),Z2401,Z2401⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,Z6392,Z1960,Z1960⟩,⟨Z2659,Z7708,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z4935,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,Z5626,Z1368,Z1368⟩,⟨Z2164,(R Z6736 u74 74),Z2164,Z2164⟩,(R u116 Z2905 116)⟩,⟨⟨Z663,(R (R Z5062 u20 20) u84 84),Z663,Z663⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5788 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2280,Z6923,Z2280,Z2280⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u3 3),Z6092,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2451 u127 127),Z7242,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3521⟩⟩,⟨⟨⟨Z259,Z3827,Z259,Z259⟩,⟨(R u71 Z1171 71),Z5511,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6468,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7772,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4972,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u90 Z1421 90),Z5670,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2208,(R Z6783 u28 28),Z2208,Z2208⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z716 7),(R (R Z5099 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u94 94),(R (R Z5831 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2316 u61 61),Z7005,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3323⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5242,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1820,Z6176,Z1820,Z1820⟩,⟨(R u104 Z2491 104),Z7299,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3609⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1228,Z5545,Z1228,Z1228⟩,⟨(R u104 Z2069 104),(R Z6556 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u62 Z2783 62)⟩,⟨⟨Z599,Z5000,Z599,Z599⟩,⟨(R Z1497 u94 94),Z5712,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2238,Z6848,Z2238,Z2238⟩,(R u57 Z3021 57)⟩,⟨⟨Z754,(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),Z754,Z754⟩,⟨(R u65 Z1704 65),Z5930,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2362 62),(R Z7070 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3382⟩,⟨⟨Z1054,(R (R Z5276 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u116 Z1858 116),Z6248,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2556 u117 117),Z7464,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3739,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1108,Z5431,Z1108,Z1108⟩,⟨Z1924,Z6325,Z1924,Z1924⟩,⟨(R u116 Z2642 116),Z7614,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R Z5607 u63 63) u127 127),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R u121 Z2117 121),Z6700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2858⟩,⟨⟨(R Z646 u69 69),Z5031,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1591,Z5755,Z1591,Z1591⟩,⟨(R u12 Z2258 12),(R Z6893 u74 74),(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R u116 Z3115 116)⟩,⟨⟨Z811,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),Z811,Z811⟩,⟨Z1756,(R Z6032 u74 74),Z1756,Z1756⟩,⟨(R Z2426 u63 63),(R Z7169 u74 74),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3471⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3782,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u7 Z1141 7),Z5476,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1965 104),(R Z6412 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u116 Z2695 116),(R Z7734 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4956,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z5637 u63 63) u127 127),Z1373,Z1373⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6742 u74 74),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R u104 Z2914 104)⟩,⟨⟨Z682,(R (R Z5066 u20 20) u84 84),Z682,Z682⟩,⟨Z1637,Z5796,Z1637,Z1637⟩,⟨(R Z2291 u76 76),Z6933,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u126 Z3301 126)⟩,⟨⟨Z864,Z5222,Z864,Z864⟩,⟨Z1793,(R Z6112 u74 74),Z1793,Z1793⟩,⟨Z2458,(R Z7250 u28 28),Z2458,Z2458⟩,Z3530⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3832,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1177,Z5515,Z1177,Z1177⟩,⟨(R u71 Z2018 71),Z6492,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u53 Z2731 53),Z7793,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z545 u67 67),Z4980,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5679 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2220,Z6795,Z2220,Z2220⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z5105 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R (R Z5846 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2336,(R Z7041 u74 74),Z2336,Z2336⟩,Z3335⟩,⟨⟨Z958,Z5248,Z958,Z958⟩,⟨(R (R Z1839 u40 40) u52 52),Z6192,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u104 Z2498 104),(R Z7353 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1233 u84 84),Z5553,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u104 Z2073 104),Z6576,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u62 Z2790 62)⟩,⟨⟨Z609,Z5005,Z609,Z609⟩,⟨(R u62 Z1509 62),Z5719,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2242,Z6856,Z2242,Z2242⟩,(R u57 Z3034 57)⟩,⟨⟨Z774,(R (R Z5132 u20 20) u84 84),Z774,Z774⟩,⟨Z1724,Z5964,Z1724,Z1724⟩,⟨(R u62 Z2368 62),(R Z7075 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3388⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5285,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6264,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R Z2584 u52 52),Z7508,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R (R Z5297 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u53 Z1885 53),Z6292,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u116 Z2598 116),Z7572,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3881,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5580 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u104 Z2078 104),Z6604,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z623 u5 5),Z5013,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1553,Z5729,Z1553,Z1553⟩,⟨Z2247,Z6878,Z2247,Z2247⟩,(R u121 Z3059 121)⟩,⟨⟨Z788,(R (R Z5146 u20 20) u84 84),Z788,Z788⟩,⟨Z1740,Z5984,Z1740,Z1740⟩,⟨(R u126 Z2386 126),(R Z7114 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,Z5447,Z1121,Z1121⟩,⟨(R Z1948 u40 40),Z6352,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u116 Z2647 116),Z7654,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4926,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1353,(R (R Z5616 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u121 Z2126 121),Z6717,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2876 u127 127)⟩,⟨⟨Z652,(R (R Z5050 u63 63) u127 127),Z652,Z652⟩,⟨(R Z1604 u127 127),(R (R Z5767 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2269,(R Z6900 u74 74),Z2269,Z2269⟩,(R u62 Z3191 62)⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1761,Z6052,Z1761,Z1761⟩,⟨Z2432,Z7203,Z2432,Z2432⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3803,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u7 Z1149 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6436,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2704 116),(R Z7750 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u12 Z453 12),Z4961,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1384,Z5653,Z1384,Z1384⟩,⟨Z2194,(R Z6754 u28 28),Z2194,Z2194⟩,(R u116 Z2922 116)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1649,(R (R Z5806 u63 63) u127 127),Z1649,Z1649⟩,⟨Z2297,Z6942,Z2297,Z2297⟩,(R u126 Z3306 126)⟩,⟨⟨(R u90 Z899 90),(R (R Z5234 u63 63) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1808,(R (R Z6132 u28 28) u74 74),Z1808,Z1808⟩,⟨(R (R Z2480 u40 40) u64 64),Z7268,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨Z291,Z3858,Z291,Z291⟩,⟨Z1206,Z5525,Z1206,Z1206⟩,⟨(R u104 Z2057 104),Z6512,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R u53 Z2741 53) u61 61),Z7837,(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩⟩,⟨⟨(R u12 Z553 12),Z4985,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1469 u61 61),(R (R Z5697 u63 63) u127 127),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2228,Z6818,Z2228,Z2228⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z740 71),(R (R Z5112 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5878,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2347,(R Z7049 u74 74),Z2347,Z2347⟩,Z3353⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5259,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u104 Z1851 104),Z6212,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7444 u28 28),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3713,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1088,(R (R Z5311 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1899,Z6305,Z1899,Z1899⟩,⟨(R Z2611 u122 122),(R Z7590 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z334,(R (R Z4908 u20 20) u84 84),Z334,Z334⟩,⟨(R u121 Z1276 121),Z5589,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2082 104),Z6628,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2825⟩,⟨⟨Z629,Z5019,Z629,Z629⟩,⟨(R Z1578 u63 63),(R (R Z5737 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u12 Z2251 12),(R Z6886 u74 74),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z800,(R (R Z5151 u20 20) u84 84),Z800,Z800⟩,⟨Z1746,Z6000,Z1746,Z1746⟩,⟨(R u126 Z2393 126),(R Z7141 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u94 94),Z5457,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z1953 104),Z6368,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2655,(R Z7693 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4930,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1360,Z5622,Z1360,Z1360⟩,⟨Z2157,(R Z6731 u74 74),Z2157,Z2157⟩,(R (R (R Z2899 u40 40) u52 52) u64 64)⟩,⟨⟨Z656,(R (R Z5059 u20 20) u84 84),Z656,Z656⟩,⟨Z1609,(R (R Z5778 u63 63) u127 127),Z1609,Z1609⟩,⟨Z2274,Z6906,Z2274,Z2274⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z6072,Z1771,Z1771⟩,⟨(R Z2448 u127 127),Z7227,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3505⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3824,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),(R Z6456 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z7765 u28 28),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R Z519 u3 3),Z4969,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1391,Z5663,Z1391,Z1391⟩,⟨Z2202,Z6763,Z2202,Z2202⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z710 7),(R (R Z5092 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1653 u94 94),Z5820,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2308,Z6988,Z2308,Z2308⟩,Z3320⟩,⟨⟨(R u90 Z910 90),Z5238,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1816 u67 67),(R Z6160 u74 74),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2487,Z7289,Z2487,Z2487⟩,Z3579⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3862,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1222,(R (R Z5541 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u104 Z2064 104),(R Z6536 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u62 (R u53 Z2777 53) 62)⟩,⟨⟨(R u12 Z561 12),Z4993,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1487,Z5709,Z1487,Z1487⟩,⟨Z2235,(R Z6839 u28 28),Z2235,Z2235⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z748 71),(R (R Z5120 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z5906,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),(R Z7060 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3373⟩,⟨⟨Z1034,Z5265,Z1034,Z1034⟩,⟨(R u104 Z1855 104),Z6236,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2542 121),(R Z7452 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z5425,Z1103,Z1103⟩,⟨(R (R Z1921 u69 69) u117 117),Z6316,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2632,(R Z7596 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4913 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1316 90),Z5599,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2095 57),Z6660,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u53 Z2837 53)⟩,⟨⟨Z637,(R (R Z5028 u63 63) u127 127),Z637,Z637⟩,⟨Z1582,(R (R Z5751 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u12 Z2255 12),(R Z6890 u74 74),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3104⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1753,Z6020,Z1753,Z1753⟩,⟨Z2402,(R Z7154 u74 74),Z2402,Z2402⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),Z5473,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1961 104),Z6400,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2665,Z7714,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4936 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5630,Z1369,Z1369⟩,⟨Z2167,(R (R Z6738 u28 28) u74 74),Z2167,Z2167⟩,(R u116 Z2909 116)⟩,⟨⟨Z666,(R (R Z5063 u20 20) u84 84),Z666,Z666⟩,⟨(R (R Z1629 u28 28) u64 64),Z5789,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2282,Z6924,Z2282,Z2282⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z854 65),Z5208,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u3 3),Z6100,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R Z2452 u127 127),Z7247,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3522⟩⟩,⟨⟨⟨Z267,Z3828,Z267,Z267⟩,⟨(R u71 Z1172 71),Z5512,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6472,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u53 Z2722 53),Z7775,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4973,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u90 Z1424 90),(R (R Z5671 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2212,Z6785,Z2212,Z2212⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z719 7),(R (R Z5100 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u94 94),(R (R Z5836 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2318 u61 61),Z7018,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3325⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5244,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1822,Z6180,Z1822,Z1822⟩,⟨Z2493,Z7300,Z2493,Z2493⟩,Z3610⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),(R (R Z5550 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z2070 104),(R Z6560 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u62 Z2786 62)⟩,⟨⟨Z603,(R (R Z5001 u63 63) u127 127),Z603,Z603⟩,⟨(R Z1498 u94 94),Z5715,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2239,Z6849,Z2239,Z2239⟩,(R u57 Z3022 57)⟩,⟨⟨Z758,(R (R Z5127 u20 20) u84 84),Z758,Z758⟩,⟨Z1706,Z5942,Z1706,Z1706⟩,⟨(R u62 Z2364 62),(R (R Z7072 u28 28) u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3384⟩,⟨⟨(R Z1070 u69 69),Z5278,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1859,Z6252,Z1859,Z1859⟩,⟨Z2560,Z7468,Z2560,Z2560⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z1109,Z5434,Z1109,Z1109⟩,⟨Z1931,Z6328,Z1931,Z1931⟩,⟨(R u116 Z2643 116),Z7629,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4922,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5608,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z6708,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R Z647 u69 69),(R (R Z5035 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1600,Z5759,Z1600,Z1600⟩,⟨Z2259,(R Z6894 u74 74),Z2259,Z2259⟩,(R u116 Z3117 116)⟩,⟨⟨(R u1 Z814 1),(R (R Z5169 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z6036,Z1757,Z1757⟩,⟨(R Z2427 u63 63),Z7179,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,⟨(R u7 Z1143 7),Z5478,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1966 104),Z6416,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u116 Z2697 116),(R Z7735 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4957,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R (R Z5642 u63 63) u127 127),Z1374,Z1374⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6744 u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u116 (R u104 Z2916 104) 116)⟩,⟨⟨Z693,(R (R Z5067 u20 20) u84 84),Z693,Z693⟩,⟨Z1638,Z5799,Z1638,Z1638⟩,⟨(R Z2292 u76 76),(R Z6936 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5227,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1794,(R Z6116 u74 74),Z1794,Z1794⟩,⟨Z2461,(R Z7253 u28 28),Z2461,Z2461⟩,Z3531⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3833,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1182,Z5516,Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R Z6496 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u53 Z2732 53),Z7799,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u12 Z547 12),Z4981,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1447,Z5685,Z1447,Z1447⟩,⟨Z2222,(R Z6808 u28 28),Z2222,Z2222⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z725 7),(R (R Z5106 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5852 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2342,(R Z7042 u74 74),Z2342,Z2342⟩,Z3337⟩,⟨⟨Z961,Z5251,Z961,Z961⟩,⟨(R u104 Z1845 104),(R Z6196 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2500 104),Z7366,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3876,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1234 u84 84),(R (R Z5558 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u104 Z2074 104),Z6580,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u62 Z2792 62)⟩,⟨⟨Z615,Z5006,Z615,Z615⟩,⟨(R u62 Z1510 62),Z5723,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2243,Z6859,Z2243,Z2243⟩,(R u121 Z3046 121)⟩,⟨⟨(R u12 Z775 12),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1726,Z5968,Z1726,Z1726⟩,⟨(R u126 Z2377 126),(R Z7078 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3390⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z5289,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u116 Z1864 116),Z6268,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2586 u52 52),Z7518,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1081,Z5300,Z1081,Z1081⟩,⟨(R u53 Z1888 53),Z6296,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u116 Z2599 116),(R Z7578 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4904 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5585 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u104 Z2079 104),Z6608,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u126 Z2816 126)⟩,⟨⟨(R Z625 u5 5),Z5014,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1554,Z5730,Z1554,Z1554⟩,⟨Z2248,Z6880,Z2248,Z2248⟩,(R u121 Z3060 121)⟩,⟨⟨Z794,(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),Z794,Z794⟩,⟨Z1741,Z5988,Z1741,Z1741⟩,⟨(R u126 Z2388 126),(R Z7124 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1123 u94 94),(R (R Z5453 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1949,Z6356,Z1949,Z1949⟩,⟨(R u116 Z2648 116),Z7663,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4927,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1355,Z5617,Z1355,Z1355⟩,⟨(R u121 Z2128 121),Z6719,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z653,(R (R Z5055 u63 63) u127 127),Z653,Z653⟩,⟨(R Z1605 u127 127),Z5772,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2270,Z6902,Z2270,Z2270⟩,(R u62 Z3192 62)⟩,⟨⟨(R u65 Z840 65),(R (R Z5180 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z6056,Z1762,Z1762⟩,⟨Z2434,Z7204,Z2434,Z2434⟩,Z3500⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3805,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6440,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2706 116),(R Z7751 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z493,(R (R Z4965 u63 63) u127 127),Z493,Z493⟩,⟨Z1388,Z5656,Z1388,Z1388⟩,⟨Z2196,Z6755,Z2196,Z2196⟩,(R u116 (R u104 Z2923 104) 116)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5088 u20 20) u84 84),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1650,(R (R Z5810 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2299,Z6955,Z2299,Z2299⟩,(R Z3315 u127 127)⟩,⟨⟨(R u90 Z907 90),Z5235,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1813 u67 67),(R Z6136 u74 74),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u104 Z2482 104),Z7274,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3548⟩⟩,⟨⟨⟨Z292,Z3859,Z292,Z292⟩,⟨(R Z1207 u20 20),Z5530,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2058 104),Z6520,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R u53 Z2744 53) u61 61),Z7839,(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4990 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1472 u61 61),(R (R Z5701 u63 63) u127 127),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2230,Z6825,Z2230,Z2230⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5886,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2348,(R Z7052 u74 74),Z2348,Z2348⟩,Z3357⟩,⟨⟨(R Z969 u67 67),Z5260,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u116 Z1852 116),Z6220,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7446 u28 28),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1089,(R (R Z5312 u63 63) u127 127),Z1089,Z1089⟩,⟨Z1902,Z6308,Z1902,Z1902⟩,⟨Z2613,(R Z7591 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4910 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5591,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6632,Z2083,Z2083⟩,(R u53 Z2826 53)⟩,⟨⟨Z631,(R (R Z5020 u63 63) u127 127),Z631,Z631⟩,⟨(R Z1579 u63 63),Z5740,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u12 Z2252 12),(R Z6887 u74 74),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z804,(R (R Z5152 u20 20) u84 84),Z804,Z804⟩,⟨Z1749,Z6004,Z1749,Z1749⟩,⟨(R u126 Z2394 126),(R Z7142 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R (R Z5463 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1954 104),Z6376,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2656,Z7701,Z2656,Z2656⟩⟩,⟨⟨Z387,Z4931,Z387,Z387⟩,⟨Z1361,(R (R Z5624 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2159,(R Z6732 u74 74),Z2159,Z2159⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨Z657,(R (R Z5060 u20 20) u84 84),Z657,Z657⟩,⟨Z1614,(R (R Z5782 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2276,Z6913,Z2276,Z2276⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z849 65),(R (R Z5190 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6076,Z1773,Z1773⟩,⟨Z2449,Z7232,Z2449,Z2449⟩,Z3506⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3825,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z5509,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6460,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7767 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z535,Z4970,Z535,Z535⟩,⟨Z1392,Z5664,Z1392,Z1392⟩,⟨Z2206,Z6764,Z2206,Z2206⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z713 7),(R (R Z5093 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u94 94),(R (R Z5822 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2310,(R Z6992 u28 28),Z2310,Z2310⟩,Z3321⟩,⟨⟨(R Z913 u84 84),Z5240,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1817 u67 67),(R Z6168 u74 74),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u104 Z2488 104),(R Z7297 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3589⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3863,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1223,Z5543,Z1223,Z1223⟩,⟨(R u104 Z2067 104),(R Z6544 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u62 (R u53 Z2780 53) 62)⟩,⟨⟨(R u12 Z564 12),Z4995,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1495 u94 94),Z5710,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2236,(R Z6844 u28 28),Z2236,Z2236⟩,Z3018⟩,⟨⟨(R u71 Z749 71),(R (R Z5124 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5910,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),(R Z7061 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3375⟩,⟨⟨(R Z1044 u5 5),(R (R Z5267 u63 63) u127 127),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6240,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u121 Z2547 121),Z7457,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5426,Z1105,Z1105⟩,⟨(R (R Z1922 u69 69) u117 117),Z6320,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2634 u52 52),Z7605,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4915 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5601,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),Z6664,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2850 u63 63)⟩,⟨⟨Z641,Z5029,Z641,Z641⟩,⟨Z1584,(R (R Z5752 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2256,(R (R Z6891 u28 28) u74 74),Z2256,Z2256⟩,(R u116 Z3106 116)⟩,⟨⟨(R Z809 u76 76),(R (R Z5160 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1754,Z6028,Z1754,Z1754⟩,⟨Z2423,(R Z7159 u74 74),Z2423,Z2423⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),Z5474,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1962 104),Z6404,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u116 Z2693 116),Z7729,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4952,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1370,(R (R Z5631 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2173,(R Z6739 u74 74),Z2173,Z2173⟩,(R u116 (R u104 Z2910 104) 116)⟩,⟨⟨Z675,(R (R Z5064 u20 20) u84 84),Z675,Z675⟩,⟨(R Z1630 u64 64),Z5794,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2285,Z6925,Z2285,Z2285⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z856 65),Z5214,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u3 3),(R Z6104 u74 74),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R Z2453 u127 127),(R Z7248 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3524⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3829,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1174 71),Z5513,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6480,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u53 Z2723 53),Z7778,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4978 u63 63) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1427,Z5673,Z1427,Z1427⟩,⟨Z2217,Z6789,Z2217,Z2217⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R Z5837 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2320 u61 61),Z7033,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3326⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z5246 u63 63) u127 127),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1827,Z6184,Z1827,Z1827⟩,⟨(R u104 Z2495 104),Z7303,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3873,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1230 u84 84),Z5551,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u104 Z2071 104),(R Z6568 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u62 Z2787 62)⟩,⟨⟨Z605,Z5002,Z605,Z605⟩,⟨Z1499,(R (R Z5716 u63 63) u127 127),Z1499,Z1499⟩,⟨Z2240,Z6852,Z2240,Z2240⟩,(R u57 Z3032 57)⟩,⟨⟨(R u12 Z770 12),(R (R Z5128 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u62 Z2365 62),(R Z7073 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3385⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z5279,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z6256 u28 28),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R Z2581 u52 52),Z7470,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨Z1933,Z6336,Z1933,Z1933⟩,⟨(R u116 Z2644 116),Z7639,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4923,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5611,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),(R Z6713 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R Z649 u69 69),Z5036,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1601 u127 127),(R (R Z5760 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u12 Z2260 12),(R Z6895 u74 74),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u1 Z817 1),(R (R Z5170 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z6040,Z1758,Z1758⟩,⟨Z2428,Z7185,Z2428,Z2428⟩,Z3488⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3784,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u7 Z1145 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,Z6420,Z1968,Z1968⟩,⟨(R u116 Z2698 116),(R Z7737 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4958,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z5646 u63 63) u127 127),Z1375,Z1375⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6747 u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R u116 Z2917 116)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5068 u20 20) u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1639,Z5800,Z1639,Z1639⟩,⟨(R Z2293 u76 76),Z6937,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z887 u20 20),Z5229,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1799,(R Z6120 u74 74),Z1799,Z1799⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7256 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1197,Z5518,Z1197,Z1197⟩,⟨(R u71 Z2021 71),Z6500,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u53 Z2735 53),Z7819,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u12 Z548 12),Z4982,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1450,(R (R Z5686 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2223,Z6810,Z2223,Z2223⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z733 71),(R (R Z5107 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1677 1),(R (R Z5861 u63 63) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2344,(R (R Z7043 u28 28) u74 74),Z2344,Z2344⟩,Z3339⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5252,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1846,Z6200,Z1846,Z1846⟩,⟨Z2503,Z7367,Z2503,Z2503⟩,Z3618⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R (R Z5565 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u104 Z2075 104),Z6588,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u126 Z2809 126)⟩,⟨⟨Z618,Z5007,Z618,Z618⟩,⟨(R u62 Z1515 62),(R (R Z5724 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2244,Z6863,Z2244,Z2244⟩,(R u121 Z3047 121)⟩,⟨⟨(R u12 Z777 12),(R (R Z5138 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1729,Z5972,Z1729,Z1729⟩,⟨(R u126 Z2380 126),(R Z7084 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3424⟩,⟨⟨Z1076,Z5290,Z1076,Z1076⟩,⟨Z1871,Z6272,Z1871,Z1871⟩,⟨(R u116 Z2589 116),(R Z7522 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35807 ok35807)
