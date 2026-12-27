import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035944471588290644) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 1144024268729286710) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877828) (lf 666609716033650700) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 3383707) (lf 87967910117408) (lf 3383707) (lf 3383707))) (node (node (lf 79174032212100) (lf 1053941275965161496) (lf 79174032212100) (lf 79174032212100)) (node (lf 58827831894059) (lf 16108011622) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 76971183226892) (lf 1744981) (lf 1744981)) (node (lf 3506485) (lf 828753596270444582) (lf 3506485) (lf 3506485))) (node (node (lf 11879587985) (lf 119857237147676) (lf 11879587985) (lf 11879587985)) (node (lf 1387139475112869908) (lf 5534689829625983565832) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 140202699579599) (lf 7010456384819777716246) (lf 140202699579599) (lf 140202699579599)) (node (lf 3391851) (lf 118754235842630) (lf 3391851) (lf 3391851))) (node (node (lf 48930482233365) (lf 136354877718568) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 7453232278088559411208) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 720660607472500762) (lf 15772246187) (lf 15772246187)) (lf 131952938418187))) (node (node (node (lf 1138823) (lf 1053967664244621323) (lf 1138823) (lf 1138823)) (node (lf 99517413499043) (lf 1117018064396517434) (lf 99517413499043) (lf 99517413499043)) (node (lf 8043708269824413548682) (lf 6125012663782550487052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3293455) (lf 747687705076613156) (lf 3293455) (lf 3293455))) (node (node (lf 42334217707533) (lf 954873077803057176) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 1117018065336041544) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 6272586620770541846548) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211591) (lf 1071947978161913894) (lf 3211591) (lf 3211591))) (node (node (lf 1220629) (lf 1144042958682406940) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 6493929528659879837704) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6913040483) (lf 720658410730946582) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 102814874558611) (lf 16644407340) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 7453277314084833198088) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080992568731861164) (lf 765696603746287642) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 900819990360948790))) (node (node (node (lf 1409392645) (lf 17047683211) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 125358016593996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931085) (lf 7453205258689818394636) (lf 13758931085) (lf 13758931085)) (node (lf 3277083) (lf 828752496758816804) (lf 3277083) (lf 3277083))) (node (node (lf 7527046286980976582794) (lf 1053968763756265496) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 8634103164865969160278) (lf 4228259887) (lf 4228259887)) (node (lf 5973401625) (lf 7969714097152671875092) (lf 5973401625) (lf 5973401625)) (node (lf 3211601) (lf 855780693203468336) (lf 3211601) (lf 3211601))) (node (node (lf 954848892909928580) (lf 12214255656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813353) (lf 7453178234893030866952) (lf 31339772813353) (lf 31339772813353)) (node (lf 1603338648727339044) (lf 6494019608349008805910) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 126453166161944)) (node (node (lf 1279038238836817932) (lf 125356405981236) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7822338331541218279556) (lf 882780299124572168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080995317913796814) (lf 738678306798600224) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 14228185172))) (node (node (node (lf 1105927) (lf 112155286634520) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 128657222615126) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436448841) (lf 7453232280287582666764) (lf 5436448841) (lf 5436448841)) (node (lf 3408169) (lf 999889284209819684) (lf 3408169) (lf 3408169))) (node (node (lf 1187857) (lf 136349911154716) (lf 1187857) (lf 1187857)) (node (lf 16107577488) (lf 136355549855846) (lf 16107577488) (lf 16107577488)) (node (lf 1558297154224275482) (lf 792714903646765076) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490139) (lf 107757508804676) (lf 3490139) (lf 3490139))) (node (node (lf 100065692762246) (lf 954873077803057192) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911211163) (lf 6493992579054663139336) (lf 105015911211163) (lf 105015911211163)) (node (lf 15503999142) (lf 82470351978518) (lf 15503999142) (lf 15503999142)) (lf 116557292929064)) (node (node (lf 4228112411) (lf 1117018063993864244) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 74773770665992) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986667575) (lf 7969786161343779700768) (lf 7986667575) (lf 7986667575)) (lf 954873081494143048)))) (node (node (node (node (lf 155659) (lf 981902375839809622) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 116560715481146) (lf 11476983971) (lf 11476983971)) (node (lf 13490487432) (lf 8781316788803793485836) (lf 13490487432) (lf 13490487432)) (node (lf 3260681) (lf 972865486348484640) (lf 3260681) (lf 3260681))) (node (node (lf 109960827576454) (lf 136351924568088) (lf 109960827576454) (lf 109960827576454)) (node (lf 90068884532267569981440010) (lf 16644915306) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531270608053633044) (lf 999876089399083020) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3359035) (lf 8781478932684030279718) (lf 3359035) (lf 3359035))) (node (node (lf 1812111379) (lf 16107405340) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 6124985639985762959368) (lf 101716973740181) (lf 101716973740181)) (node (lf 139652943757518) (lf 693636812966674454) (lf 139652943757518) (lf 139652943757518)) (node (lf 3539307) (lf 118754235842640) (lf 3539307) (lf 3539307))) (node (node (lf 48930482233353) (lf 7822230229749414133804) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033746499) (lf 747672311913824264) (lf 5033746499) (lf 5033746499)) (node (lf 129207851638955) (lf 6272631660065350516762) (lf 129207851638955) (lf 129207851638955)) (lf 12080701492))) (node (node (node (lf 1204363) (lf 1053968765970890854) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 116561655005256) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058124478159274122) (lf 693631313126834188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3162391) (lf 765702101975515172) (lf 3162391) (lf 3162391))) (node (node (lf 81000833945388945089052676) (lf 131955086163992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 1117009269511323724) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610110882003) (lf 693635711844433940) (lf 122610110882003) (lf 122610110882003)) (node (lf 3342663) (lf 7453277332776530870314) (lf 3342663) (lf 3342663))) (node (node (lf 46732801187861) (lf 963864884028997672) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 7453160220494521352200) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772459235) (lf 6493992586751244533782) (lf 15772459235) (lf 15772459235)) (lf 9060024331)) (node (node (lf 837755303000948874) (lf 1117009267363840044) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125907571876035) (lf 792708308187611144) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503516619794991923246) (lf 8191210137324945391642) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1035927979182309430))) (node (node (node (lf 4630814725) (lf 10469212184) (lf 4630814725) (lf 4630814725)) (node (lf 100066766635142) (lf 17047322700) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436465223) (lf 720652913172807692) (lf 5436465223) (lf 5436465223)) (node (lf 3473693) (lf 8781478931584518651940) (lf 3473693) (lf 3473693))) (node (node (lf 253963) (lf 774704900767809564) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 1144039664308224090) (lf 7449468971) (lf 7449468971)) (node (lf 119311441764553) (lf 6272631656766815633428) (lf 119311441764553) (lf 119311441764553)) (node (lf 3375445) (lf 96762392526896) (lf 3375445) (lf 3375445))) (node (node (lf 954862087519248516) (lf 13422362664) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136901614297269) (lf 6051252706886319079432) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789605) (lf 7969786155846221561878) (lf 15369789605) (lf 15369789605)) (lf 10470121500)) (node (node (lf 86322065875085) (lf 16644472884) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167501956) (lf 8781532959386884407304) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175194289) (lf 747685504442744864) (lf 16175194289) (lf 16175194289)) (lf 15301927012))) (node (node (node (lf 581639) (lf 126450682626072) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 125358956118106) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 765688907164893196) (lf 6107603027) (lf 6107603027)) (node (lf 3309867) (lf 6789194543922755797030) (lf 3309867) (lf 3309867))) (node (node (lf 5435957261) (lf 7822194192156302082076) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 5903588682303826657288) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 882786896194338836) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 972885277557784644) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 1026932871938015272) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155389082) (lf 738665110377365512) (lf 104466155389082) (lf 104466155389082)) (node (lf 57731273498665) (lf 972859988790345750) (lf 57731273498665) (lf 57731273498665)) (lf 126452897726504)) (node (node (lf 6375858207) (lf 1116994974383554614) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 5534689831825006821388) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773386943) (lf 828750297735561248) (lf 140203773386943) (lf 140203773386943)) (lf 1035937874518523976)))) (node (node (node (node (lf 548883) (lf 1053959967663112203) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 126456320278586) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 6272568601973985820684) (lf 1663051) (lf 1663051)) (node (lf 3195149) (lf 999887085186564128) (lf 3195149) (lf 3195149))) (node (node (lf 352267) (lf 14362001432) (lf 352267) (lf 352267)) (node (lf 837764100167843978) (lf 2081016) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117112149942421) (lf 6124994653782087483412) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211583) (lf 855775195645329446) (lf 3211583) (lf 3211583))) (node (node (lf 12013707411) (lf 8412670146501176623132) (lf 12013707411) (lf 12013707411)) (node (lf 101167217918100) (lf 7453151213295266594824) (lf 101167217918100) (lf 101167217918100)) (node (lf 6376071201) (lf 6493974572352735019030) (lf 6376071201) (lf 6376071201)) (node (lf 3342703) (lf 1071975465952804952) (lf 3342703) (lf 3342703))) (node (node (lf 84628054252200188107210772) (lf 112161729380396) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14161633475) (lf 7231889363602151653384) (lf 14161633475) (lf 14161633475)) (node (lf 1925325) (lf 6272640667264605274138) (lf 1925325) (lf 1925325)) (lf 963869285364187188))) (node (node (node (lf 1597587) (lf 131957099675659) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 126457259802696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 42336231399437) (lf 693631315408535564) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293463) (lf 7010555471708161441828) (lf 3293463) (lf 3293463))) (node (node (lf 112710479126669) (lf 1035944469373550616) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611234469) (lf 1117019165116121164) (lf 11611234469) (lf 11611234469)) (node (lf 122060287959250) (lf 6125039689778361270292) (lf 122060287959250) (lf 122060287959250)) (node (lf 3195211) (lf 882798992432857130) (lf 3195211) (lf 3195211))) (node (node (lf 99516339626131) (lf 1053936877918584872) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841239) (lf 675614717875765256) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007363) (lf 738672809240461334) (lf 15504007363) (lf 15504007363)) (lf 2684551179)) (node (node (lf 981886983751221386) (lf 1117018063456993324) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 117111747322053) (lf 828737105206640648) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203907735787) (lf 84669375315994) (lf 140203907735787) (lf 140203907735787)) (lf 954865384644313146))) (node (node (node (lf 13221568645) (lf 1053928081825431576) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 126458065109076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 6789140486433576091660) (lf 6375989323) (lf 6375989323)) (node (lf 3244321) (lf 882795693897973796) (lf 3244321) (lf 3244321))) (node (node (lf 647215) (lf 10469310492) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1080990369707769956) (lf 1450033) (lf 1450033)) (node (lf 1117012018962530504) (lf 6494001592850987663380) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3490133) (lf 972874283515314224) (lf 3490133) (lf 3490133))) (node (node (lf 47830836387863) (lf 14630469672) (lf 47830836387863) (lf 47830836387863)) (node (lf 16644513974) (lf 7231844327605877866504) (lf 16644513974) (lf 16644513974)) (node (lf 1892455) (lf 8191210135125922136086) (lf 1892455) (lf 1892455)) (lf 94560953106443)) (node (node (lf 87971467575436) (lf 1080976072835170356) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821732469624815622) (lf 999873890375745544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 679987) (lf 765699902281170976) (lf 679987) (lf 679987)) (lf 15436177510))) (node (node (node (lf 1122313) (lf 810742494416699416) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 16644784218) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916739) (lf 765688909446594572) (lf 14295916739) (lf 14295916739)) (node (lf 3522861) (lf 792724799251415078) (lf 3522861) (lf 3522861))) (node (node (lf 3288604689) (lf 8486313007608072929308) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 6493884492663606050824) (lf 12148170899) (lf 12148170899)) (node (lf 122060489179290) (lf 909808493958610964) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391845) (lf 999910174259494982) (lf 3391845) (lf 3391845))) (node (node (lf 18143619768329) (lf 1053958868151468072) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732412989545260630046) (lf 8191093033839028895752) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13282128667113555558440) (lf 972859989864153110) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 16644137000)) (node (node (lf 10805805200) (lf 119858981978166) (lf 10805805200) (lf 10805805200)) (node (lf 44535120437257) (lf 6124985642184786214924) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203706269886) (lf 7969849211738563002400) (lf 140203706269886) (lf 140203706269886)) (lf 136352864755784)))) (node (node (node (node (lf 1138821) (lf 1053962166686400523) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 17047175226) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 675616915288408076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3162383) (lf 7453232293481722200100) (lf 3162383) (lf 3162383))) (node (node (lf 1400971) (lf 15704342552) (lf 1400971) (lf 1400971)) (node (lf 1053944578863022218) (lf 7896161336625625464904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 972894631594852500) (lf 8191029990041315360788) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3350935) (lf 882796793409601574) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 1117010365801742364) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 5903633718300100444168) (lf 31339772698647) (lf 31339772698647)) (node (lf 729169) (lf 720658408449245206) (lf 729169) (lf 729169)) (lf 3506547)) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 6789194527430081380360) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974445) (lf 7453232287984164061210) (lf 1974445) (lf 1974445)) (lf 131953475354635))) (node (node (node (lf 872488965) (lf 16644964487) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 17047289928) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495237412451287052) (lf 6272613637970259607564) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3522841) (lf 7969786163542802956324) (lf 3522841) (lf 3522841))) (node (node (lf 112711552966797) (lf 136353803845656) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611185293) (lf 1117010369559838804) (lf 11611185293) (lf 11611185293)) (node (lf 1777753) (lf 7010483405318030360596) (lf 1777753) (lf 1777753)) (node (lf 3457357) (lf 93465468338218) (lf 3457357) (lf 3457357))) (node (node (lf 117108525670533) (lf 981883680853491752) (lf 117108525670533) (lf 117108525670533)) (node (lf 855785096552530070) (lf 6125012661583527231496) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8634112179769926238370) (lf 747680006884605974) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1105944)) (node (node (lf 15944730714125) (lf 112162266251316) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 855758702970912776) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411994831) (lf 6493992592248802672672) (lf 131407411994831) (lf 131407411994831)) (lf 136351925231674))) (node (node (node (lf 11074183301) (lf 94560953106456) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 17047388244) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449862223) (lf 738667311682322444) (lf 7449862223) (lf 7449862223)) (node (lf 3227943) (lf 7969903257133114802212) (lf 3227943) (lf 3227943))) (node (node (lf 1695889) (lf 1026906483658653724) (lf 1695889) (lf 1695889)) (node (lf 1369121227842846736) (lf 1144042963514245220) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 136354006204616) (lf 747678908983590932) (lf 136354006204616) (lf 136354006204616)) (node (lf 3490135) (lf 104458973921342) (lf 3490135) (lf 3490135))) (node (node (lf 84023517546404981246148614) (lf 1966120) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371814629418) (lf 8191075019440519381000) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808136231) (lf 7969876227838769135638) (lf 61029808136231) (lf 61029808136231)) (lf 100059182333963)) (node (node (lf 2214846487) (lf 8486457135990288580660) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 8191264170624869285896) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 8191120068630932701216) (lf 1728691) (lf 1728691)) (lf 2031751))) (node (node (node (lf 79791760533807327459983364) (lf 136350984929304) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999369) (lf 16107995236) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430134419) (lf 882782497476739084) (lf 14430134419) (lf 14430134419)) (node (lf 3375413) (lf 7010591501604692099110) (lf 3375413) (lf 3375413))) (node (node (lf 10805715085) (lf 109961632350236) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 7453115184498247565320) (lf 12550824099) (lf 12550824099)) (node (lf 6376054863) (lf 81370840432660) (lf 6376054863) (lf 6376054863)) (node (lf 3539301) (lf 122052099571782) (lf 3539301) (lf 3539301))) (node (node (lf 48929945346057) (lf 136354072313896) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819316918) (lf 6789149491433807593480) (lf 12819316918) (lf 12819316918)) (node (lf 1630363545429098570) (lf 6272613645666841002010) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 918828887084204043)) (node (node (lf 1335331) (lf 16107618358) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 7010429357724455305228) (lf 57730333810761) (lf 57730333810761)) (node (lf 3252619) (lf 8191237162221244547104) (lf 3252619) (lf 3252619)) (lf 131955086163979))))) (node (node (node (node (node (lf 155653) (lf 1053958868151468043) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 1144039661892304950) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485861384) (lf 7969660049559096819724) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 3178761) (lf 909815091028377632) (lf 3178761) (lf 3178761))) (node (node (lf 900799099506311300) (lf 131953475354648) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831861283) (lf 16644882534) (lf 58827831861283) (lf 58827831861283)) (node (lf 1531272257522516036) (lf 76972793839628) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3522869) (lf 7969822193439333613606) (lf 3522869) (lf 3522869))) (node (node (lf 792721505079361672) (lf 125354795368476) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387137825643986964) (lf 5682263782215928414216) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610177982670) (lf 693636811356061718) (lf 122610177982670) (lf 122610177982670)) (node (lf 3441003) (lf 122052770775110) (lf 3441003) (lf 3441003))) (node (node (lf 31337759285257) (lf 136355146186792) (lf 31337759285257) (lf 31337759285257)) (node (lf 4765294659) (lf 747672310303211528) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962059) (lf 720660608143589402) (lf 131407411962059) (lf 131407411962059)) (lf 131952939196460))) (node (node (node (lf 1204359) (lf 131956696973323) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 1117019163908161594) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634004080183119200394) (lf 6272586616372495335436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3326223) (lf 6494019616045590200356) (lf 3326223) (lf 3326223))) (node (node (lf 42333143932933) (lf 1053952271081603096) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 1144039663100264520) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 7010456383720266088468) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227975) (lf 972868785957175334) (lf 3227975) (lf 3227975))) (node (node (lf 29139004497941) (lf 11543085096) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091763) (lf 6789077433839769534472) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181475939) (lf 8781370837496880168982) (lf 7181475939) (lf 7181475939)) (lf 3219847)) (node (node (lf 120407060603027) (lf 17047060524) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 792708306576998408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 7453250302382673575962) (lf 1957999) (lf 1957999)) (lf 954863185621057590))) (node (node (node (lf 2483134469) (lf 85764591550488) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 128656551526476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713499443340) (lf 720652911562194956) (lf 112713499443340) (lf 112713499443340)) (node (lf 3293467) (lf 7969822192339821985828) (lf 3293467) (lf 3293467))) (node (node (lf 7527046286980775231620) (lf 136354877718552) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 1144039664039788630) (lf 7449485359) (lf 7449485359)) (node (lf 5973385289) (lf 8191075026037589147668) (lf 5973385289) (lf 5973385289)) (node (lf 3244369) (lf 882802288686039088) (lf 3244369) (lf 3244369))) (node (node (lf 954862087519248530) (lf 12482723880) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 31339772813337) (lf 693629114774667272) (lf 31339772813337) (lf 31339772813337)) (node (lf 1603336999258325028) (lf 7453250300183650320406) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 16644104216)) (node (node (lf 1279039888305586188) (lf 126455917625396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412634141899923931268) (lf 7969876220142187741192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144046262788374734) (lf 6494001599448057430048) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 14362001415))) (node (node (node (lf 73735) (lf 116553870016536) (lf 73735) (lf 73735)) (node (lf 57728185999399) (lf 16107880534) (lf 57728185999399) (lf 57728185999399)) (node (lf 12396576851988690042896) (lf 747674509326467084) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162411) (lf 6789167522324991524902) (lf 3162411) (lf 3162411))) (node (node (lf 1140957193) (lf 6641602571436743295004) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 5460866824533992112136) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 792714905257377812) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211615) (lf 972885277557702724) (lf 3211615) (lf 3211615))) (node (node (lf 117657878806662) (lf 1026930672914726952) (lf 117657878806662) (lf 117657878806662)) (node (lf 102816351084699) (lf 6789140484234552836104) (lf 102816351084699) (lf 102816351084699)) (node (lf 15973802150) (lf 909809593470238742) (lf 15973802150) (lf 15973802150)) (lf 117656804573224)) (node (node (lf 6375596059) (lf 1144039661758087220) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874311) (lf 8191327221019652587528) (lf 57729796874311) (lf 57729796874311)) (node (lf 2040024) (lf 8191147090228696973344) (lf 2040024) (lf 2040024)) (lf 963880280480464968)))) (node (node (node (node (lf 286731) (lf 1026938372113596502) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 117660227125306) (lf 12013854883) (lf 12013854883)) (node (lf 118760746287240) (lf 5682272791614206427148) (lf 118760746287240) (lf 118760746287240)) (node (lf 3293449) (lf 999887084515360800) (lf 3293449) (lf 3293449))) (node (node (lf 1138699) (lf 13422362648) (lf 1138699) (lf 1138699)) (node (lf 102815948431523) (lf 17047568490) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522401300) (lf 76972793921548) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3440955) (lf 855775193363628070) (lf 3440955) (lf 3440955))) (node (node (lf 1812127763) (lf 16644276252) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 6493920521460625080328) (lf 99517816152213) (lf 99517816152213)) (node (lf 1144036915530088654) (lf 6051252714582900473878) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3162479) (lf 122052770775120) (lf 3162479) (lf 3162479))) (node (node (lf 48932092911641) (lf 8043591158634331406380) (lf 48932092911641) (lf 48932092911641)) (node (lf 13624713411) (lf 8781397851398063046664) (lf 13624713411) (lf 13624713411)) (node (lf 1071985919098699946) (lf 6493992588950267789338) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 900818890849321012))) (node (node (node (lf 1335435) (lf 131956831510630) (lf 1335435) (lf 1335435)) (node (lf 810742502000967812) (lf 117661166649416) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 7453178237092054122508) (lf 1679437) (lf 1679437)) (node (lf 3211543) (lf 8191120070829955956772) (lf 3211543) (lf 3211543))) (node (node (lf 81000834017446539126980612) (lf 136353132675096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1144031966787190860) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441748119) (lf 7969687075554907602964) (lf 119311441748119) (lf 119311441748119)) (node (lf 3408201) (lf 792726998274670634) (lf 3408201) (lf 3408201))) (node (node (lf 83417800140907063963435012) (lf 981879282806915112) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091735) (lf 675614716265152520) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 6789140491931134230550) (lf 15369789635) (lf 15369789635)) (lf 85770966892568)) (node (node (lf 981870491076804746) (lf 1117010366875484204) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747289283) (lf 8781442887394336833544) (lf 117111747289283) (lf 117111747289283)) (node (lf 1648378493627121710) (lf 882790196339834906) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 12483354682))) (node (node (node (lf 9463472261) (lf 963856087935844376) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 117661971955796) (lf 126455045701766) (lf 126455045701766)) (node (lf 6376005711) (lf 6125057699778824273932) (lf 6376005711) (lf 6376005711)) (node (lf 3490077) (lf 882795691616272420) (lf 3490077) (lf 3490077))) (node (node (lf 385035) (lf 810733698323644444) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 8634112174264247173210) (lf 4228243495) (lf 4228243495)) (node (lf 136903762043093) (lf 6493992585651732906004) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391829) (lf 96764003139632) (lf 3391829) (lf 3391829))) (node (node (lf 1237015) (lf 13690830888) (lf 1237015) (lf 1237015)) (node (lf 12416630964) (lf 6125039683181291503624) (lf 12416630964) (lf 12416630964)) (node (lf 125909316706469) (lf 792716004769005590) (lf 125909316706469) (lf 125909316706469)) (lf 954848891969896476)) (node (node (lf 88521223348365) (lf 17047126068) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687899719) (lf 909801896486158344) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175186096) (lf 8191102054232423186464) (lf 16175186096) (lf 16175186096)) (lf 15301959780))) (node (node (node (lf 1122439) (lf 128649974317080) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 126458467762266) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107619411) (lf 7453250294686092181516) (lf 6107619411) (lf 6107619411)) (node (lf 3375405) (lf 7010555472807673069606) (lf 3375405) (lf 3375405))) (node (node (lf 2214731785) (lf 8412490002516081475612) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 6051162634893771505672) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 882786897804951572) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342687) (lf 107759119499332) (lf 3342687) (lf 3342687))) (node (node (lf 13745439023113) (lf 131955086164008) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816283967642) (lf 7453223270889304653832) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731273269289) (lf 999881586957221910) (lf 57731273269289) (lf 57731273269289)) (lf 126453166161960)) (node (node (lf 1318945) (lf 109963377180726) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 5682263784414951669772) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114710238) (lf 7969822190140798730272) (lf 17114710238) (lf 17114710238)) (lf 1035937874786959432)))) (node (node (node (node (lf 548899) (lf 131955757334539) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 128655343566906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 6493929530858903093260) (lf 58829979623499) (lf 58829979623499)) (node (lf 3244301) (lf 1071944679627227168) (lf 3244301) (lf 3244301))) (node (node (lf 614411) (lf 14630469656) (lf 614411) (lf 614411)) (node (lf 1053936882281627786) (lf 7896125307828606435400) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311307415701) (lf 6493929535256949604372) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244351) (lf 882796791127900198) (lf 3244351) (lf 3244351))) (node (node (lf 14161191059) (lf 8486457122796149047324) (lf 14161191059) (lf 14161191059)) (node (lf 99517749035156) (lf 666607517010395144) (lf 99517749035156) (lf 99517749035156)) (node (lf 778321) (lf 6789122477532624715798) (lf 778321) (lf 778321)) (lf 3482023)) (node (node (lf 84628054252200188107194376) (lf 116559775957036) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 15235375299) (lf 765686708141637640) (lf 15235375299) (lf 15235375299)) (node (lf 1925293) (lf 6789149501329412243482) (lf 1925293) (lf 1925293)) (lf 1026919677798285323))) (node (node (node (lf 1597603) (lf 131957099946090) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 128656283091016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 8781343810401557757964) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326231) (lf 792723699068698660) (lf 3326231) (lf 3326231))) (node (node (lf 112711552868493) (lf 1053958868151468056) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234445) (lf 1144040762880344140) (lf 11611234445) (lf 11611234445)) (node (lf 999917878962176150) (lf 6272613642368306118676) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3342667) (lf 93463857643562) (lf 3342667) (lf 3342667))) (node (node (lf 117108525670547) (lf 136350984929320) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 8781325793804024987656) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504007331) (lf 6494001593950499291158) (lf 15504007331) (lf 15504007331)) (lf 100064886702104)) (node (node (lf 1286173) (lf 1144040760732860460) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 855758700689211400) (lf 125907840344261) (lf 125907840344261)) (node (lf 140203907735783) (lf 972862188887408666) (lf 140203907735783) (lf 140203907735783)) (lf 1053944576715079738))) (node (node (node (lf 10000375941) (lf 131951864545304) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 128657088397396) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 738667309400621068) (lf 7449731147) (lf 7449731147)) (node (lf 3195173) (lf 90165322760228) (lf 3195173) (lf 3195173))) (node (node (lf 81605370723245044590002182) (lf 918820090991149084) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 1117019166726733924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311374647496) (lf 6789149498030877360148) (lf 119311374647496) (lf 119311374647496)) (node (lf 3539285) (lf 7969876246530466807864) (lf 3539285) (lf 3539285))) (node (node (lf 47832447000599) (lf 15301640232) (lf 47832447000599) (lf 47832447000599)) (node (lf 16644513972) (lf 720650711867850760) (lf 16644513972) (lf 16644513972)) (node (lf 61029942616135) (lf 882787995034877974) (lf 61029942616135) (lf 61029942616135)) (lf 94567328481320)) (node (node (lf 86321998758028) (lf 1117004869854134324) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768226848774) (lf 74773770584072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1666396739890462770) (lf 7453250305681208459296) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1966215))) (node (node (node (lf 40133852209157) (lf 11543085080) (lf 40133852209157) (lf 40133852209157)) (node (lf 31339370061833) (lf 17047437402) (lf 31339370061833) (lf 31339370061833)) (node (lf 14295916691) (lf 7453277316283856453644) (lf 14295916691) (lf 14295916691)) (node (lf 3178801) (lf 7969786164642314584102) (lf 3178801) (lf 3178801))) (node (node (lf 5436088337) (lf 8633886960198017777692) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 7010393326728413020168) (lf 12550856883) (lf 12550856883)) (node (lf 120410617757850) (lf 909808495569223700) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424613) (lf 111057654333510) (lf 3424613) (lf 3424613))) (node (node (lf 31338296188951) (lf 1053959967663112232) (lf 31338296188951) (lf 31338296188951)) (node (lf 1432179320012783646) (lf 738665112659066888) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1621353597059530792) (lf 999881587628425238) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 17046790184)) (node (node (lf 10805805200) (lf 125356540198966) (lf 10805805200) (lf 10805805200)) (node (lf 57730333745221) (lf 6272559594774731063308) (lf 57730333745221) (lf 57730333745221)) (node (lf 3187075) (lf 8191210140623480274976) (lf 3187075) (lf 3187075)) (lf 1026932871938015243)))) (node (node (node (node (lf 1204357) (lf 131956025802763) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 1117004870256787514) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416455883) (lf 7969669056758351577100) (lf 120410416455883) (lf 120410416455883)) (node (lf 3211535) (lf 747687703466000420) (lf 3211535) (lf 3211535))) (node (node (lf 1663115) (lf 1966104) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 1117010368754532424) (lf 1417261) (lf 1417261)) (node (lf 117112082825364) (lf 675621314945531924) (lf 117112082825364) (lf 117112082825364)) (node (lf 3547567) (lf 91264834388006) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 1080989265364287516) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 6051207670890045292552) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973352481) (lf 720658409120333846) (lf 5973352481) (lf 5973352481)) (lf 3539315)) (node (node (lf 85231410240267290920763402) (lf 126455380754476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 7010555456314998652936) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876173) (lf 8191102050933888303130) (lf 1876173) (lf 1876173)) (lf 139650057461812))) (node (node (node (lf 1409359877) (lf 16644964363) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 116561923440716) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920055308) (lf 7010483400919983849484) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3162395) (lf 792723701350400036) (lf 3162395) (lf 3162395))) (node (node (lf 6346382602072256233604) (lf 139652338728984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 1117019165652992084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973401685) (lf 7231844334202947633172) (lf 5973401685) (lf 5973401685)) (node (lf 3490125) (lf 828759095439196208) (lf 3490125) (lf 3490125))) (node (node (lf 117110136348821) (lf 1026919677798285352) (lf 117110136348821) (lf 117110136348821)) (node (lf 828762948696850582) (lf 6272586614173472079880) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1876069) (lf 7969741119849947774998) (lf 1876069) (lf 1876069)) (lf 109960491499544)) (node (node (lf 18143888187405) (lf 116560312827956) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 8781505937789120135176) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203773485263) (lf 6789140497428692369440) (lf 140203773485263) (lf 140203773485263)) (lf 139650460115002))) (node (node (node (lf 13221666949) (lf 98959536488472) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061863) (lf 119861129461846) (lf 31339370061863) (lf 31339370061863)) (node (lf 14966972619) (lf 8781388846397831544844) (lf 14966972619) (lf 14966972619)) (node (lf 3260711) (lf 8191264186018032074788) (lf 3260711) (lf 3260711))) (node (node (lf 1695883) (lf 1035913683047612444) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 136355549839460) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 6494019607249497178132) (lf 1794139) (lf 1794139)) (node (lf 3359067) (lf 972881979022901310) (lf 3359067) (lf 3359067))) (node (node (lf 84023517546408279848181766) (lf 2031656) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414162721943142426) (lf 720650714149552136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143526567) (lf 882787997316579350) (lf 131407143526567) (lf 131407143526567)) (lf 1105960)) (node (node (lf 4228128799) (lf 8634031088580233429044) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 909801898499457032) (lf 48933166964805) (lf 48933166964805)) (node (lf 15168323762) (lf 7231916398394055458848) (lf 15168323762) (lf 15168323762)) (lf 2031755))) (node (node (node (lf 79791760605864921497911300) (lf 12080021528) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826474012186542088) (lf 16644866148) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14698569923) (lf 882782498147827724) (lf 14698569923) (lf 14698569923)) (node (lf 3391797) (lf 7231952430489609371686) (lf 3391797) (lf 3391797))) (node (node (lf 11879456909) (lf 112160655638556) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 630578719991365640) (lf 12550824083) (lf 12550824083)) (node (lf 12913148743045081579550) (lf 999880488116797460) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178857) (lf 6979977286) (lf 3178857) (lf 3178857))) (node (node (lf 48932092846103) (lf 131956696973352) (lf 48932092846103) (lf 48932092846103)) (node (lf 17047216314) (lf 7010510420318724866056) (lf 17047216314) (lf 17047216314)) (node (lf 1630363545429098538) (lf 6789122479731647971354) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1026915279751708683)) (node (node (lf 2617548835) (lf 16644489270) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 7231790286609372577804) (lf 48933703852041) (lf 48933703852041)) (node (lf 3318163) (lf 882793494874718240) (lf 3318163) (lf 3318163)) (lf 136353133191244))))) (node (node (node (node (node (lf 286725) (lf 131955623100427) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 136355549462582) (lf 12013838499) (lf 12013838499)) (node (lf 119310502109321) (lf 8191020978444014092300) (lf 119310502109321) (lf 119310502109321)) (node (lf 3211529) (lf 8191264183819008819232) (lf 3211529) (lf 3211529))) (node (node (lf 900799099506311300) (lf 12214255640) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 17047535718) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522515988) (lf 909804097522712588) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3359031) (lf 8191183122324250886182) (lf 3359031) (lf 3359031))) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (node (lf 1387139475112755220) (lf 5903624711100845686792) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 139652943790294) (lf 7969687076654419230742) (lf 139652943790294) (lf 139652943790294)) (node (lf 3457387) (lf 1071978764487606342) (lf 3457387) (lf 3457387))) (node (node (lf 48929945329673) (lf 16644964392) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730115) (lf 7969741112153366380552) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962027) (lf 7969714100451206758426) (lf 131407411962027) (lf 131407411962027)) (lf 136350985707564))) (node (node (node (lf 1335431) (lf 136354743804004) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 1117021362931449914) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634058124478226456714) (lf 7010456379322219577356) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3195157) (lf 6789167521225479897124) (lf 3195157) (lf 3195157))) (node (node (lf 42334217805837) (lf 131954817695768) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 1117019164847685704) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 103367511432038939215151174) (lf 7231817312605183361044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260743) (lf 999890383721447462) (lf 3260743) (lf 3260743))) (node (node (lf 46731190542357) (lf 918828887084204072) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 7010438362724686807048) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181492323) (lf 6125057705276382412822) (lf 7181492323) (lf 7181492323)) (lf 3416479)) (node (node (lf 120409073885339) (lf 1144024268058198060) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926681079912863791333380) (lf 7969786148149640167432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076833839) (lf 765696604417376282) (lf 61030076833839) (lf 61030076833839)) (lf 1026920779927552054))) (node (node (node (lf 4630618117) (lf 774704900767711256) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 16107798604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 7969714092754625363980) (lf 1695823) (lf 1695823)) (node (lf 3326235) (lf 8191183121224739258404) (lf 3326235) (lf 3326235))) (node (node (lf 139275) (lf 136355146186776) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 136355549724758) (lf 3154468903) (lf 3154468903)) (node (lf 5973385241) (lf 720657311219318804) (lf 5973385241) (lf 5973385241)) (node (lf 3293521) (lf 882802289357127728) (lf 3293521) (lf 3293521))) (node (node (lf 954862087049461892) (lf 1026922976333217832) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772715033) (lf 8191047997842755108872) (lf 31339772715033) (lf 31339772715033)) (node (lf 1603338648727093284) (lf 765694405394120726) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 16644136984)) (node (node (lf 88521223397525) (lf 128654940913716) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670170696942895236) (lf 8191237149027105013768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144046262788341966) (lf 6789149504627947126816) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 14362402902))) (node (node (node (lf 188423) (lf 117653515862040) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 16644751446) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 747674510937079820) (lf 1728595) (lf 1728595)) (node (lf 3195179) (lf 7453250308979743342630) (lf 3195179) (lf 3195179))) (node (node (lf 2214731789) (lf 94568469331996) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 5534653800828964536328) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 828743700665794580) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244383) (lf 107759119417412) (lf 3244383) (lf 3244383))) (node (node (lf 963870385950048390) (lf 136352864206888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 104466155454634) (lf 7010501413119470108680) (lf 104466155454634) (lf 104466155454634)) (node (lf 130857387704486) (lf 7969903249436533407766) (lf 130857387704486) (lf 130857387704486)) (lf 125351036780555)) (node (node (lf 4228112407) (lf 1144040761269731380) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 972852293282758664) (lf 44535120453641) (lf 44535120453641)) (node (lf 2039992) (lf 792721502327144480) (lf 2039992) (lf 2039992)) (lf 963880280748900424)))) (node (node (node (node (lf 548875) (lf 1035945571099918422) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 119859250413626) (lf 15235080355) (lf 15235080355)) (node (lf 14497161352) (lf 5903633720499123699724) (lf 14497161352) (lf 14497161352)) (node (lf 3326217) (lf 87967910199328) (lf 3326217) (lf 3326217))) (node (node (lf 106507) (lf 13690830872) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 2031856) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311307530437) (lf 5682272796012252938260) (lf 119311307530437) (lf 119311307530437)) (node (lf 3473723) (lf 7453340380972290916390) (lf 3473723) (lf 3473723))) (node (node (lf 10134659219) (lf 17046929436) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 6789068426640514777096) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376071249) (lf 6125039690877872898070) (lf 6376071249) (lf 6376071249)) (node (lf 3285391) (lf 130849266532432) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846089) (lf 1116991675177533484) (lf 48932092846089) (lf 48932092846089)) (node (lf 14161584323) (lf 6494019600652427411464) (lf 14161584323) (lf 14161584323)) (node (lf 1974507) (lf 6789140494130157486106) (lf 1974507) (lf 1974507)) (lf 918833285130780683))) (node (node (node (lf 1597579) (lf 136354878021734) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049378) (lf 119860189937736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388921925) (lf 693631313797922828) (lf 44535388921925) (lf 44535388921925)) (node (lf 3227927) (lf 765702103586127908) (lf 3227927) (lf 3227927))) (node (node (lf 86321394720901) (lf 963886874261880856) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292621) (lf 1144034165810479180) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610110881943) (lf 693635713455046676) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490121) (lf 792726999885283370) (lf 3490121) (lf 3490121))) (node (node (lf 83418980732527781374738436) (lf 1026915279751708712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 7969669054559328321544) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 738672807629848598) (lf 15369789603) (lf 15369789603)) (lf 85771235328024)) (node (node (lf 981886983818403978) (lf 8634058105779951190060) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 125907840311491) (lf 828737102924939272) (lf 125907840311491) (lf 125907840311491)) (node (lf 1648378493358686254) (lf 84667764621338) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 12483387450))) (node (node (node (lf 10000343173) (lf 1026906483658555416) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 119860995244116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 6272631652368769122316) (lf 7449747535) (lf 7449747535)) (node (lf 3522845) (lf 882795692287361060) (lf 3522845) (lf 3522845))) (node (node (lf 385031) (lf 819740897712603164) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 1117019166055645274) (lf 7449468967) (lf 7449468967)) (node (lf 136903762043081) (lf 738671708118220820) (lf 136903762043081) (lf 136903762043081)) (node (lf 3424597) (lf 972874282441506864) (lf 3424597) (lf 3424597))) (node (node (lf 30238247673875) (lf 14227767336) (lf 30238247673875) (lf 30238247673875)) (node (lf 136351858475188) (lf 6493974564656153624584) (lf 136351858475188) (lf 136351858475188)) (node (lf 15369543845) (lf 7969822184643240591382) (lf 15369543845) (lf 15369543845)) (lf 131951864545291)) (node (node (lf 720662262378037388) (lf 1080973873811882036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98530627489893313900199942) (lf 74772159971336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 747685506053357600) (lf 811091) (lf 811091)) (lf 15436144742))) (node (node (node (lf 1237127) (lf 16106455064) (lf 1237127) (lf 1237127)) (node (lf 31338833158153) (lf 128657491050586) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430150867) (lf 765688907835981836) (lf 14430150867) (lf 14430150867)) (node (lf 3457325) (lf 792724798580326438) (lf 3457325) (lf 3457325))) (node (node (lf 3288473609) (lf 98966515908636) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 6124949611188743929864) (lf 12550840499) (lf 12550840499)) (node (lf 122060489244874) (lf 81369229738004) (lf 122060489244874) (lf 122060489244874)) (node (lf 3514795) (lf 972885278631592004) (lf 3514795) (lf 3514795))) (node (node (lf 31337759301653) (lf 136353132675112) (lf 31337759301653) (lf 31337759301653)) (node (lf 855786745484361882) (lf 738665111048454152) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139051561) (lf 82470352060438) (lf 57731139051561) (lf 57731139051561)) (lf 16106455051)) (node (node (lf 2214830105) (lf 112162400469046) (lf 2214830105) (lf 2214830105)) (node (lf 48933703852101) (lf 5903624713299868942348) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114710206) (lf 7231979448788838760480) (lf 17114710206) (lf 17114710206)) (lf 1053952271081603083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136353804247126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 16107651130) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 7231799293808627335180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3260685) (lf 6494001601647080685604) (lf 3260685) (lf 3260685))) (node (node (lf 1155211) (lf 15301640216) (lf 1155211) (lf 1155211)) (node (lf 1053944578930204810) (lf 8043699260418551283784) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 118761551708356) (lf 6789077440436839301140) (lf 118761551708356) (lf 118761551708356)) (node (lf 3277119) (lf 7453367402570055188518) (lf 3277119) (lf 3277119))) (node (node (lf 10403111059) (lf 8634031075386093895708) (lf 10403111059) (lf 10403111059)) (node (lf 101167217803412) (lf 8191020976244990836744) (lf 101167217803412) (lf 101167217803412)) (node (lf 6376005665) (lf 7010483406417541988374) (lf 6376005665) (lf 6376005665)) (lf 3359091)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 1017928978064244931) (lf 7453250292487068925960) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1974501) (lf 7010510430214329516058) (lf 1974501) (lf 1974501)) (lf 1035926879402246196))) (node (node (node (lf 7158066364012550996100) (lf 136355146186763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682631049348) (lf 16107765832) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1495239061920104516) (lf 6051252709085342334988) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3408153) (lf 7453277329477995986980) (lf 3408153) (lf 3408153))) (node (node (lf 95118293049477) (lf 131955623100440) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 1144042961903632460) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761685926038) (lf 6493974571253223391252) (lf 118761685926038) (lf 118761685926038)) (node (lf 3375437) (lf 8191264189316566958122) (lf 3375437) (lf 3375437))) (node (node (lf 117110136283283) (lf 12080021544) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 5903651732698609958920) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772442819) (lf 6789149499130388987926) (lf 15772442819) (lf 15772442819)) (lf 102263641554968)) (node (node (lf 18143888236565) (lf 1144042959756148780) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 7453340364479616499720) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203907735759) (lf 6125057710773940551712) (lf 140203907735759) (lf 140203907735759)) (lf 131953878056971))) (node (node (node (lf 11074117765) (lf 136349911056408) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 16107864148) (lf 31338833174565) (lf 31338833174565)) (node (lf 6375989319) (lf 7453223273088327909388) (lf 6375989319) (lf 6375989319)) (node (lf 3162407) (lf 90166933372964) (lf 3162407) (lf 3162407))) (node (node (lf 1187979) (lf 954848888546983964) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 1144040764490956900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354006221012) (lf 7453232284685629177876) (lf 136354006221012) (lf 136354006221012)) (node (lf 3359063) (lf 1071957873766481976) (lf 3359063) (lf 3359063))) (node (node (lf 84022336846697872777953286) (lf 15435874344) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 720650712538939400) (lf 1531963) (lf 1531963)) (node (lf 61029942616103) (lf 7453367393773962166294) (lf 61029942616103) (lf 61029942616103)) (lf 98959536488459)) (node (node (lf 87971467526284) (lf 1144026467618357300) (lf 87971467526284) (lf 87971467526284)) (node (lf 98531217821735768159698950) (lf 1071931485487415304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 765699902952259616) (lf 1859795) (lf 1859795)) (lf 1966091))) (node (node (node (lf 40134926082057) (lf 954857684640038936) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728186064937) (lf 126459138850916) (lf 57728186064937) (lf 57728186064937)) (node (lf 14698602707) (lf 792710505600253964) (lf 14698602707) (lf 14698602707)) (node (lf 3244337) (lf 8191147093527231856678) (lf 3244337) (lf 3244337))) (node (node (lf 5436219409) (lf 1080962877084827676) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 7231754255613330292744) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 972858889278717972) (lf 1826911) (lf 1826911)) (node (lf 3457381) (lf 1071967769371164742) (lf 3457381) (lf 3457381))) (node (node (lf 48930482233367) (lf 136353803845672) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732412989545260630046) (lf 6272640657369000624136) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1925227) (lf 6051252716781923729434) (lf 1925227) (lf 1925227)) (lf 810742494416699403)) (node (node (lf 1319068) (lf 126456051843126) (lf 1319068) (lf 1319068)) (node (lf 48933166948361) (lf 6493920523659648335884) (lf 48933166948361) (lf 48933166948361)) (node (lf 3195139) (lf 882793492593016864) (lf 3195139) (lf 3195139)) (lf 1035940073810214988)))) (node (node (node (node (lf 1335429) (lf 136354072715354) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 1117009268303364154) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 675616916899020812) (lf 120410282221763) (lf 120410282221763)) (node (lf 3244303) (lf 7969741127546529169444) (lf 3244303) (lf 3244303))) (node (node (lf 1155085) (lf 2031640) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 1144031966518755400) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761551593620) (lf 6051225691885624573972) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195205) (lf 91266445000742) (lf 3195205) (lf 3195205))) (node (node (lf 14161240211) (lf 1080990364875931676) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 6124994647185017716744) (lf 34638307581975) (lf 34638307581975)) (node (lf 663585) (lf 7969714098252183502870) (lf 663585) (lf 663585)) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 128654404042796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 7231916385199915925512) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876141) (lf 6494019610548032061466) (lf 1876141) (lf 1876141)) (lf 837769595577647158))) (node (node (node (lf 2483101701) (lf 16644964491) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 117661435084876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980293) (lf 7231844329804901122060) (lf 13758980293) (lf 13758980293)) (node (lf 3195163) (lf 828752496087728164) (lf 3195163) (lf 3195163))) (node (node (lf 7526974222789667537028) (lf 136354072313880) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 136355549708372) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 720657308937617428) (lf 48934106603545) (lf 48934106603545)) (node (lf 3539277) (lf 855780690921766960) (lf 3539277) (lf 3539277))) (node (node (lf 117110136283269) (lf 1035926877187244072) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 7010456377123196321800) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 57731139018789) (lf 8191102048734865047574) (lf 57731139018789) (lf 57731139018789)) (lf 117656804573208)) (node (node (lf 1279039888305635348) (lf 117659824472116) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377182341) (lf 882780298453483528) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203773452495) (lf 738678305187987488) (lf 140203773452495) (lf 140203773452495)) (lf 13422878792))) (node (node (node (lf 13221798021) (lf 327704) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 125358687682646) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 6494001588452941152268) (lf 16040714443) (lf 16040714443)) (node (lf 3309863) (lf 90166933454884) (lf 3309863) (lf 3309863))) (node (node (lf 1695879) (lf 1053928081825529884) (lf 1695879) (lf 1695879)) (node (lf 11879678096) (lf 139654084722788) (lf 11879678096) (lf 11879678096)) (node (lf 52232909840411) (lf 7453250299084138692628) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440987) (lf 999903577189777470) (lf 3440987) (lf 3440987))) (node (node (lf 84023517546408279781031942) (lf 2080808) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 6125057697579801018376) (lf 105015911276715) (lf 105015911276715)) (node (lf 15973802210) (lf 82468741365782) (lf 15973802210) (lf 15973802210)) (lf 1138728)) (node (node (lf 6375612447) (lf 1080980470881746996) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 972852292208951304) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798679) (lf 792721500045443104) (lf 7986798679) (lf 7986798679)) (lf 2080903))) (node (node (node (lf 79791760605869320014209030) (lf 1026919677798285336) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 17047519332) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 882782499758440460) (lf 14698569875) (lf 14698569875)) (node (lf 3424565) (lf 828753595599355942) (lf 3424565) (lf 3424565))) (node (node (lf 10805715081) (lf 116558702215196) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 8190984947447971807240) (lf 1482805) (lf 1482805)) (node (lf 140202699612375) (lf 5903651740395191353366) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309929) (lf 130849266335814) (lf 3309929) (lf 3309929))) (node (node (lf 18143619751945) (lf 136354743484456) (lf 18143619751945) (lf 18143619751945)) (node (lf 17047216310) (lf 7231871349203642138632) (lf 17047216310) (lf 17047216310)) (node (lf 1630361895557480490) (lf 7010483408616565243930) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1035922481624170540)) (node (node (lf 2885984291) (lf 17047142454) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 666609715362562060) (lf 57729796874249) (lf 57729796874249)) (node (lf 3350935) (lf 87966299504672) (lf 3350935) (lf 3350935)) (lf 963886877550231636))))) (node (node (node (node (node (lf 548869) (lf 136353670062164) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 109963645616186) (lf 15235063971) (lf 15235063971)) (node (lf 14497161412) (lf 666609717644263436) (lf 14497161412) (lf 14497161412)) (node (lf 3227913) (lf 909815092638990368) (lf 3227913) (lf 3227913))) (node (node (lf 109960357789828) (lf 12482723864) (lf 109960357789828) (lf 109960357789828)) (node (lf 90068884478223274941366282) (lf 16108044394) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544182333624451366932) (lf 8781559983183671934988) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3408183) (lf 828753597881057318) (lf 3408183) (lf 3408183))) (node (node (lf 1543675923) (lf 128653330300956) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 6051198663690790535176) (lf 101716973740197) (lf 101716973740197)) (node (lf 139652943790286) (lf 8191048005539336503318) (lf 139652943790286) (lf 139652943790286)) (node (lf 3506539) (lf 999910174259544138) (lf 3506539) (lf 3506539))) (node (node (lf 31338296188937) (lf 98967589650476) (lf 31338296188937) (lf 31338296188937)) (node (lf 5570601027) (lf 8191102041038283653128) (lf 5570601027) (lf 5570601027)) (node (lf 131407411765419) (lf 720660609754202138) (lf 131407411765419) (lf 131407411765419)) (lf 837768495797583924))) (node (node (node (lf 1597575) (lf 139653278687332) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 112163608428616) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058123378647646346) (lf 7231817308207136849932) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3227925) (lf 7453250307880231714852) (lf 3227925) (lf 3227925))) (node (node (lf 80999653353768227677749252) (lf 139651399090200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 1144040762611908680) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511432038939215151126) (lf 693635711173345300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293511) (lf 792726997603581994) (lf 3293511) (lf 3293511))) (node (node (lf 46732801155093) (lf 954857684640038952) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 675614715594063880) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 6272631657866327261206) (lf 15504023779) (lf 15504023779)) (lf 3383707)) (node (node (lf 120409073868947) (lf 1144026467081486380) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853827) (lf 8191147077034557440008) (lf 117111478853827) (lf 117111478853827)) (node (lf 1648378493627318350) (lf 792718202181648410) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 1035927978913873974))) (node (node (node (lf 4630683653) (lf 819740897712504856) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 16644669516) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 8191075021639542636556) (lf 5436465227) (lf 5436465227)) (node (lf 3440925) (lf 828752498369429540) (lf 3440925) (lf 3440925))) (node (node (lf 385041) (lf 16644964376) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 139654084608086) (lf 4228243499) (lf 4228243499)) (node (lf 5973286937) (lf 6125057704176870785044) (lf 5973286937) (lf 5973286937)) (node (lf 3342673) (lf 882802290967740464) (lf 3342673) (lf 3342673))) (node (node (lf 7822230220957683957892) (lf 136351924568104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638497305) (lf 693629116385280008) (lf 31339638497305) (lf 31339638497305)) (node (lf 15369789637) (lf 792716003158392854) (lf 15369789637) (lf 15369789637)) (lf 810733703893778460)) (node (node (lf 88521223397517) (lf 16107601972) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172895966150788) (lf 882780300735184904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1144045712696983758) (lf 7453232291282698944544) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 14630871130))) (node (node (node (lf 319495) (lf 125351036780568) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 17047404630) (lf 31339370061861) (lf 31339370061861)) (node (lf 5839167571) (lf 7231889365801174908940) (lf 5839167571) (lf 5839167571)) (node (lf 3244331) (lf 8191120071929467584550) (lf 3244331) (lf 3244331))) (node (node (lf 3288473613) (lf 7527046286976412385308) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 5682227753418909384712) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 7453367392674450538516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277151) (lf 909834883848290372) (lf 3277151) (lf 3277151))) (node (node (lf 117659959222406) (lf 954875276826345512) (lf 117659959222406) (lf 117659959222406)) (node (lf 104466155454618) (lf 7231862342004387381256) (lf 104466155454618) (lf 104466155454618)) (node (lf 57731273498697) (lf 909809595080851478) (lf 57731273498697) (lf 57731273498697)) (lf 125353654517800)) (node (node (lf 6375596055) (lf 1144042960293019700) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 999873891047030792) (lf 57730333745223) (lf 57730333745223)) (node (lf 16711876792) (lf 7231952427191074488352) (lf 16711876792) (lf 16711876792)) (lf 981894679258415176)))) (node (node (node (node (lf 286739) (lf 1035945571368353878) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 125356808634426) (lf 12013887651) (lf 12013887651)) (node (lf 118760746287240) (lf 6051207673089068548108) (lf 118760746287240) (lf 118760746287240)) (node (lf 3178765) (lf 972865487422292000) (lf 3178765) (lf 3178765))) (node (node (lf 221195) (lf 14227767320) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 2081008) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311307530389) (lf 5903633724897170210836) (lf 119311307530389) (lf 119311307530389)) (node (lf 3506491) (lf 8191210143922015158310) (lf 3506491) (lf 3506491))) (node (node (lf 10403094675) (lf 1080976071224557596) (lf 10403094675) (lf 10403094675)) (node (lf 101167217918116) (lf 666607516339306504) (lf 101167217918116) (lf 101167217918116)) (node (lf 778329) (lf 6272613643467817746454) (lf 778329) (lf 778329)) (node (lf 3309935) (lf 999917871512141912) (lf 3309935) (lf 3309935))) (node (node (lf 84626873552489231146975240) (lf 109962706092076) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 15235326147) (lf 7010528434717234380808) (lf 15235326147) (lf 15235326147)) (node (lf 1925349) (lf 7453223280784909303834) (lf 1925349) (lf 1925349)) (lf 954862086109429812))) (node (node (node (lf 1335443) (lf 139653412905062) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 125357748158536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 7969687071156861091852) (lf 44535388921869) (lf 44535388921869)) (node (lf 3277079) (lf 6789194542823244169252) (lf 3277079) (lf 3277079))) (node (node (lf 95118293082253) (lf 1026937269984591896) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686315) (lf 8634103159368411021388) (lf 11879686315) (lf 11879686315)) (node (lf 122609976631447) (lf 6051252713483388846100) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162443) (lf 7453340383171314171946) (lf 3162443) (lf 3162443))) (node (node (lf 83418980840616371656237074) (lf 1035922479140667432) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 105015642841255) (lf 8191029983444245594120) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772475619) (lf 8191093041535610290198) (lf 15772475619) (lf 15772475619)) (lf 9060024344)) (node (node (lf 8043618171440365453450) (lf 8634103141776224976940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125908377182403) (lf 7969822176946659196936) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503516619794991923246) (lf 84669375234074) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 900822189384204346))) (node (node (node (lf 11074084997) (lf 1035913683047514136) (lf 11074084997) (lf 11074084997)) (node (lf 126456052375686) (lf 125358553464916) (lf 126456052375686) (lf 126456052375686)) (node (lf 5302214727) (lf 6493992581253686394892) (lf 5302214727) (lf 5302214727)) (node (lf 3211553) (lf 8191237164420267802660) (lf 3211553) (lf 3211553))) (node (node (lf 385055) (lf 837755296490520604) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 1144040763819868250) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026697) (lf 738671709728833556) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473749) (lf 96764003221552) (lf 3473749) (lf 3473749))) (node (node (lf 30238650343447) (lf 14362001448) (lf 30238650343447) (lf 30238650343447)) (node (lf 136351858475188) (lf 6789122469836043321352) (lf 136351858475188) (lf 136351858475188)) (node (lf 125909249589412) (lf 828744801788035094) (lf 125909249589412) (lf 125909249589412)) (lf 136349911965724)) (node (node (lf 87971467575444) (lf 1144024268595068980) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217785703672605851654) (lf 972852292208869384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 7231889376796291186720) (lf 811059) (lf 811059)) (lf 15435874315))) (node (node (node (lf 1368199) (lf 16643325976) (lf 1368199) (lf 1368199)) (node (lf 57728185999397) (lf 16107913306) (lf 57728185999397) (lf 57728185999397)) (node (lf 14698586323) (lf 8191120057635816423436) (lf 14698586323) (lf 14698586323)) (node (lf 3506477) (lf 7453277330577507614758) (lf 3506477) (lf 3506477))) (node (node (lf 5435957257) (lf 8412526031313100505116) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 6272523563778688778248) (lf 12148170915) (lf 12148170915)) (node (lf 122060489244826) (lf 81370840350740) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375461) (lf 111056043720774) (lf 3375461) (lf 3375461))) (node (node (lf 48929945346069) (lf 1026937269984591912) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 7969732104954111623176) (lf 1564735) (lf 1564735)) (node (lf 1621353597059760200) (lf 8191327228716233981974) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 16644104232)) (node (node (lf 10625473221738958618640) (lf 116560447045686) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57729796874309) (lf 6051198665889813790732) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114579134) (lf 855771895499833376) (lf 17114579134) (lf 17114579134)) (lf 131954817695755)))) (node (node (node (node (lf 1106053) (lf 139652339163222) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 16644522042) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 7453160222693544607756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3293453) (lf 6789149506826970382372) (lf 3293453) (lf 3293453))) (node (node (lf 1269899) (lf 15435874328) (lf 1269899) (lf 1269899)) (node (lf 8633913990596238000266) (lf 8633995070778330677320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118761551708308) (lf 675621313334919188) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309887) (lf 882796791798988838) (lf 3309887) (lf 3309887))) (node (node (lf 12013723795) (lf 1080980469271134236) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 666607518621007880) (lf 1499191) (lf 1499191)) (node (lf 778273) (lf 7231844335302459260950) (lf 778273) (lf 778273)) (lf 3424627)) (node (node (lf 50031738724379) (lf 119858310889516) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 8191120055436793167880) (lf 1613893) (lf 1613893)) (node (lf 1974477) (lf 747682205236772890) (lf 1974477) (lf 1974477)) (lf 1053941275965161483))) (node (node (node (lf 1089541) (lf 136355146457194) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 16644636744) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 6125039685380314759180) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3490073) (lf 792723699739787300) (lf 3490073) (lf 3490073))) (node (node (lf 112710479093893) (lf 136353669611544) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686285) (lf 136355549642828) (lf 11879686285) (lf 11879686285)) (node (lf 122060220809366) (lf 6789122476433113088020) (lf 122060220809366) (lf 122060220809366)) (node (lf 3440973) (lf 909820590197129258) (lf 3440973) (lf 3440973))) (node (node (lf 99516339626117) (lf 954862082686615592) (lf 99516339626117) (lf 99516339626117)) (node (lf 855785096552530086) (lf 6051225685288554807304) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15772442787) (lf 7010510428015306260502) (lf 15772442787) (lf 15772442787)) (lf 102263909990424)) (node (node (lf 18143888236557) (lf 109963242962996) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 8191210127429340741640) (lf 125907571875973) (lf 125907571875973)) (node (lf 140203773485287) (lf 6272631663363885400096) (lf 140203773485287) (lf 140203773485287)) (lf 131953878720570))) (node (node (node (lf 13221601413) (lf 139648445939736) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 16644735060) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 738667310071709708) (lf 7449731143) (lf 7449731143)) (node (lf 3211559) (lf 909817290051633188) (lf 3211559) (lf 3211559))) (node (node (lf 1187975) (lf 981870486713860124) (lf 1187975) (lf 1187975)) (node (lf 1369121227842879504) (lf 1117021365750022244) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 136354006221000) (lf 747678907372978196) (lf 136354006221000) (lf 136354006221000)) (node (lf 3424599) (lf 972878681561825336) (lf 3424599) (lf 3424599))) (node (node (lf 84023517438318590189256710) (lf 15704342568) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 7969714090555602108424) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273252903) (lf 882787995705966614) (lf 57731273252903) (lf 57731273252903)) (lf 100064618266664)) (node (node (lf 2214846491) (lf 8412670159695316156468) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 909801896888844296) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 7969759139746015428640) (lf 1859763) (lf 1859763)) (lf 1966219))) (node (node (node (lf 79790579942186610048679940) (lf 1026915279751708696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 128658162139236) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134467) (lf 792710507210866700) (lf 14430134467) (lf 14430134467)) (node (lf 3309873) (lf 792724800862027814) (lf 3309873) (lf 3309873))) (node (node (lf 9731940489) (lf 1116991674103791644) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 630578719320277000) (lf 12282388627) (lf 12282388627)) (node (lf 6376087639) (lf 999880487445594132) (lf 6376087639) (lf 6376087639)) (node (lf 3506533) (lf 118753162035270) (lf 3506533) (lf 3506533))) (node (node (lf 31337759301641) (lf 1053962166686400552) (lf 31337759301641) (lf 31337759301641)) (node (lf 140200551866551) (lf 6494001586253917896712) (lf 140200551866551) (lf 140200551866551)) (node (lf 61030076604459) (lf 6125039693076896153626) (lf 61030076604459) (lf 61030076604459)) (lf 11543863340)) (node (node (lf 1319056) (lf 128655075131446) (lf 1319056) (lf 1319056)) (node (lf 57729259970569) (lf 6789068428839538032652) (lf 57729259970569) (lf 57729259970569)) (node (lf 3227907) (lf 882793493264105504) (lf 3227907) (lf 3227907)) (lf 1053954470104891403)))) (node (node (node (node (lf 1597573) (lf 1035953267949748324) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1117012566838296634) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129207314768067) (lf 6051225687487578062860) (lf 129207314768067) (lf 129207314768067)) (node (lf 3260687) (lf 8191102056431446442020) (lf 3260687) (lf 3260687))) (node (node (lf 42333143965709) (lf 2080792) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 1144034165542043720) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 6125012668180596998164) (lf 1761367) (lf 1761367)) (node (lf 3162439) (lf 91266445082662) (lf 3162439) (lf 3162439))) (node (node (lf 7748434236364146507923) (lf 1117019161894895644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 6272568599774962565128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1859683) (lf 8191075027137100775446) (lf 1859683) (lf 1859683)) (lf 3449251)) (node (node (lf 85232590957989897410068490) (lf 16107536428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692805) (lf 792708305905909768) (lf 46734143692805) (lf 46734143692805)) (node (lf 1679533) (lf 7231889373497756303386) (lf 1679533) (lf 1679533)) (lf 12214919222))) (node (node (node (lf 4630585349) (lf 17047617547) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 119860458373196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 720652910891106316) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244315) (lf 7453313358275015016484) (lf 3244315) (lf 3244315))) (node (node (lf 7527046280383705464964) (lf 136354743484440) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 8634058128869695373398) (lf 3288719399) (lf 3288719399)) (node (lf 5973401673) (lf 720657309608706068) (lf 5973401673) (lf 5973401673)) (node (lf 3178833) (lf 855780691592855600) (lf 3178833) (lf 3178833))) (node (node (lf 810733704834072708) (lf 136351521865768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 693629114103578632) (lf 1515577) (lf 1515577)) (node (lf 1603338648727339076) (lf 747680008495218710) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 126452897726488)) (node (node (lf 1279039888305635340) (lf 119858847760436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412670172896167502018) (lf 7453367386077380771848) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1144046262788374758) (lf 7969732118148251156512) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 14227767303))) (node (node (node (lf 7231862348606289805445) (lf 109955994943512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 126458199326806) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040845519) (lf 6789149493632830849036) (lf 16040845519) (lf 16040845519)) (node (lf 3326247) (lf 972867686445547556) (lf 3326247) (lf 3326247))) (node (node (lf 113259362467974) (lf 131951864643612) (lf 113259362467974) (lf 113259362467974)) (node (lf 16107577516) (lf 1117021365884239974) (lf 16107577516) (lf 16107577516)) (node (lf 1558297154224275530) (lf 765693305882492948) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473755) (lf 8191327250706466537534) (lf 3473755) (lf 3473755))) (node (node (lf 118209782145171) (lf 918844280247222312) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 6272631650169745866760) (lf 105015911276699) (lf 105015911276699)) (node (lf 130857387704486) (lf 972859988790263830) (lf 130857387704486) (lf 130857387704486)) (lf 112159514787880)) (node (node (lf 2080595991) (lf 1117010367412355124) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 999873890375827464) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798647) (lf 792721500716531744) (lf 7986798647) (lf 7986798647)) (lf 2080779))) (node (node (node (lf 110510650499205) (lf 1035926877187244056) (lf 110510650499205) (lf 110510650499205)) (node (lf 58827831877675) (lf 128658296356966) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043744303020015894674) (lf 909804095509413900) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3473717) (lf 7453313359374526644262) (lf 3473717) (lf 3473717))) (node (node (lf 11879456905) (lf 117658213859356) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112869924) (lf 630578721601978376) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 140202699612367) (lf 6125012669280108625942) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359083) (lf 999917870841004102) (lf 3359083) (lf 3359083))) (node (node (lf 31338296188949) (lf 131956831207464) (lf 31338296188949) (lf 31338296188949)) (node (lf 139650796044470) (lf 747672309632122888) (lf 139650796044470) (lf 139650796044470)) (node (lf 16040943787) (lf 7231844337501482516506) (lf 16040943787) (lf 16040943787)) (lf 1053936877918584843)) (node (node (lf 2886000675) (lf 7527172402059630149686) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 7453151215494289850380) (lf 57730333745161) (lf 57730333745161)) (node (lf 3514795) (lf 972865486348402720) (lf 3514795) (lf 3514795)) (lf 981901276059746388))))))
set_option maxRecDepth 524288 in
private def p28008 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc27bfc0671efd3e5608580651f293d4e04c8f529e8b01647a2442181361082061c095018502fe04a80be849301bc12444238136108a213c09b084d0936037824c849701bc125424f80de093a14cc09905310a4604c8290852702641494f1d81323c7214bc099052d3c7e04c8f1e82cf01b40b3408980d6022205ec095017902ee04a80ba81830254060416580da05920b1c06d02c5021603580849e33025c78c41ab812e06aa0d4c097035106be04b81ae81070144041425180de09420f9c1cb03e53eee7dd8076a03f0a6c80f4b11962206e457c50258a6a00d2811c67f0cdb1c4c3364fb781da3eda0f9c0f903e5408626685e285a70b0407882d2a03f0bf41154fd59faa0dd2349cfa30d2540762838509203711d427946978dd21a5a359c6990d654066307863b8e4218ea80bc023005e092280ac08d01ce0a8c02180a6a027041c0b48154a02300c41e3416180de0cb40b0500f840208ba7d6c3e31f5919963328288a01b03e40fb461f81fa07da069c61f01a5196e025806b0cb5402e0278f28a013013c7a34081804a0074040461d80c6034c031861c958f13dc563462d87ca118a30ec2490c3a0c5c31650078d3e180a30cc0d30c321c8435f500580c6024c2fd8fe2a00718f43504f9f9f3e034a7bfc2c51efd400635086b18e461ac27ffc09901bd109604d84249ffb040406f4ffb85b6037a7fcc0d903ed3e860698fa102ad3fde19a837e8853026c2144ff580de037a7f7c1e1011e3fba3cec31d0f393fce06c82dc9fe30c7432e4fef82160c747dc4fed81b20b827f5c03901553fa62ac85ac9fcf181c3334fe3888e018c1c48fe29fcb018c7f1c3e5079d3f7e7ef80d28d7f1afc2314fe181f2037a7efc61d0c0e01ea311c62301a53f7624984d89fb7018c0b881569fb3181c361462d8e3a18b24edc17113b53f5e30c80d286e70d5c1b94235846a08fa7eacfd501a53cc602c8f309f1b018c12b803d00ed19d630386748cbb018c7d386e90cba08f400780051f193e9e031860b0c623e9a7cfcf9f04853f5630f86958e1a1a527c7cfa30c7d17d600a80d31f1e17d2334c6e90cd13f4e03684ad02c53f460868f828d531a64354461b8c36034a7c8c35701a63e440cd4fcf81f60b727ddcfbb03dd3f361008f969f970164100822a9f9304347e3c06d02c13f1603180e3014e01e47e0c6070c250a161ab82849f6b11ac27b84e09ee7024414249db80c603ac0ec81ef02aa3e8c328491580d601347b948f380d63f0230bc6690dd2185a459c0fb056a0b72440c09501f60ad47da4851820207da392c7251102276c09288f28e4b1c94091812712291c96459812910a1188631080d28d971c943654fc385ce0c027e0c0ff1f493efe17382fe8cab03dc32a4f8380da3e0a7dec30d045519960698f8f0cc9198e39086628cb31c7432c4fbb8ca2181e38e86069f6f019c12e8fb69f7301940698fa102b91a2639386889f6f00ec03b46118e4618427dac05501753ece39186649f3f3e7c32c4fab80ce3eaa7d8c1d7036e3e6e06980a90c321c843074655812a012c05d45fd809601340e945fb8d52034c2fe86228be7195432e85f30bf6180c3538f9a9f5f18740694f9b9f3601ea7d6c0d3079e1874351c71d0d453eae0ff823e9f530e2425183d48c5b18b40aa45f980ca03b4139817701a6186430e85f30bf2180c3168fa780ee000c0aa4fa5809a02027cecf9d01a53e8e38e862c9f4318b47cfc71d0c393e7630f8f3902a919de2fd86769f37001c1e746298e4218a27ccc065007a03ac0b88f7b80ee034c7bd86029f2f01bc19482488c831c343204f899f1219527cac1df02a93e4e39086548c7b1c8c31e469f8e421a7a7c8c63d1f1f1c8c30d41ad812e06b232dc0f7010118be317870d0cb53e360aa80771f1718a47c4c7210c053e1e0f7812b0c9e18963918624852b026414a4f858bf61972380c7250e013e0e1958160846b197406985fb0c4108b6116801d04693e0620280869eff07fc11e4f7d85a6034c3398f7b8e4218627bcc06f04020922043c06b010d3dde037820104953dd600f803304553dce07e80808363025c0d84f718b6617b236dc6db0d113dbe26585e69edb082c10685da9ed7133c2f141bd832e06f233dc7250cf512962ee83cb09493da617583109ecf3ccc01a4f6588da132c09d84968d0b1c9c34246db8e4e19e2366c4690909191e32386378e3e1b322ffc5ff0c6d180630086db09bd1a3e37086ed0d1d3d8e3648f618e4e1b6a7afc10105b91c5e2e986dd0e3e1c5a7aec6c90dab1c9c36a4f5b86ce0da417c82929eb33d542ed4f578c8e19f638f867c9eab00bc01885389ea708441494f518bc213040a984a69e9f119c2414f4d840a080c1b54f4b86d63d2604c820305253d1e03580ff01013d161858111027d3d0e7a18bdd07c62f3a7a1cf3d17c20f9c5e64f41827e00bc1184f3f81b207ca79ec3f907c22f4a79dc6a51e731c343174f3785da0c3a79ac0db01ba00d2799c205040e176a798c30d027d3cbe22f80de9e5b044c23f4f2b8baa12ca794c0fd1e4f01ac040408381fa01ac20280829e4b04340a04f2382020b82790c229044600d278fc57f05293c7610482908de31c943784f1b8826139278cc11d03553c5e2ea82490ac13c5623884730069094610482509e2713dc23584de880312fc23083cb0801) (q (ReplayFast.packedGroup 6 0x448637a867ea23f0b94180511d8b5a1ba4310505b995e06dc5f74cb381aa416a605c095012e302c61d4ca18a46150261cc099194230e40db81b9196530e6650809501322fcc0da8c38a237148c13f857aa233104c26f46cd898a1b3288bc4cb0bc5323604d80971919445623384bd09093abe6588b0504ca33126a1c27f08263abc6a1831d1cc9444e291827f082615f2888c469098a049c242910f8602443634186d2a217025404b81d0991b11bc2794c0ba2120c746468cfd0376302a884c095012e35dc64f81bb18414216382868c9af3086485f4ca1812a026404b8c231af206ec6504cb9889e421261dc095012e30966129109197206e461d4c25984a35f280dc09b012e406a651c03900f23f043884c2d837606d46164c25994606ec6125109836a06dc5fc4c4583723112883c209049525be7c5815492cf015c05f496192de259c1cd8960a20b083c10885daa207176c108836aa203024415e8620a003113c1c483d52002106287fc55907a543f60858fa0a1f742ec21450f984ee43bc74350f7859607a47d7421f84ae07ec10f50f586c206a2879c2ab04060a42878c031219e3c540a050efa1de2ea41308e76a1df09d412d8273171143b623a90a2a1d7148c2a150e980ba413a873c42f085a2fea872c6370e0541ee83d83cca1c7300c0bc8be8a1c303e46004bbb88920f945dd83d2a1bf0f941e950db853e436a86ec0590289436e05386171ee543660ef810b03353f667ec8462a1af046c0d84fa180ca3e827c7c1070372077c0cd8f8f02ad3f9e7f38f72a1ab07fc7b950d380ba00d2868c1fd05423dca867c5310bb5433606c85e90b85432e15e81fd053a0a1a864c4570aa60f3a863c11502c943161b08378a1870d8414850c1856e03ec05f40b98172075285fc5210a8142f623384bb090942ee23a84ee8293043c0d441438292006c0a150b98a7e0f263798702877f0efc00f83c8a16f0b9485ac68305fd42ce2378496a1630bb41b550af8d961bc429f85cd090542b6237849aa157089c18950a988da1262853c46d092d429637f866aa147069427750a18dba18dc242509f8d3a1b0284ec1390935426e296852b0069426623784eca12f04ec18941c18252070284ac671054d424e35c86dea1230b9c1ad508f81260244846c5230af9422e23484e4a113019c35386a31f0a3ebc005823e9fc302547f04da9803608aa327c1ef0c9e029a6a8c30d00b208c2683cd0703be3542683cd071a02079c6d44d0783ca07840f48d069aa3078c0f08d50a10f03bc07180ed18e942161c483eb21070f3c5ddd00700f52eae5dd8b9b059e2eaa840c06509461c8479d815c86e30b041b8507f807e03b413b83f700f53f561608fd497770b0c1608bbaa0fb00fc1ef83cf20f7401c03c5079822a3f1a83bc47509d941d608a81a8a0e713a478c50718aa616a2837c1db1f7541b608781c503514096116822f05de0c42783c1a9035a047427645378a6e4092777cf07089611547774f079e0e1124778506b8a72176a834c6a907993e4604882c71f21199604882c706ae1992833cfdb078141962da85ea9f133e2411e506385d60c3a830c0291f8d417e01c83f1086601e47e080a8a0bb17a4284505b80323c9a82cc32b06f141561bd905506f9415e1ab81e103354156179836aa0a70e0c1e65051821a0592327c6110c9d413e7ed83c4a09b0c647ca504788be411a825c3310bb5189e053812b0c4e184a824c6250259411e2f485c4a08b0b9c1ac5043886602a2820c31706f140fe0198230a07b00cc1e150398dda188c30186a9207140ee799822ea07301ec81bc007079940d6251815ca06700bc11950318dd216aa817c5e90a1540b679982329f8b03b41fd8fc4a057155c814c383079d404e32c86c2a00b17a41be4fef8db21c527f5c6291f293f961aa83789fb70e3c1c685da9faf01dc7c58f949f8b11342314fbd809a3c9a7d8c1711f293ea614d870e8d233ecc3484fa5836607d230ec06f0c3908d603382349f3f019c7cf4f9981ca3ec2316c0f50c593d0622790048be701a42f94f3d83b23e62142c09105091c9e16082d88e470b2c7f7472188a23ea238fc08d1f891c7602c8f408e370764809471983b23f6a389c4491fc91c460468fea8e1f01647de470d87f63cf203dc06300f501de031807680f3018c03c407d80c601f20cdc08f033508f6033823c81570234055428781220a1a0cec08f0339067e047819e87a301a41e843cf80d20f3a053c08d014d105e0498416879b01a41e643d580d20f521e9c06907a509060338240848b019c122423f80ce08fa121c06704850576032815c82af01940ab415980ca05620adc06502b505560328154882b024c20a40a9811a02a2144c0910511106604984188e1701b47d246d78e3e1b5a379c71f0de5005638e80148c4f1c7431346ed8e423f5a357c7210e151a6e39086ae8d071a6c34146718d3619c2326c69b0c9918e634d86388dc31bb437046d98dda1b62368c6ed0da11aee37686ba8d5b1bb4356464b8dda192a382c7130e091ae638986b88deb1c4c37a45f78e4e17da37fc7270dfd1a6634c87108dd71a6437546c78d321b1a374c6e90e1d1bf637486fc8dcf1c34373469d8e461a72329c7230ca5174e38d85d28e2b1c642e945f78e2a174a00ac5f700293eee07580631f75409e1ab81e1058e) (ReplayFast.packedGroup 6 0x2dcc1ec8253178e2ea41e0859705c117d6037806b07c62da412c8b7e863701ac18d45f381ae07dc0358023002e41f40a287bd233a466c8cf816906372c5c1f18b0e81bb178c8bc80dd099e1ef206ec0dd0e721f140a9831b02d605c40bb80d703ee008c00b85f30f4641f40a28eaf0ec117ce3cf907d0fba1d5c8c240dd863645e406b873903ee178c25c873f00d617d406e87bd02fa133c20487c1072e1f14243c5e108ce44bc24340dd81de0374037806d1a3e348468c8d0d0a12099422485570be61e1c3b4823e8f0f004c00290828beb1cfc18d80ef22f2035c39c81f70bc60374037806d0bea347c6908d191a1a142413284490aae17cc1218769859a0b2c69185e91a2917d6037806d0046005c3de817d0f3e133c83e814519363244132875a863745e406b873903ee178c25c806f00da01ac01180170bea2cc458e87bd0f8a133c20487c1072e119c18d879f20fa05143ad8b0104be09643a38b21163622cc0ea431b80da01ac5988b2700de2c742ab80dd165e142418b85e1101a129c2b085630db2147c2f4871506362c922fac7390bea054c3e245f5a2f2035c39c81f70bc6037403585f516b214240358b5b16a601bc5a5855700da1da42b085630bae17a419e879e8ed3008c00b87e90f4e1da4267907d100205143ca81271d5d17d68bc80d70e7207dc2f1806f00d6008c00b87bd02d21e7c267907d028a17d458b8b09161e1e1c2ab875b04be2c2c17091910f9945e606b873903ee1cfc06e806f00da45e4284919d0f8a467c0a9879f22fa15842b185d70bd20cf28cfc06d00d62cc41f18b26a33b01b41fe83e51ac205c4700519b80d62d6c1f18b52a2fb01ac3ad87c50f9a01d42b583cb17a53d761fe8e00991f00fc03c83a50d3a18122fac06d00d6323a0a6c14f029a17d2406c7a71002203423381531eb945e603591791e060ff45e8517987ca0f8c5f34d5f80da0f946af81711bfd08ee7c6860304761bb283ec34922f134f61c1907c974b094c12b8ba48ceb19d416a473f8e7e178a0bdcb1902f62d3a647c183191e34f45868dcb82e62c0269ec06d00d605fc64ac1691645323e036818300d62c64582816d169d060e0c1818702e205f464a4183830632dc0bb8c8e830705ac0c18d128c5f0914317815c99332cac0b48b128f0f03742848023002e1e1c0a283491a791e1e036806b0f0e2cbc0b48b148f0f01b43c3817d193134f606e85091a7a0df43cf917d1b961d6a8bec06d00d62cbc18e8bb69b9734f4036878704ca35ca661c0d703ed1e1e06b8023002e05ac0b881f70f0e330c0a2834922f934f606b806f00da01ac5c38d3d02e207dc6e5519984a62ea28cbc1a5039d46560b8817d192d464e1fb8e0ca32301bc3e4c5b30ac51cfe39f87c8a31f0fac6b647c98f921d6a8c6c06f07d6099474d47c98f7a1ce403a806f00d62f345f087c91705462e12f8b608f93155c2b687cd22e61f2239fc5e50972133c39f51899696097c5a647b184ca09dc6e1478780de01ac6e58b5904ca384239ac7b10f0e049c39a4eaf80de01ac757518799c62c2c1328cd0a30b1f1439c87890f564606093917122ff44347e1475780de01b41bb82f306791cfe81080d700d6008c00b84090e7e0d240fb81450eb61d5c3e0873900da01ac3c48127192e05c4589475780de01ac5aa8dc904ca383239fc3970e7e1d8c3b0875722fa17842338f5d894e3d74241473f8e7e165401380170b2e0f1a39fc0d700de01ac8bf873f17c23a7c12e82e11d9d1cfe8b9806f00da01ac8c08bcd16562e0c2ab880d0e7e054c3d3518181ae01bc13b826505c239c28bfd17f004e005c01283c70b3e08ba8bfc06f00d645fc8c091839c3609945b6518180de01ac12c8271170545fe037806b17c23a7c12b8e5ca2fb1cbc3b181530ead45ee12e82571c5d45e6037806d05d60cea8bbc7390eb60d1c3c4517584ae2f828b9c06f1fdf149c2b044a58bba3fbc2525171824e42f28b7c6090d4a0f941e6800700f145b62c385890ab90dc60ed8370a2d717cc11f51698baa1764109515d8532410e1798366a03303a40f181b909ba410c80c915ca2cf0e0c1ed83cca2cb0b3411f514d809645327c0c0511f01458e6f2825d1b99458606c85e90b8d457e1c58420a2bb04240dc819ca1b713a40d846439eda0922007c357053e190c0cd8003001e436a321c6430c8219a430a8285000a029a8adc4dd033d436e15e90daa2b301940f38620a2af03e40e380baa2ab0e4c2ed5153858a09128a8c05b07860f1c249840ca29f07940ae514d81ee02124ebc5db122311742c18393084522be38286de909b1bfc33c478f82c60cf23a5c74b0f1e213409389108f1f048c09488ae8e9721f4477812513ad1d1e3c78747024e1d2a3c7c12502461e3a8a5c06f049600ac06f5133814a44ca8a4c5b30bd5451e23685daa28b01340435143873a4506291853ea27f11d425b513d83a2073c02980bea277159c290853f086a44e635d86f6a173148c85c8578a26f0bc409a8312a26b0ea41db8034a267070c3238488a023006c808513180ae030a85ac5230a8242d437c512f8d921b54253512d86de17b22a2c2190a8944ae26685e6a253026c04b84f0982b44a460c842d182944a621784311aad449e0158248a24b1c54891c6d1090530ee36887149873162c2c685c4981730e461d83571815))) (q (q (ReplayFast.packedGroup 6 0x20ee38487f988561fde05f878d803a0a4a3b2cd991b1e1fe440847518366024c0468091038e1fdc3fc87650ea21e34408c765043a1d423fcc7f916d6097471a47f984a6095c5d047f79c323a3466a8e6f1b8e2e04134906e818b1bc43ea85950e1213d4370842b018a0004065808f011a024422d8423084a00cc00f838b09d608cc1498c231b12367c6d080bf218203dc6d28d9d16760f64134807b0c1619dc16c47f3986630a461087998ab21e5e2b287ce8edb0234048866d054e085c3b646e1811e024c046859d0b32208c84787070d761b8421c84e3072e0e841cd881b100a1fbc2378495099e20ea3bfc8310b321dfa3c9c09310223c4c40c4779843a0a9a3bac1a51eb91c2638485950b361fe2384c7090fe6165c4114709811a02443ba87790b2e16444188781211e087484a87088ef31dd404680910ff21de42c6821d0fee1e3615390a5211d1dd62cc859f0ff11d5617983368de31e642c687970b2a1e4c84787070d76024c04685970f1a10e42cc877501221c2433886f10a7a0a9a378c5990eea16543c9858d0f2e423c38186f30a46150410c87548cc315a46bc427b8ad2086413d90bf0de219828b5c02f003608c28b3c32504994596376800d07991e1e3c38240a2a7175c2b0510181da4352837c17d007641ba86dc2ed06cd0b4e14e82d2a1ab1e1c8b5508388be17a4283504983fe454a6c2c4fd217531161d090ea817b02f46228d84a0330f940304f438a4e157241cc8391e853fc607f82e09fcf0dac1558f4a8e1b20e45f0870d17c9257e1d0839d12bd2a9e553839b15652ac655d83a115613f7608e90da91d707ec165823c91cf239c47583a111d13ede101822e9ebb11bc2774ed98bb63f6c75ec53300693ace1c2842d08293a9e1048292809301241f7853d074936b608a8f8291df36b447788e3043623aa477c217043223ba6d6c8c911b208744654d5f85ba16641704d53821a0c9c7e34bcf8976295a3f4c20104990e8e1f68433008a11241c184c122ce1a8434e84c507451d862ac9164804f01b40358761004e1fa45958761233d1fa603683e5231d1d8601387e907be0f941f587611dd51fa63b08d5e8ed311a424147618ec21fa403587690e7205ac6618b548ed31fa40b487430fd205a41eb8bcf004e0374251873d09963f723b0c769004e0f943b04c2f89b6140a440c4eb03551cae7b9866922011ca618b90c48c9f039432744f9811a024c63042ad87be3baa096c47f0bb502f60dd81b5185d02e62ec833c804f330c01340619aa60fc41fb8efa804f40640138f5d1bf9009e05e802720321fa40be83d700de01b43b48e9b1aba3b240838fb704ba0afc30186290e3212fc77b872900c1009e3b4812d017a40643f4812100da3574083817d01d600ec1eb80d7004e005c16e80b91df60fdc8c68ee100ee0f043028481209104b605e90190fd205f4395406183b2041c0be80eb0076018430186050c521bb43128719025a127c24084f901ba134205ed0190fd205f407580d700de01b40118017036606ec0da80bd1d3635746408dad03b202ec0d4829b06aa3a9c44082ad1ca63acc7c681fb058a3f9a753c02303520d540368d5d00de3a6c7648ea71f6e09747f886031db2198c87a90d51d6502f63f481b320320ff40dd8c8301ae005c05e859f01753a9e01182bf05960b1475e90f51d4d40660358cc316a62f343b4c5150ed13a4e0dd80e50151203602390188fd31fa44068d5e9b032d445aa83d916a5357e0358d811abe2ef26c0cb1b2105357e5e683ef17a52c6e1f18b1a901b20341fb83f11abe3bea055c2a30155354e8bc8ee0901b1fa46af806f1d2601b46a98ee504ca1cbc0b8880c9abf1fa41ef83e507d63baa3f4cbcf07ae45f46c087e91abe01ac5894d818fd201ac1f283e3162d1fa60358d810fd233b26c0cbcf07ae45f26b0c6d30d060c125e7cb35107236040358bcd0a1a2f3a41cc8391ac14666076825d057e1bb47d08603000601da6c0c06b107246621ffcd811dc60ffc7724d8187ea36028cec3df07d60fa4776519b83fe08d27d5c2c51f5546667a18be500d63d0c1f08be0a0fb41f45e751858b6e17b28bec4931fb92bee5eb843115f5410e0d29042a2f30ff477250fd9bea0f946fb4fdd804e005c7ee5083978e0f645f0483987ca0fac41c507d97860f745f24fdd878a166c1e04f99979e3b8c6c0c3f71e0135866b083fb07fa3c026b0cef707fe3bea3f4c7e9161d357e1f58cf8975b1a943518f391f5e00240ab4b3581ba1f6258dc3dd17812c0e2ea84b4960346645c44ae9811e3e62459c2cb1fe120e61f48f08901b330c6fa480183b22fa23d1c7a31b0206e461f47a3837606d461447958c5205523b4c79507e20fec3b483d701ba01b43d188011986357c7ee8d5302e237d2400c7a30f2a0ff43b4806d100205ac6b048018ed21e543f4c3fd19dd1e9e68c816b19791e8e06e87428f2b1da403580d70a3a07dc5a9476981ba20e403583e307ca0f645e383d7004e005c2cb859507851d86661919a8e7f0e2420a45f583be43f22f9c5f3160a2b8c0db8b028be717cc57481b9166917ce0dd81b515cd0c6e2cb858d084503762f1873f0e72037426684cb0f7a17cc06b81f7233a466c8cf817302d20c6c3b085f50eb51d860358bad07c62ec22fac01701ae01bc035802706960c342fa8bd31712) (ReplayFast.packedGroup 6 0xbfc1a0894c9b3b10e489c854283830e8405281c09b1f44e48a04d89867e179266ac05501851af607f82dc8d6f0e448aa41c1825210e435b86bd0c6e193424481c108ca0654277478d99aa1e3406281a51af305140e94cdd88ca121266ac02f052532262bc8c878b4617aa637c21b12b531b637b86f90d061b44634c3030ba21222633c6d10915316e17985da98ab0d044ad4c5388fa069c2774c4d843642fa393c4610e4d312e1bb85ee98670e847a74c2b94e63c4c533482181b22082614c13300691fbe3f789028d1f007c1c5868e97770eec84e468f8936043c09f435b8d1e0d6a58dc4b90bc52a6e0188857803e051241fc01f046120ee2ea855c907311dc01a48358ba20bfa418c3930851208e36886f690430a640198428903704540d548199e263d8c85e4813a1ca1212408c129024e215a402c03505f6200e23c85da8e1b20e438647f988d2422c7b184828fef04a409388488fe73c9c20446dba1221b6c7df47ef83da22523eacd6109151ed626184bb14551ec688282988f33082414c4793898612ec54d400f8582003a3c0c07121f11dfe0f08f908ccb0784332477b81de45ba3b6c0fd01111d363d891628e4f0e6c89d42d981ea0b62390c06721ed1c7e0778bba8e37079c840471188ae41c2316c44d0c591c260778f408157010c055470784c245ea378c3eb16350ffe8ce83fe8d77078c8ad421f807a087a346c45721fd19be074905e850b0b1c142466b81e21c9a324c0690e41160601c871e8417082c8b344f9888e3aca21bc0411d250ae6032871a854f038c388421185da0d920dfc5851ea503163b287f681831bc40478093011a0244060858d0b26163c3c08823043a0a9c335868910321ed410880c518d630ac2bf82b8818b0844060858d0b1e208c3788709011a024c04885930f020874153866b0d1220643da8f610856023c0df8da31c4e031402a84f50186138c0d2881a837f0844060858d0b1e208c378808d012602442c98781043a0a9c335868910321ed4047857f051e06fc6c782b986c217b441f4211818216342c788230de21c2404680930122164c3c0821d054e19bc35d84370cd63d8404785810422308c15c84f509d6138c40d42b9811a02442898c6e842303042c0858d0b1e208c378808d012602442c98781043a0a9c335868910321ed47b0808f018a13d4271881b09d636247a681bf80aa08ca062c093011a1c240488781054e19bc35d84370cd61a2440c87b50c963d84215808f018a1fb440d851309c50316047808d01221d3406181bf00aa145471540c18de2023c049808d0122031427c80c1042231ac61582b90c921e043b6868d10321ed41b085ef107d19260468091012631ac384859d0562208c62a908f0e0e1aec21c853d19090ae60608211011a024c2cc85950de20ae41168c54857316542cc877a8423030437880c50e1210ac0478093011a02443bf82b90f021db4324868d0dbe20643da87930e9a08443f6881b084e13948458c6907160e44235880518da319c24a881307b213243f74793811e02340df85170a3a32223a8c425084611bc1c5849a8423023c0468ea70dc2117414982950066084421381a50fe51b86212842300660e44851829685730ae4060808d01221bc43bf8595045a1dec62642b98de21dfc0608ea70b2a1c24215808d052600cc1018211084611743bd8c5318b61e6462542b38ab24352060c6f1018a1b843ea80c101f203ec27c82b30e1210ac04980910f2602b415c84f91d4e0a4c14a82030ea11e4e04980910186007414982b985723ad2060c4f905661c2421580c1011e024c04887f91d6a368c0e382b98a2e374a159c70901260234048859d0b320ae415988231c4e423c38386bb087214f475b46e18de2031427c87090856023c048881101b210942118033003e1b843b280c30fda200c37887090856030c2ca82330f252046384842b011e02443bf80c1017e007400f8055084e0a4c3f6879310071e043da876d05ce1a341ad47ed834a13bc2ec836a8f27023c04885950ef636247158e29038e14546db477b9022086c10b877a8eff13e4370c709012602342cc859d1046423c38386bb086e144c37044f98e12024c046809110621dfc2ca8821043a0a9c335866f1ec21aec21c839707420e6c40187ed09f21254236846f0f251e5e3cb80bf018603643ba84249033023c04890908f2f007c02990ad084d1d9606c82930066108a062c6f10e12023c049808d012213d406288310efe1654410821d054e19ac3378f610d76138c21c8819072e0e841cd88030fda11bc24a84f9899e20d2062c6f109ea1c2437087d50b2a031427c822d012602440468c6b0b2a1c2427a86e10856389c3b290c11d6e012c5ca827110211d9604880931c4e023463585950e1213d4370842b1d521d9407b8b9504d220423b2c08d0122024c635808f1b46000406480c1017e06cc0e381c90096374c66e8b9502fa09a47dd44f9818a1bc43ea85950e1213d43708093011a3a9c3cb8293052a0074101875101f6321427c8c5504b220423a8c595012602343a884f9185231523a8c5950e1210ac047809301ee030c3b281c906c21d423cbc6f10e1213d43708ea7018a1f542ca883b0f2e08b46194797811a024c75384f90b92321464382930aaa08443cb4c33811a024c62a84f90b2a30a663982531021)) (q (ReplayFast.packedGroup 6 0x69425285951ec6229c6c281210dc227e452a8a63113613d42f08153222a12ec233912e914312fc54c84c11141129617681a506d638ac062905503ee278c06c8508818b13c4062876509491e360d283950f1a2acc83885d905f613cc22d9094a1f3131425d88908dc3069437084f0a1ef168c27a85eaa1db11dc79050e588b61092456c4770bb513867b084e0897f12fc26388aca14b0df4108509d826e08a418950958846007c848c1451ec518de36e86370ed13b760d28edca11f3d8c845c05703a535ae27b8f508b9b104c78d84e30b9a3222559c1a5072a35ac1798ab318b542061948364a0e30df41b34a03803a00bc5014da1824e368276ec5d9156711f4715801d14052486179837715661fb462585ed124206fc76e506f8402158282ac1d1227a025406c8f5b20aa031480e505f86fa3d6a4f1c47513c5403622d84228f1b06943c684f0991313d464446cd824e1b327ddc5270a9d1ae6234841309860e642308483086a1ae43674f9188d213827b1c1cf03a603e405f4f5388d23c6a7a7c01d00660f0276fca9115661fb4546837705e6312c2f685b5037e140c76ec4af0bb53b6e5168399147d3a4e29385da9b8f13f48764d6b8bae14b47154a03828a2b524b3c45b0a1122de017847f13c51e4e3c988b709822ae21dcc097005638aa1caca0307720ebc1de839505da04ec4da83130446259c6618d6a9407166c50183949abb0f2c6ae43958b2a0e544e349e7884a116c4f34a0385da04ec24d89b5062611c423982291e42035c66180bf03a90e564ea83951b8e11bc3ba81a509fe280c2794dc7872a0ef41d789d50b2a30a42a385e3139e176c24984cb13c60bec4da8f351ad6140c6e385ea86d30d9c1b48099154537ce43c84c1135537c604b809906d1371e8b985c09b3b03540fb910a9ad72a8c01a81a11c5534be06c850292cf26d40ea81cf12ce068406b80348a23144476e851b1be51446288850d1bdd2b0e6f88edb0a2a3b7a551c2f905f600d24dac097012a074a1cac9d50b2a0e542378c8d0eea069427e849b114e41442cd8f5b200a30a47a18f6b13f228d4531889b148a2a041e5846102a63572252c1f703a10e562ca8395134e2a321cacd2f09ea30a406e84a513c6140c24d81390266036c22d8f35136a0e52252c9d50b2a30a47b58d2f09ea2a8c17e84650baa2b0c841855d159212e454389f9146a298c2528a809a5f275455185951ad6125424d81330b3630a42658f6b02ca34ba62acc5513f535ae4ea8aa30b2a11cc236859b02ca30a47b58d2f94de27e451a8a63113629140a984f708c235aa614c59515192b560e7900d03a52a8e179837706ca0a4c29691051b3a2a8a564c34b0bcd2b0e2368aa695670bcc1bb8e9306792a9e281845f0bd92a8e23985d906ee0d94753878e953b0d940df85da94070ee4500c38b0845278e17c852d0bb527562ca8a8e939f12342f149b58baa14b42958c290935269e23684cb09292696799822a92430bcc1b283671d4e06843c748a785e60ddc1b347ed85e60ddc1b2478d8fda166c3c647978dba1b5c7a847278716109a347c46d0f2d0fe636b86dc83830fe42cb81c1084a419454543f98b2e248454581c18d1e07041fc8597084e00c421283910f2e0e4c62d816508ba15742ca838b003e00cc8328411092a166425c84cf046626d44e789a7134a0874453872715662a9c2308e4c914f280454e88a709ee054c697472794721c9c52449b593c62b245618ad51546280c27b846b094b149417284a48d1f26d40e0877508de13bc3478597084611746e389d49e83054c60649d5838211bc277877507f21a3c2cb842308ba16547a0841114fa27545244f41899e42cc20688f30b951e5e26584b087f31e5c2cb83f89d6b1494569413f8062007c09f4eb38a66176a05dc05301f602ea749cea706c9393e2ea8c529c570a4c1b54e1985e627f2495c21d12553676179914698a7091c2b243f9884a419454843f387f20fcc1f38ee0860719f437983031c32150a3cbc5950b2e07043ba890b038211bc3ba8c5314f6148c2cc89c90822291c4d080a5043a36741cb8797093607d444e813f03da374c61a4da59b4a43aa70cc3970242126a6e9c46f150b017402c849a8383165c0e0842520ca2a1452c4c6985e60db256ccaad22812b3e1ce9143155b448c37b4a858b2e2a1254fc21d0436248a542ca85038241942124a978dd21a9a542c1c10b2e109c1c9842508ba15742cc8033003e1654119838b01b2104454b8a7d0b2e16644d1821d14920e845424a978fe6273a542ce4f0a2639324f2c3a1073a2a5a4d9c1270909269e5568a9f0e4e2b3a4d2c9a513661c9c4d349d594721c9c54249cf93c627544f28727139d2ad602e83c48383165c49081c114b11b863f686e113cf11742f541c1838226d62cb89218bde41942f5842312220e44277835f0bb5204613e908c8383165c2cc84111ba62044490859713ce26d456c81c115692b662ca8ad8936b16644da48118b32165c6e989cb1c3238ac749821d0742311437b86f90da21a0c4088c689d53443c2454e938b2a29f2737c4670bed38ae2cb8a489c4f04a463690ea98cf319c37b4e198b32268a6e9c78d0fd9371e2cb85990aba0e4c21180d905ba172a6dbc2e505fd369689083049b47134c2f14d79816235e26d0d10f22e124f62b6893c9b3f) (ReplayFast.packedGroup 6 0x225452e81530bc213048c782ed14f2165c5278467080603145348edb09ee06541fc4403949e290451783bf09a60e646ac40b1a24243aa012c395016200942d08403140629cc5248a8b1346104c25f89cb043a15147b7833f134d15164d189cb043a29cc533850509ee07041168e5a897f29cc7b286d6886b424c21a441d8bc211ac38b4403924235ac0588395004a3dac176912b0972100c4ce8a431132255c519846107361512201c02501620e547b5905f034a100c176813b062608540ca8f65090210742e68810883b2ab4848440394da148c4a840258162165c54787d3150e1f5c490852313f2100c88b89c714c60b942f0802514de13dc23587150db23d4444d4025834a11bc01284f317761072201d05f1eca226c0ca81a514c61e5c537427d8c021bba058c4030c6e09f405884bf14e6272c44f917b1f22386225fc4030c6e09f449084bf13ee22644e28f9114d912fe49084030c6e09f405884bf221e130c37089e3215e1ae44458f9113d51b864f88893137e0d0c54c44bf84fa02c431b8403124212fc8cf85e5067e215c4fe835f0dc1215e55989b8897f28fc4f88a5b132e224c4df83a109762792201c63704fa02c41ca82ed22f6248442b84bf2042100a25fc5232042130c4a884690ff212fc556c94b0ada289a4a8c951147d215e76d819510ae290c5308a6d097643fa42bcb1b10ae11a43fc90951119215e51f8a5b1ffe1b561d08467155a311231bc0b114062064058901b018a368a25fc857116e289a062c3950b420314501427d816229645298a3b132624844f7827d1376087417284bf149a367c209867f0cf21bd47b090eb1e260e6c5259021145112fe13e8a590162206213eca59124202c451d8a53072a0bb413e8a4d13ce104c25f902114520efc897839b1dcd12fe88581951db509f60588a5914a6148c52a84db018a12fa058c597151e295449089f904fa29bc05889c71f22226a058c59714aa09f4543839511361314058902115b102c62cb8a551136131454782ed04fa29bc543839514c61b8427b819515b218dc8aa8397016109f62cb8a8f124227e45438523034a406c531889b15aa12ec2f084670242445436486d50bee3d4417184f5190e09f287cc34921f1280e80d8a02a33f2a9c2f7505f82762b52370cedb05da1b8280dc475034a440c1798dc72036417a495c21b1255467623684cb092e04cc8adcfc7096915162b6807522b61512356c6ad0ded463e8638165005e463617d8e2a8e2f1c5c789503380b240ca8bec3490bc943e609d83109857016480749fda1f21fe236bc2ed1492299c545889f22f6104c23584f7027630ac18886dd06921b5c7a889fc92a32544516517b949229cc545889f14b213143fc49a78996269c8538397102704846d2427d95aa0dac881812104fa119440990a2a2f30e5c2a150a38a4615ea501d0a30bb211bc5015103a20638aa851c1a5214645ce4b384f2940706947a58a031e6e0d24838441d883a2a8a8b7c21910b509ee11c827a8987130c8b3c4c511152b6653c8a3514de25641ce84690ada2b628b1c0fd03a9442e8858a4c9af319ec31a441b8bda0ee622f85ee804b106c1dc8e2b06d60074012802f220a037c2378d78883713fc20d84f09407280c7154fb5803a00bc0a244a788d613dc1fccfb507f2129a8aad1410bd6116c281514188ba1adc21440b1888602c48a05143806611fa8a0c443016e1fca244c489104645027c8c2e50686444231bc6371f2144e610e8db6a247290451786b914ed42be513888d132227b4261839d13cb049c1a191229147293c8a18a688d5729042308a2e880727944518a331132290c4ab913908c201d485786ab080512fe25f8a3b228628fa25fd15505da0e6c2308951034a371c7158ad5003a00cc09d83c1097e134c774495188c20e6c4498fff12a2131c2a180750ada456e37b86ad080545565148a2d228704ec89dc1a515a944e6519856d12ad228e26184c51145173629182ed124244bc09d831315aa08540ca85cd1ef21bbc2a183970736126c4a485d50ad21584518512f945215b44a648118a460bb409d831315aa08540ca85410b9a1bba3fcc41307421da43fc86cf032a1c14408836aa25704ec24e831300ba3b767ed83c290af130c5674819834a3b7440c90a309e638ac27f82fb0846215c56a5123843a1f52887c34b2255442e4f7888f14961e5e2358796a1ff29dc53083a10c6e3ed27ffc9970432254276dce2b06d600bc76d40c585da0e540d290db1c560dac00e8025006603141e384ff0bd23ffc2e580ff081142564f68a3d0f2f13dc3cb8fb4a123290451e85230a823ed482acf610ddd3d4e80484089db700cc23f91048b9b3d8437f85cc916f0e8456c4819803a00bc848478d86a20c420e7c1cf03a212960298144872b0e5445b8a59094a166c45b878d103230a2754c1270fa920664e58a8b14e6292420986b9147240845338819024e227a6b5c34b0bc92ace44689ed05ca444254cc9f1137e224c76d82e5024e3aa24f1c9b70d7226e22eec5dd08ce449245bc4a518521b862f28921069512964ea8395094a165452a44a598520e542cd82ed094a1b840ca89210b2a2a1c522889b14de27e435c8f5308d228d436e90210dae35ac53146e19c5616540198a8d150e29145378a550d7222dc8108a34894b0bb484e859b072a)))) (q (q (q (ReplayFast.packedGroup 6 0xdbc27b85e1004e0b9418f86870cf61b2c8b887bd062e005c26787ff223e037427a85ef01ae1d1c7f2873503ee465a3a1d10d21790d3e1a787428edf03b403d434f8eae054c18b806f00da01ac1a7876f164634d41328d4e8eaf1f7459a87391bfe1e24181879f0eae1eac3ec84cf23021f026ffc4c101ae145c0fb806d1a3a128c6ff40178046005c26781449ea3161c2114f1b8b320092787c47509fa12da686c16b02d22d6a648c06f00da01ac58e8d3f1a1a09c40be8d25061a324277fc4a30e313b9e0a98d3e9dbf176c24783129db744148ae477b88921dea16cc2c305b12c6e0b48b1a95b313d456c40ab81ce02aa760c10d02c53af601990f08477019c11d414d80ca0532751c2f906c93a460328f9c9ceb076c7ea4bad80ca2eb258dc1d9163539be1f8803f00f11c660b8877b07ca3ce438c8011000641ea72fc04f1ecd3816705842f1c090f0602d83c0837b06f47ab8fc28b6b16d406f464788d20494242864703790ffe1ff907c97c73c3c77f83eb17c5392645088029c7f03dc05f400f81ce003a590c17d02d22c8245dc3bd1175280e50180349c3307540e8810f21b936a602d81449b1b00d40d08368992b068408f4be59cbe2f9412b8ea28e5708a43954b4f83aa07440988d8c854b09fc1524b0d83062d3c64a8b0c909b21342bd4d9f875e11c424d4d8d812e00d26aec09701320daa5ccc09b173135664508c889a57035416e46dd83461b72644c4750bb5321e13f835898ab01440434bcf84060a5a5ddc2ed06212ee613f86da974f00bc6d44b99871600d258dc10702ad2b662288eee95670e442104aad82c60cea54cca99100643b22fac4a30be92a6617585da948340342794a038266068456a472b9e42273439549fd9142176a395c13106211c1e3958b630e0e385a4fbc2171f7d27c619d89e58232176a4f1c131006927461a8830e939b0bbc178803491770ebc45d48a185ea2732395c8a10e55273617b8034934f171c2e549979d822ee412e8e9092a3254473a8277170d254612f8265174d24860339198917704ec45148af862a0c4c1758350914744dc18982ef00692286134825316f1215e09d831490472ec475d825d1d0d206623c82f70bb5204678a80350266125a3fcc5d9066d1ed63da88a08f9713dc45d472b9cd21c1c5cc47159392256c1a3889c868b27ec4ad834511391c0e877827904ea098c5bb46f38222044c2ed46d98db239a41328b988dc307dc0e6466583fe199236ec47d09dd1b6612f827716f117de4e884611399146628c8a56897b2af446384bd1589146653284bd1139138651589eb02a6222a25fc1a509e50fe67128e490aee38fa1cac5230af10e1e1bb8f70869b03642854303804e1ef217fc8af1e3500960128518816302c417f4025860600945444303897e0c0c27082f305c6176401286d918aa1c5c17f867f0dea43ac1cb849509922a3451b85970736291a181c4bf0a46138417982e3004a1b645468a65134227ec2cb85e1148e0c0c1fc8a70860713842ec82e30a460874181870305e60bb417d82f9004a0e541aa81a509e610440b2857918aa148c0d982ff0cfe19e437a85f7194243ac1c383970936125409c84d7069a08cc1eb8d8d1a56436431f86a3219238f236cc4e105da1b8236bc5db0d5714c475e43ab8756126a2e7c033045d138636c84db004a3b7c25f84e108da1b6401286ab139231545448a91151a148c2cb89a12206291c10e81950826173c36e87030dad173e379867d060a0bfc09085cf22f2126a270c6d909b6009438a8a9109c22a3238ac0250d561b6438a8a888e2f08744d047158dc200942918a8d0b2e29944fd8a4705ca0fe2370c02513911b6625f802514e2069423791028d571aac25f44e39ec2138a355c0251512009409d83131e9606940ca82150622148c5488a8d14e2165c523841312b61aac2a086ef1ec21bfc36bcc8909c51aae2b48a831ee216cc7e685628c6f39bc37744bf804a12fc54846018742319c622452588ee433a25fc4bf0a330e540128a7a897f00944d08025097e371c292851914e227245448a8d043a11a4300850f0b2e291c209827d188918062cb8a470742311441187688ba72a0c2e6c56912b514661768dc7004a2a245468a710b2e11a452387f908260e842878519086a137a2a2c2bd0e5512fe25f80250a4a2a2454689c90a4629944d08bcf08ce08742a284e113f60b942f085d30d06315417f454588ce06942cb88a7148e27ec1d082e50bc24492292c02514ad13861bb8c4b0bda16d428144bf897e0bb40128a8d14ae165c5388a651512291c5e787f8897f0bb401281a51e96229c253c3511e6d107627086788807119c291912487f3104c20e40c590463112012c395004a29f44908a790b2e031480d919d07f103161ca802514fa24844f980c513820b9453c8597148229dc52e840314d2104c20e851f0a4a29d4240c5b30ab9100e012839514fa29e452e84031ed628bc2cb86ab124227cc3e581a508de1dd48818f5b112a463c2eb90050aba054c6ae8a7488070e5401280c5138229f449089f3149e100c5348f911129100e1ca8025018a29e42cb881914f90316012839514f2165c062901b1eca0fe68108a692246293a062c025072a225453e892113e6297426085e102a60314240905f1146065425340c5872a009453e892113e6) (ReplayFast.packedGroup 6 0x1922347c0971672077c04d8b810712113c01680190946137427d86e50dc61a8c3588649879a10541eb83dd08560f0c5be428381b6026c04c8c3885032dd42bb8b8a813f027c3b38099012e0a042eb836b06f50a062b0809f0ece1e942f2883282af124c1e2414d9ed60f1a04fc7670aa21d4c04d80950116026404b88330f3641840a680a31a0e027c5728b1f165e2ca4163845507122cac03480e91f59027e3cd85e520c205342a880950052026404b809f15fa2d145cb8357058e055c3508fb30c7a434486c8b71036606e47988b1482af026c5ec8389089e025c5a2809515fa01a406a802d00320f541e784a107ae0f745f18bc507860f142158493162a01040fb8ae916b1027e2a8809b005a006404c809708aa128c04f8b41172a0d5c163815707aa0f4c1c183d7177e0f14347881682af025c04d8b4101322e5404a8af90d423ecc31e90d121b22dac0d9871d1621027e2a88095012e1924350863d02ae027c573835702161aea0abc6490d4a1b9c251845503ca026404b8b3b09ba13ea04fc5510c921a8c22a81e500d2022c04b82c7013e3ebc0748b42829b154404d80950116026404b8af3176a2cf45c780a3164a027c5db40a38136036c04b901c813f077c0858389089e128c26e871b0c92400435086a50c7a1ac479c86bb033a10540ab82810506027c051814c8f37179404b809918d20d244208019005608c404c8097104e1eec3b9879b04361f5a420c019005608c43b98b6501aa09ac6af8b9a90671d9c42047d7966e0d5c5af47678ece3dc43eb47678ece17943ed47b78132025c85847678ea61d9c57747838c92400c35d476781322e343b3809716761e0c01582490ac2175c5d947838aa20c5c194832b0ac62c7c2f4810b0e362e5a3b3c76701aa00640158ba10ac615842f485b30bae0b845d98349189608c404a809905761e0c419827f0f6d2ece6ae8378974300ac7cb4b8d80562e347cb809901362e5404b8b410aa203540458b810ac60b140ff85e90b662f640f18455046a097c1708ba0971b026c04a8af901d22f5a577cbb300563e5c2b1479d95de2d7c1518b8c8ecf14bc88747538ece1d4c420879d176716cc41e4af7849215823d2c32906f91e7604c8b9301362f2c5ea855d0aee14bc41b47538bca025406a8019013200ac3ce834904622da43a98d5f05751d4e04a8af701322e4c1508d2b0ea609ac5cf479d805609242b085d7005609245bf8097167e02645c9802906d63f1c1bc8b2717660d5c3ce4767a3421dc43b385690eb91d9e2f2801900561d9c1258b7f04b208e45b487a5069208c23b8c8250ad21dc28d1cbd50aaa2dfa8d0c82d0ed6207c0148019005615b412587eb16fe408412c8163101e1d045b48b2702a608c48be87a8a33b06a4279519989fa17aa8c7c09701bd45ee2758502848307ec12b8240a07f017481f83c4a2f303bc737517784061eaa280c50120c94556146828f045d44be1b19073153944ae10d834105ca42d2893c39109ce10a2891c5a32259443e2db855ca07b007481e40c380a6030a886c4810baa16cc7b885e52217158c19486429c93392401a510188be3ff287fc5b70bd543e62db855e942311d4559499b933629fc13f8a10960339dc5808b729cef39dc12e82571c7539de71082691ced43c6031806500d22c9a71fc2011aa1012e0258e3e855f0abc16f427d88d2148c1d0853f082609f2877c46b22313aee0dd81b5184116fe15f85571d5d062e0c5889c8567115c15943b981c601ea133c5bf0772170212dc26721de096c75d82531d0d43be877826b04b239a2877ce2f04be385a133c26704ea09bc1318e1484cf096c12a82671ced1c1e381870684b738ec710825b1c8d33061cd853e984f309c0dc81b51879309e61381bb1afd329e6538bfc993f327c5f84cab980632ac0db8cc0a1db32940db8cba994f32f40db8ca6993f327c0db8cb0a17b331460381b7195942be0dd81b91b0d2b6e56d898495c325f449f821d1265278610b821913c12b6e56d856915c1425689380de98cb09746324fdf807a3f7a5d7c27700f92cb601e80788e3b0c3438e4b23a12a2c8c0ba8173175d2c8e84a8b2303162cb284ac189030e05c46a650939eda092a848c10b02ad41f67998d50a0f733e41f28ceea0ef116c8af505f82e2326a81ac4db0355406e88282909a03076c6804fdf84d201da6e5c03900f12c860d48b0b80363f7a0bfc17f1b95037606e8b211615372e0f581831b962c327ffc091011e308a40ac54b10293f7e01883c29fab05a40b98bf69587013c118859d045514462888ac29f3b08241244f5b822a058a7abc04d02893abe84483cf1bff003400982349bc722440f688fe9bbb227c0f6890c99270e2c8064b358aa60f5454b85a88ceb03b433a807a9353111c231481580ba08ca3ffc5310ac11ff62ea84ef09e60e4c80647e388b610823e0c9a9098a21e23dec2eb21f113b620f84ec8f5701745cc479189fa41da3c4c2bf22011d8e2cb87578b3e0b7a3a3c0631fbd1cf67b6824c8e6b026404a82bb0ea51a1e1158bbb052101262168048869f113c1c483cc863f079c81a40dd82fa05c464940279bc637742518d10802f45dc18f8815063e1e4401387e30e7a03742f18017099e1ff40938cc30a2e3abc3b1431f863e178c1a7431f8eae1f741a787890e72054c06e84f50bde)) (q (ReplayFast.packedGroup 6 0x20a607a82cd04ba0f9415948278042301a412c31706f919ce7ce8bf285b3441c5f942d7858603d4224806907c619cc16c827704ea097c1358ae317ee2fc45f7900b1f9a2fb45fc81db05ae43241c0800d0712188c30c8bff0d3214542158711180a15d480642d78ce60b641358bef04ee2b8c13a8bf720162fb412f8bf11f9a2fe40ed80f505860b5c14d844900d21a9c35186e91f5e1c4404885751d4e2fca339c5530586112433986af0b59208e0b384ad18060f9c603481f88923002407c80f17da3f1c08a881795aa07d2407c1d720f22faa405c85117d92026603825920122fba3fac5590706115c1ea47f1815e07523f5c59722791f9e3f38bc307ca3ba23f3c3d907be2f723f2c0590281143668d850d1a3d05ee0bd8b571bd605dc68e417b82f605e40c68d128fc31f84150829d18251f86607829f1a511f5e3eb87e111d2049c47147e1824604944c447d790ea211409488708fa3439c67447c78f8e33c42188c008f8f10cc2168bfe8f7700cc2ca83c68f672ac456947af80ba0f1a3d6c0e319451ea621689a88f4b216c431812910851e867d08bad00220f323cec79d1c8e3a1c12b8bb08f3b1e74132825916c51e7670b827116f11e6e3cd8e2104f22d723cdc26d04de2e223c5c84f1226049c47847038e061e2c578825f15d91e2e132827718b91c0e63b8c6515fd1b6638186d910451d363a6918916b51dfe3b5885c8efb1dcc3bbcdb504ca2d223b9c27104b22d2a3b8c4692142137a3b5c1ed11a10a068c38281162e097466c4283823606a2140c28104be2c220bfcb0102fe1b8c1414183926a2a7c4a9417f960209ac138825916ed05b60c18b0d02fe2c140b68b188ecf0f941ec8bc68ea70fbc77b474981fe02223a0c01d00660f1239dc13b136912062ea84808e3b029409481c28dcb09fc04d80950132025c0528c6b1846104c0cb87b2817b02f465545fb8b8217aa140c26504ee3342051c0d51abd027e150829f1995022e2eb855c80c30fac0304021813e03543ed8021011645f46af80a281171d74010917d01aa0b7413c827104ee018c04d80950116006404c802b012e08ac1408e2f1c6a362c7198c4f1c46092c1968329089e0e241f580e30aa234a471883cf03be0b1c2fd46e1a0b63272324cc351aea06e465740a3812a006404c802b0b3a08c415d40218eba179401080db01aa425404a809704ca028c2f186e506f217bc1a5871d0c921cec18686e08e7703546af86e28c9300a400c81410c911c7606d8c8d0996140a324c0d503e2025404b86490e911b962f287b706950a0606a801900560a02051c37d1be2028a140c2dd04561b8a051c0a30136025c278802101b6035484a82650dca026c04c80970502364473284dd0f8d0a0601080db01aa425413286e520c2025c1be8d0700c6026c04a808b050236646cb8c2119fe365422883eb01c6128c16385fb069d0a06830837d04ca008406d80d5212a026c1408e8d1a6e3a2c26e84a307d61f9c81088088dcb0df404c80971cce3a3c1408d9a8dc7099413b82711c291a4681182a48c93442464f81b5014306e461b409f8142027c06a864905c2165404f46498b2a32cc2ce883d003200ac2f28349045619243bb40a1814234ac2ce809e814332cc050468f8f46329a050c09f01420de42ce87b7003200ac11586491ad61e12324c09501320db63ce836d15d60a74578436d853e0a845b040a1813e32cc2c780db0c921f44050836d0bd91926015852715ed028604f858f01b6171c015824d2346155c050436d8b2a1702108cbef0a7a2fea04fccb306da084404f87530fa21dc42a98557062e025400c80990056025c2f28349049608c45ae8b7516722bb45c581fd054219245bd90270d220a12324c32b0bd22c743478b8686db027c41788270ad21dca141d18b16b9084604f8753042202842ab882e814300ac12680db0132025c5ba8b390142171c14185d706fa2dec1b6828186ae1eb2050c02b049a026c5c0844f012a2bb404b8b3901322dd403482811716154c41485930b221df43fa837d0c920294050877f16f50846015824d0136026410886e317020a045c585531052163441546e3813600a404c8557103e20b43d485e30dc6127c0b286e50e82054c58f8b2916660b1422783890aee16bc54b90c88dc7155c04d802d00320264407902109961fac1e283dd17222efc5e482c5089e0e242bb8b34842308442ab881f105a1b8c40790210e391b8e2ab87a901360254014849f02ca1b943a0815315ca2ca42278389079e1a8c3618b2b01d210bc2314211805609340148211105a1ea42f186e3101e059458e81530e811c763f586e58ada1daa371c02d0032408426587eb078a0f745be4649812e2ce4014810b1f8e2c72108c02b049a08448308b1c842300ac126809b1702113c04a8aed012e2ce404c8b7500d2036c045810b03be1a3c5c385e916f60b1c1ab8211093e140c26d819f0c82034c0748b82842302645ba809716722dec1ab82c703be042c04d8b81089e0254576806901aa022c324821107ae0d3c35086a30c7a3ebc0cd80e5036607c45a5421181322dd404b8b3916f60d5c01680190422159c1f383dd104a202c5c28b7d09960f12108c0990fe21e843f287af0bc60844265873b0f163e443f0464981362e041c4844f012e2ce40168019033e18fc32286a30d66) (ReplayFast.packedGroup 6 0x31c22f845d18022ff46028bff0e3e093418b880510562fa4251831f11c73cec1a7482b805e005438f824d022a046419a8bf91db62d72402c3e510562b8a3c1c2f7022a0cd41b3471f818e2ff422e8bff0712117c6028c01002a034408280310036008c0148551180e0f8c1e786a10c7a1c7c1aa8aa30d7618fc08e8bea8e3f031c2de855108ba2ffc22f8c0517fa0054082802f05322fcc1638bf906fe3fdc18b80cb8e362fa2063c01501a2031c018801b004600a401780df01960a645f982bd058e2fd45fc8af302022b8c5f6824b0aa2156c38f8c0717fa2fbc7e68f7917ee0c5c4fe83350422061c13c811d17d2001c7eb8bea819700a401180150062006c0178aa30196092c31fc55b0bb5032e01880290046006c5518355002a0414017811908fa047423c8be908522fac5ff80cb0aa22ff41b38783205e3012065c24d0b8e0ddc8ae8c68802b008c014802f17e20b3416582bf058a30245fc8bf517e6300400a8ffd01be2fb406582931ff6433435a40cb97e20b145f982cb17f2032c01880290046006c00a82cd181200bc2c2863f180a201482e463f97e20b145f982cd1812161c5ff857505962fe4065836117d60d54068810509ba1aec32286b3019b10641c48bfc81972fc415f8bf5005200545798ae305962fe40118ffd17da30041628bf3059a302406880c7005e0a641bc837b05ee17a45b28c0502322fa477f8bfc802b2fc41658bf9168a0dec1668c0908ba2ffc5fe838908be30140118c01058a2fcc15f8bf505962fe406880cd01960414018801b00520d54551836117d6137435d863f0c8a1a8c35984190aea3f9c5f781fb002a00f4571882b11c52d161668c0908ba2ffc5fe838908be301460082c517e60afc5fa82cb17f203340658105005e16ec149829905560d541b08bef17d607ec35d863f002a00f4571851516892d962c285da8dcf112c27a8dad06563e0c5f58167022e11e424f8bfd0bb60f945b28bff09ba0d3c35286e709f52d967c180310656059c6d6837d0bd611742c190fa96c7058c5f445778aee2fca17ac2f51c9e3aca5aec2c717e500460f2860700ca03bc5758bf30c061a7c0a5800900221bb416582c117e22fd45b18ae316ba441a5b1c20900a23e7216cc1e500ca03bc0b88b6116c6180c303869f0c5205540088bfd08921c4c575855105b12d8e0778b4900f12d860f28007000600f40aa8bef0c663ddc3548b5d8aa21c4c5fe476f84ba1dba5acc09b08b62bcc204482780d603fc41382e10b6a0df25abc0eb031201e25a5cbad07992d261fe8c0681df03bc0798b36968b01245f64b4184ca301a59ec3d920a52cee1eb8405180e40ac5fd4b398aae2ff2078c0f101da2cde5f6804915c52cd62508bfc96672fbc1388c06965f115c5fe4aef89460f4a42dc55317f91e1e0068bf307aa154488346fd9e7a1a767ce809117e50e9618b824884df0af45928bf484230cd41948be917ee05dc577408187d609942ab878680a303fc1258f2717d201245f68b2d180e007c01b804f00a208447dd826f06522fe45fd8c0718020fbc0248bed01e6019407f8bfd08920e0c04086a10d461a7457583a517e610ac3e3916d201a1ad628a8c0484df0144027821117de2fa40248bed17ee3f5413788668b4f15bc138827917de2fdc2b8c32d1ef110e6224803d07fa15bc30686c70c161bf430186af0d3e03bc4208c090aa6432423185711fc60e0c21c86b50dfe169c2d682c92119210622f851318090e162238385082d0126603900b18022fbc5fe804910b62102317c009001618ba596c1d903b626265f4833517f11c7e0488bfd00d2301c07080d901aa1c7c57180fd15e630045f68bf508920af414e826b1efa077460289890a36300a38fcbfd180e038401e83eb04e201ec301860b0e3e19dc5fa8b2b857a0a7416a471f98022c7c0808bed1802038406c803d0aa202445fe871f093e2cac16382c917f230242ad8b2d17d2128c82e8c04965b0cd40b289e5822e2792595c0631e7a1bb45f481d703b62fac5fc8335218d2ca658f8c00964b300458f8bfd02022fb407f8ae302e2076404880631802038406c83e50e32128c596849f180a180c30386ed15d60b245fc905d18112c7e2248bfc963305c458acfc717d12c4615e829d1fca3dca586c11b0bb600bc2ad824a96131a7c3148b09062e0cd41948be917ee05dc0ad4b0984a22ff42a883d316030fac6034aff98062fdc2f3818d10dd2bf65fb8fcd17dd2bde2ba829895e701ac07f80de95e30c5c194833517d23f547ca4aef87d609e41e7900700f92bae04882c71f5d2ba613c8c0695cf3f6c8694ae580de3f7c03b8bef006e080401f80351fb62fea558c18d11e12a5e5fb832d17d126a61948bf681030f3c2a8855701022fc207ac0f507b21b0c3d4498983b2075c5f48beb122712b47ad48f19fa6300a415c3d917f6014441548e3879e21d62ab8c06810703f48708ae3108a09a401e856e81030204125404987062114010808310a22fd407a887508ba2ffc3d4909f009121d607e806b01bd15be077807a8107216c601808317f60e0c4228c0905ae154c8648bf50d4e402437e82110add216e07e84b910b6101c044485b80a23ca2422c3e507c20f6457188419806020c5fd483d851a070422d9126906702448cd482f97e643145f5482d84be301a415c3d7010d))) (q (q (ReplayFast.packedGroup 6 0x54222845d08be188c5ff8c0518021aa414441ff86ea30240428be903be023c5fe8065002a2fd407884190c461aa40ff845d08be2ffc6028c0105130e242518805079907fe5fa80f1010a2fa40ef8015011e019420c86230dd6186c7d980d317e20d5c18e8bf9062e0dd46049005180a16bc5f980d317e207fc5fe808517d2128c0ef8015006213ec26d84dd17fe10a42ba8fe5051116be5fe808517d20dd46048bf506ae0c5c0698bf1063a2fe48028c05094603c40ef8015011e019420c86230dd600c427d84db09ba2ffc2c38428883302145f480d317e20d5c18e8bf9062e0dd46048bfd08aa4014602435797fa207c5fa82af17f203c41ba8c09010a2fa40ef808f17fa0054082802300523ee42518c051e5e411c2c69160855f03c41ba8c0901a62fc40428be903be023c5fe8065002a00bc594861b0e460d5c2d7863d0d62127c2518bf306aa301415782990aea161c5ff8389185e10621bac50b010a2fa40698bf117fa115c0ef8015011e019431086e91fd1034e164819517fa02140118029005e0dd428580d317ea092418b82f70652047c23e84790b8e111422b845501be302460286578bd20d322e3cbf7010a2fa40ef808f002a041474885f91faa2cda069c02f0492023c0428be903be00541ba850b00ca2ff4600844901a63ce4578880a86eb0dd460345af810a2fa404781df020a0054032861b0c7a39d40cd8fa517d90d5e0428be9011e077c082801500ca186c31e905706ae06cc73a81f517d90dd65fc8bfd103e02140ca85af0a1615445f481df011e2ff403280150c42188c34b86a9048630041f183cf07122ffc813837517e60d542c387988b5f022c2ae85d5023d169618e900517f116161b08bf28b0705c45f64373818e2fea159c25d0ede001411e4243805e0e92066cae3018f41fc603408597fa031c5ff80cd18121c440148023010a037c07085a517e2019c08a8beb011e046400a80310ab2115c1218bed03ae188438f86e9105615d42d740c7819a302438880290046021406f80e10b4a2fc4033811517d6023c00a8105005e114c5fe855904862fb40eb80d30c421c7c41986410dd230145f986bb018e16ba121c0e1009243840ccc84505662b8a066c7110052008c04280df01c20dcc5fc85a517e2019c08a8beb011e046408b80150b06090c2ba878317fe2ca42ed858506fa2fcc18b81ff1efe195c32c8fb30d623ebc14481990199090e2c187110052008c04280df01c20dcc5fc85a517e2046408a80150062171c2a88bfd180e1c4c5ff882b084610ac8028c01062e11241f184632026090a389c7110052008c04280df01c20dcc5fc85a517e204545f58015020a113c3898c050e3e075c5f6804921c2211486a8ae28e3f023c7cf8eaf062e208a389c067011e078c7cf80d3062e19041bf83550d75160e38880290046021406f80e106e62fe42d28bf100ce04545f5808f0232045c00a8105006200bc2f485db180a078c2c18bff08a2137406986210c4619047c286b30d760d54066829917e641047bf40cd8aea0332388c029010a169434acbf10ccb16e460345838b0620aa042c37317f216945f88115022e142c3328085105a2fd44048ae304c22fdc1b59058810b2ff460085a517e2142c3328bf3010a2104604408583fe111408a8beb002a006c3b085590cbe20cc35481e3010a30141c4845b17fd1996222837317f216945f8811517d6005433281e303ae30145f6845f009230245fe8c0115c6156442290d504c22fdc195880e8ccb11142d28bf100ce04545f5808f002a034c31086230c821ba435982af181219945fe86950aea1c446034695820a00c4017829905260d540cf84db0b3e109a042c44501b20f3c38980848ccb04545f5808f002a11142d28bf100ce034c32086230d660abc6048faf0d46036400d8bff17fa30042ac83891fc60f3c042cae307ae0212157c445020a00bc22f845d17fa30145ff84dd0d760e2415745b984be09945fa8af315c50dce38f850b022a2fac00a81e10b4a2fc408b811916521fd434a836f005e19942dc837317e5199603385750bb61614332482b89de10a2332c66517e51fd6285811517d607842d28bf100ce023c00a8b2901a51e0e2c185da8e3f142c604811517d607842d28bf100ce023c00a8b2f1f5e1a8c38f849f17fa1fd43468bfb07ae31545808ae28e3f2cbc5fe81670b4a2fc42ac8067022a2fac047801503c218847c2836f0232045c00d802f062e41241228f9f0bb62fcc0fd882d22ba2fbc5fa852922aa43ca2dcc3670531169608a8beb011e046408b8015202e0c5c19a85db17f207845fe8069059218fc2978c090f061e6422b8bf30a16188434b90268a1703bc60042af8832031e1aa8af6802b00bc00a8249055e30245fe80c7002a0344082831705ee16942a8855b0b6e16e431f8c071006046423e8be90a16301418f86330d522bbc1f18c008b4b0054164c02f04950abe06382c905862fcc5fa858d055d031e00a802f04922ff401880290046006c00a80c718120b245f9879915460b3c5fc8361066a047c23e82c317ea3a9c15583130b4a2ffc214883d1fd9169601880290046006c00a80c718120b245f9879915460b3c5fc8361066a047c23c847d17d20ddc18b8beb020a16942828c048e37238c0ae45a589ba128c38d85a5157d031e00a8105005e) (ReplayFast.packedGroup 6 0x840248bed00d6300412180de86ff01245f6824f220e092c7bb8b2d17e600745f78f2701222ff40348c0701c203fc5fa8c01057a0a7413584491ef90dc6603885b18022ff460382d717ea1d241bf8c0317fa301c16b8bf507c603bc0248bed080a2fec12885150d4630143618b5906e10dfe024851b17d90dc63d48bfe86af0c1c2ed4199833206a2164c44903b205d41f084a1059200343d042c982ea0f84164434d802a058a169c04917da005428a851b11e23012164c1d909422d2a163c04f010d094622483d9205109160248bed0487117c35a421183ba2fb20ffc1e703d226220cfc15b1fe906661aa837082c305c40c38a9682b700540808c0117da056c58c818702b22fda0adc24f1eee2fbc01e810117da300403180e1165a05645fb826d00ee181c8838b1f17e62bac592898882b30c5c196832917d20b645fc405182b212e400a8bf5033209dc5fb805102c2438a028c01500a205845f440518c06198c0cf8bf91eee2fbc30586770c5207940288317166a056a028c0e100a2094458f8bf321c20b4c5f6419f9eee2fbc194824d04a207e45888bf283332fd413b84b9067e2bfa0acc08501a73ddc5f74085807a03845ab807b17da09a40808bf480a3018c12887e917e62fbc04882c7007a3dea011c24917fa092c1c18551180e30040778449042100560188bfd01a62fac08d811d002a111422b8455089e30246028bff09d61e0c21440159802008c00a8bec80472ff40288bf1108a00a401181991812090c602910117ea02140248ae310ea1e22042c199181201445f88243180a008c014801517da01248808ae304ba2fd200ac199181207fc285815900a22fc45fe808517d2019400a81050036076438c8fa11f5e2b8c0ba86a306ad0666285815917fa02145f4801b048a2fd4600819917da1c647a38ae2833306641218c05004609145fa8c0102b201445f8801517fa156401480491ffa2114571845b1fe61a3412b8bff0d4e2fbc37482ab0aee16a20cccc0117fa01445f885590a1605640428be9002a067c0ec8bed00920662122cbfd00a22fc42ac850b02b202145f48015105a067c0ec8bed00922b8c4148c0082b3142c5fe808517d2127c0288bf104863014011802902b207640f28bed17f201241ba8ae3181230044148bf51ff23ff20acc24503fe05646044245810a2fa40288bf1048a0c5c1648bf917fa090c6028065002a188c34c8875200a16b4604424597fa01445f88243048a3012164cbfd010a2fa40288bf10486301418e8245848a30240ff845f10ea00540288bf1005219947cf424580a22fc45fe808517d2019400a855902b23ebc7cf86a30cb220b41228bf5002607ec1e78bef18020f948048ae282b32ff40288bf10ab2168c1218c0501a62fac018809101261f3c5f98bff08b613ac21485890ac901460698beb023a01445868c0880a30d346008bfd010a2fa4082802f00a22b8c1f282c90aa20f4c3528f3904920c5c8a7815917f205dc4d4434d9802090c60280d317d62ff40428be9002a00bc24f834d02a20dfc604805115c60a245ff82af0e110dfe0698beb023a2c321a6cc010a16034c5f5811d023602145f48015020a00bc1a68ae300922fb40ec8051181218fc0ff824d062e3a42028cbfd010a00bc1248c0700a20b5c5fa434d810a2fa424f8243180a142c0698beb002a0414017834d0c3a07945fc828917fe00bc1258bfd0712142c0178551180e0844124437588be41721a6c243180a034c5f5809317fe0a2622d917a848700bc1448bf1074a0a245f88243010a2fa40f38bfd0946034c5f5811d02360054082850b1f7202440498bf317fe0d843cc85890bb50abe2a8824a84872fe45fe8105010a2fa4121831f0c661aa47d1828917e2079c2518065002a142c7dc8aeb0f0d090e144824317e10a260428be905120c741578bf885132ff41448c090ab202145f481e709460054082850b0c5e3ee2157c28909ea0c5c2f5837c85130a245fa808517d2079c5fe84a301a62fac00a81050a1607fc7dc82af062e0c745f68bf902020de40d081f083ff034c5f58031005e02440498bf303fe2ffa157c28917ea142c0428be903ce2ff42518015020a3e847dc8171062e0c74571882717f10a260428be903ce2ff42518065002a041400d80f105122b8c0248bed069a30241578fa10c4605d4354835798062cec04342af805e02440498bf317fe0abc2c38298869b03c40428be903ce2ff425180150ab220b40cf42af81a62fac5fe808517d204141aa836117f20c7418f869306e10a26078808517d2079c5fe84a3002a097411ac875033d07fe22e85870532069c214419fa11237fc1ea40d397fa02145f48065002a023c0ef80d317e20d5c5fa81ff01e215440cf8c050946115431186a915de0f541eb8013070608d45fd825d18aa2b8a0cfcbfd103e0dd460482af17f217a4014835717ea008c078828901be02145f481df011e06540328015020a00c400d861b0c7a106418b837f06aa2a8c0cf811f09b611e41a64419811e034c5f8808517d2077c1ab8bf501e207fc2a88015105a3e7a157c35717ea034c5f8808517d20c74157435786ea30240698bf1010a2fa40ef808f17fa005408280230052142c14480df15e604045718bed180205c422485f51d22301418b85a485130dd4604808517d2077c0478bfd00ca)) (q (ReplayFast.packedGroup 6 0x20601f804915c6020401e80c79ef22fba040c03f00262fa45fc81e500922b8c031806d01c201e43768603002a3dec58c8bed21c23de407a8bee80f300fc5fc801317d201b406b80150122024c000800b17e62ffc03c8bef04061eac5fd80850102180c7c980c71ef22fc2063c31d047902160248ae304ba09245f8408180da03840248ae3002a054403b90e1010101e601f801317d22fe40248ae304d201e45f8831d0eb101e634e803f97f200fc5f8808500f22fec600801501222fcc104809317fe01b406b87ab17de023c5f5800900020c5c0098be9018e2fd407a86030c52453c24f8bfd063e0a2460240f580922b8c13480cd80da03845a4807a818f004c5f4806d00922b8c0808bed02e205645fb826d0e6101e6042800900020c5c0098be903ca01b4070804915c6031c5fa810118022fb41f8817112de01e2063c085011e2fac0498bff01222fcc004831700262fa40f2806d00922b8c00a80c721c22fb40b8815513b618c40d986970331031e168831700262fa403680e101b2012457183f10206031c314815502ee2fdc19280cd0c16183433b86c7180e09dc23182d508560a6c0fa87651e3a44ec2c48ab30bb5033602480cc818f01245718603018d02160098be903ca01b4070804915c6018c37686031802021407a837317e903d60098be903ca0124571806d01c20c5c06b80d5002a02145fa85f917ee0c940778bef007a09a45a4874681df0804573408580da0124571801317d20c5c08082d917d900fe0098be917f2079403680e100922b8c01f8051968222ca01fc31700262fa45fc81e500da03840248ae302e22fb4870810117ea09745fe83e501de00040058f890edd004e01f801317e100fe5fe803f0d3e30041a6849f00922b8c1f2844910ea0f4a009c03f0d3e01b40098c01069a127c0248ae302b615445fe8b2921bd00fe0368013180204045f6834d007e300c25686b4807f01b40248ae3002600fc5f8860302022fb460080e101ae035400a83fb031202147378bef17f63de4100833315cd00fe301804915c62d04036801302022fb4600834d093e03840248ae3007e300c2568bfd180a0f9422481dd00fa05840c382cb17ee1b9c5fc403f87f6062403e401397fa2fd40288bf1057e0124571825d069a127c01f86030d3e3e4c07a8875047e004c1e840f5807e180c5fa805117e20afc1a6849f00922b8c1f48c0310ea12b40cf8c04807f00547e3804915c62fd40288bf104ba0d3424f806d01c2035c06a8015062e07fc60284af095a300c1f4808500f601f45f7803f01ea3ccc5738bfa83ff0afc0248ae304ba01b422a816103ba2fb4870884501960acc00390690cbd058603680e1046901465fa834d093e01b407080d500922b8c03180151f8e0cd4196833317f22fdc160827317fa01443018ae5156205846028bed08aa07fc870884520720004065405197fa01245718bf5002a3f1c1968bf704e60cd45fc82c1069a127c03680e100c61a7c60383eb042201446018fd3180a11540ff9164842300547e3832d069a127c0248ae30aa2067c57f8fd31809067e22a869f00da03840248ae300c60f4c1ea83e5001a438410886ec80db01b45fe4151807e0fc42b7414f83b22fb207ac04915c600540c68fc7064e2fda078c317002a053c58a40d3802a127c0a88b6280db300403680d317e20afc0248ae304ba03c41f2844910ea4352077c0630dda3ebc3a390390c061964002807d02a608f2069cc0100de301c01080df180e2ff403682d71812117c602851503ee2fb2036cbf500da301a065c3e50add020658c8bec80db0124571802100da1544069819f167201b60248ae3010201bc5f8826500da2fa40248ae301ea1cba040c02100922b8c00a808104ca09c413c8bf117de2fdc7fa8f7904021114192850b15ce2fec5fe8d3d02c2202a040c0810196158c065808100423fd45fe808b1802012457183eb004200540778bef04022b9c5fd8251007e1aa4306856e819700840248ae30196067e5f8819f1eee2fbc5fe80ef80922b8c21c8c0081970204604804915c60b342858bfd08ae0fac86a4081804201245718c0101be03bc222845d08be2ff45ff8c051fc6024c35386a31f0a032c0698cb9007a2fbc7bb8bf10e423eac0408bf917e616ec879836106ba3f9a069c04915c6099413880d317e1032e0108c0100922b8c22e8bff17fa3f8c354860d0d4e3e14351809308be301422283fd01de16f40408bf10196169c03c8be901eb21442c140cb80922b8c00a8003007e00f45fd8bef1ef2080457383170666032a040c04915c61c84040882517f10126600804906e23024603802100d6091406f4049848615445fe83711812301c010806b002a03fc5fa8c0108920f8c1bf8bf1009209ac13a8bef17ee013c7bc8201064a00d431f8ae707020e445fd83cf17fe1a8c07a4049980201241698be88093090c1b88c0906fe2fc42ad8c0101fe2fd407080d90aa22ff4603804917da145460283a5057a0b045f98bf91f3a17a4841832f191214221d2c1d907c6112403483a50d3e1bb400683ce874b0f8c37d857286ff2ff46038c0107c6112407f8bf501c203641218551004201245f685b9057e0e92121cbfd180e00840248bed06fe2fc42ab824301b2038407f85b917ea300415f844907c60e9616988011d5d090e1b88c09180e) (ReplayFast.packedGroup 6 0x34e2cc87ea81a300bc00d822e819f426c2a740cd8726109a064c0c9019a1ddc06785152305033e70f826516e103363b9827104b22e1c28a8b82819303246e08e610a2a3972064c0c9019a095c6e685151d4903365ad851517cd03268ba8e9e80ef04dc03b40c78b6217b2049c9cd0625023e2a785d7062502161d0853e81070eec24d4081826e0c4a03ec325048e200c5734079843642d203bc225000501ce0398125024e23d2039c91702462772004c00918ee316414e8c7080df176419c406d882610d4877405180de03ba024cb2302f500fe8bf848a80470ec424e4015803604c47b14013844a04f41894011889607a4376400b80d610144084007889603a421784dd033a191432086b30c2a105400380a88013002475682a11c750026151829f1c5900162518cf68003001418b802317e2004c5f4800100da3de45f7826f0ce500160118bf100262fa40248ae300122fb40b8800100da038400a800517ea0af41608bf317f22ff4603820907d62ebc01f86031fd62faa002c02317e200040098be900da035c06a804915c600540088bf900162fcc1378bef1ef20804002400b80222fe40118bf10016004c5f4804915c600245f6817100da038400a8209007e2fac7eb8037007a2fbc7e682ab0d0d00460368c0100462fc4005801317d20124571800917da05c400080d1019e03845b080770c0600443ca403fa1ea1fc486140238016004c5f4804915c600245f681710002033c03680e1002a0afc16682cb058a2fd46008c0917f22fcc0118bf706323e9c7c2803f17d60d8487a90f317de1fc41208515052a1544602837b0b62411a01fc01317d2008c5fb806d1802002c0248ae300122fb40b880e1209a3ce43048072804700fc0098be900922b8c0048bed02e201b4070802317de3e343028653007a00041658bf9057e2fd41628bf30016005416f829b043e0bf41a583171fae2fac0ea90f4807f00245f6806d00020b145f982cb17f20b346048c01057e2fd406c82db037e145460290050bd2420c28483231911008e00082cb17f20afc5fa82c517e60b34604806d1802002c0098be900922b8c0048bed02e2038487982ab04060d8416f829317d616c4603837d07fa0c5c03e8f8b1f61002e03680d901aa1a540048bed00922b8c600807902b22ba45fb4009800201b40248ae302022fd415f82c117e22fe4005807904d200245f7400b800201b40808bf505822fe415e8bf30586302415f8bf101a2033c0098be900922b8c5fe800b0c062c2424f84a306ea3012005c06d21c20124571810117ea2ff41f2800105822fe415f8bf100262fa4070807d010605dc57e400196520002004c06d0402035c06a804915c60054002c32f0011000603680d701aa01245718015007e00145f8800100f20ca41978bf704da2fbc100800981de008c5fd4001800a2fc401f801317d20124571800102ee2fdc1948fcd06f20d2c001c2ed062500060098be90006053c00181870c1619dc301869f00262fa40ef8beb007e00145f8800101022fd4004832f17fa002c5f7805117e608241b090c30b261e62028c06d01c22caa005c06d21c2035c06a8015040203bc5fd82af04a1002600181870c06198c0098be903be2fac01f800517e200040408bf5218a2fcc06381fd1621000e01f800517e200040098be900da03840248ae300c63dec001803d1d222fbc18b8f788003004c5f4806d01c201245718091011e0324000800917e62fac03b83610c0618a48208154800b0124571800517de07ec03680e1007e014404986031f2608f418b800b0cc602145fa8b1117e608fc0098be901ea431411d81df17d5002e0028bef03f6014404986031f2608f401f806d01c20124571806301e2002c3764093800a2fbc0248ae3007a01440098be900da038403b807b02e22fb45a490e0800b01440098be900da035c0248ae3002a056c0b88bed21c20664301815117f6001432f86590d520334048809317e645dc5ff40cd80922b8c036801317d205c45f690e101c2018c7d780d317fa0f9481b80ca800b0144036801317d20124571815b02e22fb487081990c06001411e80f102a605845fe400580922b8c00280cc833300fc0248ae300262fa40ad805100da03840318f9300161bb407881df047a3dfc5f581f917e60ac4861400b8122023c0058bf317d61ca411e415b810a2fd4028803f00262fa4036804915c603d40ad81df03ce07645f58c0517da43840c386031f262ff44148c09200a17a418b837b1efe16120c3c06d00262fa40ec8bed21c203840248ae300fa21145fe415b810a2fd4028801317d201b4070804915c6018c3768faf1ef624843018659000a01f411f83cb17f903d60098be900da03840248ae30122023c0648bf317d61ca432e408580a200fc0098be900da03840248ae302022fb40ec865d062e0204048808f105d02060098be900da04045f681d9180203840248ae300c61bb43018073969201f2028c06d01b20354332403f80262fa403680e100922b8c5fc81e500e62fd40808bed02e200fc0288bf0807f004c5f4804915c601b40398bf502022fb401f8f7917de1bf403cc04915c63de45994073807e0124571807304d209740428bef04022fc2039c06d01c20124571806300262fa45fc81e500f23ebc32c86ed0c0602045f8831d11660acc60080730199))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc0108f271eee3de40ac80d91f9a01bc0208155040205bc8048fdb0aa2038432d900b00463c5400590b30c7e457c28185ed01ca14446ee8c0d1a2234646918d1f011a0b0403481e882ab3de40278f7701e60084035820102de10140a5817302aa149c2ad807d1f9a022a0aac04f1e4e1014079806b040200847bc816f02e6055407780d92016176c40c847d0a9a05d20c0c1690b7105d6027807d1f9a140c28841739eee4024010820100d603bc37985270ab635442e585e7151905567bc804f06de3ddc079802100d610140a5808b0a9a013c0aa416f85ee0bac89a8230811708040458f430aba0ce4077900f0462175418684970213167c80840e5889211342238ef480fb08041888230808303940798021080a0f5c027900b20123de4793865b062e03840e6810902b201040b9861502de0ae40b48c2d1f4619440f7406f896a2c0c03e806e82df18540838d831c1237f46ef8c431bde06e40b784a1001e3e3c425871b1baa0d5425a84751c0645b4410417387ae101407980e50212013c805865b004205640208107039a3de418b806b1f9a0cbc2f380ef023e17542ae81d902e6360c7048dfd1c06077c313417382d230b442a40418402340c6b48c191a36075c0c0804082b3013c7bc820100d615c419980ef02323a4c7b482308213402c32d81cd1ef20c5c100804f00d632a467a8cbf000206dc0848c970ae233942f3818a8213075c6768cf50296042c25081750e36212c67884b508f22e62072c0f30042013c100806b1ef240247bb80e50ab605cc11882eb021103962e58f4301c904262ed811d01dd0396100804f046205645464041836a042407280411f0e407c32741d98716013c03582011732026c7bc88a108ba0ecc0aac155201d05ce1d48097226a04744fe40f381e6153421a40f39ef23ddc079859d02ab3ddc027820100d608c41758f2701aa3f6c31f859f1e2a0f1a079c0f3080a013c7a1855d201e167c2ea8531092e0f1a079c4050c5e3de42de814b061605540798f091df612840878db102260bdc100804f0cb6322c7bb81b7096a3a4c425813104610556100817302ea3b5c6a8859d0e1d03ce185862f0b7a3de420283d701e6146c78040f3820a076418b81550c661aa40798113021e0bdc1008449049615441e983cf09420034164863f1e2240241618ed08617013c1858f268593076422482c91d22042c6d9430b809e080403580d5061516f67bc806b0b7a1c2c086833301aa03ba2dec62f080a16f2317c9151c02383422484051c1e013c100806b20123de4793865b1bca0c5c06a80e118923ddc046830b020a0bdc086810f022634846c3863f0942077c70982c31f710c2e5739135061608c2313c4a10e3518867098e010ab2373230ec3cb0d1d185630a81df03b207946be46158c2a075c0f08d148c2b340467e445d88ba092c8af847d0c7d182622e8f508bf3069c2fac47d023d171e7148c57053e38da0e0c1c1213116f66b8851b1ad904a603988530252220a04fc09f000116ee75c8c8b053e3b3a2dcc04101ce0a7c08481b90c4d16be749824a8123024415e8fae810b0e8463380848b53175c2af42bf88d6065c15f45a78ace14846604573835a15ca2d2c4c5113916160f684c50c8d160e43d81ed11d915de8578c49036a30c20a3c031003e051a2b9c5d70baa057c08f407b87ae01ea2b7c11f0d5515966628b0504ee32d229fccc51a1a3482285c2831eb206a227dc47509fa361483a84b2897713f40fd4495a27e12b483a90ba891716c48cc406d89ee118403643718b220dc2164c0f30591118e1f1876688af1b8c73b445581da2eba222c5d50ac1003e0f0800e87a309741e8443b889e1cfa1c2c42d070910e62248b3c886b013c80744198a5e43e2200c2071029038e0718dca877300e41dc43fb811a3ffa1fac02d1d790fa60358e5e87ab0bdc4f8420984123a8a1e8c2d10f010ec602c8f66874b077c848439980ae0e2c21f83c28727161c7a441e983d244721c8c3910fce0fa41f083db17810e467cc839107ea0fb45e643919dc20fec5de437f86f23dc21bac89903da241a1b9c6ad08010ace26582b31edd0dc62cf802486bb13f46c285ef1b5a44fa1acc4ff20c90d5e1238212869b0a2c1b543278ad608e474e431f8742119c0929132863311bc6e9903a85b704a424542d98b263c7216bc52f0a660a620abc05b02ad095612a87e11821056e0a9815a85ab069471542d39ee216cc2f283290abd0b36849833a858b371469a817116f10afe20982ff0af10ace23690a7092a016c1e1838f096a354c8a342af85d62a6213cc44908c503c625d8c3281af03c406b427388921c62137c4ad02cd09b6091812711f9098e5e0842f177d08fe60a8d548423084411f896884c3016c54d83c484ab02743f08d2705463502122c01d005e0502121c0331e9e166c1e2423f92c208441cc8962847704dc09886aa846b016c827421f861a4372108c95f12c107fe3c581ff024a04a443f41ff9162048c4ec41fb86f217ba0eec05900aa074a0dfc3a10911067e0898838833b15ec842835883330e6c2b38d8f0875061e62484311bf505ee70184311885058608781aa82b7048c1a181911af2447a0acc3491ed105461ab85e4829f11f423d8f2081eb27342ed40f18f3a098c3cd40e98ace15ac4bd40d78f3a1e6c130825516e5) (ReplayFast.packedGroup 6 0x467408784f28d6b13ec2ed46b3925624e2356c46f0bb51aae8a8840887eb007c1fa46a785d60cf4352cf5b21b51a5609e86948d3b0f340ea44e588de139234cc10f035d107620e8fc28d2b04d401a465385e6229c1bb8f5b0679193e1bb90428beb068c2fa44e59ba640b21eac3d5155910d623b864486b7043c0a0434784ba2cc2159c2e904fe0d6a14bd105052d031e51b8a35086a0d1c15983771ee2031c88b82f306ee467c2378c5b1eaa058c849833c89c3206c19e42b3946e10d41598ac9099628d41a384e5056710d451a8347146e193c324859905da0c642cb831303ea0acc828898f145e2524270888b11f208640f68d0a8c9f28dc21a9117068e28d432784e58c921392327c64f068e28dc51a843505da19240d5858d1e96440c001848f0bc513964f584e511f10d1e51a8a370d2a193c8be8a2f0b1a1a6450389b7146225243298a3311160b9c2b4834721691a662d98f710bca1a5e19485628d2b28bc3278a35086a1a5423784bb0632059c1bf873d146225244f584e1131e08e410c8d248d2b1a4c51b911708691a4e0fd8379154d139651589b702b6222a17fc19708d60bfa1adc41308d6065c1ad84e485ff0bfc889468d89fa17ba0adc1ed0982056a20ec1970839099e13385ec8d0f1bbc37f90a28ce709fc84646418ea2467215cc49b057211cc2388225044200d22f8cb0b0c8116de2db85f084c7098c57d842d08662be2332c2e10575197e09d8bba8cbb16dc14a465981f60b82329ca9f136d19461228312835706ac0b080d1000510d65148a350b2e10d451a8a2f22ce252432488f90ca2289c327898f043216343008a328ca30494445464f8b3228d2324c58d1e35005e00b918e8047005c011400b802e002a035c01700d50ec600b83b0819f005c0674093802e024a0a7c017029d067e00b819e8c8f005c3554645802e1b5a11dc017047503d600b80f48c83005c573463d802e1eaa319c01713f918c600b909a8b6b005c2da462f802e3632313c0171405185e00b8d588bcf005c5a745bd802e1caa157c017055d16e600b89cc8b63005c45d45ad802e228a2c5c017114115c600b8aa286d3005c1b4456f802e3b621fac01707e9154600b8ffc8a6f005c7fd4511802e3f82286c0171e41037e00b80de806b005c01a44fb802e3c52276c0171e2d12f65dd800305621fb41a844b38a6a22b221aca35146e10d42cb8da308ea13f48cc87910bde07ec488904b227d125627e8494894316c42f54495892a13ea231c32b02cd117678384f0886b10d42cb8a34886b289c5148a37146a28bc2c68a2d1466104c1d084690bc612e43b486cf0d921c147b0839521ee137a13ec413074209f487b90b8884300bc8a144058a5e16dc2c543d3802e002c27680348543005c29b4285874228a20fec4fd0965010e02182a103fa029c30b8284879b005c09b89e2876727940b1426384c62bd21d4c42d0866321215cc2b906250d8e09d82b9212d0ce609d90970bb2125a199c25d1a7d0cbe6dd8e450a2a3902185c58d00490aa605282a886071df46e082f796b6095c6e642c988920f3215fc4db08410ae62ec849a855b148415f42758276126c2ec8310802f1f642f287d30fba46443e682750f8a330c3ec8739002e1d6c1a4879f02a608e46484275860640843ec423f84d22e120f7c28f06d507a602d908a83b311bc78c41d78bb60d8c80d41bb8376075c569856d1549075e2b58569154106ee4b2897d0ace26020c5c18b17c20ab477d41b58bae17643218560831740642318bd2830f441c3aa4175885e0a9a0b7c16f0dc105ce0b981b9036e32fa0b9c001036a310a0b7c649037606d460f415987ba1d4a0aac58f22a904267768f0107b23c22082ca6f09ee298a003c007058d00363d0800d169503ce273845b156503be22682c30b59022e2f284d480fb061c703406f913629545438a6f148a242409284130ee101ae4568e488047176c005c47d08f600d2003c0071ef20ccc2b8804f1e4e3ddc06a820100d62b0c188810d1d82149401a40079ef20804003917d1585001e1008ac31ef2008c192804f1e4e3ddc06a9009040201ac0038f150015001e03e8f7900460c940278f271eee03548048007040201ac0378525006a0474005c63f001501f67bc8023064a013c7938f7701aa001c100806b011618fc2038f1500fa00d429284d480fb001c0278f271eee022c20380d5040201ac7bc8023064a18fc78a830d00fa206426a40e59ab635b460e8d09193635cc4068d66811701ac0278f2701aa3ddc7bc8023064a0c342ae807d8baa15ba020cc15047e010460b406f89aa101a011cf79009e3c9c7bb80d5000e08040358023080e2b0c175863f1e2a0c440cf84d4808310cc6b14023a012002e2e58a8c800f013c100806b080a03cc010900b20123de47bb816f01de0554003810d0de6149c2ad8b03046235442e58131026a179c011877f001612f46a440079ef2013c079802100d608040b780070a9a01f2005c275097a3532003c0f30042013c7938f7702b201040aa8f7900d608040b780ef01b2196c80584051f9a01bc00580e5000e022c31f847d0a0503960798021009e3ddc0ac8f7900d610140ec808a800f3f3408280e50c7e047430a81090a3602f46828c1b1aca001c6b741098a1a3472072cf430212403a011c4bd1a39002e035804f080a)) (q (ReplayFast.packedGroup 6 0x68c00a440385d20e8420143a7844208941838022856720941594093812600d2159c4bb05661e1c2ef8c29074e135428c8351068a295c53d8a471342256c1d082191da6390c37087ae874f12ec159813b06320e9a2efc2b309760d443748c290f0e177a2d8c82915ad0f261e4863689b3251c4998789130609fc75b427d9436288c50e8a1f144209f451242758b6209d43788723060e1bb225dca8d06fe0acc546859718520d4426c85990dd10ace15984bb035a0d441a28a17121607d43ce8d7b032e29c2416caa9098a22aa415c5ad0f5e0c4a407cacd11862aec2c2891e85670acc1bf8a8c901718fc2f642b3904a0aca11cc2391dcd09f62b4827c85670acc3c6c59715190ace614878d0e6e2a3415983590bbe0bc42ec919d10161d423c6c78d151a165c405d0510186202c44e42b385662a323d9cdc11a6205c45b94637843218dc40743c98792444a31bc6610f65177e52b89a114f6256c4fd8a8314ca285c17485df0a4218dc330432787960c9a159c58d056502f605e890a90532b7c2b48982904f06c484748258b322a32411c5b31519100e2f08402874f323485990ad074e135a410c5e10a4630ea3fdc6471dbd1f9e485889d024a295a3c2c061018d1cde2c68a8c8e671f9c55b45358baa14d41e1849a8d77116c35b86ba8dcb20dc3a787b90f0a1fec372881c8e5b1ccc3968c0b0e6d207e12287aa89b329ec44e89fb1506291c52b8a1714e20e8429085df05d211a426291248723031c26c83908e431c8444e426f84de07ea40dcc2721da000240cc1a506d61ff41458022902b163c2ce80249023291c1d08a56901f150c875852115bd20368ca8c98901707d44d0890b13f6291c532879d014a3d02159c9a1121627ec5238a65142e29c41598a888e4326844858a470e42295a404c9a11216291c5388a17032e0294618480586f2099a05bc309016d200e23c84af1f0617ba06ec0dd196a2d340b58d10831b063445240cb807a032a400c09f199104b67ed812c8fef102c1c880c68feb140c2fd47f186f217b20ccc46103311fae83d8b168f570584715479d913a07b448547279b0243f41f891928daf41e483845c586fa0d92131c7c704c605ac020447b892611ea2dcc25502d60db22bcc579118d14fe29f87ab162d11ee3c8879c87e70ef42dc43ed94fa0e7452c43e18e4e324c36b43db834a11ec20f84f282b303642e2410982120fcc1ed8eeb07c23b92084c10902b23ba41f18ee287b70fb41ed8efa8af328140a98ac485ff231442a88b9117a222445f88ab05fe21e21cac3951d6a15e23f4d17309dd1f9e1d08abc8fcb13dc55547e18576164c3d847dd9d9e3a7c1298e5c8fb3367c28647898f12260a3e9c4dd17b51f4670683e51c0114fe29f817d20bd1c7e2ed88ad0e3d1f3634785f307be309c00087cd036e329221ac803086a00d23e7c7cf02d60004670829f19bd1f3e60c8d45053e351a3e3c7c70fa2339a3e6ccbb07be32f21e2c03107891f16230896a859b149c16647bb8a9e023c296852b07991eae6868b308f53165c1e140cf811e04f406746a58d4a2de20c6c461115105de0bb8e8302f234d20bbc18d02ee34ea3d0c7a10aaa155c76a47a19cfa154c74446a59cfa0f94740446388c61a9211fc23f174a2dbc12e8e38847f39cc11f8e1c8f3f016c389479d80b60f123cdcb7f07c62e0a3cac0591e66176c1d8852b045d173e2e783c48f2300c400f81408edf0484184876e8f171edc176802283170aac7a4406180c2062a395c5d50e550c568a282c706291e264b6841312f10c46187831100b23c923bbc46f0eee0e2c2794633a19e191c31947879b8e12ea0fec47503f90a161cd828481270884049478385f20a2c3c0c16106d51dde2378a411eb91dce02c8fb68dd309d4374473b843636da2dec527228d09d613a873b075e16f23b8c089229a45148b1432185d20c822dcc3af0b7109b63fb826d111d1ba642b813b04ea01748124273953e060c10c898682531ba40a04073825201cc45a40af815e037a075c0eb04e516c62d887238e761c8a3adc73b0eb51bc639d86f08e131244384436186c244ba121c01d04851d5600e87ba8b7b16f43aa45b18e7616c21d5c5d906120eaa22dc6bb0846052422d47599fb616b602d83c68adf004c76e43a7876a0e9c89b87590b5a12442b740b78bb63f6c24883c080bf02dc02f46b58c8e1ad21d5c3ab05de1a5404185b88edf33742ed472382760d8c24d82290e451da601984ec8ecf41cc2ed45a98bb2190c2d447658d1e155c050cc9f1d7602846bb476188d244622fcc1a723190bee17d85f88eb704ec13a83110eb30ed41d385b88eab0c3c18a81370b711d4e1e683128e7f0d445dd473981a20c4a398c5b30abd1cbe187831101a21f92328c2ef0ca11cae83784ec8e530e845244721814a1c82391c22309f51bc609d8d9f0672125c239850c80c301843788bbd07de2f32390c12500011c7e23c850c8e37191c2af46ed8a961bb238cc61f00960752353c3770fda441c35347138de60502388c05500b20752387c32b0bdd1c2e3c8891123311c260898da88dff043c7a542cd8bae175476082cc8dfb043419e46fb8b3a3dd2376c48d0bb51bae286852b055d1ba67aa86f28dcf44c4025840e8dc73d5440c46e18066007c117445b9eba116c35d46d7a15a2c847ae46bb88de) (ReplayFast.packedGroup 6 0x55204cc09901aa036c8a58108831f3f6c25d415f94f620441ff41298b220ab205ece932075020e04c80bc804718c4011402d80260bac041802d06ee229c3f68a8d1ee217bc88384fd09c100b654685990026020c0168129031e057c615802d002604a45468f710652418a0c7c013005a04a45468f7106523da20afc2eb0a4e16f4389879f04523eea094c02d0f922a32084cf27017b008404a80bc805b00b47bb8109005a04a4122824a8253004c1758312821300b4041801305d6451c106824a805b020c00982eb02122a34280802d061a0cec0af8311228e125423685970b1a10942cc81f5040e0c3402c8795045e030c06a80211a56152c79386d90efe01f43af402d821200b439b8c290252013402d8409072100b654685990026020c0fa8737151a11b43d88501092a0bac8a388310212067c8318597005a063c57981fd1fa222743ce823f0efa256a11fc4d905ee1eca0fec08300262a34280873705d6451c0cf802d031e2bcc084813508161c3420680c6831f1cdc009808305d6451c0cf8a8d0b2e042483181f508da1ec428084951062063c7e8879d03fa06ec2648f2b0bd2172a0c7c01305d60cf40418495151a17b42d1814b021204d42058737033e165c831833f03ea11b43d88501228e20c4090889d0f3a291c0fe81bb0b621034038818f0c6a1c04158839483fb13646f28dcd04a637020dfc0d712b5067e00980830e6e1254084813d026a0bac8a3859b037d042641281090026020c1758a8d115e085415781fd033e1b842c684bb08ca29ec11f82cd0b4a295a166ca8919421bdc52b86d10fce121215cc7f910060cf20cfc08300260abc0fe88af0212067c3a287b9100e1d3c2c2881c855f004c54688af042a020c08482eb18521b842c684bb08ea12a42f585a3055e29ec5448a170d0e0ace13f89a0855f29ec11fca1712b615a440741fd89fa07f43878f68833f1bac2b982ae82130424009808305d608fc2cf819e847f0bac18990ab08da42a4100cfdb0b2612ea0cfc31321561324163856f0f090426041801305d6451c4578207021208bc027805d215213243c241098106004c1758549228d020e009808302121edc17586a707ea0ddc4538f5b067a091c34a87ed033e0a4c2ce810f006a016c026819789aa0d12084c08300262a340848059061a065c0a0871302260b342cc903a832f0c3402c82eb026a165c556858d1eee080435d914907ea118a084c013151a020c1758197048a04241258f7106520c3a084c083032e2a34084873105ae05242cc80830e62452411f8d2f0b2e14bc3fe423f89aa0b747de823e82132a342cb8197151a30a42c680830f2216b426a8129009a04220cbca8d0b2e004c0418a8d05d616342cc86bb0d32165453d81f5142e2684485895b0f3a29c410c81971ae90ab629782b90bb5042620781088533026404a80d50cc906fe3728630817b00240bf8734805b00ac01685388107004c14c87ed0f1a02f45468481010502f64128c29017a020c1568a8d0b1a11940df81bb0dce1c820dfca7b15121f9c0df40bd98520ab4041846f08e62a342c682b319aa02f417f84c114c90ace0418a8d0b1a11bc23981af185207d4156849d22620acc16a8df305fe29ec10c84c102de2462159c2ad093a44c4041846f08e602f60d781f5017904261df8109018d0ab604185d505660ab215cd0ff01e61012156c8af0106135426b848d055a089415c80d50fe50ab604184d508e612342378471115e30a439b878d035e07d466a8427101229ec52382ad0f8e242c54185530f450ed62ea82eb04960f52159c8230ab90ab650b8a6512162a0c5238a89055a29c2041c3b509120acc4578f330b3e08bc041804f00ba0d1211fc51903ea08fc3bf89331b7e375c14e8de089130ed415988af1e6612fc4128488897f0ed424b4155880e021c0aa44898dc208bc3d7804f0fed0ed626a83b50935118e79a850288170cf47e985ee876b22bc79984d705660ed4412822e8567004c17585db0a920c4a14cc0130532229c1bb82b320e617ba159c01305d60a641bb8f6908c60cf440586a68533004c175831304061cdc14c419f8a5e1d9c2db4013904a0acc205882505660bb43db801306d60d4479b8bbb00b21e04087835b08de1e52009c01305660d4417687b71e6e2eec02c8203033e3edc2ed87950a521bfa16ac86f098225d20eec8e112da0294499401385660bb43db8013091227440d2836b1e9a0774011800b097e16241b8881905a912264128488894f0b7c0bf44899852122415982ed06a21cba244c01318520c642534013904a0acc009840b86162a321a2c40b06890ffe52b8a89091229ea009ca8d0b2e004a1a2c0c709a204220aac0c70f2613441ff40138bbe166415982ed0c6e177c253830d02aa1e0c009859d0eb20d1426a851914f61ccc769401385da1edc00981350d691a1e3438ca08bbf055415982ed0c6e1e042ef8773094f129c15945df8566177c25346378e7e0aca2efc2b31ef20bb429382230bb6106478c8e2a837f291c0df8a568af3291c54482b1882629c20aac2b305da0d4479b8bbb0f02055415882b306a23cdc1768bbb0f0201642ca8fb682ab0acc1a88bbb20a23cdc0aa822715b60d142bc8d4e82ab0acc1a88f3717760bb43c082030f5601640aa42b38f1a0aca25dcf3320d5068e0ee8f62802b))) (q (q (ReplayFast.packedGroup 6 0x33c01582490146020a067c30d061200a417b84d3226e04f43fd409d9bea0fac5a8406b8a5e1682014c06b0052033c4da402980d61edc1bc802902ca0064043802b049a008406a81f1013a01ac067c30d0146026204ec53f0e5901ae04e830700d6033c05e805d1fb61ea205ec2c700c20c6204ec06b019e0c9c17f80bd0b2e1dc41b1813b0b320ce484b91370b1a1234001820b02ca0a5c84781af013a015c860915702fe0804434886110ce066443542018a7e03744918201101a375414e8dbc84030ff41f18b93053a2da20d7c1d510a205fc0d7885910d2219c2b38008835f248c004836d07fa1f3a05ec2ff064e02f48a2865b0112315400180fd215a0de40d6919f062102f617b82ff064e01ac067820100c212342cc873d0b2e018400181f5161644c40b280bd0b1a08340d687b1059a06bc13a82f4835f07d429f82d511b2159c46d40bd80c244c458581af233a02f41f041af83ea06bc166890c840311ec03041fd8a461772035c0cf06a20c3c035805d03fa173c117820706ae178a0fec3070442167c2f8406b80d6033c1878c5506a2084c074820106260bc410581650676167c3f582b702fe1f145f081fd1ad90ade15b837390a2075219dcc5504020c4c10580e905be05fc2f184d307561f145f08d6d0fd607f60b581fd10cd0806184813b046901ae067830f00d60174183904f00d60c1c187805d019e0cec11084fb04010cee19d835086af12340a8433b80ba273c81d406b819e0c9c074830f18aa0cec0358243049a06340b281f50a7e21b43da84d317c9063600d83c480d703a40fa8313226e0eac10581650a7e06345f08e5d1d3e01ac706434582fe0d0629f885c86770d4423d85e2864f033c18cc0c714710c3e17b830f09a503a618c80e90ada2b4218cc0e912fd0c3e067830f058e1e145474311855a2432187c30f215a000c3498a8e861f033c54791450f0909d613a884685ff134c17b40cf819e275217bc5e306a1033e1a880cf0bc50bd642f886510d2187442140cf811e033a13ac84f064e212a131c94102a6253a047d145058e315404740cf85ea0184067413581ba14fc140874d04ee097c0b48b1c819f134c13a8263061a04d406742638b3a163c0b3859b215a023c4f3822904460c1c3ec8cd509f6047c0ca888b04c627fc54a879715250bd61a884d3139e0fcc2a385da85af32fc5aa816b1a350b560fa80750a7e1e6c2b5825913362d7a166c5f302e60f9434742b191ba233c46b88c911a6350c466405f8272017a157d17d00250ab640d868f07b205ce0b98d8302e630b4654428f86ee2a42146c24b0842424a145cd89002a09f2066c38701990a0e34485a3225a411213ecd890e2902ce0598102813f271410d809e84e71acc4958219131507f6432886910be08fc430409f938a087449840018002027c1518cda8393072442c821b10e105261d98f5502c502f605e81fd029206a400d853483d304e40f4849a847f0e6c1b985a68427031c547420d88de0d6432041fd88de1fa202fc3bb00bd072610e916e8377016411941ab8a7609ca0cfc28b1d45036e36e80da832f00cc41f4187851a17120afc0550625055600989c8829f0d0439d413f835606b2096c25f0b7d036e89483d28133006404c40d39a5e16d2066c377030e1fb205ec46f017a1ab205fd0ad027e116a05ec2830fd101ae12b877e8063175c295852d0ea500b68839080802b2a44009c01305d600b403580150f6e0ddc45387ed034200c403b828b0c5e191c35a84351fb6194c26a859d0fee001c32782eb06263ef46978c4a80630ddc8c28024802b1e34412806b002600b401880151b3a02f454680bf019a04dc11d900f0e6103362d99149034613a481d87111ebe172a05fcf7105d60c3c189832904761cc205ec2eb213a3a4c2938023029e0d5c32e82f480631f6c035802d00260bac0188525151a16cc05e823b18a60f3205ec031017a00b406688ae817b004c035802d05d6006c0988479017a22ba018c01300d600b454691490b6634bc0fb80d305ea06c400d8031017e179a035c013005a0bac035873701b60ddc3f69107066e009418684bc81b71e345468599025a00b409d801305d6036c3ac806b1eee0c340988aad067604dc090873720761194255815f080e06ea06dc01300d63ddc096830d005a04dc098822701b603546958f270db21d72096c06b151a30a4096859901a104b66148013005a01ac39b8a8d05d6166406686e1063212ec415871908ea065a084c0610812031a06dc30d0446089c17586eb076a1e52066c1b1034501ae009802d05d60c4c03588a70fda1a9c0e281c9019a00942cc801305d600b4189806b114e07140e487ed0d4e03341bb8266819b1edc14784b30d3901ae412802d00260bac18981370242425c39b8a8d0b2e16543ac806b0baa424c066870b09aa0552066c0cd01b61f04416895b04fa2a2453883c914f5036e06d85b114ae29c453d8a4710221804209895b04b23a5206dc15f14ae11a4538406b805a2a342cb801305d60c4c84b85950eb201ac644810880d7004c17585db08ca2a342ca802d212e165c39b8295062604843ed815f00260bac2ed802d0b2e0c4c84b8759026e0c3c0dd80db00d6084c19485ef0952101a084c013005a0bac84b84d5062604dc0aa40db802600b4175909709aa0c4c09b8131025a) (ReplayFast.packedGroup 6 0x39ec07b8c5f008a3a04219849f08721a84358861102c102360068e7b1d0239f404684ad1d060e8c07c8c5e811b127c0068e7b1d022de473e84390d42184406c82c50a22317c2198388801b3a04077800c80c7075c731400d893e036c740800d00c63a0c2568e7d1a6a02347c08b790ef63ce41d28d9306be02f427e837a811b3e0406d8b7902d6334c088805b0926051417682eb06f1018e00684b901b6176425a80db0bb20cc408b915a801b127c06d85d70bb20ed474080d901aa39e407c8c5f01d6371407e855116f239a4160800d1d06018c0f081e51b2634d473e808d01c6180c34f82c9069e0e0473f833b053a10ac065408d830a41e466982f320d9018e5bc80391cd202341da80e107a21d1a006ce7901aa03640758dc50aa239a416080f918be03f45bc803900c6023424f80db076a03842568e7d1a6a079400686230e8e05ac354870719a60d3c10281110c7a39fa075c0eb16f205447c08e8281d703ac74040f99d0203dc07c8b791b8a03ae0db80eb1cf903be2248e7c81b7036c62f80ef1d0603e40ed40db81de3a0c74080db1cf6080c1d18e7c8407036c73d82a101aa03641288dc50aa239a41018b7901de3a0c1da8e8101c61eb4301860d05360a8c14f869b0d8e385c7318fc51e923a242ba8587070a39fa06dc2a101aa03641288dc50aa239a41018b7901de3a0c1da8e81057a038c3d6860d05360a8c14f86c71c2e398c7e28f491d12161c06d84471cfd0af615080d501b202441288dc50aa2080c5bc80ef1d063a040bb818519a63b0408684af1fb60ec40658e7c8543035406c809104a237142a88e6904062de41da8e81085610bc2198e7f1cf60e2c64990770aea0b34744844d05860a8407186030d5e16aa150c20316f203bc74180d502ee0614669805b057a043415042cd88560244740842f1cfe03cc4eb42bd81aa016c08682cc84a303bc0a88e8284073a0407e8dc501de06de28d8e8282c303dc62f80fd1b8a10dc66980e10152080c0d981b709b605846c941db9b8a054628d8e8081df024474080e11cfa01a422480ef18be0af407e8dc5072639ec219804503b639e474381510d861b0435186b10c2210e41288203093e1e8426d865683b703f46e280ff1cd202341da8e8101c20b040ed861887273e0415ec0ef18be3a0473e844901b203545bc82871b8a154473482bd01b50e2601c80e11f4a02a2065ce691c2e032c7e080aa857b10ac04880ef18be3a042178e7f086639ec64980d501b20a1c6e285510b1a1b642f28984850f1474740420381c210dc054843b075503be04883b501ee03ec07c8b791cd2080c07784551d0d03be74080911cfa03dc5bc80f91b8a03ac07d8e6901b2180c30586af0cee3a1c36c866b1cf214242f48e890f4203ba075c49f095a03ac69a42039b8a0e545bc417589ce34ba06dc3b51d0203847ec83b8812339f406c8e811d0a14546e2851118be03f45bc8039020239a41da81751cfe0a1c2158433012239ec744838b22be0b0c21180db07a219d206dce81086639ec73482a3053e029470b8e6300ba080c06d86d90b96237a143c1751cfe036474085151b8a144462f80fd16f20404734844b050e0a6c151829f1c2e398c1c98f491d1215d4161862d20621b12143c0d91d0214546e2851118be03f45bc81011cd2078e1da82a7078a184a0bace810a2a37140808e6901b2144462f80fd16f2112c1da8389085e078c0ba86130c1e1a8c34d834f09ee10520f1ce81085e0ed4070829b05460a7c70b8e631e9215d420b869b0d7d02460808e6901fa2de404680691d02112c1da80e101b2035421584330776244473d8e630716457c15e84230aea02443338fb30cd2181c30d91590196078c69a805d1b2604541664091853e0af40348287219607e470b863d078a02440f181e71b26045469a43c58c0e0ee21ddc42b086618241c58e7a81972de438380cb1c2d0ee61e883b88757334c1d58e7e876b0f5c74086a51cfa0f6462a8e7a875706cc0db8d93021e22021cac2c502fa12b47608cd287231a447df434d834a0bb41a6878a870f235449b812310c50db66678b1704ae33621b1c20b1135084e1098896801745a40054357924e368442c433b89d61f8a08fc5d50bae047a19cc4931b510c9e2dc80018002200216ac2d5064e0fac1f18b54864f37f41fe8b528623136c282430f95c20c3c4f0871713190c3e4be89e113610c2e7b287bd0052197a17bc67b0d960bda180c34900510bfe2f28012837b048c0f681bc85ef0c042e889b285eb09fc4268fc285ab1f445ad42cd82c6185c7e342b7856e0b345e9825f16fd0b3613b825d1d390ade7658b9f04ca39b214ec5db1e66046c31e4297932e0a5c13b82651cd50a5e5cd825f16f509e6849863f064a06d2096c449025909d62f682218b962a3a0d5c1d503a2043c7ab41838356060c4e082171331084e0f68904841b16344d3420b83da2422037c10500dd081e4478895110a2234448889901e2119c41042019b4222520f8c025179d027604e83dd07ee2d4a0d7c20306160a42048c0e70121066607b844282a30f6413c40bd86be435a041cfdb105500a61a88029010605442ea85270a6202f402e83c30b3e40ea05ec3510052020c0a885270179054639581508107020c014813d836a0c4a067c85d1246098c12a40a39f3a1712041d145061a)) (q (ReplayFast.packedGroup 6 0x24540e881fb1fba0a242ed851f025a04fc020808b02a627d44f989ed13de15a4042413f910e0ba4442412da04212e410380410116054c4f789f513e627b41d085dc8117022c1528a3c80830954020899081c716642cb804b05fe0c2430f81d480d316642c68025013a0bfc00985e30692028401385cb0b661dc481085970972038c1718068814307c40f04027801e0274096817f0b2e004c0508083004e038e00783130242165c00985e309720bfc1a480e309ea07ea096c01305fe0d241bf824e81c721744a982631296253c4a0894d0742121a04ec01305fe0d2404e40a180260bfc1a4800f061204f412782f105c6178c25c858d0b2e2b54032806902fe02762e487f080d3254c4ab894b129e25544a683a103f901963c381b0804f40843c2400f80260bfc186800f0b2e0c1c1a4858d0b2a166401286e1034607ec7ee84bb01c616cc42885ca801f004c17f800f0b2e0c1c7ed85e30b2a0502007c1f5001e165c2cc8cd4801f003c2cc859501a206a4007809700d21664009809d06b2178c25c858d20423dac1eb82ff069241e4186821506aa3de40d3859701be165407086e11e92108c204804f20120fa41178465090241cc0fc812d027e009c3f780650f8e01040b48de30daa223a032c1ed1119009e013804100fa05d40328e05014a079c56c80a11bb615146e74027947a26440e48027053e37446ec84a31a1d05d661e8c43085a310209fc59920420dd444c813f158226bc55780a5039104fe529899d14860c7c530412d8b1a240c48380130bc63dac25c812d11fa22dc47d412d825a234204ec5950b3204fa034c2c700c20aca007c00f05fe0c1c1b58f4d0b1a1664149400f80260bfc1a4809d0bc609bc8108f6b07ae0c3417e82bd009e001c80487f30b2e172c2ca85991e3e03841bc85b320760fec0fd861502ea01a4007817b11ce16ec1d488fa82f737ec6ad8ceb1b563ac463e81811d8d003e0b9817b1b9e376c61e8d7f001e37b20bdc8fb014302840bd41738efe1fbc096c56912090286219842d18e631fc0968c6080d305cc40d868f01423094034838308920b2c7d786190d460ea43b283ce857b102404e42b99a2e2d440b58cba813b0bfc1868013058e0acc3e685e305fe0c34009834904de0a742ca82b90ada1fbc04e42b98a7e2122159c595018d0a9e02e903a854b292c0428a5c838f14440e38f3e845700ac00c822a85430e1c0928127119504a620c8f9d02510a760fa877f0e4d08fe2b3823e832f1bec0cb402d864a00b20f0cf650b3200a437441b98692445c01440e786ee0bcc54e9073114d011e10e852305ce09fc7df86db016219fc33c80470cda1c143448779054a15ec2be904501ce06e421882cf08a607847cd428384fe0a2c7e182f5050619e2143d11b2246321a128cd4b175205ac671420f88de13cc21e8776800b33b40028c96840724742b3891a838709b447640d3899e034c53884cf1522083c12884cf002627240e1859518de29ea0e1c4cf00260d4c26782030f3a07d414580131392242c0918305196e1a04249864b1bce070c6f484330b2e291a128c4cf002611bc10785950c921664128828b09ca406c1a98e250b1a2a241598a1684a3083c2cc8595099e004c187420f899e2a32069c4cf151a165c26780d3040b163454440d38992133c53284cf01a600544e440d381a615d426d84cf0af2242c78985990b2a192436f89a114f6285c382867281a713dc23584db04061324267812302b60a2c54889fb0fb6107450b83771896034c2f64203899e22720f8c4cf06a21d6a08ccc5b06ee0bcc15c80b902321e3a0f1c1e308a2116477a41e39de2114c78241db96a6075e0b48b268393311c61f84a3181901560298055000506de01785f881df07240774185861e391a0bbc353066d058606c808882a303646af4147809606aa0a0c05d0786133c3d74117942212c207cc599151d03be43b887d042e219a075c9331306251c1878bb9127d038e388903a81b7004c1a540cba12605fa05ece9f1e1a156477d40ab9d42155c77e409189b610a2006c287001902360a1814100b23cda045ca5f0ad22972031c4430b3e1952006cdc5001a07da02dc10d0671011631a8192801b024400682871b89003600680db0bae03f45bc80631cf601141d98d3502ee05ac6698493011501160318e7b01aa03642a88e690a22317c07e8b7901b617641da8e8101c6180c3318045085610bc73f838b067640346c98575011a16040dc8cd30222016c01a83b1041e385c8658e62811b036c06a829b05460a7c70b8e63040a01742b88290808b0ed407186050c2200e406d85d901c203543d680ab01520a6c14f80451c2e06cc7318d93040a017481d8291037215c41d782ed028e334a031c0d501b21544734851118be03f45bc80db0bb20ed474080e10866018c6c9808d0cde1eb40dc829b0546334c70b811100b20ec481d83810a76323a046c0d90a22317c07e8b7901aa1544734800d01b6175c2ec83b31a6a05ac6698d2f0222023414d82a3053e385c731820507623d1414883db03e10236740843303c5018e06c851118be3a0421980d50aa239a407e8b79001a0114153860f0d3634bc14484db0179011606d85d70bb20a6c14f8062801b3a0424f800d1cf602340228b7922f2180c34f84391cf902f627c8e7e811b0234022ce7d001a) (ReplayFast.packedGroup 6 0x13400982ff00624084042833f055e12e409e8081102a04fc293805502fe08dc52a876f0d921a1453189f902e62852027c00f12b2008c009804d05fe021415781f500ca0d8c18180c3009d02060078013009a0bfc04282af004604f418481290062408425c8081004a29546ce823b0ede1b3c36487050d1229e454389f9133e28541748286810304f40988137061204a400782990b3e08ec32287691e5a0d3452a8a63148a29e44fc8a8708062852034ce371ce209643ee4065849e04f4122824880ab3e047dd812c809f05fc30f80a08047004c15782ff006240840b3830d009e0154007822705be038c4ac802303d60192011c00f1136004c17f803120420154007804f044e0b7c07189590e9a07dc1578167061a0c1c111822900d226d40118d2f14c627e40a98080804717d40114081801e2564034805500260bfc027822705be038c18682af006240840b381fb227604144a88d7280d3015417f800f009e089c16f80e303ea07244ac4055809e08a411182ff01c60c1c1868013055e00c48108167001e3c9c2c78fef01aa036440287f505f6008a027c2af00aa01c4027806920761cac17f833f055e003c4ac806f950229e44fc827b133d01a6034804d00aa3e04018801305fe013c3f980d901aa187c32d80e3061a0abc8108167010a003c037859f074e164c4ac836301020bec32385c1150229e42b486208103003c3f88911113629545228081121101be034804d00aa3e04018801305fe013c3f98307019e164c2f59141033201ba040c1250f8d01be026801305fe00c481080850972003c037406980aa0bfc30f865b061a075202ac2ff060e0c3402680130062408404282af00aa3f6c041805d00d2167c1b880d120762b5423f84e903f501a602a8013009a0bfc04283070106167c00982ff055e00c4810800f05be038c186816702ea07d4032c1351135015620480318026013417f808500620c1c1638055009a0abc17f802900620c1c163800f035a018451a403181ba0b4415782ff00520134034826f0062175c18482f1027a093c032808f0b36153c2ce817f00963c3c413406580260abc17f8031061204f412782f105de1764026806904de03741688085001e0bf406380e9010201940fa81a9068a196c15687e1052229e40bd8009073a23a2032c2af05fe00c418482f100d200a40328ad481030abc17f8031061204f400780c701d2093c178804d00d209bc06e82d100523e040bf835d10ba06c440b853e8063004c17f804d055e01a413780dd05a200a4042800f0062031c04e8f8102ae08d4827824f01d202040bf81f506810276018809d0ee2042204ec031018e037416881e105fe0abc14e817f013a093a018c2af01ba0b4404781811f7600c42a7418185fe0134009808f055e00a406e82d1010a055c7ed824f013205fc1898243011e0f340254069855e0bfc0148013009a021417680031f923c3c034858f102a167440f40698006451402682ff05da004c0428069018d03760c082af001e037406381a7036a03a403080c31d9e3b1c1ec8eca81bb03740c082af001e023c2ce8fbb0a9e0b7c018c24f013205fc018804a834f03740d381e1a28a0c4a0d3c181021103760c082c702120bfc16380e3060e0c34157800f2156088c2c782df034e38ac012907903ea037442e81c986c61d320d3c2ff001e0c1c026858f055e00a40d385271009069e0d385da83030abc17f8029002601340428181060e43a40d6c54b0e3e176c3db81a7895207ea0c0c013009a0bfc04281811fb60c4c1e0859b0469068e1b18302809707d402541818026013415782ff0052055c1278f81010a003c18482f105da3f1c78781b10302031c1df80e90eae05fc128885c8303003c2ce82df02fe2b5442e81f501b9055e0098085036a14940ab8e93048613b20abcab502ae04f20bac00f12b10236087906d038a02320b9c1530bc20c8209fc59d05bd04b6007858f1009038e00983491ef1033e1638f27204234ba061c00f1fe102ee0418408813b004c1a4813d0612013404283d700d308d40304055818e43a4030404d8bc6004a013c89b001f009c007801305fe0d242f18085009a16cc32882490ac5013600982ff0692093c2f180850b321634013800f0ca2013404e806905da000c715805506b5027632d8599004e165c89884088117165c061406980260bfc2f180850b3216540138069061208d405d808a80d3196c00985e305fe0d2413780850b2a009c0078597013a033a026c01305fe0d2412785e3010a009c0fa85990b1a16540078597009a00a4063835d077e279c034829504de02740d6808b06f20ab415880a1008205cc00440cf877e07d40bf885d0efe084415c408b8b2a031c013800f228a05fc14e406985da207c001404d8026165c013800f05fe178c04286510b3216342ca902100d20bb40018e2b01060d6c026840880d3004c17f8349049e009c0fa85990b1a16540078295013a022c0508041001201a41094041808221ca050c0a1019e370c1358dcc819f09641298de4814336e46da825f1b81022e009858d0b320a5417f834902ce003c067408586923dac265802880d315a43f7404b92921dfc16a404183da2392013c5950b32165c007801305fe0d242c685e3097202840128027052a09bc04e877100963e042e590210b6601a407183130242)))) (q (q (q (ReplayFast.packedGroup 6 0x19fc33c87050d120b9c14340cf89fa031a058c595001e29ec1118a7b00da2a0c058867f0dea173485f40b1801e272453d80cf0516053c05840cf928e033c7df40b19f7e27a2036c06d0b66172a036cf710b66003c03685e50d2e35aa051c183199a1474657406d8fb6163454485970b2a16642d99149001e01b42ae90e50a660a4c116830f0e2a045a036c00f00da16642c68595229229ec06e84ff15e608b41878fcf01461c545448a7b025a02c44e4412d872e102208bc35307f102c605882e7142d028e00787150b66466454485971ee23c6c1bb81b7148e036c0b28e4118a204b42198813014501b61689149030a045c2ca806d01ba13fc29b910d0b1a165c0078a7b0e2a0c3c5448a47073643ac37c86710d0627244d08da51f7e0aa40908a17232e242a036c595229201b4281910d010629ea036c5972292163487285990b2a06140078501090244340638a89148e29ec1cd84130d7201b42308ab913be26ac0d6821d1cad045e88687da81072a44546800f1392020c10e81c081072a342c68a891522003c38a8a8d022e2724041818512b615b489590b513f60b8c14781771ee208241254117951a081450b8a91001e2724546811715063dc41b7819d0d1619f410f419d9522003c4e48a1705ce321c41289a0822f2a4400789c905ce020c0c285670e2a42d2041c227151a2a4400789c9045e2a0c2908083018e122c8cc84fd0d1a2a242d1836f022e285c173819d04fe07062cc89a0822f2a24548800f13923c6c2cb81c103fe242a041c78d0106295c1178a830a422a4400789c9044e20442a1822918d9020e548800f151a1404113853b01a6015423681e10106291c11b84a1022e2a242098e590a1e396a11bca8d0b1a2a4427a81e1148e003c1178a831392089c5448413046e42fc37786f91ec21a0c38a883509bd08de2e9822f95222a34113858d0b6645247b88597151212048cc856309ea291c063822f14ae034c25a83350c8508be62290550ec108a6093889c844f2a44007822398de272210fc7151f7d08462308184840f256c0168a470116086c0624203801e0d4a0ffc8111c4e295a0fec775018d07ee23780c683e32a1411841efa15a031a0f6c32906ce1e620c7c1a70dd9029607885ef06460ca42c683d70b2a02944288749021212340c780c8814b16541eb800f0b3208b40bf865b1f02187c3b880a5008207ba0f1ceef089e078a046c2ed1776023483840a583e202941f783d9190639541518eca814b02940f683e318fa0a8c72841f183e207ec1ee8ec51c9a0a8c63d41fb9d9e39741518c8a83e3320476482a31ca507be0f78dfd1c1a0f746fb41ef83de37ec1f18df483df0fbc1ec8e0083db392c1518c7883d70a843d2412384060612052cec707c63b0a045c28b14c6165c04589950b32298a045c1eb05fa07b452e89bd14c61634530852305361f0c116808b004a282c023828314cd022e44881ed14ba0874531829b147a23fc0fa8de3014a048c657808b186907b62ca8a6283d726f40078a6683cf0c948a941e19ed61e320ebc4cf081d058e760816308e6126a0ddc01d003e14e20d6ca85207506a61df8b0b0926209a0d3c3af077a162a0cfc4c7030900a600a802883330e740c240c794de29c42ca8a69018e29ca0c3c5571505061618c8595146905ee0fa8375001e1c940a18a87138a14ec0bd8caf03031664116417b8436255a0bac2f903dd05ce7df888682db0a040b5833304a102f61168184815702ac05e415b89ae1c3209ec85d027a25220abc30d0bc902ae05585550aa63a6a0a9d1810059033615581ae805b29544a6802d0b2a293a016ca59001e26ec10d828b02a629440168569129900b601689ef02a629442908a590a82003c37c90b7137500b652b828b02a629448be894d1376030437c86831f7e282452c82f302a603341bb88a71896178c01689130679054e0a9800f14b1054e4dd8a5902a6295c7b8837714120a2c2ca8a4f0f7e16341698a530b32147c4c980470505054e52c89ef0b1a294c2cb859914aa223c00789bb06860b942ba8a571476264c2ca8a4f2272087433f867901621c143448285050e40845048a4b004a056c47e413d80ca14fc16a83fd07c6075c5874137801e2692041cf33054e06ec24c40478106011a008c083002104c60418fb8825b05b444e4015a2fa0052094ca7d0e522962063c00f137e179419f8a6f0b1a031c09b8567026204a40078273025a1be43418fbf141a009418289010246224a09bca6b026317945378f710b6620ec885412d99422b2c4d6866112ed04a62cc8a6e81e3003c6b540c794de16345398595018e165c2cc8a7114d229b400782731ed6408452d8a4d147e031606280f0820b049c17b40ef843e0c3481940e9a0a213341a840e384ca34ca06ec4ff0aa103463a18304819f003c13e40c3801e0d2a060c5691899028e4e988f7014a263204ec44103a207540878338811f0fb451c40838fbe003c060408185da028a037c2ed030d019640682d680ab445c412404f833e0092026c0ef03da23ba018c56903fd009e8b5821e8047049443d4013824e3582007c00f00260abc018902102ce25640138055049e008c2ce8a7914c627e454085690471008e1578055049e013c00789590046013417f833f05be02640bf84571f021eec0374055809e009c00789590046) (ReplayFast.packedGroup 6 0x20c05841b1962633e407b8cec835b445c005417597ae13745ef415582aa29e2057c0bf201a02c204dc09b0149028e6ce808303f602940ba81e90146189a04ac095015d06a66798cfb09ba32b20d2cbe70fa62d1a0c3c1871bfa383407b8b54830f061c084814516b5061e5a980fb1c010616032853f01f605140ed4181939e002a0bdc5e3001505de07b87a682cb002c2f285e3010a0d2a0adc0290dd105560048a7c829f039c568414d83f6125a0a4c0eb12b1051e1ec8184828b0f8c0c2411787be0612084c3e5030903f61f8818481f70ff40c240f787d60612079c3e7030901d603a818481d715ac0c240e78ada061206ec3ef0309036e1ee818481af0fdc0c240d5873e0612065c3cb0309031e26d847e8183136c28340bf89b6109a05ec4db036102c627780c6815b13c406340a589e6031a051c41f018d027e27f80c6813313a40634083834a031a040c475018d009e186802680f30c940f6406d801217ea030c00f010100c600790a48033165409f401380120832006c00904cd002e5488a8d001301b4006828b0b1a16540048599001e271453b8957133a29fc50980c1224227da004c595001e060400485950016020c4a9400b801216544a98031001a02c400c85e50bc61654009858d001601b4007817f2126441c194832d0b3217bc254828d1ed6123c0c288950a7e01842b5899a80c301d40c18b5e8063003400c85950026002c063828b001e187c01880610fde028446c893b10ce06f44a240618cb61dc47b581aa806301b404c4009801a1654009858d051601b40078599052a08b403c80830062018432d80090142026604c90928013010410985690011026600680b1003217942f1800b00da092c194801d0bde3c9c2548d2e80c3004c2cb80190b2a01b4030817e8107006403680130b2a187c0bf859700c3092c0a681088063003405880190b2a003c2cc822d0bc6004c2c6800b051601b42cb80830062034c0c281a90ee20182018c00f028e00c2041c00f0dc6445c0d881ce80ff12a42f74079801e248c0bd89348063031c007828d00fe05fc49a40198b1a00341458a890b2a29ec2cc8155142e03744d040138b2a163400580c7001a0a2c036800f00321664018822d1ebe0b7407f8079002600b444a911105ce283a009c00f00fe027c4ab8a131f7e19fc37a899d0cc2004c460407f80fe086c009888701ba21ca009c02d00261b3203fc85d12860b9c06e9111124d01e62f184b90b1a003c00580c700da27144e08079030a40841468d2f019224d203cc02d08d22b3c2b3893c8063166453d800d0b1a2a24007828b006100662cc8018805701840c24019803229ec04186bd003200ac02ac0d3081900ae0ad81848033002c03685e30bca16347b584cb1ebe3fcc0a481850e92140c08480a5092604f2005c0190b2a172400585970056015403c868c80571664006800b191a00ac2cb858d001e01fc107810901ee03f40e880be80ff0034005846f00da424c2cb80790bde003c272858d0f620d6414581950a1601fc1a985e31ed61dc40c280cb00c2217408b891309260c9c288813c80ff179412d80ea80f30034058800f001600642c68359051617a47ae909908461d4435b906d0646035a00cc5cb001a02c40058c8d0b2e16542cc85ed005616342378359051601b400782d115e603ec84980bd0646176c08481bb0ffa0e3c1e1850b0d560dca005c00f0b1a16542cb800b151229ec00c84fd040e2722018ca17134203744e44019801616542cc800f0516080c116830f1c82144c722400b801a02c400c802b001e16542c68599052a165c1ac806d0bc61794116803106560ca419180790bd6172489f84d3001605fc084885d1fb61d6450083c708ba02b41938922801701fc06a800b029d01e600680b10bca00c419183290656166400780190b2a165c1ac806d0bd2172c7af8fcf15e604243ac81d50146036c1368176806316642ca800f001a02c411680190056163414a859700da17b434685ef0b92052403c9093049611f40798fdd003a1d540a2810915aa03dc018800902c901e6007828b067a0b8c03c802d138208040454079801e08b403c89c50116060c01680c5137101e6073809902fe01e430f80d50ad2084c0504099813205ee06e894281cf05ec06a817f12e621ac6d0897081ab003c30f814681330d5c494402b86b2037a00cc5950b3201b4007802b003203541198d5f0131036e43d853f126a270c2b489c081af08b42f2830f065d028e116885d014624d4093802c817b08b42f280d7128e2a24187893f072224ca006c59900da039c00685d90e7a163401285950b2e02f407880da817b1954007822d04fa030c2f280bd150629ec187856903ba314206dc00f045a036c0df400d835a003c2ca822d04fa039c036824d01e20c3c06d8e3d1c8e061c006414d806600740a6903c835b06b42f5800f0b2a08b4073806d049e172406185e504b6256a0d6c00f0b2a08b4073806d049e00ac0db85e90b963fcc57981ac836f163401285ed006600741b2836106d106b61a585e5037d039e2c6802506ee312c07385ec833b2ddc5ba829f15d902c60078d6b016105963eb816482ef08b4181836d009a2c1c1328cc6806308b40b281eb00621d2a0b2c0010f8e26420a7c50b09dd04b679981f0822f2494494892f047e24b206ec21d1f7e)) (q (ReplayFast.packedGroup 6 0x1647678e7104ca0084078895c8043002c02c80191ce23b3c1328021000a06fc19f8317002a217402581b300720cac6a3810d02e2133c6ef81f3038a010c6d3860303be042c314863b02ba066c0a98934809721740fa876b1bbd00e67388ebf059606fc42e83170366012c8438c75008600e430186051f261844475823d014e38dc0fc8fa88097002c0e5804b1bbe133c0c48ecc8097014c00a8a9b094a162c37e4043a10e31d401c807a8033002c02c8005037e03fc00c804b002a0c9419683291a8e043475f8171099e377c0a181cb038a06cc8438c751b4e0d9c0308eab008603f471b406185b201e2025c00b1d9e06fc078834b061a38dc138895c8033002c07f8071000a06fc03080f1049200cc7b68019024a103c26780e90ec6357c080808d0252012a092c4910ec616b2030c071000a06fc00a8325024a04ac03041339a5a05c46de41258266002a07fc00b00e20014092801501fe04ce849824b0e12075c7da40ff837e001402c80ff024a0c94038813188120054095c7091fb63a4c3b186aa824b002c078889e822f35ac00540ff9d9e06fc42e827101fe38da086cecd02f2351a02cc0c100b209740388005021a005454d8117081216b42cb8958822f0974092410d80b20974076c95d0187030c0df40598182001402c812b1f6a016408b800500c2016409580ed0262386c01e807b0c0a184442e81431b5206cc08690151a72318c0b881cb1b9104c6125800505a206fc1a58709064a0ca4097c63f04e904ae007895d022f09dc1348e5c80b301840028117037e0c340cb8059024b16544ac405980b20c34116859f078d045e0df82771d3e03fe18680fd9c7e036e2ce8fca80c301c4204400599f2001403080090b2a257406d8b1304ca09c466b8ccd01fa08b206dc00519f20184004895d022e33847f9802101fe3fd466b825920123332030c00519f20b7c030400599f21664002806180c23382002c599000a33e401085510cb232fc0ea8362816b167c0ea80b52181018608b8958800b002c06d8cf9037e3fb4670811700c2257422f80f10bde0cac00240db8016036c810808a822f097c13b826b19ae2c4c0038ccc81e7408400540db99f233b40d880f301b633d47c08ce880c30b440304107938e039c2ca89c080d3035c0348e5d04be386a07ec0151ef1035e06b8e9f04e209ac5c180eb91e601a206bc25904ae094c5f088f31d9d032e70d82651cb9026e5c18ba304be2f8204bcde30196213a001c003018203546ee81f5030d000e00580f900060534267815b13aa07bc7c0895d113e01d406b406f86e61f82001c0eb001604e40fd817b099e021c2cc813b0266025c2ce859f025a17941a5800303ce18ca001c95d00de000c5f08b73013617da075c13b0272227c060895d010e01d44ea80d7939625744d18217045a29f40738b728147028c01240a5835a07ec04181fd12ce029206acc55228a07ba066c9c70012272a060cf6b0015024e40d868f01b615dc85e4045834a024c0a280448127024c5e8409b84362b72049cbcb09ba2cfa046ce0d17c205c46b6407780ba04da037c149029d01364ac80a1009a05bc03780e7123501be7288e5d028e3952024c0d7009100ee01d80fb01ba05145de403b80762f1c0a38bd2809f3bec08b8be080972f046ab8df702e2217413282711d2e3de4726404582ea2d0a01dc0fd02123b92014c127020a0112001c075113d000618a914d001e000c01482c70ee245143a481ad062617643f0901b113e296448689a3024a0002001c03b000606ec025403b80060bb400a800f0dae00ec0278477096e41c404180c108be0544030c5cb12b1013e01d82ed002a003c36b87b700c201dc027809308f23252027c015001e01bc3db83cd06fa013a030c025000616344ac404981b62f3201dc00b000621740dd82ed002a003c36b830b0602023426980488007002c01d800301360c2c1768061102a08d406680d504ae395408b8e5081ab002c06682ed0076000c04d830b102a08d40dd8bd3178e051c5f040cd80c200ec04d81bb04b209945b480db01a900ee00a803b0062026c0e080cd05bd035600581bb06160bb40018815046a2d9a030c00b013606ec185801500c20bb4075810716fe035406d8003102a08d45be4107802a018407b80fb1d3503ae5c480eb1d3900ee005809b03760bb400a830b00c205fc15b803b01aa2e24075c1091d3d035607b80db01aa2df201dc00b013606ec00a806102fe1b6418682810052127c15b82ed001e1b5c18582fd01d607dc3a681350076097c13280db173a03562a690e8807706cc0ed8107163618ac312812f025600dc06a803b178e0dc483340eb813606ec00a806102fe1b6418682810052127c176800f0dae1edc06c80e106fa171483882970342020c1658371018212dc3958477142214340de81af02b2078c07581db03ca041c18e813081d703ac0738a748137002c04d801500c20bb40ab8bbb037606e40fa81c90b2a43a40c5874d005a1fbc07381991d8e2f1c12e8e9883170054018858d0315072604d81bb002a01840e481c105bd07260fa81c883b70d1c6a5415782ae002a04dc01500c2003c00191450135073e0e281f4838300541558030837f179400541bd844a024a0ddd145058e000a04dc1f51bba0c0a04bc0970135056e0d6815a836f30bc20d83108163) (ReplayFast.packedGroup 6 0x2c3a023cb17021233ba021c14501ee2f7a020c04500c23c2c07b8ef880730a2c4e58a7d1516286402389a280531bcc0258f62804f3fe4013800f0b2a163c2e18f42804f06fc2ca80218696007e0038a8e80370a2c754400d851605cc43d400782f606fc014800d000e0ca403f8052801b06fc01484ad0e1d001e0df8029035a001c01e8039001a12dc00a903f004e3e0400d81f500e604f200dc1bf005206b4003803d00720efc0c680cf00d2005481f80271f02002402e817f12b100360df8007005206b401e8039002a40fc0138f81001212ac05c807712b1001e0df8029007a002400a802b0cb61db48a28749010e0b1c00e801b003e001c00685d50bae014c2058377065612dc2f480cf0ac602f429c81cd008500360df8029007a00ac1638007010e006c3a491450eda196c0048015004201042f784a918b6176c02980bd03ce073400680438b260132020c1bf0052008401e802b058e001c043801b011203643a491450eda196c004801506ee0c8c19480bd0bb615840e684a9009a164c03640398a9a001a010c1bf019e020401c4007801204fc2ce8029035a00f400480210bde12a4029800712b100860df8029007a06b41948021000f05fc003876d008100a60df802100e23e04021807b00a201e40144051804201c47c0804300a2002400a808515361c242d680530b3e129a014c17f065200a2042c02100e23e04021807b00ee00a2039c01503ea050c039407b80e201440218f81004200240428f23011a014c1818363010a002432c8f2305be00840388f8100860144269807b002a167c808833903a902360048f2305be005438480b500e7002400a8073014e33145828271195d02160df802100e23e04021805109a601ec004801502fe0ca41928053083617bc7ed87090132021414c80df15aa07d408180b300ae0f1a042c021008601c47c0817f002a0144029870915aa001a03dc1bf002a166c1db807902fe0ca402985ef0b3a1c2404c8f63000d01e6004813e80a3010c0388f8100420024246849300a6014203bc1bf00120ca4028c17f05be3c8c05a81a2808701442cf804280bb002479186590399010e038805d00a20e342ce804280bb06fc02e80151e66014c1188fef0a96176c191858f0019014610a8071072e005403b8401174e08ac23285d9091a1c24028811900f20a2c00a84b910f6221c7df86810da2120c0164079802a01c47c0800905be008404282808083196c00a81aa804700540c14007802a07d40a1802300821f5c6628cb5000e09ac6574071851601c4069801500f6028410a808d005a022c2c180d1002a01e2046c0a100e201ec7a9801500e2034c0a181f500420234003ccc50aca32d4003825f1961028603880d3002a01ec0a181f50042102404680a1014e32d4657826b1989029e0048362814300247f8408d802a0024039407b80e2034c03d8408810b00b409389c680f7005432d861f035501e6136858280e300ac0df84d3004200243b680d50e920b1c3b8802906520d8c0504053837e0ca413c85ec805306dc2f74023804600b40148849051621ec42e821701a2022c079828b042e0c1434086d10986014c44a8595113500a6145802d0046050c0388029042e0c1434085ff0da245c404580f300ea067c0c987d503321fbc2ca820a80530a2c0fa8143004600b4038829b0ed6234401480f3011645c406886d3030619342cd871d129500a6145802d098a041431a8191029633140bb802880e30a6c145893503ea160c2628cc5020e03cc04591150da6272c31c800903260b7c038856480d302f41b8903480c3011408480fb1de63c0c26e8dae80b71d0401d405383320b6a027c0c3151d008e13681c3004600b2025c11d0236176a024c211121d00e62f783230bb500660bd8005003206fc8a280490072124c013804b071e0eb405b8a9a809745140248039037e124c1e0859b004d0126024804e80732f0477580f71dc1009e13083090469006600c895d0032008600489588033030401c80050032012c01081bf004e035c5b6404b8072001400c8021037e23cc01380688073001400c8021037e00e447980c100963d5c1a58fb502260444194812f0495012e0df865b11e638fc00780151f3a0aec4d18a7d0432171a01cc0050032030401081bf1c7e2db401c8be10096003c00a82490c8600cc0928bc10a7a29f2025c11700a6012a02cc63f0e121022029c1bf064a04c2025c24f049600547da400b810a002a021c141001500f6266800a807300840df8e3f16da2e8c1358be08043002c0df8f6b004200e418680da8073165401c8be116da09ac09f8ba28073165401c800f151d00e67ab8fb5022604442d740218042035c70d8e5d16da097c075402180163dac2ca81bf061a167416f8ba71eae026a00cc00b000a06fc0388019004200e401e8043061a012c7b581428097002c15a81bf061a012c013907d099e1c24207404b801616547b5830d1e463862021c0d7019500f60058039004200640388005037e0b7c7f980090b2a40840bd84cf0a12214407780c88073002c010801900e200140768317002a21740bd84cf1536050c204833900b6043c379885100723f3c0e8403980e210240d9829b0b3e16b42ca8fef0a9614a47f682e10cb204cc2e080e1007a02ac03d86030c0a3e4c3088241014e318a010c00b0032))) (q (q (ReplayFast.packedGroup 5 0x52006c47103f606040068062802b05ec24781d503b2060406981ad0126058c0fd8007062211c415f8049003e06a40728efb02d2025a008c17b01a60582001c0070182000a002c00500863be407d8bd0800b3c2c5f381091e05000e0d6801100060c4400280150042377400b402189ee022a00bce0b1c2203746fc401598aa004400280139bba061a006c59101210016006816502f61dc40018011035a00640c38493091a26d400a8595034e0ef42ed80050c62004c08a8021113500560bd81650ee2006424684930022061c00681ad00060c4400a812d000a004c7ad813d0192005c7ed81d500ae02741e1401386220104022817d0f9500360b2817b0ee2000c0088015035a104400c8493091a0e2c00981951eb600941cc8023004200343e584e30cf1008e10a806f004500962c7859b017d004e1c5848d092607341cc843f0b1e02ba008c17b02ca25740fa80111ff21db400a8019092612344da909300263c8c0bf818f0259004e00880130b323d7a010c185008e019200fc3111c2201f43f24007800e030a005c00b037d007619481be802f0c940df4011837e187c00880170ffe0c947ed8019881200aa00bc61f002e00840138011002a08b47af861f02fe001c4ae4017837e00441928329004207d400b802506ca14bc2bf855c802f004412381f51b3a00847af8017006a007c2e585970ab600a200bc1bf00220c940108027002a08b40bd8f5f03ea005c069805f0056123413c85db0b9601aa00bc1bf02f612e4008801700320cb400390f1151e004401080270b1a001c00a8038803300141458015000e10241cb89cb14b200fc50c4017802a05ec0108f5f0242006400b8339007606fc00a8325000e01641104017800e1bcc2ad8220802306fc0bd81f5004e0d2c0058d9d002209247bc801d005e00cc29982ef1e5203d41898121039e006400b803d00b5005e0df834b001e3fe428480c7015a0c6c5474011837e05ec1a5800f06fa07d46ce80211ebe06cc7fc80270062012c02680f30a12059c02781cf038e005c30f80e1002200dc02885c2806f16a439c871a802306fc14a834b001e00dc02885c30b4210ac4ac8703052e02a44d1889f0c1e014c04d8bab033a019c008895117cd014e140816d02d609dc0714051837e01441a5404f82f6013407981671ff2012c0fa8027009e17f4794404f837e0d2c0078d9d009e170c028c597001606d405d404f8b52157c11d811f0c8e057c0e9404d837e012c0bd834b001e002c7fc80270eda158c2e18597077e00aa025c58d009d00c601280310a5e15fc2af40218042003c07c40218b3200840df4005800a011e023814501f6) (ReplayFast.packedGroup 3 0x1654005c007151d0016016800380160014060849b18aa000a002c0c102f6124c8a280188007030400181ad000e0c44010800480070304001800d000a145c0c3400380060034008809f00aa004a008c1ad000e1422001c00d0016000c05880a3010602940e8809f01290036001800d03ea05ec069802b092600440418ad48023001c0fa800302f6034c00681ad1ff230bc0028649158d0036060876c80170604005861f0031002e00581810031002e0bd80d3229a123c0ea81d900161764001800d088a045c00e8366801b00440bd80d30e92001c106817b01a6453424781d5002200340ec818101261754163854f0246)) (q (ReplayFast.packedGroup 2 0x440bd800b007a022c00280090b32165c2c689a314922a2c10c80c48003002c2ca80070002003c4ae8a7d113e000c0738075178e165c0094007801a001a001c003011d004e00183be800f001c2cb800a800f002c2cc800302aa001c094817b0972000c01680cd1346227c10e801a80232564004895c801b) (ReplayFast.packedGroup 0 0x681550002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28008 : (runProg 6 (evenMask 217) (s28008,get4 s28008 0) p28008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h48 h64 h76 h79 h84 h87 h96 h99 h104 h112 h116 h118 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u64 (R u62 (R u48 Z3267 48) 62) 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u56 := (R u64 (R u62 (R u48 Z3278 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have good : Claims4 f s28008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5453 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1839,(R Z6896 u104 104),Z1839,Z1839⟩,⟨Z3341,(R (R Z7472 u99 99) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4795 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1038,(R (R (R Z5644 u32 32) u56 56) u96 96),Z1038,Z1038⟩,⟨Z2136,(R (R Z7017 u99 99) u104 104),Z2136,Z2136⟩,⟨Z3569,(R Z7592 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4983 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6731,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2444,Z7179,Z2444,Z2444⟩,⟨Z3803,(R (R Z7828 u99 99) u116 116),Z3803,Z3803⟩⟩,⟨⟨Z559,(R (R Z5185 u60 60) u84 84),Z559,Z559⟩,⟨Z1659,Z6812,Z1659,Z1659⟩,⟨(R u118 Z2755 118),(R Z7300 u99 99),(R u118 Z2755 118),(R u118 Z2755 118)⟩,(R Z4243 u56 56)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4679,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z895,(R Z5575 u60 60),Z895,Z895⟩,⟨Z1919,Z6919,Z1919,Z1919⟩,⟨Z3388,(R Z7499 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z263,(R Z4839 u76 76),Z263,Z263⟩,⟨Z1082,(R Z5696 u60 60),Z1082,Z1082⟩,⟨Z2198,Z7056,Z2198,Z2198⟩,⟨Z3644,(R Z7626 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z440,(R Z5053 u63 63),Z440,Z440⟩,⟨Z1365,Z6753,Z1365,Z1365⟩,⟨(R u57 Z2509 57),(R Z7200 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨Z631,(R (R (R Z5245 u32 32) u60 60) u96 96),Z631,Z631⟩,⟨Z1729,Z6833,Z1729,Z1729⟩,⟨(R u118 Z2821 118),(R Z7336 u99 99),(R u118 Z2821 118),(R u118 Z2821 118)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4732 u60 60) u63 63),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R (R Z5602 u32 32) u96 96),Z941,Z941⟩,⟨(R u118 Z1969 118),Z6940,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3446,(R Z7526 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z297,(R Z4894 u76 76),Z297,Z297⟩,⟨(R u7 Z1137 7),Z5803,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2249 48),Z7078,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3690,(R Z7703 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5089 u32 32) u84 84) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1396,Z6773,Z1396,Z1396⟩,⟨(R (R Z2582 u54 54) u58 58),Z7227,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R Z4032 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5346 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1760,(R Z6858 u104 104),Z1760,Z1760⟩,⟨(R Z2874 u87 87),(R Z7409 u116 116),(R Z2874 u87 87),(R Z2874 u87 87)⟩,(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z4757 u76 76) u84 84),Z88,Z88⟩,⟨Z978,(R (R Z5621 u32 32) u96 96),Z978,Z978⟩,⟨(R u48 Z2041 48),Z6965,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3509,(R Z7564 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z334,(R (R Z4919 u60 60) u84 84),Z334,Z334⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R Z5866 u56 56) u60 60),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7123 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3739,(R (R Z7798 u99 99) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5128 u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1487,Z6795,Z1487,Z1487⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R Z7276 u99 99) u116 116),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5406 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R (R Z6876 u104 104) u116 116),Z1823,Z1823⟩,⟨(R u57 Z3034 57),Z7440,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4592,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z5511 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6900,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z3355,(R Z7479 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4824 u60 60) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1049,(R (R (R Z5648 u32 32) u60 60) u96 96),Z1049,Z1049⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7028 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3589,Z7596,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4988 u32 32) u56 56) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,Z6735,Z1317,Z1317⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7186 u116 116),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3809,(R (R Z7844 u104 104) u116 116),Z3809,Z3809⟩⟩,⟨⟨Z564,Z5198,Z564,Z564⟩,⟨(R u1 Z1672 1),(R Z6816 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2764,Z7308,Z2764,Z2764⟩,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,(R (R Z5588 u32 32) u96 96),Z910,Z910⟩,⟨Z1923,(R Z6925 u99 99),Z1923,Z1923⟩,⟨Z3422,(R Z7507 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z269,(R (R Z4856 u56 56) u76 76),Z269,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5715 u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2216,(R Z7063 u104 104),Z2216,Z2216⟩,⟨Z3651,Z7637,Z3651,Z3651⟩⟩,⟨⟨Z459,(R Z5064 u84 84),Z459,Z459⟩,⟨Z1372,Z6758,Z1372,Z1372⟩,⟨(R u121 Z2538 121),Z7204,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z3903 u84 84)⟩,⟨⟨(R Z646 u79 79),(R Z5275 u60 60),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1741,(R Z6837 u116 116),Z1741,Z1741⟩,⟨(R Z2848 u56 56),Z7367,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4352⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5607 u32 32) u63 63) u96 96),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1984 7),(R Z6944 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3455,Z7530,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z308 7),(R Z4904 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z5827 u63 63),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2270,Z7083,Z2270,Z2270⟩,⟨Z3707,(R (R Z7713 u99 99) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5115 u32 32) u84 84) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1424,Z6779,Z1424,Z1424⟩,⟨(R u118 Z2593 118),Z7244,(R u118 Z2593 118),(R u118 Z2593 118)⟩,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z683,(R (R (R Z5350 u32 32) u60 60) u96 96),Z683,Z683⟩,⟨Z1764,Z6862,Z1764,Z1764⟩,⟨(R u118 Z2908 118),(R Z7418 u104 104),(R u118 Z2908 118),(R u118 Z2908 118)⟩,(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4763 u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R (R Z5626 u32 32) u96 96),Z982,Z982⟩,⟨(R u57 Z2089 57),(R Z6975 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3524,Z7578,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z338 7),Z4927,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z6716,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R Z7147 u104 104),Z2334,Z2334⟩,⟨Z3756,(R Z7808 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z547,(R Z5142 u84 84),Z547,Z547⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6799 u99 99),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2670,(R Z7283 u104 104),Z2670,Z2670⟩,(R Z4170 u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z5429 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,Z6884,Z1827,Z1827⟩,⟨Z3257,(R Z7448 u104 104),Z3257,Z3257⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4607,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z5516 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6905,Z1871,Z1871⟩,⟨Z3373,(R Z7486 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u87 87),(R (R (R (R Z5652 u32 32) u60 60) u63 63) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2171,Z7040,Z2171,Z2171⟩,⟨Z3608,(R Z7603 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z421 65),Z5015,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6742,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u48 Z2461 48),Z7191,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3825,(R Z7851 u116 116),Z3825,Z3825⟩⟩,⟨⟨Z569,(R (R Z5236 u32 32) u96 96),Z569,Z569⟩,⟨(R u65 Z1703 65),Z6821,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u118 Z2806 118) 126),Z7320,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4711 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z914 u84 84),(R (R Z5593 u32 32) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1931,(R Z6930 u116 116),Z1931,Z1931⟩,⟨Z3428,Z7513,Z3428,Z3428⟩⟩,⟨⟨Z288,(R Z4863 u76 76),Z288,Z288⟩,⟨(R u118 Z1109 118),(R Z5745 u60 60),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R (R Z2236 u99 99) u123 123),Z7069,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3663,(R Z7665 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z472,(R Z5069 u84 84),Z472,Z472⟩,⟨Z1379,(R Z6762 u116 116),Z1379,Z1379⟩,⟨(R u121 Z2547 121),(R Z7213 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R Z651 u79 79),(R Z5301 u60 60),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1749,(R Z6846 u116 116),Z1749,Z1749⟩,⟨Z2853,(R (R Z7390 u104 104) u116 116),Z2853,Z2853⟩,Z4382⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4747 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z969 u87 87),(R (R Z5612 u32 32) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1992 7),Z6949,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3471,(R Z7544 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5854 u56 56),Z1182,Z1182⟩,⟨(R Z2289 u112 112),Z7096,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3713,(R Z7728 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z500,(R (R (R Z5119 u32 32) u84 84) u96 96),Z500,Z500⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6785,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2613,Z7262,Z2613,Z2613⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5370 u56 56),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1789,(R Z6866 u99 99),Z1789,Z1789⟩,⟨(R u57 Z2947 57),(R Z7427 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4768 u76 76),Z141,Z141⟩,⟨Z986,(R (R (R Z5630 u32 32) u60 60) u96 96),Z986,Z986⟩,⟨(R u121 Z2117 121),(R Z6980 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3534,(R Z7583 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z342 7),Z4947,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z6720,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7158 u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3776,(R Z7820 u99 99),Z3776,Z3776⟩⟩,⟨⟨Z551,(R Z5153 u84 84),Z551,Z551⟩,⟨(R Z1574 u32 32),Z6803,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2689 u56 56),(R Z7288 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R (R Z4184 u60 60) u84 84)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z5435 u32 32) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1831,Z6888,Z1831,Z1831⟩,⟨(R (R Z3261 u125 125) u128 128),Z7457,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4508 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,(R (R (R Z5520 u32 32) u63 63) u96 96),Z877,Z877⟩,⟨Z1897,(R Z6912 u104 104),Z1897,Z1897⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u87 87),Z5663,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2186 u122 122),Z7050,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3613,(R Z7610 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z428 65),(R Z5027 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z6749,Z1349,Z1349⟩,⟨(R u64 (R u48 Z2471 48) 64),(R Z7195 u99 99),(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3840⟩,⟨⟨Z615,(R (R Z5241 u32 32) u96 96),Z615,Z615⟩,⟨Z1723,Z6829,Z1723,Z1723⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7326,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,(R Z4303 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4722 u56 56) u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R (R Z5597 u32 32) u63 63) u96 96),Z926,Z926⟩,⟨(R (R Z1949 u46 46) u54 54),Z6934,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3439,Z7518,Z3439,Z3439⟩⟩,⟨⟨Z293,(R (R Z4874 u60 60) u76 76),Z293,Z293⟩,⟨(R u118 Z1121 118),(R Z5759 u60 60),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2242,Z7073,Z2242,Z2242⟩,⟨Z3675,(R (R Z7680 u104 104) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z484,(R Z5080 u84 84),Z484,Z484⟩,⟨(R Z1390 u123 123),Z6766,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2556,(R Z7222 u104 104),Z2556,Z2556⟩,(R (R (R Z3998 u32 32) u76 76) u96 96)⟩,⟨⟨Z657,(R (R Z5341 u32 32) u96 96),Z657,Z657⟩,⟨Z1755,(R Z6854 u116 116),Z1755,Z1755⟩,⟨Z2863,Z7400,Z2863,Z2863⟩,(R Z4416 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4751 u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,(R (R (R Z5616 u32 32) u63 63) u96 96),Z974,Z974⟩,⟨(R u7 Z1997 7),(R Z6957 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3501,Z7553,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z322 71),(R Z4915 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5859 u63 63),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7105 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3722,(R (R Z7777 u99 99) u104 104),Z3722,Z3722⟩⟩,⟨⟨Z517,(R (R (R (R Z5124 u32 32) u56 56) u84 84) u96 96),Z517,Z517⟩,⟨(R (R Z1469 u30 30) u61 61),Z6790,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2632,Z7268,Z2632,Z2632⟩,(R Z4131 u84 84)⟩,⟨⟨(R u7 Z710 7),Z5377,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,Z6871,Z1819,Z1819⟩,⟨(R u121 Z2963 121),Z7431,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4462 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨Z163,(R (R Z4782 u60 60) u76 76),Z163,Z163⟩,⟨Z990,(R (R (R Z5640 u32 32) u56 56) u96 96),Z990,Z990⟩,⟨(R u121 Z2125 121),(R Z7009 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3563,Z7588,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4979 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z6725,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2406 48),(R (R Z7165 u104 104) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3783,(R (R Z7824 u99 99) u104 104),Z3783,Z3783⟩⟩,⟨⟨Z555,(R (R Z5170 u60 60) u84 84),Z555,Z555⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6808,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7295,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4211⟩,⟨⟨Z811,(R (R (R Z5440 u32 32) u56 56) u96 96),Z811,Z811⟩,⟨Z1835,Z6892,Z1835,Z1835⟩,⟨Z3322,Z7465,Z3322,Z3322⟩,(R Z4543 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5498 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1844,Z6897,Z1844,Z1844⟩,⟨Z3351,(R Z7474 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4796 u56 56) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1041,(R (R (R Z5645 u32 32) u60 60) u96 96),Z1041,Z1041⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7020 u99 99) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3570,Z7593,Z3570,Z3570⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4985 u32 32) u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6732,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7183 u104 104),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3805,(R (R Z7830 u99 99) u116 116),Z3805,Z3805⟩⟩,⟨⟨Z560,(R (R Z5188 u60 60) u84 84),Z560,Z560⟩,⟨(R u1 Z1663 1),(R Z6813 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2757,(R Z7302 u104 104),Z2757,Z2757⟩,(R Z4244 u56 56)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4683 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R Z5579 u60 60),Z899,Z899⟩,⟨Z1920,Z6920,Z1920,Z1920⟩,⟨Z3390,Z7501,Z3390,Z3390⟩⟩,⟨⟨Z265,(R Z4845 u76 76),Z265,Z265⟩,⟨Z1088,(R Z5697 u63 63),Z1088,Z1088⟩,⟨Z2207,Z7059,Z2207,Z2207⟩,⟨Z3645,(R Z7628 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z452,(R (R (R Z5060 u32 32) u84 84) u96 96),Z452,Z452⟩,⟨Z1368,Z6754,Z1368,Z1368⟩,⟨(R u57 Z2512 57),Z7201,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩,⟨⟨Z632,(R (R (R Z5246 u32 32) u63 63) u96 96),Z632,Z632⟩,⟨Z1734,(R Z6834 u104 104),Z1734,Z1734⟩,⟨Z2825,Z7337,Z2825,Z2825⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4733 u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,(R (R Z5604 u32 32) u96 96),Z942,Z942⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6941 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3447,Z7527,Z3447,Z3447⟩⟩,⟨⟨Z298,(R (R Z4896 u60 60) u76 76),Z298,Z298⟩,⟨(R u7 Z1139 7),(R Z5806 u63 63),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2253 48),Z7079,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3691,(R Z7705 u99 99),Z3691,Z3691⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5102 u32 32) u84 84) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1397,(R Z6774 u104 104),Z1397,Z1397⟩,⟨(R (R Z2585 u54 54) u58 58),Z7232,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5347 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1761,Z6859,Z1761,Z1761⟩,⟨(R Z2875 u87 87),Z7412,(R Z2875 u87 87),(R Z2875 u87 87)⟩,(R (R Z4433 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4758 u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z979,(R (R (R Z5622 u32 32) u56 56) u96 96),Z979,Z979⟩,⟨(R Z2053 u56 56),(R Z6966 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3517,Z7568,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z335 7),Z4921,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z6713,Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7126 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3752,(R Z7799 u99 99),Z3752,Z3752⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5132 u84 84),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1490,Z6796,Z1490,Z1490⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z7278 u104 104),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z5407 u63 63),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1824,Z6878,Z1824,Z1824⟩,⟨(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),Z7441,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4600,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z5512 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6901,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z3357,(R Z7480 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z194,(R (R (R Z4826 u32 32) u76 76) u96 96),Z194,Z194⟩,⟨Z1054,(R (R (R Z5649 u32 32) u63 63) u96 96),Z1054,Z1054⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7029 u104 104) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3593,(R Z7598 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4989 u32 32) u60 60) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z6737,Z1322,Z1322⟩,⟨(R Z2453 u79 79),Z7188,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3818,(R (R Z7846 u104 104) u116 116),Z3818,Z3818⟩⟩,⟨⟨Z565,Z5200,Z565,Z565⟩,⟨(R u65 Z1692 65),Z6817,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2771 u125 125),Z7309,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4700 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z911 u84 84),(R (R Z5589 u32 32) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1924,Z6926,Z1924,Z1924⟩,⟨Z3424,Z7509,Z3424,Z3424⟩⟩,⟨⟨Z270,(R (R Z4857 u60 60) u76 76),Z270,Z270⟩,⟨Z1103,(R Z5724 u63 63),Z1103,Z1103⟩,⟨Z2219,Z7064,Z2219,Z2219⟩,⟨Z3653,(R Z7638 u104 104),Z3653,Z3653⟩⟩,⟨⟨Z461,(R Z5065 u84 84),Z461,Z461⟩,⟨Z1373,(R Z6759 u104 104),Z1373,Z1373⟩,⟨(R u121 Z2541 121),Z7205,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z647 u79 79),(R Z5283 u60 60),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1743,Z6838,Z1743,Z1743⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7375 u116 116),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4742 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5608 u32 32) u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1986 7),Z6946,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3456,(R Z7539 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z309 7),(R Z4905 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z5828,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2271,Z7084,Z2271,Z2271⟩,⟨Z3708,(R (R Z7716 u99 99) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z493,(R (R (R Z5116 u32 32) u84 84) u96 96),Z493,Z493⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6780,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2596,(R Z7246 u116 116),Z2596,Z2596⟩,Z4082⟩,⟨⟨Z689,(R (R (R Z5351 u32 32) u63 63) u96 96),Z689,Z689⟩,⟨Z1773,(R Z6863 u99 99),Z1773,Z1773⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7420,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4764 u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,(R (R Z5627 u32 32) u96 96),Z983,Z983⟩,⟨(R u57 Z2095 57),Z6976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3527,Z7579,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z339 7),Z4931,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),Z6717,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,(R Z7150 u116 116),Z2336,Z2336⟩,⟨Z3757,(R (R Z7810 u104 104) u116 116),Z3757,Z3757⟩⟩,⟨⟨Z548,(R (R Z5145 u56 56) u84 84),Z548,Z548⟩,⟨(R (R Z1498 u94 94) u125 125),Z6800,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2676,(R Z7284 u104 104),Z2676,Z2676⟩,(R Z4172 u84 84)⟩,⟨⟨Z758,(R (R Z5431 u32 32) u96 96),Z758,Z758⟩,⟨Z1828,Z6885,Z1828,Z1828⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7449,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4611 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R Z5517 u32 32) u96 96),Z859,Z859⟩,⟨Z1879,Z6906,Z1879,Z1879⟩,⟨Z3375,(R Z7488 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u87 87),Z5654,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2177,Z7042,Z2177,Z2177⟩,⟨Z3609,(R Z7605 u99 99),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z422 65),Z5016,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6743 u104 104),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7192,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3830⟩,⟨⟨Z572,(R (R Z5237 u32 32) u96 96),Z572,Z572⟩,⟨(R u65 Z1704 65),(R Z6822 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u118 Z2807 118) 126),Z7322,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4712 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R (R Z5594 u32 32) u96 96),Z915,Z915⟩,⟨Z1937,Z6931,Z1937,Z1937⟩,⟨Z3430,(R Z7515 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z289,(R Z4864 u76 76),Z289,Z289⟩,⟨(R u118 Z1112 118),(R Z5746 u63 63),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2238 u123 123),Z7070,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3670,(R (R Z7668 u99 99) u104 104),Z3670,Z3670⟩⟩,⟨⟨Z473,(R (R Z5071 u60 60) u84 84),Z473,Z473⟩,⟨Z1381,Z6763,Z1381,Z1381⟩,⟨(R u121 Z2548 121),Z7216,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3992 u76 76)⟩,⟨⟨Z652,(R Z5306 u63 63),Z652,Z652⟩,⟨Z1750,(R Z6849 u99 99),Z1750,Z1750⟩,⟨Z2856,(R Z7393 u116 116),Z2856,Z2856⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4748 u56 56) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R (R Z5613 u32 32) u96 96),Z971,Z971⟩,⟨(R u7 Z1993 7),(R Z6952 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3489,(R (R Z7547 u99 99) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z317 7),(R Z4910 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u32 32),(R Z5855 u60 60),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7097,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3715,Z7744,Z3715,Z3715⟩⟩,⟨⟨Z503,(R (R (R Z5121 u32 32) u84 84) u96 96),Z503,Z503⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z6786 u99 99),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2619,(R Z7265 u99 99),Z2619,Z2619⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5371 u60 60),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1790,(R (R Z6867 u99 99) u116 116),Z1790,Z1790⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7428,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4458 u32 32) u56 56) u96 96)⟩⟩,⟨⟨⟨Z156,(R (R (R Z4771 u32 32) u76 76) u96 96),Z156,Z156⟩,⟨Z987,(R (R (R Z5631 u32 32) u63 63) u96 96),Z987,Z987⟩,⟨(R u121 Z2119 121),Z6986,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3545,Z7584,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z343 7),Z4948,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z6722,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7161 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3778,(R (R Z7821 u99 99) u116 116),Z3778,Z3778⟩⟩,⟨⟨Z552,(R Z5161 u84 84),Z552,Z552⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z6804 u116 116),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7290 u116 116),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,(R (R Z4188 u63 63) u84 84)⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R Z5437 u32 32) u96 96),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1832,Z6889,Z1832,Z1832⟩,⟨Z3318,Z7458,Z3318,Z3318⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4639 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,(R Z5540 u60 60),Z879,Z879⟩,⟨Z1899,Z6913,Z1899,Z1899⟩,⟨Z3384,(R Z7496 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4835 u32 32) u56 56) u76 76) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z5678 u60 60),Z1076,Z1076⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7051 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3620,(R (R Z7613 u99 99) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z430 65),(R Z5044 u56 56),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,Z6750,Z1352,Z1352⟩,⟨(R u48 Z2472 48),(R Z7197 u104 104),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3841⟩,⟨⟨Z620,(R (R Z5242 u32 32) u96 96),Z620,Z620⟩,⟨Z1724,Z6830,Z1724,Z1724⟩,⟨(R u126 (R u118 Z2815 118) 126),Z7329,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,(R Z4312 u63 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4723 u56 56) u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,(R (R Z5598 u32 32) u96 96),Z935,Z935⟩,⟨(R (R Z1950 u46 46) u54 54),Z6937,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3441,(R Z7520 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z294,(R (R Z4875 u63 63) u76 76),Z294,Z294⟩,⟨(R Z1123 u94 94),(R Z5781 u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u48 Z2243 48),Z7074,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3677,(R Z7695 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z485,(R Z5082 u84 84),Z485,Z485⟩,⟨(R Z1391 u123 123),Z6767,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2560,Z7223,Z2560,Z2560⟩,(R Z4004 u76 76)⟩,⟨⟨Z663,(R (R Z5342 u32 32) u96 96),Z663,Z663⟩,⟨Z1756,Z6855,Z1756,Z1756⟩,⟨Z2865,Z7401,Z2865,Z2865⟩,(R Z4420 u63 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4752 u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z975,(R (R Z5617 u32 32) u96 96),Z975,Z975⟩,⟨(R u71 Z2018 71),Z6958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3503,Z7554,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z326 71),(R Z4916 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,(R (R Z5860 u56 56) u60 60),Z1224,Z1224⟩,⟨Z2295,Z7107,Z2295,Z2295⟩,⟨Z3733,(R Z7787 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z518,(R (R (R (R Z5125 u32 32) u60 60) u84 84) u96 96),Z518,Z518⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6791 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2652,(R Z7270 u116 116),Z2652,Z2652⟩,(R (R (R Z4138 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z713 7),Z5378,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,(R Z6872 u116 116),Z1820,Z1820⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7436,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,(R (R (R Z4464 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4786 u32 32) u76 76) u96 96),Z164,Z164⟩,⟨Z994,(R (R (R Z5641 u32 32) u60 60) u96 96),Z994,Z994⟩,⟨(R u121 Z2126 121),(R Z7011 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3564,Z7589,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4980 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z6726 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2427 u63 63),(R Z7170 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3793,(R (R (R Z7825 u99 99) u104 104) u116 116),Z3793,Z3793⟩⟩,⟨⟨Z556,(R (R Z5180 u56 56) u84 84),Z556,Z556⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6809,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7297,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4231⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5441 u32 32) u60 60) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z6893,Z1836,Z1836⟩,⟨Z3326,(R Z7466 u116 116),Z3326,Z3326⟩,(R Z4548 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4579 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z5506 u56 56) u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1859,Z6898,Z1859,Z1859⟩,⟨Z3352,Z7476,Z3352,Z3352⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4800 u32 32) u76 76) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1044,(R (R (R Z5646 u32 32) u63 63) u96 96),Z1044,Z1044⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7025 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3572,Z7594,Z3572,Z3572⟩⟩,⟨⟨Z387,(R (R Z4986 u32 32) u96 96),Z387,Z387⟩,⟨(R (R Z1314 u30 30) u58 58),Z6733,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2450 u79 79) u112 112),Z7184,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3806,(R Z7831 u99 99),Z3806,Z3806⟩⟩,⟨⟨Z561,(R (R (R Z5190 u56 56) u60 60) u84 84),Z561,Z561⟩,⟨(R u1 Z1666 1),Z6814,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2758,Z7303,Z2758,Z2758⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4688 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z5582 u60 60),Z907,Z907⟩,⟨Z1921,Z6923,Z1921,Z1921⟩,⟨Z3413,Z7502,Z3413,Z3413⟩⟩,⟨⟨Z267,(R (R Z4846 u56 56) u76 76),Z267,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5700 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2210,Z7060,Z2210,Z2210⟩,⟨Z3647,(R Z7630 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z453,(R Z5062 u84 84),Z453,Z453⟩,⟨Z1369,Z6755,Z1369,Z1369⟩,⟨(R u57 Z2518 57),Z7202,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3875⟩,⟨⟨Z635,(R Z5257 u63 63),Z635,Z635⟩,⟨Z1735,Z6835,Z1735,Z1735⟩,⟨Z2838,(R Z7338 u104 104),Z2838,Z2838⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4734 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R (R Z5605 u32 32) u56 56) u96 96),Z943,Z943⟩,⟨Z1977,Z6942,Z1977,Z1977⟩,⟨Z3449,Z7528,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4899 u60 60) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R (R Z5814 u56 56) u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2255 48),(R Z7080 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3694,(R Z7707 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R Z490 u76 76),(R Z5109 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1402,Z6776,Z1402,Z1402⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7233 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R (R Z4044 u60 60) u76 76)⟩,⟨⟨Z679,(R (R Z5348 u32 32) u96 96),Z679,Z679⟩,⟨Z1762,Z6860,Z1762,Z1762⟩,⟨(R Z2876 u87 87),Z7413,(R Z2876 u87 87),(R Z2876 u87 87)⟩,(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4759 u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R (R (R Z5623 u32 32) u60 60) u96 96),Z980,Z980⟩,⟨Z2083,(R Z6969 u116 116),Z2083,Z2083⟩,⟨Z3519,Z7572,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4924 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z6714,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7132 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3753,(R (R Z7801 u99 99) u116 116),Z3753,Z3753⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5136 u60 60) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6797,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2665 u99 99) u123 123),Z7279,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5411 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R Z6879 u116 116),Z1825,Z1825⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R Z7442 u116 116),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4602,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z5513 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6902,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z3359,(R (R Z7481 u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R (R (R (R Z5650 u32 32) u56 56) u60 60) u96 96),Z1058,Z1058⟩,⟨Z2164,Z7037,Z2164,Z2164⟩,⟨Z3594,Z7599,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4990 u32 32) u63 63) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z6738,Z1328,Z1328⟩,⟨(R u48 Z2459 48),Z7189,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3823,(R (R Z7848 u104 104) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z566,(R Z5206 u60 60),Z566,Z566⟩,⟨(R u65 Z1694 65),Z6818,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z7310,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩,Z4271⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4704 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z912 u84 84),(R (R Z5590 u32 32) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1925,(R Z6927 u104 104),Z1925,Z1925⟩,⟨Z3425,(R Z7510 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z284,(R Z4859 u76 76),Z284,Z284⟩,⟨Z1105,(R Z5731 u63 63),Z1105,Z1105⟩,⟨Z2222,(R Z7066 u116 116),Z2222,Z2222⟩,⟨Z3658,(R Z7641 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z462,(R Z5067 u84 84),Z462,Z462⟩,⟨Z1375,Z6760,Z1375,Z1375⟩,⟨(R u121 Z2542 121),(R Z7210 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z649 u79 79),Z5288,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1744,(R Z6841 u99 99),Z1744,Z1744⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z7378 u99 99) u104 104),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4745 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R (R Z5609 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z6947,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3458,(R Z7541 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z312 7),(R Z4906 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R Z5830 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2276,(R Z7090 u104 104),Z2276,Z2276⟩,⟨Z3710,(R Z7723 u104 104),Z3710,Z3710⟩⟩,⟨⟨Z496,(R (R (R Z5117 u32 32) u84 84) u96 96),Z496,Z496⟩,⟨(R (R Z1443 u76 76) u96 96),Z6782,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u118 Z2605 118),Z7253,(R u118 Z2605 118),(R u118 Z2605 118)⟩,(R Z4111 u56 56)⟩,⟨⟨(R Z700 u110 110),(R Z5360 u56 56),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1787,(R (R Z6864 u99 99) u104 104),Z1787,Z1787⟩,⟨(R u57 Z2945 57),(R Z7421 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4765 u56 56) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z984,(R (R Z5628 u32 32) u96 96),Z984,Z984⟩,⟨(R u121 Z2112 121),(R Z6977 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3531,(R Z7581 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4939 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),Z6718,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7153 u99 99) u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3763,(R Z7813 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z549,(R (R Z5146 u60 60) u84 84),Z549,Z549⟩,⟨(R Z1499 u125 125),(R Z6801 u104 104),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2682,(R (R Z7285 u104 104) u116 116),Z2682,Z2682⟩,(R (R Z4179 u56 56) u84 84)⟩,⟨⟨(R u48 Z771 48),(R (R Z5432 u32 32) u96 96),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1829,Z6886,Z1829,Z1829⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7453,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,Z4499⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4614 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R (R Z5518 u32 32) u56 56) u96 96),Z864,Z864⟩,⟨Z1893,Z6909,Z1893,Z1893⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u87 87),Z5655,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7043,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3610,Z7606,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z424 65),Z5017,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6745,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u48 Z2463 48),Z7193,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3833⟩,⟨⟨Z599,(R (R Z5238 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1706 u99 99),Z6823,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 (R u118 Z2809 118) 126),Z7323,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4715 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z916 u84 84),(R (R (R Z5595 u32 32) u56 56) u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6932,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3433,Z7516,Z3433,Z3433⟩⟩,⟨⟨Z290,(R (R Z4865 u56 56) u76 76),Z290,Z290⟩,⟨Z1114,(R Z5749 u63 63),Z1114,Z1114⟩,⟨(R (R Z2239 u99 99) u123 123),Z7071,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3671,Z7675,Z3671,Z3671⟩⟩,⟨⟨Z476,(R (R (R Z5075 u32 32) u84 84) u96 96),Z476,Z476⟩,⟨Z1384,Z6764,Z1384,Z1384⟩,⟨(R u121 Z2550 121),Z7217,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z3994 u76 76)⟩,⟨⟨Z653,(R Z5309 u63 63),Z653,Z653⟩,⟨Z1753,Z6850,Z1753,Z1753⟩,⟨Z2859,Z7398,Z2859,Z2859⟩,(R Z4411 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4749 u60 60) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z972,(R (R (R Z5614 u32 32) u56 56) u96 96),Z972,Z972⟩,⟨(R u7 Z1995 7),Z6953,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3498,(R (R Z7550 u99 99) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z318 71),(R Z4911 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R Z5856 u63 63),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7101,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3716,(R Z7753 u99 99),Z3716,Z3716⟩⟩,⟨⟨Z514,(R (R (R Z5122 u32 32) u84 84) u96 96),Z514,Z514⟩,⟨Z1447,(R Z6788 u104 104),Z1447,Z1447⟩,⟨Z2620,Z7266,Z2620,Z2620⟩,(R Z4127 u84 84)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5372 u63 63),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1791,(R Z6868 u99 99),Z1791,Z1791⟩,⟨(R u121 Z2961 121),(R Z7429 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4459 u32 32) u56 56) u96 96)⟩⟩,⟨⟨⟨Z161,(R Z4774 u76 76),Z161,Z161⟩,⟨Z988,(R (R Z5638 u32 32) u96 96),Z988,Z988⟩,⟨(R u121 Z2121 121),(R Z6987 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3547,Z7585,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z344 7),(R Z4949 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z6723,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R Z7163 u104 104),Z2401,Z2401⟩,⟨Z3780,(R Z7822 u99 99),Z3780,Z3780⟩⟩,⟨⟨Z553,(R (R Z5163 u60 60) u84 84),Z553,Z553⟩,⟨(R Z1579 u63 63),Z6806,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2719,Z7293,Z2719,Z2719⟩,Z4191⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R Z5438 u32 32) u96 96),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1833,Z6890,Z1833,Z1833⟩,⟨Z3319,(R Z7461 u99 99),Z3319,Z3319⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4644 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R Z5549 u60 60),Z882,Z882⟩,⟨Z1902,(R Z6915 u116 116),Z1902,Z1902⟩,⟨Z3385,Z7497,Z3385,Z3385⟩⟩,⟨⟨Z247,(R (R (R (R Z4836 u32 32) u60 60) u76 76) u96 96),Z247,Z247⟩,⟨Z1077,(R Z5679 u63 63),Z1077,Z1077⟩,⟨(R (R Z2188 u110 110) u122 122),Z7054,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3633,(R (R Z7616 u99 99) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z431 65),(R Z5048 u56 56),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z6751,Z1358,Z1358⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7198,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3854⟩,⟨⟨Z621,(R (R Z5243 u32 32) u96 96),Z621,Z621⟩,⟨Z1726,Z6831,Z1726,Z1726⟩,⟨(R u126 (R u118 Z2816 118) 126),Z7332,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4724 u56 56) u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,(R (R Z5599 u32 32) u96 96),Z938,Z938⟩,⟨(R u118 Z1956 118),Z6938,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3443,(R Z7524 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z295,(R (R Z4881 u60 60) u76 76),Z295,Z295⟩,⟨(R u7 Z1132 7),(R (R Z5786 u56 56) u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,(R Z7075 u99 99),Z2246,Z2246⟩,⟨Z3679,(R Z7698 u99 99),Z3679,Z3679⟩⟩,⟨⟨Z486,(R Z5083 u84 84),Z486,Z486⟩,⟨(R Z1393 u123 123),Z6770,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2576,Z7224,Z2576,Z2576⟩,(R Z4014 u76 76)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5343 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1758,(R Z6856 u99 99),Z1758,Z1758⟩,⟨Z2868,(R Z7406 u104 104),Z2868,Z2868⟩,(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4755 u32 32) u76 76) u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R (R Z5619 u32 32) u96 96),Z976,Z976⟩,⟨(R u71 Z2019 71),Z6960,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3505,(R (R Z7559 u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z329 71),(R Z4917 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z5861 u56 56) u63 63),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2310,Z7112,Z2310,Z2310⟩,⟨Z3737,(R Z7788 u104 104),Z3737,Z3737⟩⟩,⟨⟨Z519,(R (R (R (R Z5126 u32 32) u63 63) u84 84) u96 96),Z519,Z519⟩,⟨Z1484,Z6793,Z1484,Z1484⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R Z7273 u99 99) u104 104),(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,(R (R (R Z4140 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z5379 u56 56),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,(R Z6874 u104 104),Z1821,Z1821⟩,⟨(R u57 Z3032 57),(R Z7437 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4466 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨Z166,(R Z4793 u76 76),Z166,Z166⟩,⟨Z1023,(R (R (R Z5642 u32 32) u63 63) u96 96),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z7014 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3566,(R Z7590 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4981 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z6728,Z1288,Z1288⟩,⟨Z2439,Z7173,Z2439,Z2439⟩,⟨Z3799,(R (R Z7826 u99 99) u104 104),Z3799,Z3799⟩⟩,⟨⟨Z557,(R (R Z5181 u60 60) u84 84),Z557,Z557⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6810,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7298,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4236⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5442 u32 32) u63 63) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R Z6894 u99 99),Z1837,Z1837⟩,⟨Z3328,(R (R Z7469 u99 99) u104 104),Z3328,Z3328⟩,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4584 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z5509 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z6899 u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z3353,(R Z7477 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4813 u32 32) u76 76) u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1046,(R (R (R Z5647 u32 32) u56 56) u96 96),Z1046,Z1046⟩,⟨(R Z2160 u58 58),Z7026,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3574,(R Z7595 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4987 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,Z6734,Z1316,Z1316⟩,⟨(R (R Z2451 u79 79) u112 112),Z7185,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3808,(R Z7834 u104 104),Z3808,Z3808⟩⟩,⟨⟨Z563,(R (R Z5195 u32 32) u96 96),Z563,Z563⟩,⟨(R u1 Z1668 1),Z6815,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2761,(R Z7305 u116 116),Z2761,Z2761⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4692 u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R (R Z5587 u32 32) u96 96),Z908,Z908⟩,⟨Z1922,Z6924,Z1922,Z1922⟩,⟨Z3415,Z7506,Z3415,Z3415⟩⟩,⟨⟨Z268,(R (R Z4848 u63 63) u76 76),Z268,Z268⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5701 u63 63),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2212,(R Z7061 u99 99),Z2212,Z2212⟩,⟨Z3649,(R Z7636 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z456,(R Z5063 u84 84),Z456,Z456⟩,⟨Z1370,(R Z6757 u99 99),Z1370,Z1370⟩,⟨(R u121 Z2535 121),Z7203,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3881⟩,⟨⟨Z644,(R Z5267 u63 63),Z644,Z644⟩,⟨Z1740,Z6836,Z1740,Z1740⟩,⟨(R (R Z2846 u56 56) u63 63),(R Z7348 u104 104),(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4736 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,(R (R (R Z5606 u32 32) u60 60) u96 96),Z958,Z958⟩,⟨(R u7 Z1981 7),Z6943,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3454,(R Z7529 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4901 u56 56) u60 60) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5815 u56 56) u63 63),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2260 48),Z7082,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3696,(R Z7710 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z491,(R (R Z5113 u60 60) u84 84),Z491,Z491⟩,⟨Z1408,(R Z6777 u116 116),Z1408,Z1408⟩,⟨(R u118 Z2592 118),(R Z7243 u104 104),(R u118 Z2592 118),(R u118 Z2592 118)⟩,Z4058⟩,⟨⟨Z680,(R (R (R Z5349 u32 32) u56 56) u96 96),Z680,Z680⟩,⟨Z1763,(R Z6861 u116 116),Z1763,Z1763⟩,⟨(R Z2877 u87 87),Z7417,(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,(R (R (R Z5624 u32 32) u63 63) u96 96),Z981,Z981⟩,⟨(R u57 Z2086 57),Z6974,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3521,Z7575,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z337 7),Z4926,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z6715,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,Z7146,Z2332,Z2332⟩,⟨Z3754,(R Z7806 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5138 u84 84),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6798,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2669,(R Z7281 u116 116),Z2669,Z2669⟩,(R Z4168 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5414 u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,(R Z6881 u116 116),Z1826,Z1826⟩,⟨(R (R (R Z3120 u122 122) u123 123) u128 128),Z7445,(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R Z3120 u122 122) u123 123) u128 128)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4604,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z5515 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6903,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z3372,(R Z7484 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,(R (R (R (R Z5651 u32 32) u56 56) u63 63) u96 96),Z1067,Z1067⟩,⟨Z2166,Z7038,Z2166,Z2166⟩,⟨Z3595,Z7602,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z418 65),(R Z5009 u56 56),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6741 u99 99),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7190,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3824,(R Z7849 u116 116),Z3824,Z3824⟩⟩,⟨⟨Z567,(R (R Z5235 u32 32) u96 96),Z567,Z567⟩,⟨(R u65 Z1695 65),Z6820,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z7314,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4708 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z5592 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,Z6928,Z1928,Z1928⟩,⟨Z3427,Z7512,Z3427,Z3427⟩⟩,⟨⟨Z287,(R Z4862 u76 76),Z287,Z287⟩,⟨(R u118 Z1106 118),Z5739,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨Z2228,Z7068,Z2228,Z2228⟩,⟨Z3661,Z7654,Z3661,Z3661⟩⟩,⟨⟨Z463,(R Z5068 u84 84),Z463,Z463⟩,⟨Z1378,Z6761,Z1378,Z1378⟩,⟨(R u121 Z2544 121),Z7212,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z650,Z5299,Z650,Z650⟩,⟨Z1746,Z6844,Z1746,Z1746⟩,⟨(R Z2851 u63 63),(R (R Z7381 u99 99) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4746 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5611 u32 32) u96 96),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1990 7),Z6948,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3470,Z7543,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z314 7),(R Z4907 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z5831 u63 63),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2282,(R Z7093 u116 116),Z2282,Z2282⟩,⟨Z3712,(R (R Z7725 u104 104) u116 116),Z3712,Z3712⟩⟩,⟨⟨Z499,(R (R (R Z5118 u32 32) u84 84) u96 96),Z499,Z499⟩,⟨(R (R Z1444 u76 76) u84 84),Z6783,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7255 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z4116 u60 60)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5362 u63 63),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1788,(R Z6865 u99 99),Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z7426,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4766 u60 60) u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z985,(R (R (R Z5629 u32 32) u56 56) u96 96),Z985,Z985⟩,⟨(R u121 Z2115 121),Z6979,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3533,Z7582,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z341 7),Z4946,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),Z6719,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7156 u99 99) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3775,(R (R Z7818 u99 99) u104 104),Z3775,Z3775⟩⟩,⟨⟨Z550,(R Z5151 u84 84),Z550,Z550⟩,⟨Z1553,Z6802,Z1553,Z1553⟩,⟨(R (R Z2687 u56 56) u60 60),Z7287,(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩,(R (R Z4182 u60 60) u84 84)⟩,⟨⟨(R Z779 u32 32),(R (R Z5433 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1830,Z6887,Z1830,Z1830⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z7456 u104 104),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,(R Z4503 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4620 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z875,(R (R (R Z5519 u32 32) u60 60) u96 96),Z875,Z875⟩,⟨Z1894,Z6911,Z1894,Z1894⟩,⟨Z3378,Z7491,Z3378,Z3378⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,Z5659,Z1074,Z1074⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7048 u104 104),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3611,(R Z7607 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z427 65),(R Z5018 u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z6746 u116 116),Z1341,Z1341⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7194,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3837⟩,⟨⟨Z609,(R (R Z5239 u32 32) u96 96),Z609,Z609⟩,⟨Z1712,Z6826,Z1712,Z1712⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z7325 u99 99),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,Z4299⟩⟩,⟨⟨⟨Z35,(R Z4716 u60 60),Z35,Z35⟩,⟨Z917,(R (R (R Z5596 u32 32) u60 60) u96 96),Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),Z6933,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3437,(R Z7517 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z291,(R (R Z4866 u60 60) u76 76),Z291,Z291⟩,⟨(R u118 Z1118 118),(R (R Z5750 u56 56) u60 60),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R (R Z2241 u99 99) u123 123),Z7072,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3674,(R Z7676 u116 116),Z3674,Z3674⟩⟩,⟨⟨Z483,(R Z5078 u84 84),Z483,Z483⟩,⟨(R Z1389 u123 123),Z6765,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2551 121),Z7218,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z3996 u76 76)⟩,⟨⟨Z654,(R (R Z5340 u32 32) u96 96),Z654,Z654⟩,⟨Z1754,Z6853,Z1754,Z1754⟩,⟨Z2862,Z7399,Z2862,Z2862⟩,(R Z4412 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4750 u63 63) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R (R (R Z5615 u32 32) u60 60) u96 96),Z973,Z973⟩,⟨(R u7 Z1996 7),(R Z6954 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3500,(R Z7552 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z319 71),(R Z4913 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5858 u60 60),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7102 u104 104),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3719,(R Z7764 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z515,(R (R (R Z5123 u32 32) u84 84) u96 96),Z515,Z515⟩,⟨Z1461,Z6789,Z1461,Z1461⟩,⟨Z2623,(R Z7267 u104 104),Z2623,Z2623⟩,(R Z4130 u84 84)⟩,⟨⟨(R u7 Z707 7),Z5376,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z6869 u104 104),Z1818,Z1818⟩,⟨(R u121 Z2962 121),Z7430,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4460 u32 32) u56 56) u96 96)⟩⟩,⟨⟨⟨Z162,(R Z4778 u76 76),Z162,Z162⟩,⟨Z989,(R (R Z5639 u32 32) u96 96),Z989,Z989⟩,⟨(R u121 Z2123 121),(R Z6990 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3550,(R Z7586 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z361 71),(R Z4950 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z6724 u99 99),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2402 48),(R Z7164 u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3782,(R (R Z7823 u99 99) u104 104),Z3782,Z3782⟩⟩,⟨⟨Z554,(R Z5168 u84 84),Z554,Z554⟩,⟨Z1592,Z6807,Z1592,Z1592⟩,⟨Z2735,Z7294,Z2735,Z2735⟩,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R Z5439 u32 32) u96 96),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1834,Z6891,Z1834,Z1834⟩,⟨Z3321,(R Z7463 u104 104),Z3321,Z3321⟩,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4676,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z885,(R Z5564 u60 60),Z885,Z885⟩,⟨Z1914,Z6918,Z1914,Z1914⟩,⟨Z3386,Z7498,Z3386,Z3386⟩⟩,⟨⟨Z262,(R (R (R (R Z4837 u32 32) u63 63) u76 76) u96 96),Z262,Z262⟩,⟨Z1079,(R Z5686 u63 63),Z1079,Z1079⟩,⟨Z2189,Z7055,Z2189,Z2189⟩,⟨Z3642,(R (R Z7625 u104 104) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z436,(R Z5049 u60 60),Z436,Z436⟩,⟨Z1364,Z6752,Z1364,Z1364⟩,⟨Z2507,Z7199,Z2507,Z2507⟩,Z3861⟩,⟨⟨Z625,(R (R (R Z5244 u32 32) u56 56) u96 96),Z625,Z625⟩,⟨Z1727,(R Z6832 u99 99),Z1727,Z1727⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7335,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4727 u56 56) u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R (R Z5600 u32 32) u96 96),Z940,Z940⟩,⟨Z1957,(R Z6939 u99 99),Z1957,Z1957⟩,⟨Z3445,Z7525,Z3445,Z3445⟩⟩,⟨⟨Z296,(R (R Z4892 u60 60) u76 76),Z296,Z296⟩,⟨(R u7 Z1135 7),Z5792,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2247 48),(R Z7077 u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3689,(R Z7700 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5086 u60 60) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1394,(R Z6772 u99 99),Z1394,Z1394⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7225 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,(R Z4030 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5344 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1759,Z6857,Z1759,Z1759⟩,⟨(R Z2873 u87 87),Z7407,(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z4756 u76 76) u84 84),Z87,Z87⟩,⟨Z977,(R (R Z5620 u32 32) u96 96),Z977,Z977⟩,⟨(R u71 Z2023 71),Z6961,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3506,(R Z7562 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z4918 u56 56) u84 84),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5864 u60 60),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7113 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3738,Z7791,Z3738,Z3738⟩⟩,⟨⟨Z535,(R Z5127 u84 84),Z535,Z535⟩,⟨Z1485,Z6794,Z1485,Z1485⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7274 u99 99),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,(R Z4148 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5388 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R Z6875 u104 104),Z1822,Z1822⟩,⟨(R u57 Z3033 57),(R Z7439 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4467 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨Z180,(R Z4794 u76 76),Z180,Z180⟩,⟨Z1032,(R (R Z5643 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2131,(R Z7016 u99 99),Z2131,Z2131⟩,⟨Z3568,Z7591,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4982 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6729 u116 116),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2441,Z7175,Z2441,Z2441⟩,⟨Z3801,(R Z7827 u99 99),Z3801,Z3801⟩⟩,⟨⟨Z558,(R (R Z5184 u56 56) u84 84),Z558,Z558⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6811 u99 99),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u118 Z2749 118),Z7299,(R u118 Z2749 118),(R u118 Z2749 118)⟩,Z4239⟩,⟨⟨(R u1 Z823 1),Z5443,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6895,Z1838,Z1838⟩,⟨Z3337,(R Z7470 u99 99),Z3337,Z3337⟩,Z4558⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28008 ok28008)
