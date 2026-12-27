import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 1071939182068891670) (lf 57349)) (node (lf 1335331) (lf 918817895323631640) (lf 1335331) (lf 1335331)) (node (lf 127556839325832) (lf 13691240524) (lf 127556839325832) (lf 127556839325832)) (node (lf 66527500509225) (lf 8781316786604770230280) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187370117) (lf 109960223064104) (lf 891800691847757856) (lf 110511187370117)) (node (lf 102815948431523) (lf 1008918477186793548) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553901350691461298454544) (lf 8486421108292781178934) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 1071957875511640072) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 112162668904459) (lf 999900283755282474) (lf 5436088337)) (node (lf 837769598262853778) (lf 1117009263874179112) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120770585) (lf 9150666034429723279432) (lf 8120770585) (lf 8120770585)) (node (lf 3318163) (lf 855785093665898508) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 1117015860944044039) (lf 1071978769453793374) (lf 18143619751945)) (node (lf 5033746499) (lf 1080980470345105492) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1026938371241181270) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 999880487445594132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335429) (lf 3539313) (lf 8191120065332397817882) (lf 1335429)) (node (lf 55528088969251) (lf 8265123213309972791320) (lf 55528088969251) (lf 55528088969251)) (node (lf 129207314800843) (lf 136353804124246) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425608) (lf 6272586614173472079880) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 12214255627) (lf 8560036937906308562980) (lf 1155085)) (node (lf 96768634470540) (lf 1409064) (lf 96768634470540) (lf 96768634470540)) (node (lf 8043744303020015894674) (lf 1080963974583681078) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 8560289124092278980616) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1008916274136809479) (lf 999900284157935664) (lf 10403094675)) (node (lf 105015642841255) (lf 1053967664244621352) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 8634085144969901506636) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 8560289126291302236172) (lf 3326221) (lf 3326221))) (node (node (lf 828746454143238280) (lf 10470227992) (lf 1044943972181000260) (lf 828746454143238280)) (node (lf 97926090784102505085681668) (lf 1080990365949755494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808365607) (lf 1117012562812010586) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 7305631311597431685142) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 8781541976481743814682) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 125354795368488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679562) (lf 128658162139236) (lf 1679562) (lf 1679562)) (node (lf 130857655943338) (lf 6493992579054663139336) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 6346382602072256233604) (lf 14630469643) (lf 7010555472807673069606) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 15704342568) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 123157785591904) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 675616915288408076) (lf 8523800631) (lf 8523800631))) (node (node (lf 86321931657349) (lf 963886877550231636) (lf 8560199074089963962416) (lf 86321931657349)) (node (lf 136351858475160) (lf 14362706006) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025195727) (lf 9150548947436481200212) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326231) (lf 8191075026037589147668) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397525) (lf 1026915283241828376) (lf 8781650087062056714310) (lf 88521223397525)) (node (lf 127008023060679) (lf 12214845494) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526599) (lf 9150666049822886068324) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 792716002353086486) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 83571944439832) (lf 7305703374689027883040) (lf 188423)) (node (lf 57727649128485) (lf 14362574934) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893198023) (lf 954865387798429750) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090831) (lf 765686708812726280) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 16644137080) (lf 1071947978161815590) (lf 1695889)) (node (lf 11216124826914795094032) (lf 125356808634408) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167513) (lf 9150539933640156676168) (lf 5839167513) (lf 5839167513)) (node (lf 16712016057) (lf 720652911562194956) (lf 16712016057) (lf 16712016057))) (node (node (lf 100615582834835) (lf 1008923970718318603) (lf 122058139484228) (lf 100615582834835)) (node (lf 11732696719070564040734) (lf 123157785968736) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1859683) (lf 8855491114249139077204) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 855785094202769428) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 131951596797976) (lf 4228112407) (lf 4228112407)) (node (lf 7047028807) (lf 119860189937736) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 630578719991365640) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 7305766419586253045782) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3457387) (lf 7305631313796454940698) (lf 548869)) (node (lf 6644097059) (lf 8486457120597125791768) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 125358553464916) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 6124994647185017716744) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 900799099506311300) (lf 123151745089547) (lf 891800692518862880) (lf 900799099506311300)) (node (lf 129205167022243) (lf 1026937273742819412) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107603027) (lf 8265105215404137693238) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488242360368) (lf 909801896486141960) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456909) (lf 117660227526742) (lf 1071950177185071146) (lf 11879456909)) (node (lf 11437260579116744491030) (lf 1035945568885194792) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691900407449786056728) (lf 8265096220299510841420) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3547567) (lf 999900281742016524) (lf 3547567) (lf 3547567))) (node (node (lf 88520954929301) (lf 1053967664244621323) (lf 1071961172301348926) (lf 88520954929301)) (node (lf 14161600707) (lf 1008923975818674262) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 9150639020528540401750) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 5903651740395191353366) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3539315) (lf 792718202181648410) (lf 1597575)) (node (lf 125905692565667) (lf 8855446045267516456984) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478226456714) (lf 126458467762266) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076604459) (lf 7305604282303086018568) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1207006482650996746) (lf 13422878792) (lf 8560081973902582349860) (lf 1207006482650996746)) (node (lf 3288719403) (lf 123156845821992) (lf 3288719403) (lf 3288719403)) (node (lf 5704818709) (lf 109963646058568) (lf 5704818709) (lf 5704818709)) (node (lf 2023603) (lf 6272559594774731063308) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1053952273028038728) (lf 855780691592855600) (lf 12013723795)) (node (lf 135802505322663) (lf 1080990361923141672) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410617757850) (lf 8855473095452583051340) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260687) (lf 6051207677487115059220) (lf 3260687) (lf 3260687))) (node (node (lf 1270031589404983306) (lf 94568200863768) (lf 1071967769371164740) (lf 1270031589404983306)) (node (lf 1630279) (lf 12483739702) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1026943868799320160) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 8781370837496880168982) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 1044919782925271066) (lf 2483200005)) (node (lf 819750800901554310) (lf 12483657884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679500) (lf 128658296356966) (lf 1679500) (lf 1679500)) (node (lf 62129856929895) (lf 8560027915313891016712) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253969) (lf 15301640203) (lf 8560081975002093977638) (lf 253969)) (node (lf 16040452267) (lf 102266795638824) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068487) (lf 126456320475238) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 6493947545257412608012) (lf 16712130791) (lf 16712130791))) (node (node (lf 702645114753925252) (lf 1008922871206674443) (lf 1071953475720052784) (lf 702645114753925252)) (node (lf 105015911276715) (lf 15436447846) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269373654) (lf 8486511196778003169364) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277083) (lf 738671708118220820) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 94568201568280) (lf 8560289160376162697290) (lf 720662262378037388)) (node (lf 7896134315035445444742) (lf 14362820694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 1080990362862747750) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227993) (lf 8191147084731138834454) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1237127) (lf 1278087) (lf 8781442900588476366880) (lf 1237127)) (node (lf 89464347790445215167578120) (lf 15436316774) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 16040714439) (lf 1026922981836488758) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 7305703361494888349704) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 900819990092513334) (lf 8560289140584953397286) (lf 1695879)) (node (lf 131953275027628) (lf 1117002666804314152) (lf 131953275027628) (lf 131953275027628)) (node (lf 8120885321) (lf 9150548940839411433544) (lf 8120885321) (lf 8120885321)) (node (lf 1720444884563640382) (lf 7453232280287582666764) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 819738705199775878) (lf 117656804900950) (lf 108863999836230) (lf 819738705199775878)) (node (lf 12819316910) (lf 1008916279237279816) (lf 12819316910) (lf 12819316910)) (node (lf 6913024067) (lf 1117009264277127252) (lf 6913024067) (lf 6913024067)) (node (lf 3424553) (lf 1044936278552674324) (lf 3424553) (lf 3424553))) (node (node (lf 53328528793625) (lf 8412535036313332006936) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535120437257) (lf 128656283091016) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 5903624711100845686792) (lf 66527500755017) (lf 66527500755017)) (node (lf 3514795) (lf 8781505945485701529622) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 828752501724708890) (lf 548875)) (node (lf 15235063971) (lf 954846692342661144) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 136353669906516) (lf 113813212455107) (lf 113813212455107)) (node (lf 132506789404873) (lf 7010438362724686807048) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 106507) (lf 9060728872) (lf 1044923081460154400) (lf 106507)) (node (lf 8633913990596238000266) (lf 116558702559316) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698586323) (lf 981884782781349942) (lf 14698586323) (lf 14698586323)) (node (lf 16175194289) (lf 891787498379329544) (lf 16175194289) (lf 16175194289))) (node (node (lf 792721505079361672) (lf 125356808634379) (lf 999892582073499690) (lf 792721505079361672)) (node (lf 11437512784544503480342) (lf 119855223881768) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275530) (lf 8855392030659290234956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 7453376395475658784780) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349911) (lf 1080992560946429959) (lf 8781541996272953114686) (lf 101715631349911)) (node (lf 1017928978064261315) (lf 1026940573351444570) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 127558718603428) (lf 8412724223781565628506) (lf 127558718603428) (lf 127558718603428)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3424633) (lf 101165405175834) (lf 1335443)) (node (lf 1026915284114751620) (lf 1026904286380720152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 14630764634) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630361895557480490) (lf 8781343808202534502408) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112709673787525) (lf 14227767303) (lf 999900283352629284) (lf 112709673787525)) (node (lf 3154468903) (lf 13422362664) (lf 3154468903) (lf 3154468903)) (node (lf 14295908500) (lf 112162669314124) (lf 14295908500) (lf 14295908500)) (node (lf 135255098540210) (lf 5682272791614206427148) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7748434236364146507923) (lf 1117002667811340360) (lf 96762392510512) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1117024657037197352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 1080976069211586636) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 828744804740546580) (lf 3227925) (lf 3227925))) (node (node (lf 102814874558611) (lf 1026904284635398168) (lf 1044957166320730180) (lf 102814874558611)) (node (lf 98531217821732469624815622) (lf 117659958689846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777123) (lf 1035951068054077536) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375437) (lf 6494001593950499291158) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 10201686040) (lf 8560027928508030550048) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 123156846313568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 131957099724906) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574799) (lf 7010510420318724866056) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647179) (lf 15704580202) (lf 909828290939273254) (lf 647179)) (node (lf 8781505959783715651750) (lf 1008906378532012072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999917328870719638) (lf 8265060189303468556360) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 1080980466318344203) (lf 909831590682116158) (lf 954848892909928580)) (node (lf 104466155454634) (lf 1409150) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843297) (lf 8486529211176512684116) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 8560036929110215540756) (lf 3277089) (lf 3277089))) (node (node (lf 87971467526284) (lf 112160387203096) (lf 1071978764487606352) (lf 87971467526284)) (node (lf 8486466157489704943750) (lf 15436562534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8781695141208057757862) (lf 1117021358905032810) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359067) (lf 101165136642070) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134925950981) (lf 123155772399712) (lf 909828290536620064) (lf 40134925950981)) (node (lf 1400875) (lf 1278078) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 8412616117599299239990) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 8781442887394336833544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957193) (lf 1026920777309929483) (lf 7010555475006696325162) (lf 1140957193)) (node (lf 1466419) (lf 1080976068271767592) (lf 1466419) (lf 1466419)) (node (lf 8120967253) (lf 8412724213885960978504) (lf 8120967253) (lf 8120967253)) (node (lf 2040033) (lf 7010528436916257636364) (lf 2040033) (lf 2040033))) (node (node (lf 963870385950048390) (lf 1026940568519524363) (lf 111063023091786) (lf 963870385950048390)) (node (lf 516129) (lf 1008918478260535372) (lf 516129) (lf 516129)) (node (lf 15369789603) (lf 8412724221582542372950) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 8560145015501272629268) (lf 3244331) (lf 3244331))) (node (node (lf 123705863938201) (lf 8265042148516679974936) (lf 123705863938201) (lf 123705863938201)) (node (lf 7047094345) (lf 116561923440716) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 6493920521460625080328) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457381) (lf 999881586957123606) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 828755800259641370) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 8634040080386325397528) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 125358687682646) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835899593) (lf 675614716265152520) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155211) (lf 109962706092043) (lf 8781695102167609573408) (lf 1155211)) (node (lf 95119232770189) (lf 1117015863360159840) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 1026920779055136822) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 8560199052099731406856) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 12483354750) (lf 101166881472560) (lf 1812127763)) (node (lf 105015777091735) (lf 1080987063388209192) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 8412679180088710447180) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 909804095912099852) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 131949851967499) (lf 1071961172301447230) (lf 101715094446217)) (node (lf 55530505183301) (lf 1035951071141085280) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 9150621008329054142554) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 6493974572352735019030) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 3187075) (lf 84667764604954) (lf 1089541)) (node (lf 1368103) (lf 1277992) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 131956428636256) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411765419) (lf 828750301493461000) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 14362402902) (lf 8560145024297365651492) (lf 95118293049477)) (node (lf 7449468967) (lf 14630469672) (lf 7449468967) (lf 7449468967)) (node (lf 5839151175) (lf 1008923976758198358) (lf 5839151175) (lf 5839151175)) (node (lf 8121147479) (lf 6493929530858903093260) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243039678253408274) (lf 1008918473160097803) (lf 891809488611885104) (lf 1243039678253408274)) (node (lf 9076653868811560468630) (lf 1523884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664186958) (lf 8412679184486756958292) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3211543) (lf 8559964871516177481748) (lf 3211543) (lf 3211543))) (node (node (lf 837755303000948874) (lf 900814493675225112) (lf 999907975236288582) (lf 837755303000948874)) (node (lf 118210990497987) (lf 126456051843126) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407277777095) (lf 1080987064327864416) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 765694405394120726) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 963853892201398296) (lf 8560036935707285307424) (lf 11074183301)) (node (lf 26940786663433) (lf 1523868) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 16107159664) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 8560036922513145774088) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81605370723245044590002182) (lf 16107266160) (lf 1071957877524906022) (lf 81605370723245044590002182)) (node (lf 7583703087) (lf 112162668904488) (lf 7583703087) (lf 7583703087)) (node (lf 9076798001593970114710) (lf 7896161336625625464904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147497) (lf 6493974566855176880140) (lf 8121147497) (lf 8121147497))) (node (node (lf 84023517438318590189256710) (lf 116556688949259) (lf 1071961177267748926) (lf 84023517438318590189256710)) (node (lf 855786745484361882) (lf 1008906383632629814) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510223393) (lf 1026937271729553492) (lf 6510223393) (lf 6510223393)) (node (lf 3227941) (lf 792714903646765076) (lf 3227941) (lf 3227941))) (node (node (lf 6375612447) (lf 123155503644696) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 1523838) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 6124949611188743929864) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 999900282413105174) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605864921497911300) (lf 11543052299) (lf 1071957877122252832) (lf 79791760605864921497911300)) (node (lf 10994736874783047434250) (lf 125356809093220) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843418129) (lf 9150485880549023481910) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 909828288926007304) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 1080963973643681803) (lf 855785095679164458) (lf 2214731785)) (node (lf 12282388643) (lf 1026937269984591912) (lf 12282388643) (lf 12282388643)) (node (lf 8120868889) (lf 1008916276150272072) (lf 8120868889) (lf 8120868889)) (node (lf 3187075) (lf 828759097855049740) (lf 3187075) (lf 3187075))) (node (node (lf 1677910037) (lf 119855223881739) (lf 122058139484240) (lf 1677910037)) (node (lf 1597507) (lf 981901278542774356) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 9150593984532266614870) (lf 15772442819) (lf 15772442819)) (node (lf 3178801) (lf 891794095449096212) (lf 3178801) (lf 3178801))) (node (node (lf 1008894837687255184) (lf 7822338305145354944536) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 128106595147913) (lf 125358016593996) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731139051561) (lf 7305577260705321746440) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424615) (lf 8781541974282720559126) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 8781695096670051434518) (lf 90117)) (node (lf 2617548835) (lf 7896161310237346398232) (lf 2617548835) (lf 2617548835)) (node (lf 127556839325832) (lf 117661971955796) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807751488355205487820872) (lf 5682272789415183171592) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 110511187435657) (lf 117656804573224) (lf 87966299488288) (lf 110511187435657)) (node (lf 129204227498147) (lf 1080976071224852556) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553901350691461164236816) (lf 9150503894947532996662) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792662138960) (lf 855758701360300040) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5436219409) (lf 112162669420620) (lf 1044936280029069354) (lf 5436219409)) (node (lf 1499191) (lf 116556688949288) (lf 1499191) (lf 1499191)) (node (lf 12691792315561036808216) (lf 1117002667207360584) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3326211) (lf 101164465553420) (lf 3326211) (lf 3326211))) (node (node (lf 2214797333) (lf 1117015861950873696) (lf 1071984267011932264) (lf 2214797333)) (node (lf 5570617411) (lf 1117009267364134996) (lf 5570617411) (lf 5570617411)) (node (lf 1603338648727339076) (lf 9150621006130030886998) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424567) (lf 1044916484390387732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597573) (lf 3359091) (lf 8781415875692177211418) (lf 1597573)) (node (lf 55528088969221) (lf 8412697165899917639704) (lf 55528088969221) (lf 55528088969221)) (node (lf 129207314768067) (lf 14362329174) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117024664621465800) (lf 6493947543058389352456) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1206973497100812292) (lf 1523847) (lf 8781397866791225835556) (lf 1206973497100812292)) (node (lf 95119165653132) (lf 116559775957032) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 1116992771602710582) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 8781695088973470040072) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 1008916276754251848) (lf 1044936280431722544) (lf 12013707411)) (node (lf 105015642841239) (lf 1080989262411497512) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244874) (lf 8855446073854818779212) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162383) (lf 8781650055176219508748) (lf 3162383) (lf 3162383))) (node (node (lf 828750302635278472) (lf 954848893110747160) (lf 1071965570347876420) (lf 828750302635278472)) (node (lf 97926681079912863791333380) (lf 1080992564973011050) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 56631493189671) (lf 8486529217773582450784) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260743) (lf 720658409120333846) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 909811792493494298) (lf 1409392645)) (node (lf 100617059360931) (lf 126454307012648) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758972044) (lf 131956697071716) (lf 13758972044) (lf 13758972044)) (node (lf 129207784521898) (lf 828752500516749320) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7526974222789667537028) (lf 14630871130) (lf 792724798446108710) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 16107044904) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631495) (lf 1080989267377651812) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 8781325796003048243212) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525703317) (lf 963886874261880843) (lf 8781560002974881234992) (lf 117108525703317)) (node (lf 136351858475160) (lf 14631141466) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025162959) (lf 963886876946251860) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162395) (lf 8560009907512451268628) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 1035922482496585752) (lf 999910174259544138) (lf 88521223397517)) (node (lf 118211393151171) (lf 13423296584) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143526567) (lf 9150639029324633423974) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 7305703369191469744150) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 83571339624459) (lf 792721500716531744) (lf 319495)) (node (lf 57727112224777) (lf 14631010394) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972619) (lf 963872587053187126) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090799) (lf 828759097586614280) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433739) (lf 1106046) (lf 891803991053746214) (lf 1433739)) (node (lf 132503030849709) (lf 131953878499368) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510272585) (lf 954873080621727816) (lf 6510272585) (lf 6510272585)) (node (lf 136905708339384) (lf 8191075021639542636556) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 118207768879251) (lf 1053959967663112203) (lf 127555697705028) (lf 118207768879251)) (node (lf 105015911309487) (lf 12483657854) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 1053958869493825620) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 101165002424340) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (node (lf 4899528713) (lf 123158724870216) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642343) (lf 8781280757807751200776) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342687) (lf 855766397941694486) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 155655) (lf 3506539) (lf 720660608143589402) (lf 155655)) (node (lf 11208532131) (lf 8634031073187070640152) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 126458065109076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 6272568599774962565128) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 900803497552822404) (lf 125351036780555) (lf 8781541979780278698016) (lf 900803497552822404)) (node (lf 6862972516324592599178) (lf 1035944472997576788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107619411) (lf 8634040096878999814198) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792259289136) (lf 74772159954952) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10805715081) (lf 117660227559510) (lf 8781541985277836836906) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 117656200593448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449651839000) (lf 8412670172889455689804) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3178761) (lf 1044936278015803404) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 1080989262411497483) (lf 7453376422963449479230) (lf 84122774184073)) (node (lf 15235342531) (lf 1080981569856733270) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727093284) (lf 9150666042126304673878) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408193) (lf 6272586621870053474326) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3252619) (lf 855785094605422618) (lf 1204363)) (node (lf 125905692565637) (lf 9150593950447406153752) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058123378647646346) (lf 128657491050586) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630363545429098570) (lf 7453178234893030866952) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1207006482449645572) (lf 13422911560) (lf 855785095276511268) (lf 1207006482449645572)) (node (lf 3288719399) (lf 11543756840) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 954875283671515212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1053952271081603083) (lf 8560145030894435418160) (lf 14161207443)) (node (lf 135802505322647) (lf 1117019159478976552) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 1035940072937799756) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 6124994653782087483412) (lf 3326223) (lf 3326223))) (node (node (lf 1270064574955216906) (lf 10200875032) (lf 122052099571780) (lf 1270064574955216906)) (node (lf 56630687899719) (lf 109963377180726) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 8634112177562782056544) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 6125057705276382412822) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 1071941381092147226) (lf 4630683653)) (node (lf 1035923583015338118) (lf 109962706780232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 131956831289446) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 8781388844198808289288) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647185) (lf 15436144742) (lf 855785095410728998) (lf 647185)) (node (lf 12819226791) (lf 954863182198259752) (lf 12819226791) (lf 12819226791)) (node (lf 122609976533143) (lf 136351925125240) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 828747003226963980) (lf 16712130775) (lf 16712130775))) (node (node (lf 7822122132367603810436) (lf 1026937269984591883) (lf 8781695110963702595632) (lf 7822122132367603810436)) (node (lf 105015911276699) (lf 15704883306) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373646) (lf 8855446078252865290324) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178785) (lf 6494001592850987663380) (lf 3178785) (lf 3178785))) (node (node (lf 87971467575444) (lf 100065759117336) (lf 8781650089261079969866) (lf 87971467575444)) (node (lf 8486430125394151096454) (lf 14631256154) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 1117019159881777254) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277145) (lf 8560081966206000955414) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1368199) (lf 1277963) (lf 855785095008075808) (lf 1368199)) (node (lf 10920940888539839889416) (lf 15704752234) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16040845519) (lf 1035930181091246134) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 792708306576998408) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695919) (lf 918834384642424843) (lf 8781650069469870669862) (lf 1695919)) (node (lf 1080961229026328720) (lf 963882476215304232) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839069209) (lf 963880279876485192) (lf 5839069209) (lf 5839069209)) (node (lf 1720444884563509310) (lf 747674509326467084) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 963853893275631750) (lf 117656200593419) (lf 999907981276201030) (lf 963853893275631750)) (node (lf 12819284142) (lf 1035937877001551944) (lf 12819284142) (lf 12819284142)) (node (lf 15504023779) (lf 8412697199984778100822) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 1071957876316946452) (lf 3457321) (lf 3457321))) (node (node (lf 6509830169) (lf 7527172385566955733016) (lf 6509830169) (lf 6509830169)) (node (lf 7047028805) (lf 131954818023496) (lf 7047028805) (lf 7047028805)) (node (lf 66527500754985) (lf 6051198663690790535176) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375461) (lf 891795194289618966) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 828753601236353050) (lf 286739)) (node (lf 11476983971) (lf 8043744270026546003992) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 14228111444) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835915977) (lf 675614715459846152) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 221195) (lf 8456044555) (lf 1071944679627030560) (lf 221195)) (node (lf 8633913991695749628042) (lf 1008923974744932438) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916739) (lf 8486511180285328752694) (lf 14295916739) (lf 14295916739)) (node (lf 16175145137) (lf 8191246156226359771144) (lf 16175145137) (lf 16175145137))) (node (node (lf 1204243) (lf 128655343566859) (lf 1044928579018293290) (lf 1204243)) (node (lf 101717107957927) (lf 1026943867054456872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 891789697402585100) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462601) (lf 1080992560946429963) (lf 909831583702794302) (lf 101715094462601)) (node (lf 55530236715075) (lf 1053962171115716698) (lf 55530236715075) (lf 55530236715075)) (node (lf 127558718603428) (lf 8855446081551400173658) (lf 127558718603428) (lf 127558718603428)) (node (lf 3178821) (lf 7453178242589612261398) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3449251) (lf 999900282681540634) (lf 1597587)) (node (lf 125355399856260) (lf 1053925884144992280) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 125359358771296) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 6051252706886319079432) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 95118293082253) (lf 14228185172) (lf 1044936279626416164) (lf 95118293082253)) (node (lf 4228243499) (lf 13690830888) (lf 4228243499) (lf 4228243499)) (node (lf 14295908500) (lf 963886880972783700) (lf 14295908500) (lf 14295908500)) (node (lf 2023543) (lf 5903633720499123699724) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 109960223506504) (lf 999895880608284720) (lf 1220629)) (node (lf 9076653869361651925142) (lf 131949851967528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 1117004866230616140) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 7010438369321756573716) (lf 3277077) (lf 3277077))) (node (node (lf 120407060603027) (lf 1035911484024356888) (lf 1071978764487606340) (lf 120407060603027)) (node (lf 98531217821735768226848774) (lf 119858981978166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 8855491120846208843872) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391821) (lf 828753600967917590) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 102264783069208) (lf 6494001599448057430048) (lf 11074084997)) (node (lf 26940786663461) (lf 125355869569124) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 136355146301546) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 7305658325498614562824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385055) (lf 15704612970) (lf 101166210482214) (lf 385055)) (node (lf 1450033) (lf 1026920777309929512) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 8412634141893413404744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 693631313797922828) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848893111279748) (lf 1117009264881107028) (lf 104465953325118) (lf 954848893111279748)) (node (lf 104466155454618) (lf 102266796605494) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510338129) (lf 8634103163766457532500) (lf 6510338129) (lf 6510338129)) (node (lf 3326241) (lf 828759098391920660) (lf 3326241) (lf 3326241))) (node (node (lf 2214846491) (lf 116558433779736) (lf 1071984262045827152) (lf 2214846491)) (node (lf 1646665) (lf 15704997994) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 1117024657439916144) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391835) (lf 891813891356016662) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926016521) (lf 125354795368459) (lf 101165807829024) (lf 40134926016521)) (node (lf 1342097980609806346) (lf 954863187030343734) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 53331750395977) (lf 8486403093894271664182) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913600174) (lf 855785093397463048) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 7305703380186586021930) (lf 2214731789)) (node (lf 3691405347) (lf 1117004865827602472) (lf 3691405347) (lf 3691405347)) (node (lf 6510256153) (lf 8486511190180933402696) (lf 6510256153) (lf 6510256153)) (node (lf 1974497) (lf 7453250294686092181516) (lf 1974497) (lf 1974497))) (node (node (lf 1253401) (lf 1053962166686400523) (lf 999910180299456586) (lf 1253401)) (node (lf 4228259873) (lf 1053954474534322252) (lf 4228259873) (lf 4228259873)) (node (lf 15772475619) (lf 8486511197877514797142) (lf 15772475619) (lf 15772475619)) (node (lf 3260715) (lf 8781505944386189901844) (lf 3260715) (lf 3260715))) (node (node (lf 123705863938193) (lf 8633977029991542095896) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436416009) (lf 117661435084876) (lf 5436416009) (lf 5436416009)) (node (lf 62129454227497) (lf 828743704423596040) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506533) (lf 1071939182068793366) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 7305676349792728727578) (lf 1106053)) (node (lf 15235113123) (lf 8855401009271242670104) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 126458199326806) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803273) (lf 8559964864919107715080) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1269899) (lf 116559775957003) (lf 6494001601647080685604) (lf 1269899)) (node (lf 97318390243469) (lf 123155772325984) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 8855473083357955145782) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 999873890375827464) (lf 974899) (lf 974899))) (node (node (lf 3422773267) (lf 918844280247222283) (lf 891813893100847152) (lf 3422773267)) (node (lf 135802505339063) (lf 1117015860944044072) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 8855401037858544992332) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 8191264172823892541452) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349897) (lf 136348502573176) (lf 8560289153779092930622) (lf 101715631349897)) (node (lf 55531042054213) (lf 1080987067414872160) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 1035947769519194202) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342661) (lf 828750302432985110) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3219847) (lf 1044919782925172762) (lf 872488965)) (node (lf 56628540153895) (lf 100066027552808) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104460) (lf 136354475212896) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129207851638955) (lf 720650712538939400) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112710479093893) (lf 14362001419) (lf 8781695104366632828964) (lf 112710479093893)) (node (lf 7449600047) (lf 15033172008) (lf 7449600047) (lf 7449600047)) (node (lf 6376054855) (lf 1080981570796257366) (lf 6376054855) (lf 6376054855)) (node (lf 8121147447) (lf 675616914483101708) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657363) (lf 1053954470104891403) (lf 8191246178216592326704) (lf 86321931657363)) (node (lf 136901614297241) (lf 13423181896) (lf 136901614297241) (lf 136901614297241)) (node (lf 105784551419033653416149022) (lf 8486466160781729382484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 8781325800401094754324) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 954857689203769368) (lf 1044943972181082182) (lf 981870491076804746)) (node (lf 127007083520195) (lf 128655075131446) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 1117015861346893920) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 8781415873493153955862) (lf 3211601) (lf 3211601)))) (node (node (node (lf 738671712145571973) (lf 1008889885857349639) (lf 828759099197227040) (lf 738671712145571973)) (node (lf 57727649128487) (lf 13423050824) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989319) (lf 16644030584) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 8781397851398063046664) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 16643981319) (lf 855775194034716710) (lf 1187979)) (node (lf 3288670225) (lf 116560715481128) (lf 3288670225) (lf 3288670225)) (node (lf 6510272597) (lf 8265096218100487585864) (lf 6510272597) (lf 6510272597)) (node (lf 206716307161192) (lf 828750301761896460) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84023517546404981246148614) (lf 981902375571374166) (lf 108863999754308) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 1053942379906416694) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 8634112170965712289876) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162407) (lf 8191147083631627206676) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 125354526933016) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 112163608428616) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243941) (lf 6493884492663606050824) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162463) (lf 1044936278686892054) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79791760605869319544422404) (lf 1105960) (lf 855771895499833376) (lf 79791760605869319544422404)) (node (lf 96218878664867) (lf 136351925371000) (lf 96218878664867) (lf 96218878664867)) (node (lf 62128917192777) (lf 900819989488533558) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 101164197216264) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473609) (lf 100064618856502) (lf 101166478819370) (lf 3288473609)) (node (lf 12282388627) (lf 1035944469373550632) (lf 12282388627) (lf 12282388627)) (node (lf 8120967241) (lf 8855464086054305038408) (lf 8120967241) (lf 8120967241)) (node (lf 3195139) (lf 7010555458514021908492) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 1026943867054456843) (lf 127555697705040) (lf 18143619768329)) (node (lf 4765294659) (lf 1008922876307046484) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 1008923972731666518) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 8781541973183208931348) (lf 3309873) (lf 3309873))) (node (node (lf 123156108116120) (lf 7896125281440327368728) (lf 123156108116120) (lf 123156108116120)) (node (lf 15570903238) (lf 126457528238156) (lf 15570903238) (lf 15570903238)) (node (lf 66528037642313) (lf 7453151213295266594824) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457383) (lf 909809593470238742) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 6493974574551758274586) (lf 155653)) (node (lf 2885984291) (lf 8043735262827291246616) (lf 2885984291) (lf 2885984291)) (node (lf 15570903176) (lf 119860995244116) (lf 15570903176) (lf 15570903176)) (node (lf 108807456308923179341512744) (lf 5903633718300100444168) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 684626317392527492) (lf 123151745089543) (lf 999887084515262496) (lf 684626317392527492)) (node (lf 129205167038635) (lf 112160656048204) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 8486457137089800208438) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138928) (lf 8560145008904202862600) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9731940489) (lf 116560715898964) (lf 8781505956480817807402) (lf 9731940489)) (node (lf 30239992635415) (lf 1008923970718318632) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449786155032) (lf 7896161338824648720460) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3449251) (lf 909828289194442764) (lf 3449251) (lf 3449251))) (node (node (lf 1677893641) (lf 123154363039840) (lf 891817184522174526) (lf 1677893641)) (node (lf 5570650179) (lf 116559776301140) (lf 5570650179) (lf 5570650179)) (node (lf 1603338648727339044) (lf 1035945570495938646) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522871) (lf 1071938082557263892) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3391859) (lf 7305703371390492999706) (lf 1204359)) (node (lf 1315073083908046852) (lf 981868290106933272) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8043708269824413548682) (lf 123159932829786) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621449416) (lf 828747002958528520) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9887797105876965343236) (lf 1523723) (lf 828759099465662500) (lf 9887797105876965343236)) (node (lf 96768634421388) (lf 117659287601192) (lf 96768634421388) (lf 96768634421388)) (node (lf 5704933445) (lf 918844287629230152) (lf 5704933445) (lf 5704933445)) (node (lf 2023651) (lf 5534689831825006821388) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1008916274136809483) (lf 1071957878195994672) (lf 14161191059)) (node (lf 100617327796375) (lf 1117018059967332392) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244826) (lf 9150593979034708475980) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211535) (lf 5682272796012252938260) (lf 3211535) (lf 3211535))) (node (node (lf 828750302635262088) (lf 1116978479696379928) (lf 111056043720772) (lf 828750302635262088)) (node (lf 97926681115941660810297348) (lf 1117021361992040554) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65428391780423) (lf 8855464099248444571744) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293511) (lf 8191075027137100775446) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 8781559990880253329434) (lf 2483134469)) (node (lf 127005875298467) (lf 136349911810088) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758972044) (lf 136354743648356) (lf 13758972044) (lf 13758972044)) (node (lf 1071985919098699946) (lf 7305649318299359805448) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046280383705464964) (lf 15033491552) (lf 7453277330577507614758) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 16643981352) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631447) (lf 125356808847460) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 6125012663782550487052) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235077) (lf 981901273039798283) (lf 999895880608383024) (lf 117108257235077)) (node (lf 136351858475160) (lf 15033794656) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245099727) (lf 981901275455766612) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195163) (lf 8781370836397368541204) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 1080958478770372632) (lf 1044946171204337738) (lf 86322065875085)) (node (lf 127008023044291) (lf 13691732044) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 1053968765098475622) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 7453277321781414592534) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 83572212875288) (lf 8191147090228696973344) (lf 581639)) (node (lf 57727649128457) (lf 15033663584) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714443) (lf 981886985562701878) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 7010555456314998652936) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695883) (lf 1032203) (lf 8191246172719034187814) (lf 1695883)) (node (lf 132503030833297) (lf 12483280936) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120967255) (lf 8043744296414825070664) (lf 8120967255) (lf 8120967255)) (node (lf 69826438225983) (lf 8781370831999322030092) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118209782161559) (lf 1080981565829988363) (lf 130854232637508) (lf 118209782161559)) (node (lf 105015844192430) (lf 954873083708735560) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181475939) (lf 9150666041026793046100) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 101165002522644) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 10201579544) (lf 6375858207) (lf 6375858207)) (node (lf 5436416069) (lf 125357748158536) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 5534689829625983565832) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408225) (lf 8191210135125922136086) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3162479) (lf 8191075029336124031002) (lf 155659)) (node (lf 11476967587) (lf 8855392002071987912728) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 128657088397396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608659657) (lf 6493929528659879837704) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 900803498022609030) (lf 131950455947304) (lf 909815091028377632) (lf 900803498022609030)) (node (lf 8633859947400709554314) (lf 1080980469271363668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107586579) (lf 9150548930943806783542) (lf 6107586579) (lf 6107586579)) (node (lf 16175194345) (lf 999873890375729160) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879456905) (lf 119859250413579) (lf 909820588586516522) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 1035947767908483112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 8486457149184428113996) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7453340366678639755276) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 125352782102539) (lf 891817185193279550) (lf 101715094462613)) (node (lf 14161633475) (lf 1117010366875762774) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 1080981566769725526) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473729) (lf 6493947550754970746902) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3375481) (lf 101165405077530) (lf 1335435)) (node (lf 94569074278532) (lf 1008889887871205400) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634058124478159274122) (lf 131956025983066) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098538) (lf 693629114774667272) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 86321394720901) (lf 13691314252) (lf 891813892295540772) (lf 86321394720901)) (node (lf 4228259887) (lf 12214255656) (lf 4228259887) (lf 4228259887)) (node (lf 1745106) (lf 981896881435787340) (lf 1745106) (lf 1745106)) (node (lf 1859763) (lf 666609716033650700) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1080973869248479239) (lf 8781505959779352690736) (lf 12013756563)) (node (lf 135801968320663) (lf 1080992560946429992) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 8855491109851092566092) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 6272568606372032331796) (lf 3178773) (lf 3178773))) (node (node (lf 1270064574753816586) (lf 954846689523728408) (lf 127550328799300) (lf 1270064574753816586)) (node (lf 98530627489893313900199942) (lf 112162400469046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214755541699262988326) (lf 8855473106447699329120) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244363) (lf 6493992586751244533782) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 10200743943) (lf 6125057710773940551712) (lf 4630814725)) (node (lf 1035927981061849222) (lf 112161730035788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 136354877866086) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 6494001586253917896712) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253963) (lf 15435874315) (lf 101166210383910) (lf 253963)) (node (lf 16040452263) (lf 963870381587218472) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 7822338331533634011208) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 693631312992616460) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848893111279762) (lf 1035944471856726100) (lf 104465953226814) (lf 954848893111279762)) (node (lf 105015911211163) (lf 16107536496) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269340878) (lf 9150593983432754987092) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211553) (lf 828753600833699860) (lf 3211553) (lf 3211553))) (node (node (lf 87971467575436) (lf 12483493912) (lf 8781695125257353756746) (lf 87971467575436)) (node (lf 8486466154191170060422) (lf 15033909344) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 9150666053121420951658) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293529) (lf 8781442895090918227990) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1630343) (lf 1278091) (lf 101165807730720) (lf 1630343)) (node (lf 10920940892388331929608) (lf 16107405424) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1071978770998051014) (lf 1080966177365033014) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080995317913796814) (lf 8191147077034557440008) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927837190414745734) (lf 963870381587218443) (lf 8781695105466144456742) (lf 927837190414745734)) (node (lf 131953275027600) (lf 1008918473160097832) (lf 131953275027600) (lf 131953275027600)) (node (lf 8120885273) (lf 8265123239698251857992) (lf 8120885273) (lf 8120885273)) (node (lf 1720444884026638398) (lf 8191102043237306908684) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7896026202252887867526) (lf 117657073336406) (lf 1044943977549987910) (lf 7896026202252887867526)) (node (lf 105015844192430) (lf 109962706534472) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772459235) (lf 8855419057754612645974) (lf 15772459235) (lf 15772459235)) (node (lf 3162411) (lf 7305766418486741418004) (lf 3162411) (lf 3162411))) (node (node (lf 10625756950164884619280) (lf 7822320290746845429784) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4899512329) (lf 136352864600136) (lf 4899512329) (lf 4899512329)) (node (lf 57731273269289) (lf 6124985639985762959368) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391845) (lf 909809593067536406) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3375473) (lf 7453232287984164061210) (lf 548883)) (node (lf 12013854883) (lf 8265105198911463276568) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 119861129461846) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803301) (lf 7305586267904576503816) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 352267) (lf 1409159) (lf 8560289137286418513952) (lf 352267)) (node (lf 97318390292645) (lf 1008926173768187994) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 8486529194683838267446) (lf 14295916691) (lf 14295916691)) (node (lf 132507124957360) (lf 8560181037701221892104) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1543675923) (lf 131953878499339) (lf 8560289142783976652842) (lf 1543675923)) (node (lf 101717107957911) (lf 1035951066443415592) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224209946) (lf 954875279644983372) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 8191246158425383026700) (lf 3326217) (lf 3326217))) (node (node (lf 88520954912905) (lf 128651317035019) (lf 999903577189777470) (lf 88520954912905)) (node (lf 55530505150531) (lf 1080983768879988826) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369781412) (lf 9150593986731289870426) (lf 15369781412) (lf 15369781412)) (node (lf 3195205) (lf 693636811356061718) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3473785) (lf 1044936278955327514) (lf 1597603)) (node (lf 1026915284114751620) (lf 9150666008041444212760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 126458870415456) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962059) (lf 6125039683181291503624) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479126669) (lf 14227767307) (lf 1071957877390688292) (lf 112710479126669)) (node (lf 7449468971) (lf 14227767336) (lf 7449468971) (lf 7449468971)) (node (lf 1745044) (lf 1080980471284629588) (lf 1745044) (lf 1745044)) (node (lf 8523817079) (lf 6124994649384040972300) (lf 8523817079) (lf 8523817079))) (node (node (lf 1243006692703223812) (lf 109959619084299) (lf 1044931877553078320) (lf 1243006692703223812)) (node (lf 9076626847213796245654) (lf 136347898544168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 8043744303011894837332) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326229) (lf 675621312529612820) (lf 3326229) (lf 3326229))) (node (node (lf 120409073885339) (lf 11543969816) (lf 909835981749305414) (lf 120409073885339)) (node (lf 98531217821735768159698950) (lf 123157516910646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 9150639026026098540640) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457357) (lf 747680006884605974) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 900803497418096664) (lf 828753601639006240) (lf 10000375941)) (node (lf 22542605918217) (lf 136350985846904) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 15704506474) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 7453232278088559411208) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 16107233392) (lf 999900283486847014) (lf 647199)) (node (lf 3288719401) (lf 1035927976698888232) (lf 3288719401) (lf 3288719401)) (node (lf 1108003719927611542) (lf 8855355999663247949896) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1117028512710705334) (lf 8191048000041778364428) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1237015) (lf 116556688949255) (lf 999903583229689918) (lf 1237015)) (node (lf 104466155389082) (lf 900819992575541302) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510338081) (lf 8855464092651374805076) (lf 6510338081) (lf 6510338081)) (node (lf 3178789) (lf 7010555462912068419604) (lf 3178789) (lf 3178789))) (node (node (lf 2214846487) (lf 117657945423896) (lf 8781695136252470034526) (lf 2214846487)) (node (lf 44535120453701) (lf 16107651184) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 5534653800828964536328) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440987) (lf 909828289865531414) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79790579942186610048679940) (lf 136349911933048) (lf 999900283084193824) (lf 79790579942186610048679940)) (node (lf 10994736874783047434250) (lf 1116992773615976502) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843418185) (lf 8633977046484216512566) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317645164718) (lf 101164197117960) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473613) (lf 1053942375476805643) (lf 8560081977201117233194) (lf 3288473613)) (node (lf 3691405331) (lf 963886874261880872) (lf 3691405331) (lf 3691405331)) (node (lf 8120868937) (lf 8634085142770878251080) (lf 8120868937) (lf 8120868937)) (node (lf 16644964576) (lf 8191120057635816423436) (lf 16644964576) (lf 16644964576))) (node (node (lf 18143619768341) (lf 1080983764853276683) (lf 1044946176573243466) (lf 18143619768341)) (node (lf 401441) (lf 1080976072298594380) (lf 401441) (lf 401441)) (node (lf 15504007363) (lf 8634085150467459645526) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 891794094777991188) (lf 3309867) (lf 3309867))) (node (node (lf 123705863905425) (lf 9150485864056349065240) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874249) (lf 119860458373196) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 7010429355525432049672) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359079) (lf 7453376400973216923670) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 7453250302382673575962) (lf 1138821)) (node (lf 8338730055520019054755) (lf 9150548914451132366872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 128657222615126) (lf 120410416439491) (lf 120410416439491)) (node (lf 1117024664621465828) (lf 6051225685288554807304) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1400971) (lf 125355869110283) (lf 828753601907441700) (lf 1400971)) (node (lf 792728653582860428) (lf 1035953269090599012) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 1035927978309894198) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 1044909887320621064) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 954873081225707592) (lf 909828291610361904) (lf 5570256915)) (node (lf 101717107859607) (lf 123153758814248) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 9150548943038434689100) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 8781559983183671934988) (lf 3260685) (lf 3260685))) (node (node (lf 720660063086346376) (lf 85772107841560) (lf 8781695118660283990078) (lf 720660063086346376)) (node (lf 55531042086981) (lf 125355869323364) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 9150666044325327929434) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 7010483406417541988374) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 891797393983979546) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 116558702215208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495237412451287052) (lf 15033417824) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857656139978) (lf 8560009900915381501960) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112711552835717) (lf 14362435670) (lf 828755801064947750) (lf 112711552835717)) (node (lf 11879702699) (lf 15301640232) (lf 11879702699) (lf 11879702699)) (node (lf 6376054807) (lf 117660227453014) (lf 6376054807) (lf 6376054807)) (node (lf 8523800679) (lf 7305586270103599759372) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108257235091) (lf 1080976068271767563) (lf 8781541988576371720240) (lf 117108257235091)) (node (lf 12416630936) (lf 13691617356) (lf 12416630936) (lf 12416630936)) (node (lf 105785658228184424395685918) (lf 8634040113371674230868) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277079) (lf 828750302298767380) (lf 3277079) (lf 3277079))) (node (node (lf 981886983818403978) (lf 963864888458526744) (lf 1071965570347958342) (lf 981886983818403978)) (node (lf 118211393167559) (lf 131953610063926) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805324288199) (lf 8855473108646722584676) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244369) (lf 828759098526138390) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 1008889888475185176) (lf 7010555469509138186272) (lf 1105927)) (node (lf 57727112241161) (lf 13691486284) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 900822192269885494) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 6494019600652427411464) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187975) (lf 16644104312) (lf 8560145025396877279270) (lf 1187975)) (node (lf 7583703081) (lf 117660227125288) (lf 7583703081) (lf 7583703081)) (node (lf 5839167561) (lf 8412670170690432434248) (lf 5839167561) (lf 5839167561)) (node (lf 16712130793) (lf 7305631306099873546252) (lf 16712130793) (lf 16712130793))) (node (node (lf 84023517546408279848181766) (lf 1008923970718318599) (lf 111063023042628) (lf 84023517546408279848181766)) (node (lf 8523341879) (lf 109963646435400) (lf 8523341879) (lf 8523341879)) (node (lf 15101321377) (lf 8855473099850629562452) (lf 15101321377) (lf 15101321377)) (node (lf 3211559) (lf 8560081965106489327636) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 126454038577176) (lf 4228112411) (lf 4228112411)) (node (lf 5436416071) (lf 116561655005256) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 7305541231908302716936) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244383) (lf 1071957876451164182) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79791760605869320014209030) (lf 100064618266664) (lf 8191210140623480274976) (lf 79791760605869320014209030)) (node (lf 102816082665643) (lf 954873082634993736) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553310987325458780586000) (lf 7822338321638029361206) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913457) (lf 999900281473581064) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957257) (lf 100064014286859) (lf 891813892698193962) (lf 5435957257)) (node (lf 12550824099) (lf 1053958868151468072) (lf 12550824099) (lf 12550824099)) (node (lf 6510157849) (lf 9150611991234194735176) (lf 6510157849) (lf 6510157849)) (node (lf 3227907) (lf 7305703363693911605260) (lf 3227907) (lf 3227907))) (node (node (lf 2214797335) (lf 1053965465221333003) (lf 130854232637520) (lf 2214797335)) (node (lf 5033730115) (lf 1026937274816561236) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 8486529212276024311894) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326257) (lf 909808493958610964) (lf 3326257) (lf 3326257))) (node (node (lf 123156108116112) (lf 8412634115505134338072) (lf 123156108116112) (lf 123156108116112)) (node (lf 13490503816) (lf 131955086458956) (lf 13490503816) (lf 13490503816)) (node (lf 66528037642281) (lf 666607517010395144) (lf 66528037642281) (lf 66528037642281)) (node (lf 3228009) (lf 8781559988681230073878) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 7010483408616565243930) (lf 286725)) (node (lf 2886000675) (lf 8265096191712208519192) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 6051207670890045292552) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379382255801213173892) (lf 123154362794024) (lf 1071944679626932256) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 1008922875233304660) (lf 129205167055019) (lf 129205167055019)) (node (lf 5839167571) (lf 954863185017077814) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792661942320) (lf 891787497708224520) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715085) (lf 116560715481099) (lf 891806189405896746) (lf 10805715085)) (node (lf 34638307581975) (lf 1026938369496236072) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900401952093700120) (lf 8043735291414593568844) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3482023) (lf 101164465651724) (lf 3482023) (lf 3482023))) (node (node (lf 2214797321) (lf 123153758814219) (lf 104458973904958) (lf 2214797321)) (node (lf 13624729795) (lf 981902378054402134) (lf 13624729795) (lf 13624729795)) (node (lf 13134550210374361710628) (lf 8855491115348650704982) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162431) (lf 8781650059574266019860) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335431) (lf 3424627) (lf 7453277323980437848090) (lf 1335431)) (node (lf 10773348921001831055364) (lf 8486511163792654336024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634004080183119200394) (lf 125358956118106) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 693629113969360904) (lf 1925227) (lf 1925227))) (node (node (lf 9887797105876965343236) (lf 1523851) (lf 7453277329477995986980) (lf 9887797105876965343236)) (node (lf 1433647) (lf 119858310889512) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 1080973874214862920) (lf 5704933397) (lf 5704933397)) (node (lf 2023635) (lf 5682263784414951669772) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 1035937874518523976) (lf 7305766433879904206896) (lf 10403111059)) (node (lf 105015642742935) (lf 1053968763756265512) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489179290) (lf 9150611993433217990732) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244303) (lf 5903633724897170210836) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 85772108546072) (lf 1044946171204288580) (lf 1269787)) (node (lf 97926681115943860034904068) (lf 131952939090032) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 9150612004428334268512) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 8560009908611962896406) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 999883785980477466) (lf 4630618117)) (node (lf 127005875364007) (lf 1409180) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758972044) (lf 15301853284) (lf 13758972044) (lf 13758972044)) (node (lf 1957999) (lf 738665111048454152) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 15033524320) (lf 792724799251415078) (lf 139275)) (node (lf 12819226795) (lf 1032232) (lf 12819226795) (lf 12819226795)) (node (lf 118211661586583) (lf 1080990366889279590) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 6272586616372495335436) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 1008922873824018516) (lf 1044931877553176624) (lf 117108525670533)) (node (lf 16644513944) (lf 15302230116) (lf 16644513944) (lf 16644513944)) (node (lf 1008928926708973774) (lf 8412724220483030745172) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244315) (lf 6125057704176870785044) (lf 3244315) (lf 3244315))) (node (node (lf 88521223348365) (lf 1116987275789402136) (lf 1071967769371213898) (lf 88521223348365)) (node (lf 127008023109831) (lf 14228602964) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 9150666050922397696102) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178841) (lf 792716003158392854) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122439) (lf 1277959) (lf 8560081971703559094304) (lf 1122439)) (node (lf 10920940892388331929636) (lf 15302099044) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966972615) (lf 1008908583326974006) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 792708305771692040) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433735) (lf 1138814) (lf 999890383050244134) (lf 1433735)) (node (lf 97318457409680) (lf 1026930672914726952) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510272537) (lf 8265105225299742343240) (lf 6510272537) (lf 6510272537)) (node (lf 1720444884563640414) (lf 828753600296828940) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118209782145171) (lf 1117010364392734806) (lf 909835988728627270) (lf 118209782145171)) (node (lf 12819316918) (lf 981894681473007688) (lf 12819316918) (lf 12819316918)) (node (lf 7181492323) (lf 1080980467258097748) (lf 7181492323) (lf 7181492323)) (node (lf 3375401) (lf 999900282278887444) (lf 3375401) (lf 3375401))) (node (node (lf 1318945) (lf 8264961083723387158552) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 126457259802696) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243881) (lf 5682263782215928414216) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490145) (lf 8560145016600784257046) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3244399) (lf 8781370839695903424538) (lf 286731)) (node (lf 12013838499) (lf 9150539907251877609496) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 131955623329876) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136905372803303) (lf 828744803935240200) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1138699) (lf 136348502523944) (lf 999887084515360800) (lf 1138699)) (node (lf 8633913991695816810634) (lf 1117009266290393172) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14430150867) (lf 9150566945342316298294) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074417) (lf 1044909887320522760) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879587985) (lf 123157785665632) (lf 8191264189316566958122) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 1117012562409111592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 8634031101774372962380) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 891789696731480076) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929289) (lf 1080990363466727526) (lf 8191246185913173721150) (lf 88520954929289)) (node (lf 15235375299) (lf 117659287928918) (lf 15235375299) (lf 15235375299)) (node (lf 15571132642) (lf 1117010363788755030) (lf 15571132642) (lf 15571132642)) (node (lf 3522881) (lf 828747003898052630) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3408249) (lf 891813891624452122) (lf 1597579)) (node (lf 125355869642914) (lf 8486529178191163850776) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 136354072559706) (lf 1679437) (lf 1679437)) (node (lf 1630363545428901930) (lf 8559982879317617229832) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95117487743109) (lf 13690830859) (lf 101166076264484) (lf 95117487743109)) (node (lf 7449485359) (lf 1523752) (lf 7449485359) (lf 7449485359)) (node (lf 14295908500) (lf 1080976073238118476) (lf 14295908500) (lf 14295908500)) (node (lf 1728691) (lf 8781316788803793485836) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1080973870792310856) (lf 891809487940780080) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 128651317035048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 1053954471447314508) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 6493929535256949604372) (lf 3195157) (lf 3195157))) (node (node (lf 10404368998033136959498) (lf 1008889885857480728) (lf 130849266335812) (lf 10404368998033136959498)) (node (lf 98531217785703672605851654) (lf 116560447045686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118569510) (lf 9150621011627589025888) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293515) (lf 6272640665065582018582) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 10201653272) (lf 6493992592248802672672) (lf 9463472261)) (node (lf 1035927981531652230) (lf 116559776546900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 15436071014) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 828753600028393480) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385035) (lf 15436177510) (lf 891813892429758502) (lf 385035)) (node (lf 16040583343) (lf 981884780365135912) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951430) (lf 7896125307828606435400) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 7305604284502109274124) (lf 16577781975) (lf 16577781975))) (node (node (lf 954846693886673028) (lf 1053958870366240852) (lf 891817192172601406) (lf 954846693886673028)) (node (lf 102816351084699) (lf 16644407416) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610177982670) (lf 1008922873220038740) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244321) (lf 747678907372978196) (lf 3244321) (lf 3244321))) (node (node (lf 86321998758028) (lf 109961363914776) (lf 1044957166320730192) (lf 86321998758028)) (node (lf 8486466157489772093574) (lf 15302344804) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394278) (lf 1080992561886003306) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342681) (lf 855785094336987158) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122313) (lf 116558702215179) (lf 891813892027105312) (lf 1122313)) (node (lf 10920940892388331913224) (lf 16644276344) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 62127843434573) (lf 1116994974384062518) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796782) (lf 8560081958509419560968) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1187857) (lf 1008906378532012043) (lf 828759099868315690) (lf 1187857)) (node (lf 131953275011216) (lf 1053954470104891432) (lf 131953275011216) (lf 131953275011216)) (node (lf 6510256201) (lf 981894678385999944) (lf 6510256201) (lf 6510256201)) (node (lf 2040049) (lf 828755799320117260) (lf 2040049) (lf 2040049))) (node (node (lf 963870386017198214) (lf 1008926169741606923) (lf 1071965575314260038) (lf 963870386017198214)) (node (lf 516145) (lf 954875282731991116) (lf 516145) (lf 516145)) (node (lf 15369789635) (lf 9150566962934502342742) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 855765298430066708) (lf 3195179) (lf 3195179))) (node (node (lf 88521223381137) (lf 7896107267041817853976) (lf 88521223381137) (lf 88521223381137)) (node (lf 57729259970569) (lf 13422805064) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 6272559592575707807752) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424613) (lf 82468741349398) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3408241) (lf 747682205907861530) (lf 548899)) (node (lf 15235080355) (lf 8412679151501408124952) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 123159664394326) (lf 120410282221763) (lf 120410282221763)) (node (lf 132506789388489) (lf 7453160220494521352200) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 614411) (lf 1409035) (lf 8781650066171335786528) (lf 614411)) (node (lf 97318390292621) (lf 1080987066341130336) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 8855464076158700388406) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 909801896888844296) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 136351925198968) (lf 855785096081817648) (lf 1812111379)) (node (lf 105015777091751) (lf 1053965465221333032) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 8265105227498765598796) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 8781541968785162420236) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349909) (lf 131950456062064) (lf 1044939574134571070) (lf 101715631349909)) (node (lf 46734412161093) (lf 1026943871886327904) (lf 46734412161093) (lf 46734412161093)) (node (lf 15571132580) (lf 1026940570264436826) (lf 15571132580) (lf 15571132580)) (node (lf 3227973) (lf 8781343815899115896854) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 855768596964950042) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 1080947481909264408) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 128657893703776) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 6493974564656153624584) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552868493) (lf 14362001415) (lf 855774094523088932) (lf 112711552868493)) (node (lf 4228243495) (lf 14362001448) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 116560715825236) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 6272568601973985820684) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981044251920580612) (lf 981896874993221643) (lf 1071953475719954480) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 12215222326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364418591) (lf 8265105231896812109908) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162391) (lf 675621313334919188) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 102266125352984) (lf 8781560015069509140550) (lf 120409073868947)) (node (lf 113812943986883) (lf 125356540198966) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726957799) (lf 9150666047623862812768) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490125) (lf 6494019608349008805910) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 954846692946640920) (lf 747685504442744864) (lf 11074117765)) (node (lf 57727112241189) (lf 12215091254) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989323) (lf 136355548954736) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324303) (lf 747672310303211528) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 16107044875) (lf 1044936279760633894) (lf 647215)) (node (lf 62125695688745) (lf 1116992771199516712) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553853078) (lf 9150503904843137646664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 8781343810401557757964) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 116557293273172) (lf 1044939579503476798) (lf 84022336846697872777953286)) (node (lf 102816283967642) (lf 981884785868357686) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332689952801) (lf 9150611997831264501844) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 7305703368091958116372) (lf 3195173) (lf 3195173))) (node (node (lf 4228128799) (lf 119856968712216) (lf 4228128799) (lf 4228128799)) (node (lf 4899528773) (lf 16644522104) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 5682227753418909384712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 101165136740374) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760533807327459983364) (lf 10470121598) (lf 1044936279357980704) (lf 79791760533807327459983364)) (node (lf 1342130966160039946) (lf 116560716070996) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62128917192781) (lf 8855337975369133785142) (lf 62128917192781) (lf 62128917192781)) (node (lf 1076488969238724782) (lf 891813890416492552) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5435957261) (lf 1080963975187660854) (lf 8781442906086034505770) (lf 5435957261)) (node (lf 12550856883) (lf 1008922871206674472) (lf 12550856883) (lf 12550856883)) (node (lf 5704851481) (lf 9150593976835685220424) (lf 5704851481) (lf 5704851481)) (node (lf 3162371) (lf 8781415867995595816972) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 119855828156506) (lf 1071967774337515594) (lf 13745439023113)) (node (lf 175926021586976) (lf 963886880033259604) (lf 175926021586976) (lf 175926021586976)) (node (lf 15504007331) (lf 8855446079352376918102) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 81369229721620) (lf 3326251) (lf 3326251))) (node (node (lf 88521156264080) (lf 900803496814116888) (lf 88521156264080) (lf 88521156264080)) (node (lf 7047028745) (lf 123158993305676) (lf 7047028745) (lf 7047028745)) (node (lf 66527500738601) (lf 666607516205088776) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408231) (lf 891795194960723990) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 765696604417376282) (lf 1204357)) (node (lf 1351717) (lf 963853891597418520) (lf 1351717) (lf 1351717)) (node (lf 129206509461699) (lf 131955757547606) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080992019110461640) (lf 6125012661583527231496) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1663115) (lf 12214919222) (lf 747687703466000420) (lf 1663115)) (node (lf 96768634470564) (lf 125354795581540) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569875) (lf 1053942376819408950) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 1071931485487497224) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 963880280480464968) (lf 101166881570864) (lf 10134659219)) (node (lf 135802102669479) (lf 1035953265466703912) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 8486511192379956658252) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 999876089399083020) (lf 3293453) (lf 3293453))) (node (node (lf 828750302635278484) (lf 94568470216728) (lf 108857020432452) (lf 828750302635278484)) (node (lf 55530505150469) (lf 1053968768185483366) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731273252903) (lf 1080983765792981082) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 720658408315027478) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 8191246166121964421146) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 123155772080168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920055308) (lf 126459138850916) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 130857656139946) (lf 6125057697579801018376) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 112711552966797) (lf 14630838362) (lf 828759099599880230) (lf 112711552966797)) (node (lf 11879702695) (lf 15435874344) (lf 11879702695) (lf 11879702695)) (node (lf 5839052823) (lf 1026943872825852000) (lf 5839052823) (lf 5839052823)) (node (lf 8523800663) (lf 7453160222693544607756) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108525670547) (lf 112158642372619) (lf 909823887121399856) (lf 117108525670547)) (node (lf 16644513974) (lf 14228488276) (lf 16644513974) (lf 16644513974)) (node (lf 123710025195735) (lf 8855401042256591503444) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293463) (lf 720657309608706068) (lf 3293463) (lf 3293463))) (node (node (lf 981886983751221386) (lf 1008900884732313624) (lf 8560289158177139441734) (lf 981886983751221386)) (node (lf 127007486189767) (lf 136351656640566) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 9150621013826612281444) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260753) (lf 7010555464011580047382) (lf 3260753) (lf 3260753)))) (node (node (node (lf 73735) (lf 1116976279532273688) (lf 792721499911225376) (lf 73735)) (node (lf 26940786647049) (lf 14228357204) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 918836590779400246) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 7453250292487068925960) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433745) (lf 16643981323) (lf 909818389160558630) (lf 1433745)) (node (lf 7583703057) (lf 119859250413608) (lf 7583703057) (lf 7583703057)) (node (lf 8120885333) (lf 8486457146985404858440) (lf 8120885333) (lf 8120885333)) (node (lf 16712130745) (lf 7453205258689818394636) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546408279781031942) (lf 1008923973335646294) (lf 12348686404) (lf 84023517546408279781031942)) (node (lf 8523341855) (lf 119859251085402) (lf 8523341855) (lf 8523341855)) (node (lf 15101313184) (lf 1035944470984310868) (lf 15101313184) (lf 15101313184)) (node (lf 3227943) (lf 8781442893991406600212) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 128653061865496) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 117661166649416) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 7453115184498247565320) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277151) (lf 855766397136388118) (lf 3277151) (lf 3277151)))) (node (node (node (lf 110510650499205) (lf 100059182333963) (lf 8560145022098342395936) (lf 110510650499205)) (node (lf 129204361732267) (lf 1008916278163537992) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901283135817486237712) (lf 8412634131997808754742) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 1044936277747367944) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 109963646132296) (lf 101166478917674) (lf 3288604689)) (node (lf 12550824083) (lf 1080980466318344232) (lf 12550824083) (lf 12550824083)) (node (lf 8120967193) (lf 9150639012831959007304) (lf 8120967193) (lf 8120967193)) (node (lf 3260675) (lf 792710505600253964) (lf 3260675) (lf 3260675))) (node (node (lf 1677910025) (lf 1080987063388209163) (lf 1044957171689521246) (lf 1677910025)) (node (lf 5570601027) (lf 1035944474071318612) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 8634103164865969160278) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 8781559987581718446100) (lf 3359031) (lf 3359031))) (node (node (lf 123156108083344) (lf 8855355973274968883224) (lf 123156108083344) (lf 123156108083344)) (node (lf 127556839325832) (lf 136353133035596) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129453998121) (lf 8559955857719852957704) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309929) (lf 999881586957221910) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p39901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2a146c09d05190a3e04e828ea3e302748f84291813a0a421e5c06d079505be034816e82e301a40b8408780ce021a046c0670119030e04c80c281830264060416d80d205b20b5c06902d502260338088a3bf026c8ef41bb813606ea0dcc09b03710f3603683cc879f01b41e743c980da0f223b7c18d0edd48361c3920ca3f7014c8fd51d980d6476298bc069009e4aa20b4c069032205a298ac56f072149be034818924dd4c4e0c381eca623024c08b81a8a61f15e401b530d823e4c2e0348168a613123c25652a181f64a82983c069031e05a2978c069031e4bc2962c1dd00c60c1c962530580aa05221e8c06d07a14c0e2a5854d0ee7125c29447498ee61d225c3c533170d489e0299226810b0144042474390721d0a980c09101ea011405152ff822a05d40ab52fd841608ca97dc16102614be61e084d4a5ef0b2433b472980ce014c04440d98e5203628ffc05323fd4bd61fc8088a5e34bc40b452f3831e01a40b592f1803e4aa2042c18b01091cce4088732a5df19fc23f52ed8f3a1c2a975d2250bad498615892608f5720ec3d552e9813a0af40764429813e10a2973c2e501d94a2606c928902b12cce08492e4885b027c2164b2d96522cb432a8b32a5cb01ac15f80eca5c70fa423e4763860e1d8a970c0e105d9029e01d80a6a5bf1c3c3b852dd80be0f7c1d752db8f7211fa395c72b01b10d863728360a5b3017c0bd8158a3eb155c8fa52d78e1e1ef2391c72301b1209641e88250d454a3602f8255007e01d2936c55709011d8e02f928d0fc21d8c11e8013000e49b2946c05f0e261cfc94652d58e761d1a3bac7e10ee91e5e4158796a5a708cc968c20d05411dbe08f876e8f4f1e243d352cf80ae0a64966c20d04591c9639280d8a3eb036424091f50e454b2e1059280a593017c07880a300ee4b1e387871aa58b04640ab52c3891614bc28952c18a5e36a292cc06b24b14afe160836884e7025413952bd84ce4aee3b58834a5731cec3a7477390221dca95bc7c10f121c8238fc7750fc21c7a95ac10905360b9a94ec09902120a6c94e52b3857e09223b5c81d0ed5496615f9258a5631ad436d52af90861f4e41e87d2906320cc41847c3907a1f0a956c6bf0a661baa955c5dd23d94976083925c907f210441f924a8e5f1cbc41d870ca553042c0c78084a54f11ac2a5475b820a1d6a939c20b04591dbe034831902d109d613a80d924e61dba3b6c8390ed91d7e415875ea54b1d3c387c82b0e1d4a86031825925414a8e03080d92512057a909c05124254a8601e80748e3320ec38c47798ef20b8294fd1e10fd54a7602b80c0a52302540318207252209d494dc75d253320ec3b7529780c64a42942c0d9014a1c8c41c87168eb7026402780c08e03013c02881ce8df31d6c3b186f90e021c2c3d292848e4f1c9c06c5285a50a01e294ac0d9075e1c9c3d0c82b0f414a4e231854ea523081c11f528f82324a1a946c075000a055a945d28901b14a1e94380d88e7720ac39d52898e7620ac39352878e5216f40ab477b8e021dea942c009075d497604c81c724b91cde41c8736a50701d492fc0d924be1c2a940c2cb00d60c5c124527f90221d22935d26b0eb549f60ed8156a4f70b2c19a52798c1a08ca93bc8390eb549d603380848e8b20ec3a2479d90721e72939c83b0e4949c63a581ec837b026c0de526f823e05a2936c15700ea1cdc935c8390e1549a63a6926790761cba905c09f241549963808762a4c7013c0424805908608de41e8804845f08bc0108236837f026c0df5261840e08f20dfc127037d1de606c877924bf20e4391525d80aa030292dc06b0596496610582488117019c045525780d60b2c105824a9037211c34287078e0e206a92ac023006a08b2929c09b037d478e233854e8f0b1ad48f147098e121e12928c215042e1ac2927c1650669493605a8448a4971ad4375524981d61532923d20f006d08c610680570461491636086ea8eff21043bf5243891e49060a184ae904f209c35147d190821f4291fc7d1108220b291ec10f05cd1c163828783061948ee1a9835505fa0a3291cc031006615f291bc21b05920a3291ac2c7051548ce162828ca4631b9c341922f907e210440a522d8d820d74185522b841e08341ab522986a60d5c04e820d058e0a32913c067021a021226bc38709ad489604f8461070e10b2911d2171d3a0f8474852218de21bcc312521f85c21d6c41c8778a43b03842a55209a4121b8a90dc4670996151a3c3c8390f0d486603684d30d6217141e8521787e20f7474a521580da0f2c36783c8a427019c0858195010d1cf63d185bd90221cf22d9c5b30b7a1ac2908c0e501d200da907c20f04221ac2906c06d08c20f22905c463085948263658548a40f042c0c781f6a40b11ac07652038d4a1aac26952018d921b8a2adc5310ab547fe0858067033602123edc8390fb547f606e81fca3f7019c0868088a3f3043c17651f788fa1e748fac8390f7147ce161867489af027c230842489a3135c35384d0a3e3084c14551ef881218ba8f6c6db0b0a47ae41787ed907a1fb28f4c4090a2d479e092812f0395479635a85d30bae176432391e38db61ba441691e1908220fa8efc12f0375477635586a70ba6173416682489a9747746a584df1aed477627284f11a7d476e2498495006d476610982c504a1475e297848b0a21) (ReplayFast.packedGroup 6 0x50a607080df0ce5509e154820504f1509622e859b075d508e07580e1049600840445421824e05c2a0fc467079d4fd623093f4a5170754945815ca83b0d3491a541b8c5a50661ad827106a1505e3ec88490fae200c325862b0d2e1b9aa0ac36906964d7a177c10901890ba617780df05d1504e17b8350a82302fc0e8540fa81e504456285f3188950462fe85ef1579503e62b8ac30bee310aa06c64d0bce1a12a05d40b0d961a9c5e486f1179a12bc26d8bc6a8171b2c5e48a5902862f1c26d86f11799502611d90caa80f158c2c254058fda1612a01c7e71091500624b852482a704840dc414d82a6007c0a653ff8c961ba29fed3df09594fee163836aa7f3124425653f788d619d29fac38707954fce2c187ef100d4f469e8843ca7e31c1c34553ef8f6a10f29f6c39d08794fae24884b2a7d3185c2c753e7836a073a9f2c6d306654f8e9e8862ea7c3200c31853df8d56163a9eec48f095d4f6e296924aa7b31b4c0b28332a7af0a141ab462f8c9618ba9eac56d0c794f4e20d8522a7a320043d853cf8da6059426953cd836a14929e5c5310a294f261638368a78f1e543dd53c5828e12ca9e1c5710ade00da9e0c4910a454b9e17192e6a77f07cc0764519891614629dec2850c7d4eee2b68590a7730a141a853b78f6a1f5a9dac20d05194ece04b809108754ec604b809527594ebe4188806887711dc21d53ad8aca18c29d5c4890a2d0db6163834d06d94ea604c810701d94e9e00f822ca74b016411953a387e601da9d0c7190f3d4e7e07e80f101f63bfa9cec3af25db4bb403c4efb855e0aec77d539b8e6e1c5a9ccc04101f609941f78078a72f15cc31e539581ea10d402380a4a72701041ed83af27234bb403b4f119e3a169c788538f809e030a9c6c51d23bd4d2e051934b03d94cae158820726554b6607d82590562081c96c538b892e14fc2915389834a4c2a9c3c121038206e2964c2b1040e4b2299ec0f7008e4cf29c2c4bd02bd208e0338822a61f15ec98745c78066048c09283d10b82171c358538387160e243585381812a0acc13a537f8ffa1f54288523d858248f29bed22b04654dee101928d24d608f29bcc01d01d927e625489f8a6ef119c1e8537588a21c8a9b9c03b07d210dc9b8c07726df4b1c052536d8e2a1f04240536b821a4c8a9b4c56d0b1d4c8e0289322a643062499052c58ee21cec96253678de60bb29b2c06901d94d8e15987430eda4d8c0098278a6c707740d4536186060daa9afc36926bb0dac9adc2f706ad4d6633a867326af15cc32153558ab211f29a9c37b07594d4633080eca69f047c0b8534d83da02949a5c7190e994d26235932486570cac19186b0a40b0b3c90253478ada190a9a2c0a3026a4d0e398871aa683119c1e4533f8e8606ba99ec43701494cee1818366a673066419e53378ab207b299ac5b907a14cce9078232a663037c1b5532f8a52153a996c0df06d14cae950870b0eda09e295cc555097a07b495c8158a43f487c11f52718e4649c296dc72325b54ca62548136a64f48ac1165325859e19d2991c19924e93df62258f7d08a64b747bf52d980764b623a4c1a90e9209e2990c1c703ed1d6638780788093081c154804904f21dc43ac8224a63f0dec1d7531da50a190298dc56323d94bfe11682110c854bd61678368a5c71ee423e52dd859e03b296cc27925be01d2964c0a30e3f1c7c13c50df80ee0fb486f529183be1c8a942c2cf06d549b60859263832a488e0289274a42f0fe4394433782d61b4c198432f865e1aa419b484181224a1237cc0650df120f607e92e290771144936483981224b22419c5d9244520ae08781fc9053075497f482780da4bd2411c10d24c520760ea92d89027113c96e40a78122029a408c2b12521203602c822c90130fcc90b407980be01e203ac05f00e901ee02f807a80ef017c03b407d80be01f20d4c093035108f6031823c8157024405541af812606ba1d8c06507610ebe03283ae81470244051440d812e10321d6c06507590ed603283b4876701941d941ab812606aa120c063048108fe031823e82bf01840af415980c205620adc06102b50576030815c82af01840ab440b812e102a207c097081d029604880a4815302440544279812a09e213bc09504ed06b604981ac810b01a404247fd9066209a3fcc8330ff11e0e41987828ed320cc3b447ef90661fba3d9c83d0f651bf641586fc8fd320ac3fe47c990561f223acc82b0eb11cc641587308e4720e439146f790721bda3d4c83910191e4641c87a88f1f1e443c747e78fd21f9a3ecc7e90fb11f163f487c48f6f1fa43db4803903a20223fdc81d0ff51ed640e87b48fe320743f8470390821c0a400c84110051fd642087f48f131e2440947ff8f1220023f1c7890fc51f3e3c487ce8f831e243e0479b8f121e6a3f0c7e10ffd1f7e40887de8f9720443e5475190221d4237dc83b0df51e5641d87948eaf20ec3ab46a390521a8a381c8230d45006638180188dff1bfc00c46fd8dfa006237dc6fb00311bde37b8018a4c3018c930527d8232018493e531183a64c4298cc105009e49d2959c06b25654aa603392a8a46f027491b5233813a48ca91ac09d2469109604f8424818b0264062424980d60922213c09f084d10ae04f842a84a301ac128424d80d60932125c06b0495093e035824e85270274149428b813a)) (q (ReplayFast.packedGroup 6 0x119c0368eaf250a04743978049014250ec384830d015638ac6f38e211c62010c15a86290d460dac16582c11c3e388c10380f50e3e0292351c4351c4d02ae0b9819b032e064435786a909a613547578303250a047402480a128761ab4233806d0e5e1c2418680ab096e1a8a389c2b51bad1a8e233806d0e5e0c0c94286a30e2650cc6fd4713a866076c08c81590e721eac94c8def1c020ad43148459081a005c13c46a3a86637ec21a8df68157385c6f28e030086045c35180ab086a384a351c71b0e6204dc2548e12861b01240b9830d00760fcc41c43858e32029e07880a6861b0c0c7578049061a1abc354819109a613540cb811d014250ec1b58303250a119c036872f0322065c178835b054e0b2c1608fc702e63cdc7dc83851f690c3602480f100761aa4357819109aa134c7578303032e05cc351830d08664dbc9d1430d861a03c401d86ad250a119c036872f023a0284a1d8709208a0fcc03b87130ef60dac80e82b501e20b2c1609015204e0964a1746a3860605cc0cb86af0d52064426984d51d5e012418686ad250a119c036872f023a0284a1d8709250a410c80f904b06d618a416582c1202e4b64814437f832e073a186c0f100be0244233806d0e5e4a1435684b703b604640ac87390b7a1d140d7850d0e120c341bf836b054e0b0406c913f08b245221bfc03b01e204640ed81590b7a1c449d1430d81e200ec08c81db02b216f4388807707e600ec078811903b605642de871100ea097c12c94331e9e4b2c7a440498d521abc0c884d509a6119c0368eaf0e5e0c0c08e9285032e066c0b984b700920c3404981db02321a8c9d482a71baa0dfc7058ddb1bc203ec94484591f093786036846727520b047ac4ddb82e601b423393a9054e382c16081590b7a1c4439c92671bb64a846f091309c1703f46f1c44d2511376e036846727520b0416582a702e6056439c9267250a37848618ddb21c1378601e93289bb703ec22c928886ff375435486af0322135418184d308ce01b4757872f061a01240ed811902e612dc0ac87390e8a06bc28681970336047435183670d5a4a14233806d0e5e1c249d482c105960a9c04c81730232076c0ac85bd0e22024c17f82fd06fe3adc01c8de101f64a246ed8f7c9bc34314853913f01fa4a326edc0fb2542437a6eac3030d5e1aa40c884d3250a1354233806d1d5e1cbc356830d0092076c08c8173096e056439c8745035e143438481970336047435193a905960a9c94c873b1baa397c72a820704e53756036846727520b0416582a703b6024c030872f06064a140cd8dd51c9a39746ed8e709bab01b423393a905960a9c39792850336375439381031cae398474f8ddb840e375e31482789bab4a1422c844d1d3d234e02593288e5f027416380ec8d4705cc08c81db01261a8a384c63f24491a8e25b81590b7a1c44942836b054e0b2c16086a31d563bfc6ed803d01fa4e8a351c1590b7a1c443518de31bc2040ca1b46a3a73e3aa401e92a100ee0fcc775430d86061abc354819109a63abc26a819703364cec17e830d0b430b2c124430da6760d24181811d250a05cc2d0943b061a0b049b045a185fa0bfc1a4811d250a119c35680990c7e3ad22b4c3ed095215a403b430d9d8e3b247538dd71dae3b14a1a932a823b0d2c1b3404986061abc354819109a64a1475784d500da119c0cb86ad009204741868ec31d720b041b280ed0692234a186c6a90d5e064426a806d09a6119c0cd93a90582383418680fd1f8d15a6397813686ff015c35786a9241e02641b382ff1d6d0c360c8819b0d521abc26a806d09a6119c9d482c11c1a00f418182c71f6e0b2c7d882a7013205cc178835b06ce0d2c17f82fd1f1a3adc08b8057061a09547d6430d812a081c03180750e1649dc37b92970ad21b141868781104a0dfc7e0411d9e5e3a9416093a880930c0c35786a90322134c75784d500da119c0cb819b02e6375415382cb058e01247958ea51e5a379412c80fb023a15740fe411d86064a1479d82f106b6070c792811d00823cd208ec0750e1a0254103806300ea1c2c93b92970d8a16841868781104a047437d837f1e6901261818eaf00920d9a253c12d24a50e1601e805f04b24a84103870b0e1a1db493b9267252e1b14186870904f202543138567244a129c3148f970d46045c1c286f6894f3e4c3518117094e04da024c191250a066c024810301f638626ead2850d5a0d941a4943880930bf417f834b06921aa4357819109aa01b42698467032e066c0b986ad2872038c15382cb1baa3adc01c80491f76382c7c58faf022e4db4950854b0e1614343a181aca6db15447dc83f30cfe114c9b6943e80931abc35484d309aa3adc0b9943d00913ade0368467006e0e1c75b40498072015ca1387710e1e50fc7048e0704a60122a1fd2a100ee0fcc7da542784f2509c1038faaa87b1aa435784d509a6119c3138eb59d6a3ade2ae93029d6b01b42338387244a109c01b853f017607f26eacdd51d863adc75a92a1040e1c2c3b682790c4e18a475f9225287714fc0e781fca8734ea40768ec311a73adc04f86451d7e18a44694eaf86064cc2756c70d0e32028a754cea91d5e3a9c75680950552076c08c943788a64a22a1ac6270c524894768528980c24a22a19c1152863076c0d492d502b150be33f82e0a85b15d4a15c6d10d61) (q (ReplayFast.packedGroup 6 0x532e03694cb298f0f8ca62c3f322d14dee036806721c61a4c3b194c510663a523b1c06d00ce0f8c41994c68bab17543b194ce911f09549bd47638de61d8c1f1806d21c60fcc89c476387c6431c155825929a203ec1fb817f111e07843b1488f8de2224441f888ea9a301b403483f31fed533e0368067299e3a441f28e86a99f019ca66c3dd07ae3a2a41fc83f2561532e03680671cee53261ee8e7aa98f0f5c74750e381ce03741764871836a520a42ec255215d17562ea88551306217427a894690bb175442a89831bf2140442e814310e1431e036806b218e438aa62c3f307ee46ea6fcc06700da53146fc83ed1ee953161f1806707ba37f2a61c7a30f4216f4393800d02b117562a885d4a98315ac2c854a38d561a9426a4e59a9463962a5fc68d0ce952f63128623297715ac2ca45d590aa13ec46e45d18baa1a942e854ad80220ed2a54c6b50dcd4e7620d863ca68702fc2244eb783b63ada48ec0a5268604da003c017000e4e72443c5630b052156036806900ce215444394a909a2220c27183fd1101215648e86cd295a526442a54ad8d9a039c035806906760cbc19a836906925052a4cc06d00ce0ff248ec06d00ce5264a5684030c262472a56d4ad00da019ca5d88a907ba0fcc3708e76a97701b4033880911515266a5680e701ba01b4033801b004e52ec20186190c3608cc17686e1293152ee86388a8a7270dec9c954b78d9652da863c06d00d6019c1ee83f31ca5427e03580671cae427c12f90c6a9730b7447b491d913e08ec465485590aa247ca5b891ca95b52a4a56485590ba247c42a94b709de215aa53c0e900da01a42a694a70a953eae6f581791c0d37c670681791be13cae035806900ce3eac70481851e553eae035806702fe05e46f6492380d601a40338e3f02fe3eaa48fd4b91246257c27e891e9247139c2758922a973217442a84e310b152de0368069296b123c26a491d923a13dc2798922923b251c27e891ca96703a4365854ca95b01a4a568ffea9631aac25654af8f2a0e82a56c06d295a12fc8dc54ad80d201b426888b8a957186411954a981d201b4034854d0a961b2ca53c49709a946fe0be8e0ea1d743ac0bd81811e6143ae79e81771f3543a670c81751bf943968df90e921ca166c87551bfa94e46fc2ce91c0a94f167c2d391d4a94b45ac2d39180a947094c73754a1836a072aa4fc30720fd3cde0bd81811e6d527671a825b1c6d526e12e826520a53d767ae8df104ba3d2aa4cc06b00ce393c85f825f2139525e12c825521495256036806b292715ac2e9549184b2446aa47c0210491523638887a307be0eb40048076a91718e431d85cc8df31be411f54898d561abc10e5487825a048c0e554858526520e17b8352a9030dec1eb83aca8ff080c15c823ea8fb12b40a7475988fa1d643de547b809e04140435479804600a4017803528ef476c25847ad889a10c420583a10f2e1eb2a3ac469079551ce2df8ec4a8e3419c12c9058a8df038406f8676a8db045c0d7546b8a3a494aa34d2510491519e28781ae86c3079415d8360a8cb076c08c815ea8c70e3c3585461831205aaa2fc51f09ad51761588240a8b704ac263817082a707140a95459820a0222a2bc0590b2951560e681d10242494aa29c4650c6a0e3c213545190061f5aa27c82f0fda160aa26c48f28971b4c358544980a2022aa23c5650b05511636984d2a88314c4a20869d0d32510e31588050dcd5106298941728714dbe2b5936ea87f1edc3f9543d8ada09fc31f543b8da6133a9f9c56527e618aaa1cc5310a2150de32485670c5550d605f82a0a6af027c04e9356a8670b4c34243dba2ca3a041ed916ea85f393c86683db219d509e85e90d10c5243629d1c21f0b094e7e3f78818a72308ec86b53719f7a42fc1839116a6df18342c7536d88ea1a0a9b0c09f0136149a99dd33b1d8210c475d533b886610d47f7532ba3c21ba2994c09f0132111a97cc0990056007404d814f039d4bb632386e8a5b3026400e809d005a08cc15152a18bee47b294bc099013a0a82946c0990136073a8f5c133039d452636792f8a27f15942c250df8bfa1b6a862c4090c55430e2048510a14f182c1195045813e026c8225085881218c2822c4910a51409e04c809d05454076016822ca02f00ec03a45b18b621ac280ac2a11f73038c06d82ec9f6b007401682328e0b1c144224faf8a62144a7c9c09f01361dca7c6c03b26e13e2e04c809b03e207327bec6470c813cd604c809b03993cb63fe88449e4b0b14109824a9dff0afc7624eeb8432086c3584ed785fa3b26358821b06ad3b16105824a9d6f04649444eb5a80210b2757c09708ae1c8a755c2b703ca1c9a754c5530ab24212753c109052e0312752c6bd0dd139c608780ec9cc311a41e74e5f9e16010c7b4483f907e20b272ec4890a2539562f7858b1c6347ac36d4e2b877200da34dc0690d35388624b93cc9c2f15942c44e138e5e03b404d83569c1737841a24e03a75e18b2700c6851bf71c1c41a4df7870211541f18defa7220eb26f3d2af0a25378637881fe9bb714246ebc7cf0e291a6e03684d08623113c1ef92ed07650c26184869b06210126181804906793756287840a8eef1e243bb483980b2053a38fc5c904a11a8e06f81fe861b18a420640ab83b604640d440498d5a1aa435783030336065c0c884d309aa) (ReplayFast.packedGroup 6 0x562e24d86b08823119420880e101d25654ac5559d89be305aacdcc3709e2314aac5c6ef0502027c34a86f303fa112405e958b006d566627d8bdcab170bfc2ec958b06a60d6c5328a6314de29c4acbc531107d5586ab08a64ab175574ac55591ab22565614b8448ab23551c216838f2b221654ac9c299089156461409547085a008c1199547085a00a4152809f04fa02dc076558fa3c254daac6c53522a94b6e08192daab17297c7a08a64ab1300cc0dd558789ca300aac2c0230465560e3e893aaa7c315949f087d6aa8f4d0caa35509aa12068aac0c14103fd55fe1b58197066955363248d5eaa8f5534aa346338ace19543195547aa8e2962abec5d70b9e184c1e45575a3c255b2aa3c5250d5e0d4c1ad940104e2101caba95470de229ac5388a6d0c5e192c40188470dd21ad435f8c20aa8f0d6c2038a6b14e22994aa38a61100655ee42392acaaf318bc32588032aef211c3745575a8021bcc3778a5f2a962992ab9c22b0b293d9e7b08f6b0dca3d9aab8c831256155be05b8448aadb1934752528b80c24a2aaa6d54d089122a62ea88a8aad713bc2788cfcaad31ad48f65567857a0bb2ab2cf651e7a155c7b353afa75e18baab1c4ef09b62f7aab0c1eb1341557e10982c5052555760908150aab713bc27884db19d1556627784db13dd555e35e823b29c955562728a02aa9b105c05e954caaa7312c32a8c58aaa30b24339554daa9a06dc52c554794da18bc5384f41aa8e154c2ac8ea909523d02aa3d54723561554841554f8d762f02aa6c09f10d200dc1408a58aa9713c426d8c20aa9313bc2788becaa8f12a47c095458aaa3cfa3acc0fd0eb14d2e079934aa573076495c538183ba4e024a3c5dd128d526e07f80a2a69b03cc9a6491f8d7a247aa46c0fd29191eb61be87aca8e3526ca3853918bd64e42755c0631d554c4e07c9312862303f418845c788d2171aa7ac09929e9550e08781fea9a3045ca685541808a0292749c0631d2551063259440a8cf077ca33538583c64e12a9fc2c11ce150c608c9430aa7b010c051537381ee4dcaa9dc2b304e520ee080883aa4131bc49045513842a544aa77c44d29dd38a60218e28aa73176ca03471f859a1c7aa9bc35d248920a60308828904f043441354e38b6a538aa2cc04f28b148de31b9236a3e30b148f85527aa4e54d406242918852109c01a838d279a0a42a9ac021004654ce14680eb084d54c62b38630800f169c003552f8d3a145aa96c1b50a4d54ae0da95298a4a1abc1ab552781be03841468035084d54962359523859203b24b1c09712c6475c4b955218d520d42a8fc1b529e554761058248aa370bdc19855198fde16123dbc7b7103d545e15f824eaa2b00c400f8232aa270c4c126551184160932a87c425268d543635685d2aa171abc19a527380a649ca1d8c37b076154260b7934f03491be623282c90c7219c2003c0070df15176103945caa0f01640a85103a2ea460c3149102aa0b1b0c35c86bf1b9543ae8758e0f21d605f471c5503821e157aa7cc5f129f154063ea87d90fde21242c286970dd553fe368856b0b9953f608682eca9f70d5c14a922895cf53e467e85fd15cd53e62ff85fb16493ab601d8eaca3c7130c8f154f78b164e7c342546b825e51aaa7ac067020a48129c7c105271d294e028811f0316052a526ca4d14a60e7452754f389221492a78c577006d53be1be8431081553b62dc9474a467084c9194ead81e23ab403a54eb825e14849295321820e4c82a74c4630a3e152a9b3c579083218f2337c10f26ce07fa336c66d01d619baa73c285053d539632686e9108a1e0c3fc830b0d3e16aaa71c6a50d564944a70c2bf0495537e1f28437008e03dc227837b29be52043cf87a10f2a1ef41d084f308f9537e1f28437008e03dc27084e707424f1c23e544f89c2139c2768d4c92bf023404580e100460f224a3c6b70ac6513c36d494192be251c272894092bf13c426f895ea9bb070c06154db838606ea9a6c043269953663ae823ea9af14342a354d58a3e06eaa69c1d501fe4a22a67c22d0b2917562ea83e3299d531638692670269431e35386af0671215e8c091730c524402404c1e3098205622eac5d500da0fcc1f6919e8bab175440488569d27025410386fa9c5303cc0524e158da60ce26eec69b12cd215e42b806d00ce12a4743485780ce01b40348e1502f204cc0128e93218e3774a628e290376070c42b54c580ce01b40348e1502f204540ed81590e72499c09b804b1d0d215e0ce885727ba2162863c04300ce01b40348e15022a04dc39687310e6e1c6c0ac80c901453a4e036806927d62504268852d0a7e21544a384fb12a520262ea806700da01a470a8e770266431c7488179101212f427494c51d2553460218136a99704dca64c7310e8d531603480670dc215740ce885e923b010c079891ca6f71aac25950c780ce01b40348e15097a138c274885513053a562b5858e9bf3080c11e491f8c9a16a2441c06d00d21aac35284d8906719341ae8ea48ec71d8ca628e768ec70f8ca6445d58baa4deca658df9110620cc3b1852d0d360f4c03383dd09763a5448f895f032e534274ac69b218d20ce0368067106614b434d80691d22385474a8553097a257c863c55f0dc2065c4b3850110b1220e296869b00da01a41f190c707e63fdc89c84bd04b2220aa68c5551c75)))) (q (q (ReplayFast.packedGroup 6 0x15406055e5ac925794b1d5649882229ac20893431695591e0a184b49ad714c46b556458672546c19d816aac870d74956563f991e0d746d056358da215dc3584d898a6a14c46bc4411882257946c4842b2bf70e342564d89abca36240188035085a03acafd828126864d72afdd5e51b12104452382fd16a200d4216846501d6489422495fb2c7e1a9c3559635169159069198350ac7f027c25981c524763b5c1b586d1169158d62eb95d924664a82afdc09f080e20141ad84b5038a48eaaecc6ab0d4e58d26c4c4112bca576404f8d88abb31044af295d9148e57ecb1ec0bb08910a361ab8353058e0a32b1dc42b004600d4aec95fb082158e686982591cf558de17b944cac6b09142eb43e187e20fac1f0919eac6714d46b85631aa2a4d72b0fc6ad06a1585e2748d70ac131b3c358560185ee0d8c1a855e5a7f21042ae2c0590965548629887d5108a4f2c8d9d5c5249510468d984111819201632a8291100a3a92208c6ef0821533e17b86cd0d614a861b5835086b30bdc1ac4e31abca133a5d2ce31288d10463798ba5236630146039225080e304c29884112c025484a6792a108595806912840708524a8623295332bba302a208d1b3180e2e946028c130a62304435a840718121594aee8c0b2c122cfc8d99601082202fc1518ab5043e4a82b04cba5236630146098531085210ac075838d2c1a304c5d7836b06ba0cfc8aa55dd85222014ae1559b871a133a9f0c2490bad46ce37786f32b361bbc3798ba527c246cc91294cf085a1194a998b51080e5772af4c35b282557765a18b452b3e14c427887d9189a2124ae1c6550d7a1b9a8d9d5dd27c22e94aec92252a4210a42158465006a00cca9996172b8630bc61d8bff2c3e2fb429883972365570e27895e8a7c34f845a284f1169d4f86aee8ba527c254869a19600a7c348942038429085603ac1c69521185e30ec9f082712c12552aa90c4f1184a13d426f8be3182e0feca1d952106d6184413895c318695776aee8c5aac5b09c4b16562f8d961ac2b16c1a72c570bc41ab535d83764d741aa562984e24eb2b13c021256555ee29986e6aa531fd441652ab8ac61adc9554ba5aa522e94abd962714bd55ee3798407174a303452f8c131812301c0da8e212a56149460182710d5e4eb41a9880306b655ea5d2d529174a291cb13c1b50a4a589635586af24521652b11c6ad2451588624b943aac3714843584ba58de6586ca9496210dde2e92b10d61b2a52101cb108a47036a3884a9586ef0a4a09c435793ad06a6200c1ad8847187630849568c5aac431bbc622561baa521bccb0d561f98b61954626561d8d9e0f04267561b89e22d12a1fc43d287e1622b08c43d287e511aabfc6b72c2154d632395dea8c70e34a3155338c12584c2e8869529fe4962a93c4df09e235c2a67c0350046533a148c5670caa18aa10cd5332a6a549c919809f052206d471081cd01d610749088525039e48ec10c86a7029e5184abf5533806200cca9954cf871e533a474c5d511d1586602b80c2ac1350eca90c4cf06d65482ae3c38f0af954a6b0486ef2b8e54a452f5617813e185c2c78597071e08ac01b56158ad618242c756138ad618242c855c7ac1254a437995c6ac23177436d560f8d9e1732b06c2f72859572eae58c54ac170e1c2308426ab031abc1a95529836a1494a94849f071a0a0421386f301c2484405c81cf2b020732b04c4112a565802b03c0eb06d50f6e62d8c4d07b62fb29aec1bb26b9581626f8a92ac0706ec1ab56018de6297c37795c7ab8e2992affc6c90bad57f636785d6abf7027c6ba55f9827e00daad7c6552b5d57de29a8510abeb17bc2fa8bea9b13576467a8d75a3b612b267fc149096533d605e844893e733fc6ba8cf509fe27ca67fccff1b6a138c6c4523fa47e145a6b5c5331ad557ce40387ef288d35d627d84e91ae924ce2ea89329263175449854bda97a165aaf8c6d70de957be15e8292abdb00cc011814eabd71bc462955e989ea2f8aaf3c1f10abd576601495d8abcb1aac2e64411a6861042af1c4f1186957864008814abbf1b041ae86e8abbb13c461e53e1988a316c9f08c3aabb713d45f555d981d210b2aebc38f085910462088a58ab5713d467747f389561f163e287f2aa8f514428b4633871e163a10dc21b041a1642208d54704e2101cad5841114be29bc5358a7114c618cc534936f09ea296aaeac5e32b7255c6ab88844aba7126c01b55d18bd62bfaae7c16509a155de35586a5099d18ce35e86550c66570c401835b2aed570e24485670d7a18cc403880b0ffa1f6417895c32755573609381baab970d745dd4411ab561044138840714d629b4538862f0c96200c11b8847102e29bc35a86e906de299cae4c5ef0d094f869f0959eab8f13c453755ab8822551cad555c586b6570e0d38352ab83182c2b595b0ab571bc420395ab14d556fe3058e94ab7b069c1ad87fd05e20d4aaddc8170d0556be29a95aeab731af432686e6ab6f54e434282530b5556b6ad68d60ab6b1b2c26755ab94ca56ac53855b389b63072ad8c6c90b9956be1d591c0ab5b19346ad43db8caa0f6a187c23b061d56ae531944114d956a62708c06ab4f49d41fe55a58c9619546d655a38c9619546ae555989e65562ac8c64b0caa312a208d54708225642ad0c4e509f63362acfc48928715656ab184dd182d) (q (ReplayFast.packedGroup 6 0xdbc376569389e626d2b1dd309167d48ce36582f70676493c9198356843308645a14b5b85ba2d6a5c3c5f315412d6e2f98684851b0a340d386ef04322d445a68b8716862d0435f92c30fb22124a9b92ad0dce0d6c325963b16b535b629885331ad958ae39287ab29dd0a36b858219051a58ac5a84b878a622e1ab15d62b05ee1b34b239700ac5756bc3778b4b0aca2d0c59b8b4d16821b04a9b864b0916210c11b88252c563b5aad3c5310a66284a146c28d2cc60bfc35784ad2c7a053a146c28d2c913b5e2b2862c851b08641468ed7088148eeac88649189d3b5e01a8021244a10b407095a6843306d476b82190d963e4c71084970a8a14a4764960b084e0bdc17f802324765abc98480df029e03140e6818909a908660da971f0d4e1abc248849f051a0d5cb49802124665abc10c854d2dae038419d80c5066a51840e64ec99d920a3210cc1b50432149ab8fc1b5279a5a56b458528ad2706d4b494ed7836a5a54b23971f05ee1b341468ed7092e5b5459f571f836a5a54b91971f0d963e4c7108497294e14a4b6b84172cd15c8e0a080bb039d5c7e0da971f2e431abcb6b56d589b62d02b4ac1b52ce65b542568529279a5c7cb4984170d961ab4b31969500aa1122b6ac4912da95c7e0da8529279a104c2a6571da73e1a2a3c6c6850f1a0ddab8dc5670d8a1924b8cc23b0b555c5e0c6819103955a4eb49828cae2b0084018814eae270ef4268571188ca518c216570fa7565c36a28862aae170f6c5a35709881210e2b83c10b01195c06146835700625c02b82c7d10fd55c0e9c183d0ae0300d42508eea8f8b1f142c556ff89a61354233854aadcf11d421c53efa7de1f5ab72c1cb039a01540a756a3859a51a21edc3db2d455b86b728cd909ce27b2188c4c106210f6e1ed8b44ad8b5b9c67384e113e1588e070854c87b70f6c0da96c52c461864b7056fd89fa33823c6c7070f195bee27b8be2adf311ac2a356e989320ee41c843db96960f6c5a156718dde30b2441c685102e5ba440a43db968a0f6cb7c963d2d8a1864b11858f0136220cb3895af10a95be6b6296bf2def1bbc5a656f588c610a2b79c4990d615bc63259650addf17f4b2856ed880e4eaab75c40708815ba611b91e128350f6e1ed96e2adcf137427b8a14adcb138c27e8a02adc72d1459f96e189de2ceab6ac1b52da92a9e16e8aa6adbf192caef56dd86761b8ab6dd53718f95b662049436adaf0d5c9fd8352ad2700840189692adab1abc24f828d00425a4ab69c7f510295b463248db0ad9f0b7455456cd8416174ab65c64b0d821b9a91dc36b24755b262318426ad8b5b145a756c78ad65adab62c3db2d872d14b60c4f1167d5afe5a8965b16795ace36796b2ad7b583c1668248ad770f0420156b9840a1bf43b88272ad6f0f04b07562b84e258aab5ac1c103455ace1e085d2ad63069c0e4559f8812567ab57c1cb039e041c0624e1582ca3852b56c48923d15aae23b96a98c961a0ab53c4c50d6150ae2b5942a9f5f12247d756718ae215bcb3856a1ad425a32b52c4f109ea13e44f84e039c061b6ab51c3db167d5a8627984f719ed5a7e6a784fb19c55a766a784ff14215a6e367854b098611ac2eb569985fa0d42a72c6c129c95a5e3258784910706c40da809b0ae215bc90888832ce15a5635894a72cd15a4e0a79662ab331adc6275549aa922fb461d84ef18215526b4995492b315a4e5f184f5180d5a462f58b48ad1b28ac4fa84ef141d5a2e231854cab43027c222555bad1a556cad0968aad1f59a41a8568dad225a3cb4656919a6e35342748cdaad1f137c27a8ce6ad1b33dc26e8d78ad1735042718ce0ad131ad435d86b719395a1e0b5832ead0b13a45f1568388ee11ec5ed568189ca2f7ab3fd437177159f625a814313e630ec61084e713c558962b386490c59472e35d86b917610f6e9fc83db2c4a591c98486ef239612b435596490c32163ab24d649139e139c5ef564989fa138c4ea55afa45230c42978c22a45314cc2988c1487b74c241ed48838a96220a8e5cc25182e2fdc61b8c3d18721024b2449f391a227642768c1691a313fc27289d485d70af408482ea917f22fc2fd85fd156122fe561860117d522b62fe85eb18950f6e37a85492c2a59ec1ed86170b1e165c35586ad0ae215bc2599229085604fc0a3809b006e484407388bf11c622b446888c5119619dc29886550812472a1edd6152c8e12b425a86ab0926163c1e6868d2b5e51241a389f32cea0f6aad7c549184a305c61a8c37187a56bc5f1567babca1102b3cc35306aa0274b345677813602741aa567589fe139427d89eeace7036c0ff8f34ace359a401b81b1051959beb3784ed0a02339ab37c9f109d22852b36c0e10a8d59aeb3591950ab241f2b35c5550aa641eab34c2fd05fe00dab33c1ef03a204140ce56658ae20872b31c1cb039e041c0ff523786a248dc3585661826e49a40f6565f8c9652a2b2ec2fd0ae21ac2b2dc40928814a3e030928ea837159c32a941b1d49596630586e29e1345cc8b084351e1157e6afc84b2acaf069c8f456238b1e588c2cb5655890a12b2b29c5d91d29594670092b0ac9f19342f18682ac9b174c2e784690791592e231854aac4b12b425a8449038a5892b24c48b0a6a505c2885645a41e08b2afbc48b2bed58ee36682f706a20d4c91981b12c8947ae05091ea8183) (ReplayFast.packedGroup 6 0x127c30c86dd0a4a53b4358854d0252135236ad4350ada190c18784250a9600cc1c686d50ada190ca1a84d70dea1864370943b095a2c3ca43955724525a0c8bc5557980e56545f1548798722fac2778c0e961f30f45f784ef18251b5611483010d621b7437a40298ada163c2b6864308ca1bcc502830f161e08ac11486d50cea4dbc01448ff80d20da41974029813e00a421194870baa23faa43d3bf006e03b40d980b3039900a604f8425005250b69df80ed01665152875c2dd1101323e24f8524962313d460946d58ada190c23286f3140a0c3c58786d5045608a437880e701be19ac16682cf0c46323c5884f53868e5a1a6cec6b71b09323e04f8423006e06cc24f85250a7e15741e881cb07fa04ec93a4b1189ae1094019838d24a612b4588832f068e07c40e5932307f92c466478b109b331b6c9589598991f0594ba6943a9623153caf3816a961f02fca1a841b05860bb40f99454940b0a8c14f80b305860bb236ac30f0de215b4321822904561b542c7477f84b6099472746d58de6119404f877f08461b5424f803701ce175433a860d11fd1b562118465013e15b436a866b0b6e1ac41809487004a4efa36ac6f308ca027c33a80e7006e06cc292853f0aba1b54a4386b08eff176419f86f308ca191c2b684d7084a00cc1c683010d6216dca88867523e6188c06f877f217e2f44557823b17511dfe37983fd24ea07c42af852d171a32445ec430f8ada0a1431f830f036a0d54167935e861f15b4142863f0b1e1a34187450597fa11cc5f544f786ba4aba187c30f0ada0a1431f864308ca2c44212838d0b1e50b401184d70c8e284c37a86a92b7e1864370867523e64c9425680df05420d54044854b034e070c0e284cf034a508428284f71bce43ac4f78a1509de280a27bc1a509ed14160d290eb14423d04502430f8ada0a1431f864308ca2c44212838d0b1e50b42ca8029061e027c20386470de21a34282829b05860bb49df81cd034e30bca81852d18b614543ec88490dce1b045df450596220c3c2b682850c8618fc2328425071a163ca1686f10d1a00a404f82a101660cfc2a885d90c8e189c3bf8355034e03b4153866b161e316c6f38b8d06aa07140e1905b223243bc7a982770952060c3b887c90a092e3662b82dd15892c3eb1f8d99161e323c6ce95571b412c462b682850c86027c31f80bf2ae650d420c82a305861a4411482ed01ba043c01b81b103990c3e2b682850c7e190c232809f080e191c2128029071a16542c785d9285a2e34379830f05360b0c8f982ed277e18340e681a71621366e1ae8bb09a8b122c28b4b11895a540c2968c91162214543ea88312a9e1b6a648d57129512c46ad58d44861f0a142b6863f0c861194212838d0b1e50b45c686d7067e00cc01484d7013e101c15080b3095a0c3a509d28506a10c3e2ec830f0efe0d540d381c301da19acb4486db105e1f4c2af852d0a291dfe1679205277e157a187c6f30bb20c3c33580ec861f191cb4493250db60d441aa882d05e21aa40e181c523c21dfc509819f02aa5084267852d29523244588830f1b35284ebb28a12a85b00a414282f7285a0d441b193251c261a3cbb8c0b305412e362b682850c7e163c34695f089ef2e34bb884f709ba287a5c6cd43142213ac6714a13971a137c27c8a12aee333ac27089f6aea3192c9184d3584321bcc69a5749aea24ffa69acb4b2e922d345a8864b0bde594450cc36f0f09282e50584df09f22862506c4ed14192e3650284ed1a692e0e5c68b8309ee13846744a359aca28d42708d8aaedf17bc1ae8784aedb274c2808bdc93735db427a84f913715db65b2850113755dae27a850114055da6bb484df09f226f2bb4cb7709da26ea505cd3d09da282abb0d3f92ec15d9e36785ce971b350450784eb19c12e0e4fa84dd1439271e5c18b8d09c2271abb2d30b09a95d8e35a86bb19415d8625684b50926112422081c72416157abadc2712eb55d7e0da8528aebb1a9c2564e179c2e47a2badc4070c615d6662b85f117d95d5e2b2862aaeab0b041b557538de60862ba8d4191dad5d3e36885ce99af0e7466b574d8aba5b92ba5c53f1c4156ee3f695baae935d0c5a74c8d8d7e1b0464657478e3202a2ba2c7ab0f755d0e37882189bcf1afc29a848b1bce1b9aba0c0e10a9d335e1cd8cd6ae7f51448f4573d86ba5aba69cc4e51a715cee35784acae7318aca288514ae6f1b3c35894f18aea53c2b9ac4df1af55cce0da8352935f13e44d757318a6a46cab97c4ed1459086610c8b44ae5b12248d9c82f105a1f4c8f091b30a2548ce91992c28433086427284ff09e22d0459f924313695cae27284f116ed5ca60da96d6ae4f1024a9057258472175ab91c0a108795c2e1e083faae0b1264a1652af8a623ebc9579244ae034adc23e421984322d3aaf9d5f31dad5bde2ee85f716295b4627c84df1429385eb828e1699a30e741cd8cd0ad7f281c69b84eb19b54cae99588148fbf03643ef853aac830bdcb20951aad5f1afc24585351bce1baab49c0bb03a15696ad296d11b71086610c8b44a467069c0e543db891a0bd4412428da53e44fa10cd6f7051a0f6c10c4b878d32144a1edd6bf16950a361ed8b472dee2d2c5a882190a620a342b2864b2c761224b498b872d5e1f4c11b8faf0c5a069c138923306ae2cdc17886c110495abe40b88430d0a))) (q (ReplayFast.packedGroup 6 0x279299bc101266d60ce2b5860b0b2160c610982c5049160bea8e805301be49d2c16c10d057e0bb2c15c12702d560a6028814e9aa3042c0ff47ff9b4635442788dbe8ecb11841c383d08c0b1674a3f87650ffe1812c13c2631bd96096326956d0bce0b7440d49a7953607ac4d3582385864b848f954d9a9c63bfc2ca535587ba4d5232ec45f0cb93a4e74994d8b04317742d6581f883614a2c0ec11f02d9606e166824eb03305940d1531b8d6e4c6ac0bc44d08fd605636586e2b0271aac2928529071e5b22796cf2d0dd560462318424b01f1abc35484d29377603c4df84f11375603e27f84f916f5271ebb489c6b01b11d41cc939f8d064e7c2c1580b8c962e94bab84310d0560262b985ceb00f1fec42358058846148abf5c49b09a91fc62b287f110065fac2c2580380d259e40938036b003143c80957ff8b4e16748b647058d821c1492252ef850e09f410c47af82064bba3bac7750f5d1bfe1be804d0dfd5ca60e281baab03544c1e89703006a0c7c12654b383c612f4bc6549988b652029cdc44f097e52028fec45507020eb26eec11703a606ba4cdc55503b24c4a4b3c12729a915a601e856892af0dec1eb894189520e82414ce29273620a2498c6392aa124262b6863e8b5f08ec2d749058dae0d1a43ac57327790906932824090c3218446284e5117121864628861117214cc42a94991261218643088c510ea266c42a890927d6255a43ac90512d1218643a896912822314036806909ca139c4cd886110aa065c25e84bb0aaa3e824a0c94110ea25a4462806900ce139c430814323fa068a4a0c87512ae231248bc1b52b01241627288c490eb231443a88551172139446e4875918a14cc45c485f918a1a9c42f88550d9621a443a924110b2139c45c487590be1b2c42a89090d4e52cc43493cd1209217e43488c510be13fc27888b32c8e213a42fc8750d521a9c074885f1bba259c2a586d32e52245a42fc8c51282139c920885eaffb45642d3914eaff7101c31e495b8c72109a484c8c5121214cc298895a90b321842998858aff314c4b9657f78bde57246fdcdfb0db55fd60bb81751c795fce03580690d5a1a9419a57f19c9e169c73b57ef85ee4ee2bf6c7ed046e501cbf5ced7043e09c414f55b780da01ac03486d12f9e1ab419c537b8ac6210c42288470fda1fe438395b693074dec2ca4953a77a0a14b0f4941896e25044a984db13055fa634882a4afcf17246b7549b8086526aa46c44f291937be0ba8deeaa8303d4aa0553d81e654f2a30c11f28c148669c19218a50f018494354c380c2530abf2c4a9074937be0ea978c903b0fa4020807687bf05eca4683df0b7a207400a80051bdd3ade0498eb6afc7014c9234e71858639c2bf0c53124895f7e31f91f10bad5f7604d809f0a515f6e0b384d52ef2134abecc16706695a86aab96a0afaf05949e786af27c95eeeb348037027606c424d97baafab041406257d38da61352be8c6ad0d4a0ccabe7c6d10ba55f36248849524a55f2e94681432ce55f262b882290b215f1e10d82929b2b07440e681211071362617d9252930b36244c28d94ae9b3e4cba657c5a196095473957c38da65f060b284d497530d745d457bf806e06c4b3c57bd89320e42bddc16302615bce17b924eaa0b1b4cb794d9daa0a3672bdcc2a3054a0b8c14957b78de659f2bdac53f280159f6aa484ad091e59f2bd9c08903395ec60a193eaaf5f197c31f57ad8dca42aaac5c6cf2b155eae04d809d06ad5ea60a0805aaf4f45348b086e522c92d4e1ae8b52af4b06641a357a38ade163abd0c5d12ece4832647c1b3191d512e24b944aaf3f4c0c293579b81d65e6abcec2bd058618fabcdc0e105cd5e66356858eaf2f049c98553a780624e9abcac7d127955e4e21597918ade1652bc7caf704763522bc6c11502b15e2e1638292af130e34212578782d60cd2bc2c6ab0b2900a62b68028af0712d40a1966eaf03059492793e52eff0b2c125577d838607140d2577b859e19dabbcc46707955dde2608eb6aeeb1a3431f5773882e110219bc337065d5d3601b96fd893e06ccb7e96c90a515bf62918525084e06cc90856758da2555c3585497807a01da564c35d1591243e4878e43292e4272b37d6752cdd5b8619a96dd82561ac2b50c6d32b15555e17c96a091ff01ac07388fe921f243caab4029805218fab50c2fb006d5a368958e8504b243726b7c2cd0495336e6b789ed09fe336a6b7c4f909e227c26a6d1530ab241aa4c2c5331add25deb50968d2dfa3532487c25f04a6393a484c98512ee14bc4b44905920a243c26d890892af255c26d8968ad8b39fc891825921ad5a7e369849b05f61ac2ab1d5631806138c5ee55f9a3b657e2ad5d253039d340e68195ab2d3d493e369924ead7f02fc222568782ca0cbab1fc6af0661318e1ae8c629a07340c6b484ef1b7556ae27a84f119f1569e4eb853513a95666b6296beab2b0b7455d4a21ab4e288429a8a14aab35564b704a25944a55c62978a1eaaaf42fca4b8e62a97f07c437a4c6f86ba31baa43c123024a1ac2646c6b5191948b607081fea45307bc0764b0f8efe42fc12e8e62940b1b34b6e40298ada00a42c746d5847648b2014c029053e1a3c502402980521b54adf96150de91b562b6864308ca52fc1158229005215b43218465013e039c33182c30daa108c01b86f50366) (q (ReplayFast.packedGroup 6 0x505c28a51bf8bb6158c9cf4ccba37e332ab98c48b2e6164ae211863cb25317dc5825433ae320a7c3239432b24f0a14321592586360daac91c41b0c85648635686a506615ca60909728b22303fcc88537582024dd2186c37d0619647e336867508ca190ac8ec415272d646e0ce833cb233037c124453d8aae14f2c8bc04107d26372c8ad83124b20a8ac89d2510495631e0449423318d64461578726b21b113c0ea817d07ba12fcc868011251164360be83dd3219643e23282c331c164360ea84bf29854c7e22783d5263d642e2b685949d5f0764757588f88c6623ac84c6391bf5641e25e92a2a8cf49fca3359058a1a06bac81c353052564062e285cb0d61057e0af873d23f963fe0ec91f4b1fb114c15d8726b1f703e40c38076b1f351acc3b54c3a9860eb2c7bc3d526a563d639d874f266d63ce7758292b1e315cc31c85ceb1df1d043d383b2b1db014c119856b306d63ae39e815cb1d313041d958e788d20f42c72c10f26c95b76226837d08194b6e33f92daa4d704a4b6e4079a4d601e28fac45123e9638e1fc85bf28460f2ac70c067021a03b2c6fc1d7055a1c8aa3fc2c10cdd519612994650b4e1e94932947eb1bb03f403c58db8f9e1422c6cc1030d021202a47d48f0111589eb1380888eef0ad413c87770cb55a9628f9224a8cb169c1bd845d07694b56a3292d5015516c62db85b099b702cc0e8497792ee336cb52850109f6281ac6bc4f909fe351a635cc3309e23022634c35d18d12d8e1ae8c6a96a72d4c5b14fa5898613249284e399f46154c7d24ccb9c7205fc7cd4c6f98de332ac10c563304163560bf8185030e3c9ac69d55727c95c36245970cb1a305ec0ae542586f65092c67c4692fce172401a83d0b19b075425f815cb197113c2ac83dd0901631e01183cab17b0254c5e58178042030ac04c1c72f3d3e360788f8caf3f01540a856c5886257fc31487bb0f561032affc431302d360e07e83f309024b5c03b4b099b0617dc584549f868e4f92a4ec65f30114a2694494c328e300541d64e439c8642cc86b82551cfd390ea38825d04ae390aa38d09d04c6393a587cb0f2d89392ea38949d1c7928fe12b825d1c95267651f899c9ebb3d74826825d1c65426e7d3949f20b13d7613182571c693d462b995fe98cf0d746334a3f83d628fa7a5c54b2f3e03b26f6cf5d1bda37fc12c8f509c9304b40dc4ded9e96096c6f64e3f9c92631c84d8e3f1c92631c84d8e40b19312a41eb89ec98bb0d7462e58c79c92098413182571c9938fe12d8e3eb18b229cc61c0e326b662c2c60c48f2c11500ea01855ab17f038c06d8099013a0bb4150494fb06e10124a6c09d129e5ebc4a6570d88125c34288579f81ca027c04d979eb17b0acc9434f4b84ba09947a558bb8392291ac5cc6a90d5a1732c5bd3590c81426e12e826504c6426ac5ac2a104595436354950cb167039404f809b0de25e7a9adc09d01364d6ac58c36b2ced62be04f809d0c8562b61ae8e72b1570b0407658a9b14e0a04b4758a7806e06dcb3c58a58ada00cc14282ff277a4d1c1ab8465036e1092c51c09d013e4d1ac50c28529ce0a8cc4fc109018562762b8989b84521652c06c5f13019538e79294e30c7d62661ce9446b12f0a5c3ad589588ca4c92c49cc11073a2ffac48c3bd09a9623e28f8546b11b4b942e7588b822a056ac44c79d0f8d621e3c983a4b10b0ea42675883855608fac40c7191c515e363ce8792aad70784bc6481d81fa20726d3d5cd2dad33c66ab956b1b4d289e27a8a2699bb33c4ab58cdc944f13ec6a34a099a9213fc5044a2589e213e451349578096255a510ca21144a28b2b9cc3c709a1551e3688338a3df5ce420491ef0d3a551ab9cc4092e7157f6bb395fd07821892146c28d27fd5c662b9863e8d8b1b14b8c4e038ace19242f18e02b0ff02cc15247f185a61fc2c3ed487006d61ee19a96e1289a05aac3bc6b10bae4944c3b587985020d5ac3bc2cb06420922c3ac2cb062e51a2b8ec10b03f15a8623a868aa1935a8401b4e7188d639c2854d71d0b15428620d952c9cb3125cbc44e49a142396472450a1a142096412a90a8a143428412f90c8b0e7076c0e981df1f4961c6551986f85ba2e02c36c44f08a644f2c35c20b274961a629894a8acc304540ea9660afab013cbea5867886a2dcac32c6b51749430e24590c2ac37586c1ab58638d76437abd7c5732f5d1d5e3ae82258eae0892c30c121024a1492c2fc5db30bb193435e9230b0b7197c9cb5645a29e167c865563f8d4e58fa2d0c20b064e1682003c45d000d429607880789bf70b241494dbf9b7e42cc891825321ad36fe6df826104ae42fa6dfd0a504b642725c3c53123c21f445c386e696570e642c14b2587ae12a453e4b1f963e36fc5928b310bb62caa6decdfb0d152c7e6de96451646178c58f56458bba17bc5944dbd8bd617dc2fe8dbc9b83014cb224dbfb0b637042f38dbeb0b717842f98dc68bf317e46e0585984ca01f2c2bc2cf0ce546fe0c391beb0ab061c0be8e0cb0a7061c0be8e06b0a3093c125984f863e4942c26c0310291612e08c8158b093483c9d25847823206ba145ceeb0515611628681ba9f23075c7c85843856e1c8ac20c4bf0a0560fe01d8076825704ac0b8583d812a024c763583b88a611747894e9385623a4ac1cc79b0e4160de029858f046560d64ec89d50a66) (ReplayFast.packedGroup 6 0x314e07981ec9893076cc254c41849a092c18182a7250d30de22b84310aae53bcba2883c985701a404e820d023e016401b82c7246a4ed41a4930d282e05aa60ec03f04c66372606c51f24152fa6164863927692f4e0be92b887b30f64a124ac18d4e542a4efc665077e54ca420c84107c65332420c84107da0f947484841a33e0fcc743478d8d4a1ab48264689828e04fca7845ed8596093a2d7d2d3054911c62388c531b9a30dc2d784f1181916be5609978875717b41d5430b8f060c2a238c6ef18a221044ef85af1082277c6288dcd186e1e346158ac1183a1b2c3718c550a621a2462084711892184c5f484ef330511c662a86bd08e121066e68c371582210460e478d9b9a30dc3c689df09e64fe4606478d958230745e986ef18a2315436585af0dc6371c30c8c4918821af4238852d0f192f4e5608c1d1b9a30dc5f484fd09de660c4ef45af867616ba560cdcd186e139c4ef84db181a591c535484b8c9a46fa2d7c5af18aa373461b852d0a6614c460e8c2b0f1b29ac7108bd28b5f2b045dd8c552a6e212c3c78dcd186e29ac42195cb05ba609419e833f06ee31240f385af17d211ec2ff93f08b5f1f4c6e68c370b5e303492197b1028630749198c2a8b5f373461b95b30c26661c4ef8dc715820b7462a833b17761b04ae58dcd186e0f04a8e8c410be61e3432385ae8f1b1a1ca2685570f19547636495c129265304166951cb30f37342798c36b30b02cc08857b1af6229aacc1cc0d248629aacc0cf2506a148be17b86b08d13373461b85d90c32182c5608be918920b7423d95b90c9a48bc3444841a61213cc60641e983d22102cbfc245043916be6e68c3709de2fa41e08dcd186e13cc27889df18a6371c30995b12d76064ca5144719b9a30dc62a85db2b721934cbd856330be5dac421884508e21fb43fc94070b0616ac02698f7040608943cf43ab8d8e0eac2d753f1aa6e0b749f88846b2f719349bd95b8abd707c40e54dcd9b9a57aa700d5cd06a537366e68c549ba7380436d4dcd8de631446e98bd332f614b441f835b2562572c53582f732f614b41a981b518565cc48d98c1d09123732cbec6cf1c630f04718597b94d665ecaf389deb2f71bc462984f909da3034cbcd309183965de0f3855eb2eb365415246878dd248bc34359738ac61b126e9c5fd158137369848c0c9b8f184c9004b7997d62f9c5d58b791561370e6e18dc70caa37326e1c64b0c9a370a6e8cdcb1ba619246e8475785ee3922022c253040601143ab597183360232cb7c6cb1cb21ac2cb6c5730aee0a4acb5c56d27d25edacb4cd4309f2287abb5c5632b72601c48f55bb8c9656eca2355998c8618f4995c2c90ce946fe995868299b319348df49ef93de13a4bb549ef93de13b427c8cd893df27b426f89eeaab35564acc4275812a09d2cb3d3a72a0d58262b59608aecb135408f9764ae37179cb8d596585120872cb0c52d279d621619983350596644abebd0551f6605ec7274e93840e3a4aabad5750fd55cfe16e9122970b1024b9f862a96ff158cc9d4b7d843e4aaa551d96132ca2a8c5be8b470c322cea5bec4db09e62d043708aa10bb22cec5a889b50c262d2435e864d26f6577cab695b9166e0d6c29697d696f30d74c124aa3b2ca658ccb085d916ca18643098b7d15462dfc5c285630d7a19349bd86852af656e440c8b770a5a14c43fc86cb16f2247c24b9884b2cb5b045a7596385ba2a82cb0c4ef167d615e02383a130720292976c5610d2e4bb431f52d3a5a608babe0d30f0c85334e1f38cd2a89b206c3765349859e07341b481b5254e51343799348a89b0b3c0e68369036a4a14235854f03a20d3417b98570ae6513432184492f810f7e22783deb2bf07540f657c18da65e24a2f84252f8257b2c2bc2cf039a0da40da92a708d61bccc2b595d83064cdacadc18311a538aea22943b02ce38aa186c45906193fb699d8fecb2b34e0c1e44cd3886e1604669595797b60e745ee59558c963b5a065c5030f8e1f243ce874f075a035406581ecb113116c2aa84bb075a6224281595389ae0ff2952c3ed13364a94c7d526983064cdc93488d2b2a3045c2b44dd588ae3752ca7c1cd00aa072aca6c05900ae073aca5c1a70a5a143c29589d6b293017c12c82ab25054b1610392c52a75651e2a1855eac070a14c52830f2c05651697b977b06a1650e84684351dc1650609081baa0a7041c827c055018541369c183cc9c6f26146dd45df8bbe17b45914e358bde1e12719ce331c6a38dc12a90529c6b097c1298e349c67413c7198259209943b61a6946aa177014c04550a3a44a63c4bd74ea3850a0a8a72dc38f085528fe51f90ed217609547514a3f947e396c13190a2a917616cbd784d729154af62fe90df05ba4af2c9fc6cd0dc564f632f8874a57717f486f92bb04d54d463319350b2770e742c159398ad618342c959378d6a30c2c9ac05900a60682c99d5573201513e1e094929a8307d42af4d378066008c0a44a25a89e350427c84ff1a6d28265128a08b263027c23180ec9a83513c6bc944f09e63502b68cfd71eca05dc73d55558a6235da6cfc52f1b19364e6c98d6d1b3d283e17b8332940f281c5158a0f09b628726c4c2f71b1137ce6f98f31030a383a6f9c17f02f237ca503d5552da2281aaaac4f12aa964be35386af066564b66b7863ea82f15e4a82539f8812))))) (q (q (q (ReplayFast.packedGroup 6 0x409477e855918a5671e26f84f1160953fe10594ff0465671603080651f85663688d84bf1f7946de2278453089a46dac86d6dd22794cbe997855eb1df114c33f8480b17b1174c77553983c262f298dc18b21bf047c0b54e3580a608ca701c193063a60ba5bec20b00a6019cb3b968f2f4608ca509c1252a0d1e0ec8695988dab541c2ca46358d6e380a057ca59148e2df49de8a1314e218d452b86c106ba191c37488450f06362cc93828510da21a41b580ed06a20d5417882ff05fa06ec21198a7147202bc75199c30daa08ac3488a6914ce38d45364a138cd6198c5098a6c96fb18d45238a59050a1ab42b9835114260dac53682cf16f918d65238a59050a21b443482f706a20d8c31a94e71d4604240768d8b0ae6284c5369351263619026c5d92708ca4ef231aca59148e0a1417b835106b629c431a93bd1b16191c53786b50dd22114418953914da437c51c5539948e2964c9e8a69332e28e231aca59148e0a1443688690af615b42b98a1314da18d4320866125ce670c6dbc057046518d62b98a1314da18d45bec6ef14d229bc5098a6d148e2964142886d10d2190448493bd14ce1ab41a88db714ae0d8c5be931b850a539c97384150842628400f935c9b6f1774181931b043e539c171836a9427296452382850cf229a46db8a130d5a0d441ad8a3905ba54e4342881523c23a9453855398c9a29c26dbc5e71471284e52c8a47324e4ef4232864714d229b44368869338a299c5098685102e1fb4a9c821f29ce3a8cbce810901d9284e52c8a47324e21a416999c329ce015c10f92ab14de284c6db84232cd138d652c8a4710ea29c43238e3505ee295caef88470e0e66342f98a38b31b66343424e3594b2291c43a8a710c8e15cc142835114260d6c71a8a6eb38b291c52c828514da15b4cd2864714720b743428815338a478453895df14ae0bdc36893d72856586c8ef59c594da291c52c990b14720b74cd284650c8e15b404f886914d267142118db714de1adc6e959c5b34a0a1411593252d1d36de5238a591426362c9de8647324e0a146db928506a936de5318a5905fe1aa435781a729aa57345388de709a62982509cd8b277a0a145094d8bb24e0a14a6786cd05ee586c8ef93d69a97352c6db8d8b09b63592803c207056209e27cecf9d1cde19fc74e4f9d8cf619f47354f918af60a0c31f4f899f12076c0ea81e1200d3e267c481d303ba3e727c4cf911f113e5ece28fa903a63e5ace2c1db03aa403ace1c2850541670630c98149b6756946d94a0d89be2832cdfc60d29fd256e232895ab37b06dcc71c49f0261631e1fc98e30b7e00d4c6380df04954e869d0933caecf480cbb35525813a5492948c093252166ee25e8c489d5f11340808eaf25c539261a58e48b37303c400359b7987a14d460b5633ac6636a2cdac5310a5e33aacd9c4310c5566c6af293c0b0cf45d478591632206619ac87d90f240566be2aa855321216466c8c8088b0fb019c028987cb35b125c26957ffa3065ffc86b59ab9846137c60952db88a64b6acd4c3672cd25b5a9a2c11726893746a15824a99ef1cf46244075807a03e40c0807497030254154872693eb12dcb378cf709ce27d2551cb7b15462e0256bcad115ae13c45654dc39b863742cd3c61731ed6696142890899d359bc50e8ce909fa35e2cd1c4bb097a3f82cd0c6a90d5a173accfc49502915e16bc284aca5f70bec97d599d850615ec10e599b8d7a14c43755819b3365beec0c96fb180d666e4e789d909de274ac0cc4fd09e62f72bc0c4770d1532a60b2819f303200c424d812322925e0262ecc5d195166660858728b32f1adc2f586dab32b0cfc0cf599388ca10926facdf502fe3ccacc8d8d5030637960be8de4b31f092c79282bf053963dec7b858eb31b0b7451c598b956a303cc128c0ab3130e1c9fa94ed2e31661e019802302a1660e35686ab32f3059c09858dd8da66372c68c01b004a019cc68581982ca067cc0c805102a1643ebbc94a2b21b19ac9cb58f7a78663a611585969efb09fc7be58dbb1b61d02c6ec4d531a764bc1658ac0a4f7038caab927ab1a305440d0527b8da649ecc69501781e2405ac66c13129e1632e176829caeb357d4bac5859a3c23a92c25cf432fea3e9ac1fc6ad310936ee8a991170cfe45626dac31509a936be6d78db52b8636eac1ec3731fbd60860b194a2afc70d1cc4257b18d521352634cc6919895dde094817099471ab435486af1dd6557c6fd85ce8d8f32343638ca2aed714d461e4da1930a3682b7ec13d028a00da629c1d318a517962ed976a8bbf17942ef52a580824a92b70c45b31d15b76080990cad3705f4c66563583aa6342b13c101319555ee35f957aab971adcc1055c181f661623d7c4530f5d36760188d9cab6710c4b6e4c1d87ea3072acdc44f31ed0bae14b82ea84630a64118557d821a589aa91c09f321d2cce04c8b32aa3b03c4c1f530d83164c32852c03b2149542e0c78d509263119449854b382f252caa4cc4bb29312e0e36b8b82a0a7071c82954dd83826502a66c091307951b603397e2a84b125cb4d541788b65dda9f8c2fb2dc14ed61c3959aa5731b24abe524784265a626cec01f2df92e0e35a8d9c93df27bc5c14cef85f258d2208c627082133966728cef0a6633b291ac63d0c8611a4a915233a8da5324a684e87820e53726e6c059248d) (q (ReplayFast.packedGroup 6 0x3240f083a51ede3d5427898ee84d73584029820b0496037c93a82330ef6185c30c85d90db20c7c13485ad1ade3c94484817329c20f4c0378dc3170612fc1d495110606082c6b7977f02aa018410f826b325e12c41ec91191ec6457c0f0873f31150c7e36c85ad1ac25444029820b0496037c93a817306065dfc79294e104d21d5c18f98c7233e44bc8c28f75220e114c08181152a711d5e36c85ad1ac25444029820b0496037c93a823302e60c0c134815500de1d9c93e877b0bb2631c30c8617041635bc7929511046624246e18b830496037cbbf821f047209ac0cf8fc503e240bc628875706a109ae79282392a261b6c41a876b04d63f441a88fbc8ef716b418f47678e821f0439c87950db216b41058d611ade3c94029824b01be49d411989090afe05cc075977f29c209a41e9831f318e1d9c8c691271eda040c33f87af33ba57fc2178379084e462a18fcd612a22082c12580eb2efe09a40aa8f9b07f6544c18f97028ecf1ce43ca857f07a6631c30c86171b861d9c7bc84a9009667741d3837906fa10bc21391b48ecf078439c926700c21cfc7ab811511a51cfe3a087c10e76040c33f98ef31fa13944b246d9841635846b78f252a22014c12580df24ea08cc484857f02e60a9c07583032efe538413483d30db2631c39f91bd227a3dec8c8910b2346040c08a84a900960784a9c8157236e1ce43ca99dd074e0de421784268e7f12fc3b3873f231244dc88491af03c2040c04a844f25111d9ec45815d03c23dca39fc37b0e721d043ca87a733ba4e6c7c246d98b5a082c6b08d6f1e4a5444029824b01be49d411989090afe05cc07580e306065dfca70826902aa0f4c0338b7d1f3647fca8998370d564f0c2589581022604c436c8f5f226e44f425484bf19651b6636c919106e6422a36cc4bf02b61ce43a087950f4e47f436c918906e6421a36cc37b293267747bf8f870a3e575a2d6c20b1ac235bc792951100a6092c06f9275046624242bf8173054e038c181977f29c209a40aa83d3043e08e40378067096e08b47e583a9242e2df45028f9b306e63dc6d791ff0ac2660c90181132d4a056c39c873f0f561e543bd85ad0db21fd43b3912d20d243dc8a181e1020202542268c408feb46bc7c291c7009612a41be83a48ecf040c34082e1198e17ac62b46d9a13246741b9914a8b5b370c36c8fd30b5a19fc84891c5232e444c07f84592a7116b61358cc70ece1adc3fa85ac9fa743d48a39141226a18a4ad946d98db23ef42f585e316593f2e36984d529461abc512426b84d62cb27e2c19f297e07f265cc4bd0aa632e27d4d133273644ea7d3c44d086611f47ccd2b701493cce1bd8f30944b54148644a07944a281a797d90d20d13c9e04994169ac3082c02992793199352e25f8d4b097a44ec8dc867f23812c6e25e84bf231d0f667b0914d1b76453c25f84a91a7d09a610585c304d20f64c76820b00a6019ca88824b02c208cc07193c3306d0f6613485c304163e64a88977f07b206647cd43d984d23e64a88820b2efe53847cd91ff16360f647978f3306e63c9a58dcfa71fce0dcc7e543d984d22c6c7cc820b29c2170ca888a0500a608cc9b4977f1f3660dc35584b11ade47fc7d495130496038c033822d31ee04c42b7831f0afe03ac79283d90cfa3584254983d1f3d35866ae95d11ac90f661e98fc10952012c6b08fc307b20dec3cf87950749358690c8fc7181a19ec7e28d609f533ea47f483731f9931466e18b831f7a3f4462c865518a13f4695d864d165f19245974fbd998e4aec55f4f9bafa260da7ccc26931993cc6032845d252936be10594e11ade1a5258dc26904160fecbf3869531da3bfa196d6fd096109a6134820b00a608cc30c86170aa21bd2134c20b33b2092c07580e31ade5dfc79295110b861764029821f047201bc0338f9b04661864484858d0c2e3cc4954832d064a05840b299d5006e0d44a3c854f0abe352c1348adb160a137c58d426985ba09a43b391e11f3238dc6d74f9997064af2798d9d900a6082c7cd82330afe092c1538d6f2efe3c94a7098c707a63cc47cc8fc7338a3f0c7df8f2f1f6e3f04c36810103ae012c04a837b09521c8cc434f9981fe0dcc7f18fe933b64f1cc774f31b3b2014c1058f9b046635bc2bf94e1318e0f4c79891ff1f463e647938fa11f523e7c081804b06f612a4c7793c707493cc67eb8fbd02063cc43cb87bd31de3f72798cfd31fa25f9479859dd8952012c1d259db9e663f847ef97e580960decbf24f9b84166764bbf94e10b8649b40c581991f363f3c1b98fbcb3b3014c99d59d789763f4a71cc52d0aaa38e2ce4cfc70ab23e627e2cfb71f9a18a47e24ff5aabe0a823dfc7bf01ee040475947bfb3a611f43de87bf0f421d441d799c91fd63af49ca8ff4b3ab1ac4ce8c49f33a1574e8a484992ba5674624e8036b37f13c457f534580864d12c66c20b31d960be35598cca677082c93c4ffb89a2125c2a54feda6763fb47fd8ebe8b87014c93a80df1d8a082cc1785bb0b8660dac17d82f318e6742c17d82f00a649d406f8ec5041666fa7fdc4371ff5674e38d87210f421f041d7847d0ab23e82cdfd9bf04656746029927501be3b1410585c5306d0f667e68fc307b23f02ba3d7470f75673e0aa81d530e6078c80659cd83aa05f40ab4b7d84165dfc7928b7cb397137c60f59c9a0c2) (ReplayFast.packedGroup 6 0x11fa1ecc053000a51641059919217602240218173060603bc1ec845f1ef606648b7445f800a5164029808901de082cc8c8303217605cc02191fb07b215640ea80610122114c39187170f72117c7ba8f5707ca63ba22fc0052176066499e915a87b30754048811510524a1c2298b7c84d34e8498f4043800a47ec021826900a6022406f8ec500ce036c105991929fe16d493986d101c26664a2c83d902aa3f2c97e860b01ae557c3b3815f01a6555c211854f0abe117c15d82af224d117e8de8cb923810f6602980050112037c762820b323253fc853800523f6010c029808901be3b1403380db04166464a7f85b524e61b44070999928b2035c3b3815f01a60c947fc82bb1fc1057e1058053000a646404480df1d8a1b44ccc90bb0b424b2c1908cb3033d035e07080db05ee034ecea86b1144a16b2021d27300a6001404480df1d8a42ec10599190b32010c0af80d701a605cc18184bf02ba1d043d383b329020f748d7415f8086014c002808901be3b1485d820b3232034c2cc8173060647ec15784bf02be0f741eb91308087117c15782bb00a6001404480df1d8a42ec06d820b323253fc1ec80d70b6a1b442cc817323f66664a2c80431f7e3f1cce492cb06420f740cf987d19660de43b38fed069a1efa021c2af0576034c00290bb02e647ecccc94590b42062c77d912920ba3d542ac80432695117e00291fb08be3f34701912488bf035c156845f0b42380c8ac445f80a6001404480df1d8a42ec06d820b323253fc2da86d10b3203bcccc945920023b0c7f483dd25960c840cf987d19660de47fe8fed33a64e547f943d980a6001404480df1d8a5c6402980050112037c76285b5041664643688599217605cc07080db23f6019c1ec845f0b863eec1548fcc8b87014c002808901be3b142da820b32321b4407080db333242ec033832502ca08cccea86b10c1616b62a791db0abe556a22fc00523f60aec15a82af1f6e168487843d981ae034c18184bf02ba1d043d383b507660de41c083dd2aae675421691c7056a4432002c053041616b400282a724f23b12134c269227a0ad4879426985520abc885415fb17a0572002c5ad0416014c00292792efd055e0f184c131d65b82002c5ad0416014c00292791e4900162d68053041649e42e185ad318e09a40ab81e3000a06640b9926d07a6082c029806729c254441258d6f0606038c6d7815f08a20f6426087f502ba040c0808741074a417a1ecc45f02060f6222fc45103c601846a590410db2402480d867f012a47d20afc17322fa447c8b4845f03c613043fa815d018e1d0439d87a70e7d055e2d698c7000a170c0cc817324da09a41e98053041608e40ab842f0eae3584a7095111e4a092cbbf94ab02be314488f80ff20e536be6d781c5316931461ac916908ba12fc3fad2890022530a1acc1d503c241ea0afc19902aa6374c6980eb01c6191c936805306b203240ea81e11f12057c83e81210a3e1fd21acc19924da0d64081810120b50d660cc926d02aa637407580e30c8e0f4c029821f00de019c757813b045a08cca1e99a7054207141ac8c509d5f05cc22983031a9601840298067271e36bca6686d90e464a1c33f87b9022612042a88eaf0a8e4fe4a834eafa01a589c81f4daf82421fd401b93f9330d362604880971da1352e049928e9967027c358838d30f9310628d84632f111d5e2d68053041649e43ab4b7da34610dc78b477ba10e10dc77247578b5a631c00285c3033249b4134815500a6082ca7095111e4a092cbbf8d6f01c603acc6998dd0ef645f20abc5ad000a170c0cc820b00a6055c5be8757267635bc8be4b7d8b5a014c10592792a211d5e0ab87570b5a631c00285c3033249b4134815500a6082c99d8f2504965dfc6b780e301d6634cc6e877b9e5e040c181819902e6057c3bd81210fea147c84b96dd23811fd66c4835124a51dee08181551f121dec3fa844f22dd1fd603092870e4e046439d90412d36403a3bdc0950126408a0afc19902aa5f44181817300ce0e448db8037022604847c4932f250e15340af47678c7a3fd23abc5ad00a6082c93c8efe82af16b4029820b24f2055a1ecc10120c1055e2d6820b00a6055c30b823282bf0254049902082af014c10585ad295600142e181992a2209a40aa85ad318e082c12598dd31a603ac07183032efe3c94a70817324da0f4c029821f047218740ab815f0abe153c286851f1f120f6488f8757207a40e480584bf08ba0dec07f94c28eaf046493e87390e8a06ba39fc06108ba12fc9a9991121050f66bbf81551f123c94030845307b21b64049811924fa31043a081010f4e41849cd905e8db34094b6e900487b34b6c04a80932031057e32389091b862e0c030806f0a9a0f64b3581e122f2057c96d80952201057e89d96dd20c9055e0cc81552fa249b4181864702e60f4c03383912dfa00dc089812106b23e2499781570a9a1d046a587a719761b648dc815f23851b6633f8fa88b5b00142e1819904d2055410598cd2a225dfc7cd43d99b8636ccad28fd11b550ec62ab8eae874b1e9ca4c431f8bfa5cfa135c45d0765056e8de83b1235d00161058d611ade3c94a8880530496037c93a8233121215fc0b983032efe538413483d30db20c7c25f845d0ef6186430b8dc304d60dec9a9879f0f461e843ca85bd0f7a67740ad815d000a))) (q (ReplayFast.packedGroup 6 0x42b2003c0e70bf2001c1b582d905be183c322835d126519162ea806b124e502444042df85b2001c2fc85d905be175449786452bbe211c38390eb0d091916036806b0c8e193432589271ea224a216fc00712650b6600388e881d352dc430400781ce17e430d80dd05da184c035806906d60b7c16c85f90c26186c073836b05be03a433a80dd05da001c479887d0c9a52e489240078bf2184c30d80e706d60b7c074867501ba0bb41e9835d000d0b7e03588f7132e263c446835d28110b6647d889105ba4dc2003c06d00d6019c88b9159229e39cc86582dd05b20b7c00345f98de2605443045cb8b4e42d22e1d39d0d564f4a2dac5630bb6160a2d6c28906ad168614293d706aa1ab417b92852779116624891de87b31ab435486af0ba65a8cc5c436580ce01a40d0428b8c7a190c164828a86b30d646528477194d0d66239847b195d0c9e30c93fc85cf5c6cb69868484d318642cb4215b3661a0a0afc57104161642069d72b1712137c5bd404381a6057c02141a980a202220afc5c9318e1a54033810d078e0afc9bc80888087034c37983c901c2034c044846701d6010c0af87010086034c1e480eb01c2119cc63815f0b921a5404480510072007ca2c957d000a05cc2e4920d0886091434a83c908ce0384075985b2982149c0fe979b05465ee4a4282f7064e640425084a3042a61cc1349565022e04dca6481a884d32a047848a95152614d454d421588863b2c8169011206a334c818415f8b92631c34a808900a2007cabe86ef048a5164002920d30b6172c0af81bb2782556a0afc69503a20b9c0c782a32f720d34507415b813603b2069d82d01a503d6ad799b71849034e06982470606516402185c9000a631ca60806702b60c9c10a810b24da0224900801d02be03b422584672306448c7858f691fb603d48bf82af012204540f19906842b034c12285c50b960854069815b064e010c0cf40f581ea3c1c0818ef881eb03d407b911e82b75164002815b04d20f24070808900a207441528a468627516400282a484d3056c2e585c50086034c1228165033e0856028987d01b602220adc0d3048e019c0858089003a056c1e380ec82b70014c6394c1008648040af80d3031e172c19982f70b921714a2c920d02b64e5c651415b88860a74322986681a755f40699459318e0014c1894c100860f24900815f053a056cc8c805122463da48b193dd095261c20add8c7000a530402180d3079248040af85c92afa5164c18829d0b8a172c92884970e1218fc221986681a703ac070948e808700140cc819b28b2010c010801f2502034c357815b2afa60c4124829d01d60f2424b835124a662ea0adc33b28b2066c0cc81d102b6291a0afc15f2bea2b9c67d86011645057e0af8d010bf22cc20afd4f915ce17cc574415ba8b212d400282a5305a1bccaa44157a12a15648e740d788c2396490640d381a660c4189990081a75164002819b033207441518a468087019c04480db01c20f240218031093664ccc8c404383320224070810d01be036ca2c819b000a019c01b82153202084c14e8245042a0f242e285c9092e130c31f855f0086477c1ab83650abe0a745a9966b14a1010e0e4821924a50016029820b000a022406f8ec50086631cc764043800a014c044804301be3b142dd98cc8087082c02980053232022406f8ec50da2166485d817301de038406d91fb3332516403394ff0b6a010c2e18fcb01a6019406b83dd089e055c0ad815f1f823e7c75d867f0122589cc7f87b91fe2637c2a78fdf064267520afc3dd263e09a43d08eb91d661ef42ac98ee82b73b0c1348ff282af113c1ee83032dba12fc0ab83b30f421ef40af847d02b61dea0afc5510a9a3b8c1348ea882b763bc23e905f086e3b6206bc0db1f961b442cc8173060603bc070815b1f46420c7709093097e0dec1eb809108ba055c7988eb7211e0d64805854d30ee1bc406b946a82b7036c7e586d10b3205cc18180ef01c20f640af854d0de2035c22c84bf2d361d043d3815b08ba52b4945415ba35e0f5c0ad44598b3240047608fef01220f5c79981d703a63f8cc7c8f9482bf157c0af84bb08b6339c4b083d725163fba1ecc3030aa215542a6815f9ffe474478f84bf08ba024494540d380ce014c10580053232022406d80df1d8a53fc2e18fcb01c26664069908902be15442aa854d2371057e02980050112034c8de9999211247ec89c80df1d8a082cc8c94ff0b6a0f6422c91b502be0dcc8c643d980a6001404480df1d8a42ec105991929fe170c0698ff7333242240ea94591e260244030804302e603bc93840d380a6001404480df1d8a082cc8c94ff0b8651648fd8043060603bcccc80d31d7a3b7478b8efd1e1e01840ea855930760f94c7787bd0f721cec391800d3399034e02980050112037c76290bb04166464a7f85c323f6010cccc83d91fd60f9421b8fa11ff2034c04885590b4219fc96d892d0de624822d0c1731f8644bc0c58437269a3d5a069c3d900a60014105991923f6022406f8ec529fe08cc305961501a6075c2d6867f1f86168489340d380a6001404480df1d8a019c06d820b323253fc2da86d101c266647d0832501a516b61ec800528b2075c2d68feb0b4246122d6c3e5086e112466a43d980a600148fd808901de66641ec908b20c24204229867f07ca10dc023845f9f32) (q (ReplayFast.packedGroup 6 0x31d636b940e96cf4fc4bc34a0f8932283a5aac5312a3e2d9a42ccbe517de21645aa8bc298e720b48f081b52a6e14b4b9093cc96ab5d645f592b1105a4784aef864706ba1aec41993ff16aa2cea638c1752cc12d565f38a1990ea11c242ccc7110b231dc5e18c7b0d6a2d546398a191ba531ce323864d0c9631cc43a8c749ac314fccd64ce799ca14c429a8ce69a9702fc0e64d01b0625e8267ec6472bf91fc632587f099f719a433580ec90f721ec9cb4ce98542483c6db4ce18fd6200476b43119f9e39cc8aa91531ec2453c01e831099af037c0fe4cd599aa335c21984311e05335e8ae84371e0933567839171086a457a667c4ed199d334e14f8cb9854632ce08482ec995f60acb314ca7af2e598a003c00728ed329600395249947001c7e54c79800e6752628c00733a12df6003982e944b001c512432d800e0cb25bdc0072ba52d4e0038dcc9663001cb7e4b23800e669a58dc00724f52ba600399a895cf001c91a4689800e1a2254dc0072f812a5600399309527001ca784a0f800e5cda4fac0071c55265e0039350931f001c96e4969800e62aa499c007315124be0039674925b001cc534929800e4f0a493c0071e95248e0038d749233001cb474917800e39c247fc0072e9923ee00397be91ef001cbdd48f3800e48a2474c0072bf1238e003955691bb001ca1648d5800e59a2465c0072cf1231600392e88e5f001c39748b9800e384a459c0072a7d22a600392e69147001c9d4489f800e4efa44ac007240903b600380ec806f001c01b4891800e476a446c00723b92206c15833290fb17549de487ba41a175a434c5732fbd21863a387310269217e05f82a28fe31c1c3f8868490b331dc2f78c7890ab10249f9484fa362469c287903a8163001cc0f81b727a6106c1a697c10c824814058844490530a14b0f99268feb245cbaf477b8d5e5d7a3b3c46b26051a0e6708cd719f919be00399d1300a00da2fcc6b10bab001c987436593ea33a216fc0072a564f3414099d085b70c5cc18415b800e02646ba979e81d305240a681250959039e00380bf0546172c17182e5039e056cb5f841508c6104c07395e52f71039e018828124a50376087956680db0914ba7406ba4d605aa034c2b93371019e1bd83a080bb1abcbd8402788621442012c23b0bce539200dc2dd2b91001e341887b05be039c2ea801b0cde001c074825904be248a003c0e705be175443d801b0cde01ac0348067000e383470482531c0d001e07382df0baa21ec00d80250cde03740fb81c703821a0c036806b00ce01740038e4d1ca6387c6ec892305b60b5404981db26021c5c391844f213d001e07382df0baa21ec00d80250cde03740fb81c1000e01b4033802704a639a471184bf25aa0c0c705402781ce0b7c2ea887b00360094337800701ba07dc0e0836500da019c7228e411c3a12fc16d82d50126076c08c86f1068a0c0c951844f1c8d0096341887b05be039c03480671e56009c337802504a63eaa013c18502fe0954794402580d2019c6f8401b804e22a400d8233004a0b7c3b380068bab22a4012868305be001c0348067004e17543bd99910bf117562ea868310f601ac03480671c6661540c3817d30a6094c704477ba74a1d9e30c83468bab0d9437990e281d31a0c43d817f00d601a47d682551f610096341887b05be039c3b3866f0ef617543fa85f905be001c012883901d20d1a3fac06b00ce1efe7ae90511c7a095482c477b8d0607ac46285d58de617523b3c5d50de61a0c43d82df01ba01ac03388c503fe07ac72545d58baa1d9c497806700da10023b3c06b00ce21ec07380dd05da1a0c16f800700d20b741a3876730aa392a3b3c2df01ba378234dc3390d5e1352341c683000e0b7c1a388c510aa14b434d88588d071bc4341475786b65cca39fc11932091c2622783ac8c8b178c32246d98a1a1092341c2df068e001a2fcc06900ce635470281791bd10b7e43d83650de6009c00d80070bf21a0c11982df0676039c06e806b00ce0bb430e8e3e8c8b1adc322468390f617e4341800706762372341c2df0bf2232cccb882f105a08dc8f0889510d2228c18782f708e2506c47142df915217e436882df0c1a525216fc8a90db221ec34180070bf20cec46e806b00ce039c06e88a90db20bb4013801b046621ec71f85d911aa0b7c2fc86d100da01ac38488b90d721b6c6e9882d0c8e47842eb857308e24ffc47147098da201b403580692946479447146d980da019c308840285bf21ec45485f906b656dc30882df0d070b7446a42df80d617e4368806d00d20d6caa386ad0bae191c45486af05be56dc30885d9000e0cec46e88d511721ae46e946458c92374a307cb1b1fc917e6003833f0de20d922e5c0bf05490d9642f806d00d22184a5384d085bf01b403497d2800f172c42782df06ca001c459436581ba01a403383650346050c0fe42df80ce01a40d181f110d1001e00388dd0b96213c27888c5094601a403382df0345172e2e5806900ce006c0b980250946053c6f945cb800e237403480671166332c07385f906060dac06e817303ee01a40338df3038201b403584ed0c1e52d435496d70b9605fc73983071c9d183e034806712d262b41ae817f1f9d17e644f806900d62b0425645cb80d23f3c1ae891885bf07c4c68400780d601a40038ac12fe6533c47f42d98b96) (ReplayFast.packedGroup 6 0x2d8c2f58ac8860b1bcc1828f3314bd2b5e56b86670d292b5ebe382a0894b57942934305917e34e4379830526de26b2182c8bf1d76631469c8b2302c6170436b830505fe07f4b6b812133290c162ec85c1117e3aec69c98c516464dbc36b833f02c65f24126968906ce07f47cd90cb15ae2c0c7e783050b1e1584901852d1a9a4534bc784a51e593e6e2e08cc996c617ac5648b0296c72d8c6644ee382c63b8a69ccebb117e170469c8f798de63aba69cc3c1318a176445480ed0cce583c2e885773062392a642d5271a712b5e2e086d7190a17ac56b4db19ab213e45184d5f9abe13c46d84efbabc6302a642cc9309e2321258ec2ff33792c0e58e84f116053b8e90193e89d5f3bec36b8ee31d5d3aee7bc8eba9d5f5bdc7574f89a4863e227cac21916713e2636783c1091e5d949ee4f79ac2a3de27c3c69524b217427bccaa10bee2d1a662cf7919893dee02c80369ef3170456485f718d1331657285f719892236b66888c9eeb1b3c1e094a30ba53dce367944e9e6311049fc8f309e2f3c5c14f4a4b8432292a7b6c4412ee61524af24f6396624f7271ec6b50dd122fe71e88be9ebb0d749ff4f578a5a579a71ec6d72f6e38f27aaca930b9d353e7928d4e9ea3015c02c81d09e5f23cc0e84ef9806e24a4a8248ad915a3be2795c49b1e5d376617b941a8bd34e2cb058dd88b8317a479585c111593cc691283fa8b2720e42c94f2b8bd2170477c4f0f8936059c26a4ef9957e178c5614d5d9aba3be42f18b149df366fc58c4d5d8bfa17ac6d684f11ab93af695f93c9053d2c5677c8b149be300cc0118a089a9f353c1254dc1b38e3af22e0d6530b81352612386728bd31bcc2f44d178ada5a7a57bc4f109be345a54ecf2532592826c6285d9135f24a42c745e98bd21704c6285d914122bdc4d793e92f461aac3528df1096526be4d78a092c8e352454e8af49a9328242e085e91e62631436981651b82352454e8ebbad222a826e0c5d926d1352659180331b3a126cb7f4d1f8bd6347a58ecdb10bd62c7257bcf0f0b81282654e85e90b821b5c6a48a0927d21aac3528af71e5612ca57bc5d92f325f8a504cd49135f2a744d6ca090bd626bc57b84ff135926be27889ae9a9317047898a9d0bd22bd475d8d4895eb370457a84e515ed370627884df1ae617ac5824d498b8217a47988f0f0bb25e64369858f0d5635243698dc108093d2ec7383fe9d7717641de83fa9a9f0afc14f4d49b18a17642028083271e001475d88a90e5e0a8257bcd490bd62bda57acd3b0bd62bd2581cd5f0bd62c0a6a1cd4f09ca350a799c4f12c0a2a1a798cf310bb23b6676c84049e634fa435286ab0bb24da42cb936f2f3210141fd80051d763704224829b0d2a11a4bbd4f2f8da65f6a795c11f029201647874f29ad9257922f4ca9d0dae17a278bd61905413c4e2ec97a3318a163c355857106593c3e2ec85969e1342ec2cb4f038a5e36c277ec1a13332067a521c56f321d17a6bdb8a5b0c0217a45214ee181c207f254ed6150b8126ce91c94868b8331d437985c08fff0bdc78145c18b8226cc2e08ee11d5e3bf42f587ff09ca35f23ffca9d0b823b8477e85eb0dae490c3ff4f03b302385254ec5c11dc23bf42f58a9c9dfb3b8455e4ecb9d5e13947654ee18b8217742fb8abe93673b842ee85f72dee13fc4d94ee19dc213fc7574b09adee13945844ee389e23b8c3ff4efb8bba17dcb7b8ef989e22bea772cf251d8a0a7a771c5eb15f13abe7578b129dc326c42f58a2e9dbb64bcc894ecb960e17ac6be4d91ac663642584c6d70bba2c22757c5eb1b4539c650485eb0bba635c4d84e418d56148a703ce7304c642aa2e2c4910d61170663a8e070b82390473898c50bb21a5475785c507f53abe2ec98c51d5e1a5470998e108093abe36898c50bb2091c2ba85ce9ce3199433398c50bb203b404184048b8b091412383bb077e171459888a916666384761822f00b5170670385d907f6631463a86d11c0e390436b93091d5e19943338e71068e0eecc6785c11dba4cb49b28ecb06693b7617b987a9db34c642244e719c0e39049848eaf1db2633c7384ed98dae381c72083470da263142ec83312a3654341dd8ecb9c022962757c6d71c0e390498483470da217647658eaf0dae63142ec8e071c824c241a38ecb048a0eec2e28ed19d723b0a765c6d10bb2173ccd086ab066a05ac08f84b09d8722444974eb9880a014425a4daf9b5e12d2720cc751c0e390475c86f31a8d3aee19881930671351e75d8ebd0bee34e669c8d469d7b2bd42728af69d77549c26f84f132513ae6c6285d907820594a5197cf048a2dec759c08108013abe2e685c507f53aa61b180ec9c833aa472086d7140d3aa670383c11ce317641fd4e69895a124c59884b48aeb15dc2ba4e538d561a2425745758d5615d41964e4d892612b2440c2f71101392e14f8db70541391635584c30b9938f652d86011471381e7208e0709f638f2720c6f318e938f655885f717c938ce27c84f5139d38ae35584c72f9d388e2808cea9c3f387c4e984ed1805387e26f84f913a93876cb484df09da2842709c665077e1742703cbe30bea30ca701ce031af613fc50f4e0389ca5cba700c6af278a238a6f8c13f16a537860b38ca29bb314fcb104dcd9c020ce2440c88106a536be0a388e89aeb0914be74c7b8366638a63bc13f000d)))) (q (q (ReplayFast.packedGroup 6 0x1b6c41691e11c6226dc4dc89c92bbe191c32a8fab138526de17989fb138234d44db4e3193d60bccbb44c77a6320ff24fdc4f913d60bcc59f49eb93d60bcc4da49eba6120bcc45ec4ed16811a861ce8854868327ec27489ea85e70d0417989a086830bcc27c8a5f09da0bcc9848a6085e71aec0a986d706821b6c41691e105e61a8470f89d31c6627941ae95372bbe4ffc29686470caa27844ee86cf0c2238c245bc9d309e22762350c6bb02a61b6c41691e10dae214435089db18ee27847ae89e48d43054c36d882f046e1f4c2b291ed043e12d498484ad27f23704c0e89d50926275c21589d12186102425e8fd485e7054c17982f509f21aec36d882d23c2304c1ae93ff0de6303a17ac4ff09f2301a179c4ed05e64c2445e84b5095a051c355989b12450bce27686d706823f34bb093090d76054c36d882f0fa605b460c8bf3116e22ec2b28fcb174a47b435082f505e601341ca84ad27f21bf42498c150e8e10ac20491e901563f527e6d30913e53f2e36d882f0aca59544124fc5a822172c06e885e8c0b18343024fc3854657bc1524fc1a41657927dfc147027e24a263bd7b70c2e3ea459197c9045631da7dec259222d2dc623d8b70887f11d421f4fbb843e3702638c10118e13ede448828129113ec61e6838909593e567ca8a469a7300ac69c4a438ad6290a42cc6d710b139163678e4485bf4d8416f4fad820663ba363c6b90d8d3b8e35e8ee28a7b114429e4e138202384a1efc0f907bd3eae30696c69f53185c2cb4f738c1a3dca036c57700d936760198d9c9b13024c6c44fa186465dda7c3c05f25053de622696c49edb03ecca44f4b880e652a799c2af25b525a604c89689e6317cc9bd4f138d565092771c5f332f53b2e0c299509d7707649ba453d83b214f2496d6771259384e22793548dff025c37f4569830a15a2703d677300537ee36593b4926759dc4994919acee24626e0c85f2eb65afa6c8d16322da0f548bd4d6b878a5ef26a3d2b10fe220d2508c35d22ad22fe27a8501142122b60f88d4682a7054c4568d6b26de22fa661c8c506a12b8e57185f7198535ae0a98c749aab08645e74d4d8c9655ea6a3d9952842072a6a1c9932762262a664c1b32f693316aa9847085df0a6c177416d82da607424a84ae95ff35542fb8afe9437125c29f961c941b283469f84f914352c862788ab4962b2ed42788bae961313c4ace4b03983e13b44f04af598721dde2788c0e8ccf60c41a8460587825f242b596bd1ee50c460d2811f03450c167e7817f1ce5054e0a98ebb0bb20c1445f98c506222c8c7898597003e181491384048c0b5e8c34a946f261249d47a5431182a60c14379930916123b2a0a9cebb117e4dbc2cc85c10dae0cfc302866702a633141b3831082a718141828ebb117e4dbc0a985c10bb21a4475c928525a608cc14c96988c0b054c75d85c1164222fa0a9caf51d761b5c2e0833f117e4dbc2cc8cc9198a0d9c0a9866706231a4458141538b823aec45f8af519920d9c36b833f26de3314855867907a645640a990cb04ae18142c0914c82a7170475d85d9117e0c1457a8cc906ce1b5c19f936f198a454c8ac84530d2a2c5417282e31f12166433c98310492645442f90f9006200d410085771bf61ddc1df862902e217348a886a708565b24920852524ea054c70383109993631466486650cce3e7cbf44cc98bb2631434a82e31992384c4544cc9b06209241b596989607454c33c91171e66350c08190cb04020aac5814b218bb2631434a8f8705c60b941df80ec95eb2bd452c4b1585c64564855936f0bb2008458a92b32f7245442e880bd2c152bd666486911d76332417183050de617642e08b211a8e4c242208f6d15e9351e2ec8ebb0b82332417288bf318a35344544cc99d760c1445f936f0bb2351c79885c1318a332449192d3006a0a04b0c93311231351e75d8305117e0a7c14098c5124633262ec8eb896431abc354946933412c5601082932566453487c90cb0b0218a412b8b209607096c90f49ad80b212d2182c9ad060a4d0c75d4af5abca3034b6b49df9ad636424d6c3051d7619e445f83d30b821b5cc6285d9067e277c6a38b232f92007c0198d9d08563b8c075844b06d623ec3798b15135a4ad4581915322a23c0421980f72e8e11fa4d6c5d90b221aac35289ad15ea058cc484b159d7617644ef8d47060a22fcc628b230066170477180eb06d61bccbe4801f11f6093436b833f0d2a37042348b1519925912771cebb060a277c6a388bf318a2c8c0198d9d1d7622fc37998c51646152c4d68ee315e937062e083670bd62d8c865825b222d351e4ef8f7895af0d7455649df9d7622fcc628d4713be22a445f8ebb318a2c8c2ec97c913be170418286950cce370456b8f9f816603b26e0c033003e23ec9988dc09f3701640e44f33b0620924757c20b053d351e45f86f31a8d37ee2ec8695318a22a475d4b0396062f626e0c033003e34e40d88ae89a8737ec72546779a8613c4b9a4305860a038406f8ebb117e176417286950cee1bcc2e086d7067e351cbe482491ee637045038083161d351e2ec970b1a8d0c1675d88bf060a631479986f3135a3abc57a8b2327d20ef4c104f338b820c1407585d9117e0dac33283bf1c2662e4c18835114b1353607586651c261a541249817322934e6019801f123209f40764b038b82) (q (ReplayFast.packedGroup 6 0x411480750198ac616aa660c46b2b3127264e4844098cf319c66050158cbe15ccb5b4a9983d62a62808d5c30caa5fb4421500f8baa17123f9c39d0fe664ea7e8d7972dad3dc63239442946b10542364a0d941a28d2128c0eb04a13a2e235854e9bff3a2c7e88dfe9d0b3a1483f81811ee118de2bd8636a01b0d7462f46378baa18dc04e8ce4a0134d8462885249fdb14fc3374d6788321102678c53f099d337624c962e997b359cad195ac87231a9c35283908ceb037c07086748c6f19b42ea863701c63fb2631cc6319790c2e36086e906162112513ccdd144e33c26b3cd672a9a358a1f0c3e1201246b41ee91a0a0130f941eb91ba9ffb0e1c1db959894ef29dc26f8bc89a4f3ff46938d56a00b32dc800c35d18c1349e1cb839b1a4d3ff61cc839b1a253fe635598af11213fd61e69779301d365e9608d9690971af44254ff1b15e28927f6c57919ca484433a4feb8832190a7f4c4630c8138de27c8a2c9b435a542924985930a38dc6d0852f1b1d3f9e3408bba9fcb4e0c26a4fe188324d1a7efd357141d3f567eb9153060e434a7e9c6cf1526175a733ce6707da0fcc8984e679cd60f947334f39857e51a274cc50f1d313a2ec25818102f63ce258ccb1907ee0fac1f88e8a941f15ccac58a0f006d3a3e9fa947527a92c6658c83ed07ca3a7258cce8f07e646b2578cb1908e611ec5784b19963211d45764fd1afea386a680c65f30b63404bd748698cbe21a27e6c21d194a175a7e5d0b921ba09547424a1da41a39849ea46878c961a1a1b2ca1d06c93d5e256932911212876b378a1c9b3f05fc7d9459b8b3616742cf916e8b37433c2cd90d89b2745ec8b184371e1535e6bd789090c4135b6c8f863e9ac348342dc93d499cf33948f9991f0af24842672c63f0c82027c2ea42b9a2aa3f6418390d4856f0ac415c82b7220933166738ce5336a33e2446c6ab0d4e2232639d1d5222a18a48e44a2b8c9646fa50eca2b09fa138c50e4a2b945613ac6bc4bbb977635dc6dc85351b252eee6b68d9f1b2519c61618670962b5dfc19a490b8da605946b04853921613b44294a31aa521b6a50bd7410abd26de6c084ed146122b628084e9142d0bce11b96eb2ead0a4614882f317751816325865519350bce1488b370522295c9a18291115a26dc1798b150c0a2eac5d8c4f5175d2c561488bb1162a26dc0a996890db620bc11b8c73177a2eb45dc96d9176531ce9c5974b080e59fc5ea4bb18de62c524dbc2f305222ec426f8bae915b054c14882f3115a2edc52b8b37198a1ad45e048ad976e26dc5d7839d17590bce1798291162a295c36b924311592c561488a5705222c54179924305222ec42728bb493f7026480a469d8fda1f0c2c1869d0955219e0da981285230a4423843db93066274115800685230f6c14886bb02a6219a1edcc7307b522c65e384f117990f6e14881530d761b6c41691e111610a4636b89fb05220f6c7e88f569f7751647274f57904a1bcc7dd43db87b61bcc0a982f313f60a447ab930914be3d5c7ddc4f114c93d5e35d8cc50de6490c6354cc58db620bc11b87ed10d931ce9a1829090db15947dd913e87b71bcc7ca429187b60a4452348678db620b48f08b512dbe2d32148c2f305220f6c43686bb02a62d445a688670db52d862b386550d890f6e35d81530db620b48f0886d07b622c653696df14e10f6e17989fb052221b492183db11621aec0a986db105a47845b0974b18e61aec0a986db105a478441782371eae577cb6f8cc50c0a576a7abcc5918621024a1b84f5189e18145f74b6197b25b7c5ea48b18d76054c36d882d23c2303cb6f8c1287b7054c4fd930916c2054c4fd930910da0f6c35d86db105a47844588c7398025b7c5fe48b18d761b6c41691e1105e1fb4c4c88b12dbe310a1edc3db17e12d8652f8a5d0d761b6c41787ed3132299a458c6bb0db620bc3f69899188d21b6379829090cf20b48f08f572d950e7e3258f5719210a461488a47052227ec179821924862cfc2788b6085230a444fd86bb05e6054c52e8a650db621b427d84f1106a296c52f87fb073e299c9ee8605027a29a45918a392e3629b21cfc6bb0db620bc11b87ed10ce15945d2913f27f20e7c1ca8fcc904b4c2452f42918d760bcc4fd924302a61b6c41782370fa61b5caa48c7311623f2c3028efb0ace0a442788bcd184a122420496ad104a58b43184291980a10241488c1298e72fc42788bf691631aec36d882f0fda0f6c278989918650f6e35d86db105e08dc4588c09178e15945d291ed009a0e5463983db180931ce6398c129f9b298c1edc40907b60ad27e5cf931b3a2c8c37a4f5da04e22a4c3f80ec9a132c8cbdb405b8102016a15ad3b12eae4eb415a96b897bb2f7427a84e918052f765ef84df17b927ee1798d0913f61aec0a986db105a47847e684df0de63f2c60f4d09ac8e12d425693f90d5e3d724fdcb092c8e27ea682cd0909ca34127e8d7b727d23ea42b8963d268608b27e6cb090de6303c7e5d6df33552c265848c0309ca301a7aec4931eb922b60a188ac9ebb29645238e3182865eac4e18b3093f729942728a6093d7192c9b649c98eca0ff24e1c2fd05022706ca08356933f147c94942f388e2267c17989ca933f13e44cf82f3175d267e1799309133d26de5db98651781267e2768bb085e70bcc4fd899f13f627ac17986bb02a6) (ReplayFast.packedGroup 6 0x483443451c799f618fa8e1d59108e14706672864308ca263a8ded78d00cd46ee36893dd0782051c34485d32373091449151b7893665e28d6d4590891468624c80369c8b0f048a495cf092e4a9c72250f185025a624dfc9bf088143ae05c90f0a0475454a834f35ae32190c334978885e7192c1794d679f52106414c84469a032c6c1dc98dc98ef1fdc42190ea93771abc51249b9895a667c25a4543a24e4d0c2a148b7817e172cb1e92d28f0715cc68045438a861bcc45b4543a24e4d0c2a19127236e150c89389bb052258f42af8f350f064c2422084150a9d150e8d089bb0abe449c1489023137258f46b397690a860f0463b8448a0470a446b39127052226ec99481f1214215fc1178b39232244ec46a803706d60b2c81151a18522449c994963d1ace2ce446a91ad2dad150e4dd97690a860a44994912723422ce28dbc4b5038e11228dac90f154108d611a820d25fd46b60e18448a34323548d091a783625b5a8d1c1b106ad1e0e20d8541088a02d407687830d5617540d9981ea34317548c4932522753306660863c937b106401b49bba24e4d0c45bc9bb116e4c244de49bb937622de8939343224e591cb614767916e1aac3b3519fa14246448c4466f991e19ba71bce372d3946460d8813b0395463e20a84409ffb0eec7fe518b912217e28c4d3670c7e0a2401b50a182825a4a45bc41b2ebd0bd617a88b68ecf106c9ce90a1036a1d9a8c2c0352b09454610f835b25da161289dd13b11f5450ebcb930b05fe0d4a4b4c28529ce3a8c7d480bd1232581c4b45141948e191c326887514d144f614292a0a2770a2448c45c38a5a170a89cc4072c5144d63c892e2a267191c43a4e23b0d2388ca1c40b18836649c41486ab016144c614288750cd64a82897c39d15f944b6a0398590fd5449e0578290a2170bf481150f7847630fa570c5fd15c12096412816114cd209652e882514c243dc2728a64a1ef137c52f86f314da02bc535856514e2192c72093f914c520964128a65261243da720c5352e19209652c8a47221617047208a6b14e21ad45d2839d104912ae1ce84aa9c830bdc75198a127ae4ee4a738969003e06ec6c5854108423902889c573125d442e8858a5ca21b1934845510b8522291c52c94e7050a3b241698a5f073a251c5349719327a29c43238a6d0d6a5fda884d9552bc25aaa883d3f9184943de2788a5ea1eb30f42788c12a1d756e425d891e9c6738ccbb6508b8bc265ca811c57b32c93cae0198f2aa02b15dc8754feb8c224052363c4b70d8d3ea62bc8fea9e5f4a34797415b80aa056a7bcc10131fd37161be8f788cdf4d843374969821225a2443d447110e3712764d8a12046007c01193eb1bb21ab40dd93d69bb3649c6c58424990f1aec64342158c9608526a0c64d26d9162e1ce858a97071084af249c7ac8e291a0b0d4bb0dae058437a8fa9138d287e0b39884938f1b5c0b0967d1bb1260e05c97a882c31bcc0b089c71bb241844c149c79672271c845990b170642aa4e3d30902c3642c85586d7138e058450f85950ae20d1c87b4a1f9bb2271c0b0910b0dae1bcc8558e1f25f21b4c2ca86ab212e0d1c50f992102ce0d8c49490f501721574151834d2dc905866ec89c722161bccc8590ab1f16442484b8160938f2ce4c85910b1bb242ac84586d7318635044e382f70da616543558ec9036224a435586d3068e287cb20836321ea150c265936500fe0ff287ac55f28760ef444f4d419a822e0e5c186db05ee441c5a84d4183e2630cca387ff06b63aa46a0852d107e2d420b0c5950ae21a94356805b1252058487a405b8172050402d5097a12e353a884c1f1221a165449481412211443617b81b1027605848f381309f4f03dc7d3510b8dae1bcca5e5109839607440d880b91251441e41691e1105e08dc5a5941b169144169b696e71c47191cbfd4dd994e242acc85908b1bb1287e1a38cf893ef287c27684e913ed287e7118a1e9bb3376495850f5a1ea0ce287bcd4f324243d6bc592bf053d3766417882d046e47845358a7114b2376453450f381d60da2871c24506713efe3558fbf096533e6355983e99d733e427284fb19d533e68718cf8a1e3007c0a395aaa1d70be4cbf50e982ca067a871c4e91af5333e1218d6c86830d042808ccea1bb1b4cb5393e4a1932c5c23b8aee930716547df8982a1731024a9850ad88ea5a0c5f150a7a14e13ecb4050abb2160a42853d685182d427e85590cb04a6445a71bc4f11c6d425e792824319a542562dc84d727a9406e67d901aa1276514848c8a90d29338e16082ec917f22fc67184f913ed422e2ec93bb02a541f6be290aaa0d3197cbd7985b3062135c2e85065925231e282ed05d0d61418604e809901b6038cc65505f805a00bc2be505d843a224253bca7714f5416698c92270541414694d9006a0834fd4a3a8640a07f132c1fe503da3be5734269487b8ae621ea81dc76520753386670913ea077639c3204d618c221a526abcb011aae17cc6b242ef80ae0bba5bec6ad16f934763068d609713347469249bf8eca0fea4dec9bf09fe13944de49bf937e13b45c4502f92524fa268ec4db1a39349e2ec936902a51a0e6938682950311ec23a8a809e6f3cdc8744e17873a385a812c63f0c8215e42125023b14201547515021932e18fa54dc03708462a6a80dcce5013a1754c958036a01f))) (q (ReplayFast.packedGroup 6 0x11440008ee7020a042408390bf00fe393c82a90d3284a03bc0c3800380be1ef43dc870f1d76000c03b407fa84a434c07784811f5a636433c90d921ae16e433a4001a1a64354228942501de02440008fb300c2078c391872b0f721f8c23e842f0866434426b850d097a14ea000d0d321aa1144a1280ef01c2037c06d800120aa042cc728e4f00be00ec03f90d1070e2484948901312ba13343ac495d9c9e00eca1290d301de036c487895d2a3a287e386871913031334052495d824e05ccbcb982b0da6131c5a981851e9901fe727803b21a650947d340018122434c86a8451284a079c03f84b712423aec000895d1f4e43424aec05f1c9e48343b283f90106157c0b790d7240217044c04921a84a434c07788858f72216e23e84cd886e433203fd0d503b202448698451284a03bc03f87230fbe1ee4286847d085e10cca04407f83ce509406d805f1c9e043449083f9010601fc2af885b110a25740c18dbf2e160ee426684c71e9a483c50f930c9243157c4905425a1a6505e1f290cca813135c86853f387da43329f8d4d520254f9686f8f4ca7a7125cb0e53c78a5a4ee29e1c6172f6d4efe0da85a0a773170441f47678ece0862832c2290456419251fc5cf0ba611a4aa84671947e19c471f53b5a49a07fa7f0c30f1fc13c5ebce8f16a75b4a9cb258640a5030d1c5b34b1384fa0a82583d3b9050a1ab46b64a9b836e2a6a520d7b70c2e4a024d8ca4116262c1c9d6964709ce26c29d6c4db15f14ea6637854318d14e869ab8cfaa73b042ccb85395899e134424d8168a71712ec9c54e5fa2f6397c8ba8fa71e154e2e1eb94990f461f2c28453838d561ab409844e189c2136c4ec537b804261329bcd4f526914dd644a809926914dc633d847ea6cf14342a4535d9ea208b29aac1530f094d463649658a67724a42ca532f8c8e4a3a7f0c56d2ae602c414293bd324e3f8448c88d5312a4f5c89891df22254c3e8c284248ce338343385301a30a376297fc1532ad14bf60a996f099c74cc467152eb9aee0b7458252e989221aac30995b109ae4e5a973c29d148d438e35786a721c54b8e1158932a5c30a149ae50c1a01a3002732c22b045200da689c33d0d9a0d1a5c4cb891a253946b468e5104ca09748604e519cca096c7284df98556094c6fc469b8da61a6a96ed0b7000a436a022c20304a60114155823ca5b7080c022825331052ca633e859d04b62ca2913c1d1039a0484c1451f183d62d128cec4d509a2125c90e506985460a94761c2bd29f939e62f9864b2339380617488c5054521a625a886905221b5c2568493091e050c0a3834716ce091447486f32ce50a3e10c828e90f75c4497548698ae65ebcc578e790da221a414482f70d621714448887b2c7a365a43dc8690ae639e437996372f0521a673c985b2bf621ec3688573315e21a470085c51b2d21a625686d10ae662bc32f8491091e3b0c434487b8ae662bc32f985b2f5e4e7420c90691d8647c4913861110f5489e9e291129d8715cc7c88ec2a0d3616c20c85730cbe4e74c57922700da3b0e8758ec290f71a9c247887a9cf315cc32f985b2f5e60c42a193f909ae5d742eb4e259cf239f42878e249b2f1844a4586d120d1277e6cb89df1b014b4e30b936880d3432c739914f1e0201a48ac512b8dde5eda833d06706ea0dbc83f5067a0ce0dc489551dba3b656e2965d3d70d5a649a6b3c2291ace2cc41ed51e9ac7a08ca5c2c56523d22e143ea87d70fde1ed42c1867b2e114b061ce85f32b754aee2b693e926de463cacc52b78bfe5a8295ac56d334a0a14ab98fa912322354167913c89931324261920ea5533844ba294eea3ef10dc8fb931e9c3720bc41687d323c2388a667c5b91cc12a767928ccf153938462268431107938162659420894f0d2c25346ffa8ce1bfa6f4c7370f3a130422d9471101137960208077103a03e482b4d9793be365a5c5c67503fd2b96c6a8ae502f2060c7024ae5b1aa37946f449c585ba27124f3ca2d06ba279a307d9a30c1d2b265648ae4954b2e2c5524e0d81d64b826facdf5030a05e47084e09aa8607426f6cded1c3605e40c28e0d04b6382270dc179030a386a951d8312a2e0a7294fd46308494a6e370859697170b745c552959e7e38ec0bb8fa2a52753ec95f4b759aa207425b8cb7108e611d45cd4b7196e22dd25b3c6a716cd4a3e2e08784a51b04c42fc528380c64a0a945d3c9257e0a82944d89d250f49cc2564cf98d4a33e277ec28120291b5636a8efca507081c1588274a5033efc2c74efd9dfa165293dcf250496536406f8f16952f3c94bbf835095035f24c74803694ff29fc5408a96943f1b4c4718a1f006d2c6e0b392051636092a93cc22b297949ce3559573112149aea2c8442a40b1b4c9025241adea27d28dbc2fb236d48e6a0f8765079a0e2429152358ada35b23c6c78d0b1d452e2308ae699cf5e7467351398cda370c8a54dcb884633043374b35966a17846e54773836a0d5c89c8772a4531d6c4e452278da25ebc8f8949ca43f0b745a65219af0e495c0b583329dbb1b3476e832e995f437c657520585f65f6269bcd3728f147d6a31842a96cf1aac3578b66a3cb0e6c5f851ddaaea16d26d7ce4d1b5d476e94f85b49ad330ecaa58c109a6734cc1ce8d689a0b12446d04af795ee34128eaccfb0b9d47260b2914916f609145604869b0b6) (q (ReplayFast.packedGroup 6 0x2341fc94df219d01ae0b9806a80ff114c22890d9122e4352004c1730002061c72780091f6605d49118f4c80d7000493a4011886e615a004c00903063d32004c1871c9e0214000c00900d64354000905521a6155c228942501de0044ba3847c8003000438d80df01c2228c773895d21a500060008f4d01be03844518ee70216393ca12870f030a5472000c0df01c2228c773810b1c9e00ec00086a90d5e509486980db024601fc08e820f16a60de4119857f219a10dc99e98390745047606f80e111463b9c0858e4f0076043c869942501de243c50f90a480ff043c06f80e111463b9c0858e4f284a434c02c890f219a4294963933c80eb10dcb80933c80d70004a1290d301de01d408e905506ea43341d88e4f00d63794385870d0e221d0c38c875100fe404c99e81ed1dce1544084966d217e14341b981af21960464156407fa19a509408e83b100d6393c6f2870b0f220e1400090d3025a06eca6a807e8763433486981051dce0e140008075023a41541ba933d0e2e1d0c1d88fa11c925d047d9873f20250ec6086811d07610e1686690d3070a393c035937300110e16866811d20aa5094869810d020a42fc7738437267a1c843e087af21b24de41c243b1a17e41541c2c37321950dd60eb81d521960ab67d08fb2855312fc1ef411da19a038406f88a31dce042c72790d326e6042c035ce4f00ea000435686a902e601ac6cf407f8a1a0ab203ad0d3096e433403a807f1c9e207438587110f3a1cdc3c887512b36433c2658fb3023a312486590132ad607847a682a920aa0c8ea6e850d0a3e0ab6a7790d085531564989407f80ea433486980ef020a042c03f8ee720aa433c2658fb30ab2035438e81818ea2657a03ac0750216415403f90cf099605f47d9407fa19a0414773804721a610dc25b959b0f3e1c6403f407582e6433400090d31c9e060486782a902524c2c19194df219601d477342a99c9e060402e80008303132c6cf411d8302415425b80012c6a3124181811d2025060625b8001284a038406f88a31dce5474385873703023ecc624901306960da20c0c00106464cc203ac109020e42fc1b9905480030004004c0091dcd000603a8e4f0002434c866818102e6367c0c294df1e9a433c26590de8303004403a8e4f284a3e3206ad33d21a502a6868850d089a44d4a774075820a3b9c86990cd086e01d4867810b20aa156408690bf00025094077933d0e3a1c843a887c108fa120c3d780d50d02436499b90d702fa0fe466784cb1f6501d603a90cc80ff041477380ef014901d60859055020a3b9c86980ef086e011c7cc8e128013041c82a810906ea42fa001c45326e1000686990d50aa6435400090cf00063b9c00490550216393c8698451284a03bc008847d070a1eea008c4cd21a50026048806521a61144a1280ef00123aec44240098012434c22880111c9e043485f82a9217a01d43dd871921a603bc26680a880eb509486980ef08fa1204c6c842f086619e486b807521a100468698451284a03bc00887bd10b5004601d94250e1e63ea004d0d9001242fc0868e4f021e4154032942521a60044156883b0f7a1ee4387807f0fb6547432c853d02e65f5c0c084b727c90ab68698451284a03bc32791f7219901fea1287a10e1e09acb70951d096e3ecc0b9818127c90046727803b20aa024486994251d761c2cc7d400981220194869942501de0abc33f8fad1ef21eec82a87190216393c01d898080070004867806521aa50948698109020e42fc82a800321a2025c00490d9055e19fc7bc4009a1a20e040839055021242fc0828e4f00ca434c86a94250c8e433422880411c2210c43ac87bd0f760ec43bf825f0f2e1eac15483a319c256ca001c10720aa076408490bf00ca434c228942501de000c38587150e1e1e743e08b81002211f47d690bd06f210bc4ad90d88007041c82a81d9021242fc03290d308a25094077800308fa1204c6c8fad085e19e486b90d900ea42f45c080090f42004203ac95b0df216dca314009820e41540828e4f284a0024c7d4011a84a434c08490bf1f5a436422880ef090219e40828e4f1026166433a4003820e41540828e4f00ca434c228942501de1ef43dc87a100ea3aec0019291002205ccbeb9013075a12dcc154075821242fc0828e4f21a6038415782a921b242f431c8075084e00d41bc990910261664ca24075821242fc15490bd055e43640828e4f1242434a000d0d321aa1144000807521a20e1c1568ee7020a042472790bf055e0aa403f90d9217a1ef44ad870f124302dc5f490cd121e645a156d0d521a61144490871b0e421c3c3e0807f217e043c08682ad1c9d248686a800100ea43441c380db1242393c086810b217e415415782a921b242f44ad8639085e4894aa08e29213a3d34c30820d1ef5248603a90d1133642fc087892093370e1c15782a921b242f44ad842f014d248682a82ad0e221d444cd42ada0aa00eca1298fa80eb434c228942512421ef43dd870f0f2e1eac38c8075217e0424087810d1dce4154727803b31f501d686982ad055e0aa486580751dce257699e90cc80eb42f4169942521a604140838e4f20aa257486b8b0f2b82307403a81732fae42747a6829918552576a1290d30bb243340208431322e0df4ad983a304be3382490d42521a603bc23e872b88624332000d0d321aa) (ReplayFast.packedGroup 6 0x157c22083e51c2611f4867845321b253d449890cb217a4d8c31381ab0a1a4892035c06b219902960428fb280d7029407880f300d6393a052c001014a3ecc06a800926e6434a0d4c4d7099d03560428e4e814b011c05485510012035425f84bd219e43540d481c120aa657c3a68719014a10bc21a945f21a106a680980470352029438b8743015506a621b90d281ab06a438e80d4835302a42a880090b7a1d44624995f2026070482a4189961235a20c0c11f2f3d047615380ec8153433486981a907a6000405490d5023a41540c08fb3010a4a94727418183b204042288553097a060429d850d0312404c08c8bd2831304840dd81c500ea3b9a0c0c10100121f8c3a9995e823b434c05490d508a2154c004800103023ecc25e811d03c6404c0e094dd0a1a07e429d81950fba393c387881c823b02a486a90d303023ecc25e84510aa606a41e9811d0012077ccdd84cd0e8216f486787cf0fc61c44284853b103a14342878e4f21a206541fc9225142a435cb8593691ce106060008189010a07e41dd8e4e815302a482a926d000206a4054905503023ecc86980091c9e0eec40e81f90e161cdc3c883232026312493e84b706060e8a0c0d461010a40fa054c1a9000202a47d9808507fa119c265854c8153434c2ac810103520f4c2a384810302404c09094d5015206ea0c0d0d30a8e12040d481811c9e156408083d3023a002436184b7189213343a090cf0f821f3c1fc83c10906142486b86791ab91b0e00486c321a615646298ee7034e04042a384810352060472783d30eb21ef4709847d219e114c1fc90d929ea1be23acd0d30f424e6c867873f88ce153237cd0d721960dcc85f929d312e42742cb83550b0232fa361d0d30a8e12040d481811c9e156408083d30e9e1d4c3d087c1273611f424190cf08a611341fc90d921a2435c3409523217d151e0ea90d300124cdc3a7874d0f421cec3a2871927364cf48678ee708ce07148098c49308e12dca6b4181a1a615640808009103a060438844cd99ee566a240c001085e10dc22fd04f1dcd0eee00481c726e63b9a0d4c11d2a92433400083bb08be434c0d485490a1a0024727881d0e161e44a77968b21a1117e1dd86d7219a002400084b721a60f9422f8e4f103a1c2c388879d0e6e1f2cacd8509219e156426590551f66312426643bb8dae000486a83bb0d96120429ec1a91c9d120686a84810aa6434a240c00921aa12dc866804107da120482a89f10a1206243e38fb3335a1cdc29e44818aaa376cc7d43bb8dae433424083bb20a9120690994611c9e3ecc1f684bd17bd0eee86680090aaa4e2c867920d21a20eec72783ed198a143461b90d287770474aac90cd03163ecc86984bd07ca2f7a154c4b7097a0f2423390d4823b120472790d3023a0aa486783bb1f66505c2518009219a4fe440e870b0e6e0dd42ac843320aa12dc29e43758012207438a87c10e221f2c2818e11096e0dd2240c11d08bf00040d443df88d21a521ddd0d3282e434c08e82a9219e117c86a8553001227c40a1818b07be393c1dd920c88bf4fe490d43dfa1a243549e08ced2b9a60021ddd0d307e60aa4867811d099643542a98be28553434c25183dd07be12dc154845f0ab2415499083ba855312041ef84b721a60f7408e8fb30552393c90990550ab22f8a154c009291a0aa42de90550a7b3124a6e901289030f7c25b90d3089e0ea408e8009000241142408fb309a2151407682a72dba41549098e4f01fa3adc266d013038207f2240d0d30002117c2ac9055031207fa22fc3df096e434c1ee811d094600244f8850303161f2ca468e4e87bf434c1ee811d17be12ec86a93f90a91047686984a307a6047498490cd27f2117c86783fd070a0ec41ef8ee6870b12fc1c2818b1f65117e00483f91c9e207438a87c108663844868876509ae16e421790d908a620f21efd3f9219a4c2408e83d321a6128c00483df219e0fe4727881d0e221f2c28184338aa64354233854687bf43341e990d3094600241d4959b07fa1e8c3e585030ab241540ca81c72e390eee77390cd0763566c02384372379047698483fb023a5d74371411d823a050c86b98c521a6433420293f9032a41542ac83b107762cc41ef84ad0d4e110491290a331e211242a49489253a43547f390be87bf4e3c26b8cd51a4a170489343b18eca4344220843115da347c69243a383fa54221c2c4bf21be3eca1bad20d21a10ab640e843106fa52bc386411da7f24c24004854914424352053d7890959002600490d280d749b482a400980d605cc98c806b001241540538f4d264204720a5c6ef17d504766cf8e4e80d701ac86640a7830a393a03fc0f708bd01ae0b9800100d60f4c1f4808d1c9d01ae7738437001241540b9806b014e01fca3f811c80ff002482a807f1c9e10dc0b9933d0e421f0441e85512a85047604f96770886240a053c06b1c9e3b9c053879700d6393c773811d014f10dc38d80a6823b42fc727805f086e011c048800920aa05cc3d0870f214a4e64487825f030a3d3402c811d0296433c6cf9461098e51f20a5cf4d001241540b9837b089e0ebc033959b07461b0c25184b70ac6052ca30940503823ecc3fb901303b63ccc80c411d9e9a047c6cf406b9dce01ac0298051213a3d3408e90d70b0210dc02382ad0f2e12a41d342ad8e364cf208ec1730002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a402580172026045c00482a7050e42f409b872d0eda09da00bd0d3002a3b9c08e90d508c6147c86683e500063d34254804b0002027c076800901963ecc08a88d30e5a1cd43b6879d0f364e6c86784d72d4a10bc1d0801703da06f40e190550ab231c20f6c627054e0a1c13c90bc8197047486a851f08c60054773809f000600044b38127037e070c06593892efa0bdc754833681970054773811d21aa259c0e190550a3e06fc0938463219a000404f80ed21a6013c065842f03da3034143913b112a33920f6c3e500063d34254804b06f20e1c1d090cf034b1e5c3de8e1281970054773804f21a6047486a8967038641542ac851f037e049c23190cd07ca000c7a684a9013e0024bea981128be10a41bc90cf10fa032c25b8e8a823b434c00a8ee703f2070c82a90cd0202154c00481d903da1d4c3e0874f0f921cc43a5809f080e000c7a6800107ca656c41d800b001a069408e8eba83f30054773840721a6019c02785530a5a000c7a690cd096a12a4543855f0de21bcc9038a8f151a28f47d982dd0bfa06ac85f90d7104e433a033ce4f01fa019a097c38708c2483490a812f29aa66b40dd412f870e118490a93f5241a027c018801f025e04b42698a0f2d49021e0018f4d001200040c78087003e05ac86693dd319106aea59873d2931019e868809f00063d34727803d00be002400090d307e6154c22880771b061c2c38887150f3a1ea43e587c108fa10bc0d290cd0952526428190cf096e582c26b83750eca189c9f584050b3216e486c80ed054e197429b806712921c8a0d2c7db0f3a11442a990d10012118423290cf21b212ec33d826b0b4a193438485090c9e1b6c29c8383252248fa06ac2c329f9005686990cd07ca434c866800900063d34008d33d0e361cc407b84a911a60054008407f889e10dc1ea807e8153132c906406b903a4b5c708406780063d3486690d300ce3ecc08a806b20aa0754934406b80063d340338fb3022a4334869806b014b393c07e856880d70294c62806a814b433486983e500063d34254920d21a210c42208ccc80d701ac0f890cd00063d3425483f921ae1bc40528153151d029686b90d326d21bcc0008d5715fe2c7c33d8cfb21b101ae0338fb3219a000c7a684a90012280c25e838480cf019c97990cd21a60f940018f4d0952154400480011c9e20741ba8715080a1f0470890d1013e0e1c230876526ca16e486c84531f5a20f485f842f057a5c642134067a19a434c1f280031e9a12a4025855f08ce019c0e5854f0a1a147c3d690d080cf433486983e500063d342548067034a29f41fc90d70de228f454785f702a64da454440678012268a001c0a900d6433403390cf00063ecc08f90d3090202945298e4f03560aa2052d309095a4fe4a3083ba8007434c0018e4f03f204848098067219e433400480a5103a114c38590d90e6e171c25b8c48800707e4a128121202602a4019803100ce433c866806b00120004911819520aa434c2af8481020203541fc90d70646171c9bb90d90b3263b433d8003213a1ef402685810e761e5c3f483a71892137c301432383f20004911819520aa434c090901303b6002425b98f51891035603390cf000202a40359223032a157c2338121024600cc00f802b00620354bbc83c91dce283cbda904f244a11020fcd0cd000207e41e983ed0a7907e60aa8067219e01ac05481f920260c8c1d18e4f00a2054425693f90777478c2af43a3a0aa433403580a90aa20024037818103461c443a88c53260a3b9a191c0a906460e162ae90d4864707e480980a90aa2002400084bd33761d042de87cf0e22140c251832324c6393a191c06b00125474154d79f1dcd07e6866806b03f2435415494dd27f205340ca8e4f21a6114405242a983f2157c05441f98136018403390cf219a01ac000846729aa4e34ca080ed21a212b428682a7012e05340fc905503aa434c22681012c5507e686680a90aa2065486992a91c9d060602098fa80cf433403580a90aa200241eb8181094612b409280671f6612fcc2087c70f3a1cdc6f491fd189243549f890d080cf02a40c084ad024a4fe498484a3219a0f5c035855100120004a3095cd20aa404c0b5818b1c9e010407c80770e1a1c443ca875100ce314c217845e830301ac0fc8ee7055206047d942a98552000403580a9219a0f5c1d48009097e0c8c5ef90d308820ff426692232026065409094d50abd0c8e25f815503f23b9c1d490cd01520024268853f2e52404c26690d285530004035904f1dce07e686990cd07ae01ac05485510002113c24080f7014a11f472787bd010a1e849cd8fb2835700241f98f8c81ab047c7d981212026076c08980a90aa2002415481590e7616f43a7871118a641549098e4f27e65472052c06b015215440048481103a4b5c41e406b815201ac77380d50de6002486690d3038e41540e2901303a6154408081ed0e9e1c3c40e8e4f0ea61f043d0874b07ca157c05281ab219e566c25b8384835706ac26b847d08624342052c009219a434c0358ee7038e41540e2901303a602a42a8810103da1d3c387881d1c9e1d343a280010a1a611c05241ab88a6113486c90d129ea24c4b0590cb217a189c9b140d580124334869806b1dce071c82a81c52026074c0548551020207b43a7870f103a393c3a987c10e9a1d143a5842f0de6) (ReplayFast.packedGroup 6 0x1aa00ac00b002a528c2c74015b02a00540c9859700a649d406d89ae802f01440cc814e802b1004005d8150d960ee40058015335a5004c598497024e005c0b48597024e3994907935d148d005e00580150d9666b4a00812731660ee43789815062a512c2b68a811f29005600b801480d7058c19e4017a6d2002c1dc98150de2021c17b935b002e059c18c8353037601ac94d4087b02a0cf49b4800b07726054378929b0b1e1ab490197ab1b4e058c035ce650431005e901858e80130ee426388a702c600dc9078008802b29642cb800b0de2005450296730b1e1aac901857113ea06fcca640158016605419e858f240606fcb8b400b877a1bc42a584c30d966054005833b0b2e132426583b92fba101499c946d306e4e0c58e81b314b1002e2cb86f126d2002c1158f94801760542cb9369064e1bc4005801501d220e49a18d9d243a4c8c20240158b2e002c36584c30b1e1ab426586f12dfe5f748328c7b163a2962005c597099208b2004c5710b29000e06f82c331190006866800107a6000c7a680131c9e00f400b90d1001212a415690d28003004c72790cd07da433400b90d1035a0054004800327ba3d3486684a913da004c0d08163002e434400090d508ae0df4727803d001641541d087930f361e4438a840b1baa5474286901329b63b9a000c015219a004c727800100063d3400484cb0986068425884a907da27b200ad0d3002e434486680131c9e00241f4881d00d61c2c38685510f220324a7799b521a9004e8698001002e43440018f4d00124334025837d07ca10c425483a10f5a1e4c3cc850d0f221f2cad9862700260fe486b81530a16141c2a884b70865004e0018f4d219a005c86890d3086212a41f2801324d63332009c00309690006000800b20aa004c86783d3010e50ba000c00b20aa005477390d30026000407e80ca8003005c8688001219e47f43d387150016415400a8ee70026000c7a68009292e032e98b8e4e8003002c82a8001019607f4065800b20aa004c2a890d3023a393c0c78180823b005c8688009023906060059055000207da065d0cf097643540c08e4f096e002c82a80130006069406581f102de2d9c37884af13dd032e86783e3219e434c06590cc834b0ff40c0c4b7001641549798013a19e3ecc25f801281e711acbbd4013a19e005c8688fb3002603cc8fe83dd21a504de1a6978a81e7000c7a68115002e43441c08455001200043cf87a30f5616f4206988b10123124ab5830321aa404c865809b112a0db4a1340cb802e434422a8009103a03f4385871527261e443e095b329de57fc324850d2df24362009d0d3002e1cac868400ba19a004c00a8ee70016434c2ab801721a200240358fba8027002c86985570202005c868845700063d341e990cd00960df4218847d0f7a1e5c4a0400b802e4344005844d21a5002e86a800b21b211ac06590cb00020054773809901da0b0c1b990be8017433406590cb0576075c00b90d1012e000c7a68009095206047278013001603cc77381a5026e06b621890d2826f005c868837d00063d34025800907421e64399813681e710d448e4013802e434404b80cb2196075c15d81811c9e000c7a68013034a3b9c079843531021c920d2c3d328b1004e06590cb002604048694013802e434404b81d705760604727837d00063d34254804b00121c9c39287310f2e4a641d0842f086a3b9c027837311a642fc0098ea70e2642f20c0c05f07da03e492f8180823b01ac86640cb802a3b9c869810121aa005c86880031e9a505c06590cf219a10c40d2843112ad032e0008099112a436400b90d108ce03b439782c1217a42fc33f8dc5219903263d5936729dd0296286842c80cf0f54227880909821d043d39352802f433403380172026029486a81df00063d3408b80151dce0024469872d0e6e52cc7d990d324d20472033c0a521aa101c03390d2814b000c7a680172026045c86990cd014a032400a8ee7219a434c21780031e9a032c86789570f261e5c3ce87bd2736384c7d9811da62e4152065c0c9002a3b9c06580bf00063d3486684a90096434c1f284b5085e005c80981170012047484e88d314fa1cd41fc879b21ae16041d3411d8192005477380cb017e000494e9217217e005477380c921a6435c34080cb017e000c7a690cd095212d400081bd151a41543798cd71529032e00184b5219a3d342548b3e8193118c0018f4d002e404c08b80151dce002400090cd01960314bea80231c9e234c76584250e5a0324286933e8197433400a8ee7001200040658023009e015cb648e4f213a189c54a82a704fe42f410282790ee21c3c08e40cba19a3104065846300063d3400b9013022e005477380090002030c469872d0e8606f482a81ad08523674c09850d035e03240ed81dd0ad23ecc8658e4f06564c1a0dec0031e9a005c809811703a649a486941ad8c4e31042319013013e000c00081cb152a157413f90bd26c6432c44a863f19ca40946d0998306cd032e06587470e6243340018f4d002e404c08b800911a5047640e90d28197032c28680031e9a005c80981170359032e23180172026000c7a680090002433402584a9023a415454a80cb241648942148033219e434c21789570f261e6c3ce87152736566c40e8fb3096e393c0c7816a823b045ca6593108197189c0018f4d219a)) (q (ReplayFast.packedGroup 6 0x19540fb41dd93c6077415d89d103da27742ee8947255620fc1ce821f0a5a274c412951f0a7507b614289e3327a5c644f086470bde07b229dc9e30bba251c41f839d0a76569a15dc8510a8602c42e0928f2772275c95886470a6220b443a89d923c22774379956d13c1090615d824113c10aee4d589db0be60b7415d84710c965bc434289e3102e205437887ed23c22764c4c8d4d0a790aee4d589db0be60b7433c853f2f021a144ec86470de20aea29fc817103220543f6883123c24ac44f186f113b226d414281dd25da4ab4c9d853d93aa14ee98489d28a735e7465942418a72273c12089db073210bc35a84f505ce274cc9e8869045e209229cc61102360902284c851251226d217ad30905e9140e8618470899b191c32689dd0c1a3eac9fe89d509be274a262d83124b60a7a260c615278512c65e18bc709ba2f22241c65516c2601caef448185ee373223ec4710caa316a1f1d14f07c639ca22fd7ad2161114e89290b504be3a02219d255259a543a216cfbd1ce510063698400884f166cbff43a78de60e9c3b38a4685b3095416c4401866238541a343a9852229ba1d3c3a708810ca61949912874f104c04f88a90752105c1d3851f013e0eec9158cf5006d0eee152829f017a0a0401b43a9874e105c209851f0062007c17f892d06ae55bc39743a7a6c202c4b3d43a3836a192ccaa975704e2101c1d0c77b06ad0e1667d88748707163c9948fbe86f314848ef4373977a08ec561433397aa0cae1958c2d066623641b984710ada2d34c938d8b277a191c62c8fe12c065e2426b86a91a4e32442968535099e307a1bac2ad15e90dce1958c2d06662d3462c862705220bdc0a992b12e62307c41691e1105e08dc46c941b189615acac597051cca0582195ca6d17aa0cac61c82ad181e5d2cce543378ada649c114822b314a108c01b4333855a303cce58c4306e62fac19b8c4b2afe310c1958c3918ea0dcc5f583371896158c35b82ad181e23644178835105a1fb43fd993b17fa150c62c84f913c2242c61684890e060bc45a68cf506660ea41dc95cb0b5208e432391c31c2a3e441ad8037107e126ccb04373855a13d46074337855a303c19b84f913c10cde1e086cf065630e419b8c2d092e33c219bc6d7188631d41e0806b055a303c1998bbd2ec6150c14886db17fa3164417882d073a0d743f691e10b062f5414292ec86670ab460795cf2f8614b43578c5925625cb45ea432b855a1dda191c4891c350b9e238815317490aee43a806a855b4c24536964716050aa69a18b4c84d7015409081c50291090637789e283f308ec00041dd86b60d740ee41ed93c61e14bb7835b03bb272cbf789cc823727340ee829108e207b4b0989db02a61b5c1a390b30aca2794958882f046e20b48f081f70c8e01b435a8ba51356088442681f906b620fc296841122ea440c09b90351e961bfc242811b0e0507e617b89e50da2455c44083330dca45fc265916d07ae0fec4e741f79c7a18b41ad89cd04e2504a0f6c1dd08e2087cb0a89db0aca4bfc4f241dd936a64f44e641d78d6e28c42d541a99cb206a20dec2410f4906b66508c9d0c92327a065c0cb1659069605c82a082c73a0412c912482af5fc474041318c920b74173411d898a04aa035cb4d32c62d345a7940f023a2d3ca078b4d02622a845a0815716a24ac4b2896f10c9a20d4323847116921dac2b995fd047209b4037806b2d760fcc59d406b968a2d34a078b4f00d618920abc131169e2d0498496c082632d3c0ab813080d716fc0354157969e137c4e38b3e826313b44da411d9b7a1ad45a8406b954201ac8938b3730c620b48f0811d136a13e459f8f8911790476af3852d2a6e2d42035caa105ba1b441fe8b5100de4ac4b2896f1106a191c238876b0ae65c94136402b880a00260048596802766bc0ab40098056004c029902f00561bcc029809b01b64ca4c51927500d64fa435586ad0d4a5eacc0980092dfd01ae37980e501c6027c04d93032b9e62c4453402b80d600aa043c46907f501ae029809d13f64072015c01300a626ba00ac02b00623782009c49b006600ac01880051ee6014c005857f07a64da40359205010e05cc7b1816301060a44626801527d21ab435294a324066244098819f0276659c33c8005240a044c25b8013023a16740d681a522fa4a1469c8c6f22a506b683c92851a7231bc83541a58ab214243e687e10c0e060611d8a74823b45ec7ed90770ab2075408e4131893600cc018926d02621574b5281fd088223fc2a54015801600147b9806b240a4da41488c4d010e058c019803100563d8c0b98113096e0f4c3368dc3230645947ee801522fa12a47b58195024241e47cb8559023b636c0ac40cb8c9a192c5934087800a01ac902936900663dcc029800b263249d40708449084e4c641488c4d00263354579823b190501ae8ff93690936044c019802b006200147b98053001612dc1fd83bd010e1b4c0b388e313ea0ce4296835b01e60d1c0b98f630106066497d80ed1d52303415382c10d2a01ac064d3b917b1021e005833e80d719b46268dc3019201ac7af8f3b1f0a3d140438f7e8193370c3369139239a400c84c91d3010f03fc04b81d51bc501ae00a84a91fe6438489b91af2352421c03081d501fe096c2268681012e1de200acd650bce2c02005d8150d96002c00a97eb02ce) (q (ReplayFast.packedGroup 6 0xe7e1cf8a6109be297c1cfc63504821bcc0a9847133560e7c1994635961218d4148479397ca13ec3c946358482054c7ca84b5028629ac52c935b0c6a29b43cd82811cd11e6e52c82f706a227041ad8a71278e66c231ac14314b20bdc31a835106b65a5c5384635828629649ad814504e20a0431a8b311122583453442419c3e09043ca92893186214a3cac8bd03b909063cd89b70f2a0a442d58c19179e13b412047a7b17e248a3cdc4710f36054c3d3864b2de20dbc9aa47a7984613b408d47a3ae765cc23cdc9f30f331b5c3cbc6f30dfd1e569fc86d7140e38743ca81530f2e4ac441691e10d6a5bc41b793fe8f2f1bcc5064795a7f2282a3c9d61717c91dfe2f78c4c8ef7217473d477985ba2e6a3bbc56d0c7e48d433a8f16874306d41d0476788e2054c89f4759ab4a36aa3a9d7a323091d360d88fa90baa2464942863e8e970c6470547438b821b6a3a0c2dd2f0104c62f381308e7b0b7439147358ada287466e8e8e8e67332c0ee4027891614d4c2f95b910861fb43e980270b69166ec51859a8e571bc463341f783ee3ca21d8c3d50761005600f80148e47189c97e4719867643a238ad51125451c4e2318b828e1f62bc81047099be24612381c3030a8515de2bb8d7487b74ca41ed46ff8666315a334c66932391be62bb8fcc8cf712647f246379f263fb2303c5791ff9180e2b9863680ff011c03f45eb85ee0cdcb0145ab8b824ac22d4c2fd1c9513362b390c487572aec1d58c330bd611c42668c390b5617cc2d443ab8bd6133461c8471187a0eac61a856b15760b7497e8c3b0c16163a2f5ca65179a16ac5fb85eb180e180c619839d075630d42b98b45099a30e49de99270c8e101c55d85f305ba1a14a7b8817043e1eccb918ea28c07180c5a245eb968a17ac3018c328bd72d142668c390b562fdc3038be3215a17c41cc867b0bd642a410f8ea3179919ee5a280b30b562fdc3038be30732133461c85f1075630d42b988c70cf62f346c586c39d525fba33dcc3d0b56133461c8bf7215a2d141d58c35176a1b041ae91bf0c8e21d41b391868c0f181c32ec4cd0de9181e2d588c72c8e0eac61a8573099a30e43648613187a1b8c55d833d0be60b7430391bb2e761ac42e292e901ea191ca26464fadbe577c316d13308e118ae40d95de8bd71334aca8c388b572d149a18a64899b2d141d58c35099a64f45e644cd899a1bbcaa486ef118e16ac6198a4114c916ae3778c3b075630d44348a64899b11c42668c330aca2d141d58c35187a1bbc61d815325624bfc417821f0fda08dc2d58bf71b8229922d5c42f327620944348c06899b0eac9b78c3487570eac2668c3b1576179c3778c38899b17ac55d43ab8b3230f41d58c3b1b3220b48f084cd176a577ca9b86470a5a2f345a28291050a66944a993bd1866581c35591270a864f3481244cd8b320eac61d8d99105e08dc61e84cd08e2181c9478647179a2d1446382f7050a66949de93d718661aac35292ab043e0a8c53281b1017217e2266c5670caa18b43c282712bd22f321d5cc3d0b321bbc61c83ab106655b45da8bcd0c0e0bdc238941b046e205c1b784cc87570eac42387070dde30e42cc85ab08e2565426645ab987a181c2d543ab908e1c1c3778c39187a2d141d58be31a8218aa1d5cc3d0756301c5da864f186618649b48abb090611c2327c8430fda2d145bf862b94ca4d0c5fb43ab987a1bbc61c862b176a20cc42287f907562f8c1938c33221a2aea1d5c8450ff219349848c1707562aea315cb45118e18ac9448c328c5730f43778c390c9a1af455d82dd304a3cc43428bcd0c0e205c17b8471046e506a303cb4506b65fbc5e64603861e2f322e3cb5327b916aec128aba8b532fdc2d585a914c916ae3258c3c8b5316a42b28abb05ba1a1440b82370c56102488345a9980e62641ce87eb10aa20046128bcd074630f22d2c2e31625166e19b990a81834c2425684490922030492e8a168b0737fc18c8e848b0327144d44569952628fa2a3cb2d01962cba29fcea919851426a3d84488a070b7495b44e18c9a178cb2844cda4761a1217ac347162901d607b8074857730bc610850317fd090617b9731144507de1d38fc083db4bb48f641dd83ba07b44f1811b0a12276a0f6c1dd261226ac0f689e113ca09040fb89db0de22764c1a847b08ee3b8c4e789d113ba184c76c41f7848207740f689e1064e273c23d81f68483077412089db064e0aea120c9ab03ba07b44f089e50482277477193f92b4d09061208613057509060f689e1135617cc4f289d50d7e077436486f1306a48c4323975108e215cc2e795b110a24e5c31f920d070e084c768983083bb07744ed811b13c61bc40ee89db13a613844e8839d03da27844f289d908ee33644ee82411399077617a8e3303ba606217ac9ab03da278416e89e505ea278c26696ee85eb002c17a44e1936a4d0c4d0400b8c32002a17ac6f109c107b637789e30de607b437789e30de60bd2270c9d309c2275229ec60d26d114ee1ce85630bb616d43f68c7685771bc4b2489d883ef1bc44ec41dd8de2278a08dc6d703ba046c4f241dd93ca1b5c4da81dd139907b64ea84e513b1046e4f181ed13ba11c42b2829102a61ad495882e7105e20b411b91e103ee192c4f0811b0c22273c1cd89d310d226820f6c4710aca278c148957f105e20b411b91e113ca) (ReplayFast.packedGroup 6 0x18bca67880311de211caef4423811e14a424f849d10122f32013c6ef004e108c0da8bcd0366204c0da80bf1255204e05980b90c0618f43218283194a19ba211c6ef017e025c0488423179a1b7c3d88915087710ec48046df921a1f44049809727962392211c0270dde02e405f8097036212bc211852d0a9611ac2a493090bbe249436f87b51002264c4a884ef2bba246c46686132d6d20060498097012210ec41f87b12f2a25ca3dac093012e02444cc897912b210ec9db8e5c8dbf023c0498095152624a446686df133225e44ca864923dd1b7e04b95dd1326262423b985e8bbf024c49c897d12fe261c9cf896e895f180cc934423804e1bbc0498097012a108c4be897f130e25bc317864b1016379c3ec8961275622f2211c0bf0126025c0488925070a4c24211899912f2256421d93b72755108e2118973107e25d2211c1b10172023c0498097012a4f2c29887d7221e1ed4401829927664cec6a14385825a0e1446b412d8126025c048899912f225ac21d93b72585009e37780bf29d2009c4a48925025a396c2158033071a494ca678dfb060b23941828385812e024421d883f0f621f444b14305812625d447c973d12c904b649281b51225009e096829929d21bbc0e181c5016602e405f80291002009c64781b50a4219bc21184210c063394107920f274265bc36e86cd0dbe233481d94210026067c2ef905907f60c12013c801025a0a64014821f29d21bbc0e181c5016602e405f838511ca53a42578027122112be0df84d70d9653ac26c4027837e20ec26b86ef011e009c4668007095e184c1fd44afaf665562013c21f004e3fe42574027804e24021c2c0bf1076071405980b9011e06c41c2887d006e2334c4a80071bf65fbc4728813004e22ba409c09311e2252c27b8970804f025c0488563287e0e744a88943004e2512400c12d053200a4a7486ef016602e405f808f127225fc4c3897b100225bc41d8bcd03620e1401b88cd1bf6009c4b04801836a2f32096c6ef011e2004212812d1799109605980b9017e4efc0d8828529ce0e1441d860319cd04b6400812d0066108c929412d811e2004a7486ef017202fc096829f102619bc7068424902702cc05f88131f2210849d091f2825b070c05c8283052e09fc31d803706d2479c09686b10dba1b3436486df23b236fc564966a900353a437781c5017e25244928913124a025c04881b508565e4c4a08dfb10021ec49d9843d181e0e744c548018fa22004481891d12c5252604b809512fa25fc4c3862f1006211cb6f8bcd11de06d436682f723e924ae4928913922a244c41f88e4924b025c49e893f1276510449b81b51201246e4928935123624ac41f8bea928312cc9f58493085524b6b0583fa92433bb479185a71e2924769d889709207024c04b93ab23ae250a41fc097012202549f1843a8bbb16ec6b74375a24e0a442a1837512062474893837501a6150c2ee8b5916d21aec2fa83990db6251c41a8b990e0e21a45cd8b712d9e1a2a2eec37501a62cdc893857f124213ec42c8b6d10d20d745b585dd107d2486296912709f62f0c5aa8b6c923b150c59e912706ea150c1488903af9623fe46384ac91a30a1498e8828918f1aac24a8491092620ec6ec90eb006d0dd62a18375180e034c66882910afe251c27a8b6910b233ccc9e8bc286eb13c4069854306ea13ec666437589f6034c148857f10b22f0c5b288ff327a337a069c3ab224e034c191964711a1034e19188c70bde17dc2ee80d306ea137c56d437595ba034e48180d309be0dd42788d7292070a4460384e512050dd6148993d06e9240e69d8d3f327a2dda463c3230756472c36d882d23c213c46018baf2c86304a191c29106464c2447f88c71fd643d448192b1105a478448b8375167e2f1c3278bae922f13c41d5490386464c2414888ff118e3fac44248ff928e0e746098c072afe20b48f08291224e2ebc1ae97e1167e30149df8bc6918f4c2477d4323a6120eac2a183231802449c2a188c7052213c46868c7d0bba0d7441f85311a0e4efc65548c789e22dba191c543167a0a447f583ab0a8630044428573256220b48f088c70a620c8cb6d48c7975a0d7492295df0a5a191c9e98875195922f69848c06910b17dc2f78ac28177110422480bb0fc1027e04e809f01c60394c5b430586ce317418289ce910320ec119485d8d8228aa42dc29117ad215679b929490a733a414f43b5870211541da48519fae05fc73d484d923256241aa483da5a20a920fcc33f189a335457981f9190520ee01a88138af6204a413c09d05f5206e119821110270a0c17d4809806e2354c3c47f7848a1be23f4c4c114b11f8eae282328fc3027c4de42fb8c7e664c32142f582ce0bec01886d305ea527a3eeca9913490b6616c81568fb743c410c47cf80a60ff237cc6cf078200842bb86f91fa61844a1447cd877a5fac8d084d48d8f32343638d8e8f93082c6db47c59d36439c12c91448f7b12d402889b88f732b944e647af84ae609a3d6d8312a2e0a7a3d4c14d263249b491347a7a63249b4be681cc8f370a041a8463580c6610a1b9c3731895189624b91de84a30f341e7803504a10f8e1ce87c509550e7e31286210cbe35e2034c3e300d10906120839f138e0e7c31a879b0de65e14114822b0f4d1e6e120839f2c8e299c535863502a629c46a386f314d9)))) (q (q (ReplayFast.packedGroup 6 0xa43c5878100ce189c063800f001a034406680cf0cb6203c3c4873b0ebe1df411f8309097a05640be82e106ed02560138029105e55fc445409391260246014882f00ce009cccb88cd01221aec36d85f70c02024c4c6853d1269024e0138029105e024435d86db0c0217dc0339997119a15cc45288432bbe191c9de88990a7a2272048c091004e00a441788fd11f20e1437988ed09ca23ba048c027005220bc2fe9863256223f2014c8a50052024445a8027224e225c3e985de81230254013808f8b562392014c093112e1ecc033808f025a05ec01493bf066e22bc1a78872805305ec3d9802912220d3c48040298126025c0338897004e1b5c0478091045608a418283c310d600a4337829504fe0a642a0855d01da07440e681110a3e5e9478243c3abe2009a182c095004e585437988cd332e13c4444417b8786225a096c7d3094604b2049c4a3112e024c1e183048127025c04987d32756225c3d98067004e209420e834f0855025644b88a5012a20b48f0802702f60eac98484e5117505ee0338285004e1b5c98486f311761bfc47286b902f60d6c1ae97ef1141177e0338093012e4c249df88bb1a8a2302253c8d50b5a00da21dc59b2c05025604a88970fa622bc1e1812c885724dc9df89008787019c04780b11149025604a8897012e024c3e988b5275610bc1e1841d80ce009c0b0882512e24efc48843c3885e1f4c033808f119204b419b88a4812b1ecc1a787d3120e04b4033889b277e21ba033c067004e0a44049809708e24ec4403880b10621f642d5874304824c2404a8959275613e4c9b890b10c5025601389171169019e23880270522019c40388310b561d0c4c686b704822334013936f261224d427a895880cf009c148809500ce239204ac095119a235cb0a88c8812b025c04a9530871700549294385804e665c46692b1070a3fac0a94385804e1ad42d580270db6665c2ec81530f0623321a7c09701224fb2182c7d3025b024c04b812c82f71ba4ab686472e3223320b5c2851fc21dda096c8b527562302033c027012e02549d785aa804f21ac46f86f1112e22949a18027012e02440b58067025a0cec782412d804e024404b8067012a3bcc14082851b1204dc786841d025a14b437785490bbe4c244928f190f6a11dc1ae88f8825b019c04b8091004e3c6c04a8ef305020a146c481371e1a0d3c0b5841d011e1bbc0bd812d0d960c1447b814111ca07443728f1d08d24e54782430599ba0f0cabb412d883a2eec096862f06ba23ba033c16b02e61074013800d0126024426b8305050a5bd472d842b2bca00cc1c694cf1bf605c41c28ecf1daa3b3476980671d610e1620e8384860b05ac20e8027299a0c141c5867d2dea10acaf28dfb070b25241c289248717129cb0387b0860b024404a833b1ddd05ae182816b083a009c21d86df299a129c1c587b188524a7cce186cd2ea90e2e013838a8dbf0d3414281c9245a10a221dc027083a0c1421d84d7012205ac33e8e5b085610a41c68465245a2394a678dfb03921b7c1a791f50d9223348ec80f512411b7e04880951dee3bd43728ef08cfb3a8c187895328a64c0221dc09301220254b7a94e9050a3b1a182c02702d60c141c5d22d03a10c160138091012e362404a8ef3069a3c34142841d0dde05ea0b5c41d004e025c0488095060a3bcc6c4834d050a3c34377816b02f7024404b80951de655442a58f1d1e361b94096899882d7009c6c486ef012e024420e94dd012a3bcc1a681b104fa0a04142834f011e03840b588fb028e3834cba416b8122025c047802302d62a4c1c588cd0cda3c441258ee882d7025c0488d8929ba3b7c66e816b0a923afc78d8a2102f6488c6ef4305883a009c21d867d08c61b7c72d842b071a37eca6781cd083a1bbc4a4830512491b7e751830f083e016440d467d88523a8c41d830f274910ee0498091012a53749168ec7050a10a220ec027011e024c0488095114a06d49f393bf1b120734763828104fa1b7c6ce841d245a10ec04781b51b12024c04a80911d8e09f436f808f27ce06d46c481cd012602540488ec7050209f46ce841d2bda5b2433e441d91e6050420e92108dbf06d40e6841311e610ec33e924d124d19f60da81cd27ce323c29288390d5e0a94459835288774c24682442385460a8441c8e0885bf06cc30180352036372a013c6ef004e02fc16f8423025a19f45e6809701221b7c3d8843a825b024c04b898712f224fc09693b326121ec4ac189588cfb009c16f8423016602e405f83ab011e18bc9eb82850d5a0bfc8e083548c5f025c4008937288224ea211c093012e25fc4cc8975122a4f2c29887d70fb2200c424953711f20bdca41835727ae0d6c14c8d43333660cc46642df804e02fc211862f127a266416f8beb08e619f41ad835d11f2520c48a42df804e108c3178915004e108c05f862f133202e40478097277e0b7c6ce89930a5a2024aee849d119a14a4309892c8cfb02cc05c8093012e0254821901f206e0b1c1b482df08c6249a317c0b9017e18bc05f867d08ee240233ec093012e0254821901f052e24c4814904b0cfa40c437090488c5f023c9df82df1b3a604c2968809093a533c4728097012a18bc49d88eb0d820d74abc462fa76620fc3d8958f11e9108e01380b9017e025c04a897f130e108c5e693bf05be604c4be8c410c96) (q (ReplayFast.packedGroup 6 0x1304b0c85a501da185c346860908da41341e680330376520cc928cd514b9166e1d487e9061e166ccd298a50cc64b821d4c51f2b260ea428f858d2ee90ea69a18a59075216ac04893430c120bdc29e45ab8c2a4d0c53743a9a68629641d498a325690ea630a9343075115761d3964b2bc906060c08a448a7b20b48f0882f046e29a4538941b14d506060c08c4c8a3f18540b084c114dd14166188c4f21723002255c7c3091230fc25581330fa6233c3788c4d09f207745a48a6917a257ac0f881b1034e07449d596ad0172101c23885d5324d13ee9a18d9d1a1113a6828945c899f211c3838b5a88af06c4591912a860b0e4c2b582f726b60d64ab98a2483af19342ed8563060602440eb95d509c24aac94788351bf21fec383875f123e593c2278103060910d68cd842b8aaa41fa20ecbc7061e297a0fcc29103f110368fd85968817124c98a43d58de601aa1e1d273072708a477e4359a6de15ac1ac859507260f542b5957304523d5a1c9c393184613a45f7439387aa0e4c1e1847087ab2d042748b3a8787628c1ac856b0b2a08a494343938d6a0d641c983330ad61654048882d23c220d438385c12cbe4ffc1ad83c32ae608a41c2904512450f0e59e89eb16750e4e37990a6870b0df429a8ab70e7a11c4bf78bc886fb2ae439e84712fde2f2a1acd36f17b9024604885c125621d0c35c8c2281234c24048434f8dae01aa08dc4fb180d02461be85c12562003c2e092b107820f5427c809109325f0c4f240918e861acc2e083c11e1e4dbc1ea84f925620f0c1c98c31070a0d6434c86970236102c6d8834f19ea2094500809101721fcc2b98dd9026656aa1a7c5c125620e1408d840b204e1d0c35983c11e1e00dc80a8281069d102e81383c10e861acc0b295cf00ba5fac2058037048a667437c440b8102260c67a8824812313e451b8db1146628041ce84090fe62e140489610823717041ea84f925620f0c08d88651f1621da08dc21f0b824ac41e1839318620f5427c83850e861a6434b840b0b0a1fac3e8811b07820054ae7852d17b2144c0d387cf1011102e9b785c12562311a1eac5c12562304a1e1c5c1256243d21c9c5c12562242c50d88be870b17049588b5086fb17046cc436185ee0d8c1238e1486b31bcc2e0835904821d0c35b86b9256233ac33b8e0312da3614308865f00da39a21acd3090b821d0c35b92b10dae340c71b8d5f02ca1844722434f996e13e44e6400d801a49c219bc00d1ed90c960068f86862b00343ef4309801a534a182c00d1d550066006801885c3003437d40d9801a036216bc00d0e490b5600687268527003437e426d86b22f32124cba705ba2aaa11fc909073d07a636897cf1a9217320d5d6830a0905eea8887ac82d311ac2a64159ae323132097c6cb09321352096c497077a15142674111ac0e1532068d6b30782608454940cfb2ae03361cc91e4815318642c786a50dc501fe06f80e111b901e63ed88fa80eb6054377861e80c30f4c03c4039862a04a40b44011a8b20044085917b00c205cc01c818b20ee3f6c2ac8f0b03aa4d2c0239162807300440308039021641dca2c819f1e163da4a9e871d0ea245ec2ac995d03b245fc054916307ca397a030c0390022042c83b810d2246038406f94591e16022c85d944912be008401190b31ed212dc1e5949b0b321c6c96d873b000237bc1248fdb064a131cc8040398022042c83b810d224645ec07794591e1645b4032844f00c2022c01c91631b26364403f89cf156201d416b81e880c300448bd810b20ee0434891945907ba2ac4030818b1fb60b54b6e4061a0ee448c7858f692a7a1c843e082dd2c4d0046046808900a2458c7b4801122fe01848b6837b02e612a41eb81ab31123f6c0c7907680c300448bf808900a2007c046945900c2458c7b484a902e63c2c066818f1fb652cc39c87ab24ce534481a81bb025e14348ba843506fa115c20540cd9ed23c2c83b81d90aaa364c9a64061802202243948039004600740469459019a0f2c1e4804321663c2c2cc800125b6448c8bf817300c241dc0ec855526950186479818f05865d9a008c08900a2008c00e8021011a0184008916d2682132cc0a8f63033e07c4aa44061801a02240288f6922c61ca4859803900460074010808d02e6033c068916d0792132cbbc8f631fb653040218061022a12a44698a89000229f4396820307261bda068c08d0112008400e916300a23da47348b24819f119c06740cd811201447b49163011a05cca2c8f0b019a40d40e48117031e07c425a8fdb0952234c0ed92330e5a143439b8c49337612dc8bf92092ab50336044802128b20334067d16d002345ec8b1808900a23da4046817328b23c2c1ea8010819b003422580eb22c63c2c230846908ce45d48c1917f22f6364c1be80f7267a1c5c3c38791081a189c8818293069a455c0f283610c6a0c0cc188000818f1b3ca494097907a38d204ac1b1236d024e1428a9b27ad02460d391ea811f0e749f796ac80cf514484240298bce220a013c06300be09b2007cb1117dd00360138029105e023c014882f00ce009c006800f0d761b6c2ec85e3119a15cc2c7800d004e003c014882f0d761b6c2f188cd0bde22944218067113a21d4a9a898c801f024443f400d812221fc04888a50052210c033809306ba577ca9b8647001a0254cd28878801b) (ReplayFast.packedGroup 6 0x30c441691e105ba2b3caef88330c8e1b3a35ccc2f184e17bc2eb8c270d7201aa367cadf10ea2c3235ccc2f18621384c9b8dd30c8e1ae443a8c288d7330bc1ba99370db620dc3c7882d23c231941ae953706ee14b4cbb45d78bae309c5318b430d6f0c3c5e545d78afe01ac2eb8c2d186230bc0eb821f012220d438385c1185250cc1428bca8baf15fc6178091106a1c1c3b585c114c601ac35b8c29157230b4368857305ba006c1338647047218f42eb934309ad1ade9558c2e8d6716b44638ea32b8a2202219c23919f9107e2b6934705f6107c011843332151a6617b8ea906a20a1c07641598c8e19340ac468788ea033a1cdc39b019d19f65538b948cef18744df40c1818212d2337c57b00620a2424099230375196e18191268c9f06640a643e587ca033a31ac469266918be2ed877e8c2f172438f80350795178e3b180ce8ba332643268c96829720e4ad5406780ce3eba067c0cf0de22f8c5f78b3b0bc617445f2862f0296033c4558be10a622f0c52d86170dde15cc9de82850b5a5fbc1508beb0c8e2ac41ad82d30be6513230bca5b019e1bbc238862f17c22cec5f5965b26862f6a2e8c5d10c2e2f9a317c0cf0c5e56fc2f1462f97ca2ac40a580cf17de0eac52d86ef17d617cc5e182f7036a0d5c1388b3b277e11c49a1910917b5185eadf80ce8bbf14c42ef414b97de2ac45d586c106ba178c0678b3b1786296c30b8be5029618b632785f3108e1c1c3f8862d16b5185e06786ef26860c3c5f581ab08e2185616e86868bc72f9c2e8c5d117dd05ae04f830f02d5174655885e317d62cec2cc85d116f117de04f816a8bc71bbc06745df89123cb22e8c64d304a0b741ad8bc32fde0bdc01484708a8b4a64139445f88be42d2067cbed0a8a024441691e1105e1fb459d8bef14b6033c5f68bc331860a141878be50a8a5fbc2d6835b1d464bb410f85c10b09151652d80cf16762f0c1878bed0a8a21622d6c0b301725fbc17b8ea927ae362c0d885d4819f2fbc52d8bed0b5a0a44048882f046e1fb40a984710aca44fc10f8bc3019e370469a40cf97da2f0c2d68291012220b48f0882f046e11c417b941b17ce1fb40a994470d6a20d43838bdb019e602c4348bea8b5b11c452d8bc30ba22fb42d682412612340a2e8cbed0b5a17445f2808717d64d0c0a992b1106a1c1cb5481ab83560eaa2e8ca4b16b916b65f684710de62fac558873d17dd165e32585968b57188c1c14597900e2114ba440f383024da4079454597ca147e379837489f71104bea44c18c46163a240c2fd0b59046e27a811a88fb13c45e344579f164be2214caf71711102e5788ab08753169c8b4432da806666a079c08710b5031e52c80878dde06043798087018e4c240158976810f031c3798181010e0cb4079840b0a9a11ac3778347084e0904626432d865a021a063c087075210a4063432d88ae1ab4196445783025f24379854d08ce11aca998a9688530604be484290d5a15ac54b4429af92164474a8f2504965804a8843a9b18606041d486ef0de610a490e854b03fa119cbdb8009080510a61d481810de6151427d88a903fa1a5474a946e87531bccb11854903f207f437784fa83f303942a640c7810e031c0fc80e50751102e0b485d08753021c37980c70a9206049ef81f90e2614a40db83a90d5a1a948328596875306dc0c085912f4639920fcc6f30a9903ce379873e818f021c0c081f90012516420680c70542119c74a92f70d29031e0c080c7010e1bbc0049459081a03cc1528291067e1ca4626946f084d07e60fc81810dde021cbe480f3067e390c58781a304560b8cbd1836481e7060407941f983021bbc04381f9067e03ce9ad82f70da638542c78e9501e6059435581811486624484841f9ade60a4456240878302021c0fc935b0b1e1aac2b783a91cca059ca2243a98302165a0fcc1812f9207e474a824c83f306040fc859686cb0dac70341f983020ea474a81f901d65e8c94b822b03022354ca2869483f3060474a95e506ca0a64377844903f10d960c0836487530604171829506cb5e6495040878302021c2c7432d8302163a043c6a50ade021c196856b0d561ab41a8827d32260d943778a6e86cb0a4424092e302c10cb6356808706a65eac22b4087865a1bbc1b280872f6e090453740878302021a1b2c6ab2bca148c377832d2c0e1ab4bd5856b030211b43c6844116461a541b29293036229bc29e809086cb15ac2b08161189a30bc62d847117fe11f47208c20865b1ab4bd5856b212606063f4859b0a3e1634114822b0c2e1824379832d03024d6c17b8a2518f210a41b2831b126648e41c843658de6147c2cd832d03020bdc2c6935b045608a451284290c12185c628836509820ea420585ab283e1d8c5ed45ab8b36185430b86f33362556a214c7130a9a5792205c40b2c323352205d6230a450d9639496232bca148a0c0c6150a3e166c1488609075208a4260927b067e0602196c6090752147c11484c124f6166c30a822b0b56037c0708429065a0dac426829903f10cb62d580e10c12185c28f858d01b608ac11482f7144a0f3c1d4859b08521bcc30a955b0a3e1634115822905ee289430a86170de649cc205832d06c916ae1d4851f09821824114927b0b3618542d5833f052206060c080008b57147c2cd86f30b1a4d6c115822905ee28942a495e50752))) (q (ReplayFast.packedGroup 6 0x242c07484df14bd0d0e5238a5911020bdc21d41b3920a004cc8583010dae0324040819b0332064c041806b20c212d40d98fc50abe0b7c36b806b20c20d0c075827f2c02153c7d4829f11c64afcc16840086871b5c035906101da0bb4ca394e714ed0b7e2968091105a4784485841b0a8266ac0768f7d295106cec8586d700d6418425a86ff104a57ac0e8842506860b7c0d9881311c600dca75984f33390d0e0d3990b012220d4383882f0fa61704006883b179e2f145e38bd903ae12ac2448b7b2866144c9e4838486030324af840e9956e036e16e826e8193004c06481dd0102066404192d30de6036c07484b52d8503a61d584f1012220b48f0882f0fda17040748825204e591c6098c090ca622c2074c3ab09e212d40738a5e81b708cc106857b0e1d032627f86f30755004e48282410192036c2e0819b07f6130c2af80130755032606d824100121b4c48297c302ca020404193cf229262441dc852d01d21ac42be905f042e38541ad8ea9019103a617b88a711c5036e12083f901d21aacbe18904803b007406d927481d30fe41208091105e1f4c11f8485092e1264482816503360664268852d241603a41a18099012220bc3e9824107f208fc2428497120a066c0cc816509a214b424c920b01d20d0c2ca80810dae328c18082450486187427d86931dc90d0e0068443104a5ac4289430187f2328c24c852d01d2125c90584710d5e0054048882f046e1a6ca44835b04e243b49e493b90fee141440484fb088503a600a806f012220d43b5882f0fda170410f80050ece1a6c1ad93b9188e239c56393e91cca03a211fc6d31b6a1ac2116c3972dcd03a690f826e819b033415680e900a6003c14898a3250e08b2066c291055a08340078571006a03a448480cd235a0bea066c0e9055a033c0668343041e1b5c248851f0b62188a074c00f047e0e0c15680e90522628c5238a59045608a493998a519fd03a61c1823f055a033400786d705224da4311830124f203a41ed43018cd24da469b93a7087e0c021c1c23f055a003c1c182910b5612d49948d670cde20322d5c2ad047e003c9948d67149112c65768409162d0e0e1c182ad001e12b49fc86ab09260a44c5182fb041a248a1c1c9ad055908feb23823e868718042fd8ac2847f003c148856d07060ab406686d726d20d0c0108031006a08341078623047e0bec2db900e8687003c984829126d20d0c36b834531460ab406784b11122014c3b144b189620ab4ae2822c8963003c14898a311fe0e0e00780cd0dae16ac8d6833f001e0ab4148918f07064d0c06793a724aa1d8c21fd3291a3a485424785c68687347450e4341a562321c36d42ada156003a066c0cd019e1bcc08d40cd801e1b5c06780cd055a1824148856d0b2a495474783410686515c96693f905f50d0e92a856d27d60bec9668053067e1d8a1a0c00f05220ab430480cd0ada165492a8e8f019e46b44204301819e0d0c3b142ad801e4da414840cd801e1b5c079400f819e13d41568baf0dae033c3288301001e0ab42a1834506ea0d740668bf1229a0d9c379832b08ea457a180c2ad019e0d0415682910ca2449c067843f028204ec1ba86f30c0617d42a1800f256220b48f08bb12bbe033432389471f224ef45e884b106023f7a007c2ad001d10fe1ba912703e20d04a0881d101422ec427a83750de617d435d86db105e1ecc0668bf1087e303a1a0c4f5167d0ab68939647055a19442a1930906810ab606786510bea19f4958882f0fda20d438387b306ea0e64595856105221bcc88282ac8cfb4c244fb465194ce194498480cf2c8e22b2328c0cf09ea302228fc33f002113be27780ce890716b4ce1400d8a3e305424180cf001a1bc427183aa8a3f120c067800d14c61944921851e8ca300340ee86f1090613f606784fd0755120e2418c27001a002c60a8483184e00341938c050ca217f626d83aa8a3f301437884ef0755120e00696711572120c5d988c31862298c2f985fd16b6205c40a87ed23c22f2c32883ab2af6305428f8b430ca70a14bf785ad22a20a8a28fca6308e208649a194472612147c5fa46518de200322fecc310c9611c43268c290c8e2d0c43a8bca8907120c5a145d7850a0d449509607059e40922abc64b08e1120e2418c2d157230c41ae9825099e191c3258c2914322f2a28fc39d1809133e26795de89071bbc006437d8bc2120a0f6c5ad1d45040627e80ce801b30c400681ed185e04041488a630d6e309a006c1ed185e0404148800d14c665ac5c841ed985e040428f800c82032f2c00681ed0202189c04382f7185e024441691e1105e08dc080941b1852309c0808c2f012220bc11b87ed0b820034531886910da3014c4c8bf483db0404313800d14c65d4c5af410182022d0a0ecc35b265d04060808c27179611c453192d9185e024441691e10b821ad414285ad2fde0a8c1ad821f03d904060068a631796009e1878086801b00342388c31185a30bc0068291012220b48f086b527fe0d6c6178027001a0df41484027986200345ca8c2f1726054c33e96f0801b2ae461886b90bae298c0068c65061e2d5a006c6cf05ba30bc2fe92b1106e1e3c41a876b004e20b48f086b506ba577ca9b83770ca2194c0ec8dbd0aae040418a84ed00191b3e35c8b9514c60c3c5ea46b9985a309c35c867d185e175c2f799370db6) (q (ReplayFast.packedGroup 6 0x150c048882f0fda1d9c10f823708e204b42b28dc10dae1e5c1798a7081630ccc04888350e0e20bc3f685c1025a0a1417b960106ae02c47d492e123be007c8898d6d0ac2161410f829f05a657248a08a708487024441691e10b824a3c92595970c8e0f0a118c523001907d6a79800c83ab1de455441bb93fe13b468d412d825a15fc0d4c6d707a904b6b6181a9138e1e545238b392e9604b400641a9a6122d042728b44825b2ce45a898c3035206ec09692b0837717bc0d9c6f3169906a65238b3906ea2d1410c85c101220bdcacb85312e620d6c8d98b4106a6121436981b1278a17e2096cb3926121e8c5a0411bb0c620c438181a90dae01ac08d812c83532b8c2f78ae0825b0c0c36b833f06ce28445ec411b86061b5c40c82910bb2187408d86ff025a60c4a19412d86060cfc1b38bd90dfe2abc1ae9433213e41f413f94fc82371aec36d882f0fda0c0c36b833f06ce211440c8291043e2f3c5ec86ff178a2abc72a858506ba0b74345843725da08c478040c98db64ac4aa740138026033c0649309023503a67a89332802704b406481650dae01ac9848013033a03a40a081a920c206cc1e0914916f61344aec8497254d06ce36b80130c3a10120d4c6d700d64c24048882f0fda087c8c28fb5274a0844471944b10761d9c63540e9a0462092009c6d7025a1704984801300d6059418184b702e643a465481a302823404a7e9297239218747ed907703aa057439d874f266e45ea064c6d700d64c240b2812d328e242c36998bf035203a417b80c90cf603b40598cdb028223dc140883d06026384a8184c901a503a609686d302ca242c36b9309317e06a4ca3945511ba02e407493331d7a06cc123909683675a1c20081b3019e4884a2c8b1881d362fc2e0848523ce03a4929827b0486072ca448133043e2f3c5e383e3178906a64129515230a06eca83819d000a014ca36938f218e202494540c981be0d84064412d825a06a40b2832303ea242c00686d301222964538930905ee297cb96852d207a603c0488a4714b24b649eb83531d525ce429e4323835204b4770832302ca4c2421f43238352024409683231dc2111c17b80c9020e043cce1853c888f04b452c4323a61204b452784f114a106a6893812d825a003c0f8832303524d0c5a343c38b8600320d4c12d001e07c4191829103521ab45a38bcf277e175a0d4c12d001e0a440f8832307862d1c5e793bf324e175c2a586a903510f0e096800f03e20c8c1488b471b162f3a096c1f1248607bc1e184f1178e490c08d80cf02ca04b421f80c8825b0bdc04881650da66244b89812d090a14b400691b3182510fe08d80cf07b745241e08ffa878707c41d543b99c4200321cbc397019d04de150813703910e2e26e80ce870b528400643838aba5afa1a2c1b1050a12bcc938641034a15ccc114343981e09ac16f935b250d0c06b008cd285bf0bdc1148281212e5992135d35b05ee0f0ca154215a2c24574287902c82db0b745d1415b833251220a2c19d15ca160209ece270a1e3a22069c84107fa033a060c271074102ee11b87ed0aca0854a234055827a02ecb23833d00aa02ec9849647096a051c25686a70dc649343099275139102ee02a84ad09261abc25a93f9017603046e38a591c620b7a060c4b50176066420286e100a902ee25a84ad092a4dec0ad844880ab4c2405d8055028a034c05d8a7a80ab034c25a8055068605b4c4e80c082db02ec0698551027a4c2425183d302e61bcc1b38677067e16649d49153229a449c28587c70f961e74388931f103a453c73983f9281e455a02ac4b5089201544dc80d3817604f4984964702da12d42248345038e0d9c06993a920d63f3c0be89cc81a712d4256964726124dbc3d389c88177034c05d826b265204f425994790d5612541808449017e086489d928523110c06926964703fe5a4a135c0d301764ca46d78449017e071424082188177034cb239761096a112409f80bb04d61202069d3f901a612d406084ad0892270c24a815a81a74fe49848549027a4ca4069898506020d143ee81fb20e90c0625a8e6913862952069c13d01a50916242851281a70a44994866f1cd204f4069930902da0d140fd84ad13721aac3de8ccb048a515c25a42458cb627a211ac511080e111a0a2c3ab09ca2f2209ec145089202f49a1813d137105160a282351f29051625681450882106409e844926324c2435583010c7d051625a84ad08920154220863b0c724ca420c8415027a4c6498488911392084c95c9280827b591c25a813d095a051435386ab0d5e0914c57918b07060a241418a488707091422484b5028a393409e96472612339411f875b06030ff431a8404848b591c25686af0d561a9c25a93f906020d0c122887b08810d0e726813d1662056cad04301847e0b7eb2393092452112211fce4d27f212d425686af1c62591c52c4235aec203020d9c6ad11c60ee411f40e98d5626ea06dd35b2fde0a1436188951fd103269ad8ea90ffd004e00980c9060206cc8ff8905033203a425a80da81d3628c7da40db8b82024441a876b00de1b5c37f821f01b6137c074890b328e020c029823503961a640e8838b16724b3c05f84d7268e220206dc0db156908d604883430abe14b411a800d14b229c452f82f72e5908d620d82df257608d21a1c21f012220d43b585c10686) (ReplayFast.packedGroup 6 0x25401580b1018e3e5204ad5f10057054c04a802b01834d0c5384095805602c41488153012a0c145ec4095812a0a4401586f3012220bc11b8c5518b2313ca1b962514e22f6420380c0812b0a44058800d00561bcc04f86d7012220bc11b809506b205b437f84712db2313a0b6cd2f1a6234ac16e8644812b02c40b08153045608a40158a71005602c498486d708ae2f6417b83051df20bd409d809482a700ac5a8412d9632033a015c12d0056291a096c02b14b20a44058802b02a64ac417b83050a7900ae05886f3013e05b4148802b019e09ec5ea84f5068500ae0b680b105220aa40b082410de662fc1158229025a00ac2c6969f1cca5ba424c924082db0bcc0d980b102c2087c04f83230de61ad4148816d257a138411c8b9f1ee60d62191c1b30e7a027a179c2a90366027c39e80cf02a64ac441a8707013e140c5b942a985524d0c04f873d16950aa637982a885cf006c53c40b18162076215ac757001902c600d8c47013e02c4199827b8e7a11c2058c6f30161091e00d8b4681630a4413d80b1048e0e0c04882f7105a478417382b5001a21c40da835b27b61292173c01b188d0ad6418801b0a625cc4a90972d056a4c2468c84091afd0ad66a984091a1509ee00d8d54848f006c61941d98036299a058c01b179d027e550809f04f62c8405841bb836a03da058ca3900362af455d86f315862a84557830f0162024441691e1158e11c435a93ff06de1c8a096c22b04524d0c66486370bd103deca6932681eb65ac37a40b195420a4404fc09f14720c3c557409f957a006e09680b1003606ec35584930922027c07b81d90b82024441787ed0162027c412821f048d027e09682b5043e409c0dd812d0036027c35380b109221abc0eb91f503b2170424786ab053e0a8c05c889120ba405484b86f30d261a442a4847101ea31ca04fc271013e0764048801b03761244006812d0162075c417823705ce159423842e7a10a11c215ac1bb003604b405881d703b2024441787ed0ecd075e24884930d56075a0ecc01b0376124424986ab016204b4148912703af209c46341bf853e14e415141bb895a006a07bcdd914b1027e04f832281774fac006409f816202ec04f829101220bdc41881d908e2027e05d812d0cf2006c058809f01ee23fc89340f78cf204b400d809f016215fc17b93d701ee4efc35940f78036116425640bb817602c460040c989225c7a05dc32300364c2412080bb003604b406497ef06b61e1432394b1277903263cc8374817702c400d93090b820dd489386f32c8e06ea00dc01b06ea1bcc44280bb00360dd437980b103ae02ec0588c010192006c1489127025a4ac441787d301ee4efc468800d080e046e9d581a70b4103de05d801b0162317c00d80bb01620dd4379857f02362b62064c0bb003604b41ba82910de602c463e8d111a2a5dbc32686471a1a21d465540bb8036449c096829106ea1bcc05880bb277e175c35693bd0c8e03240df8341106a20b438391e1181e5724609836f1c79032600d83750de6221400d9127052204b405d93bf001a12241ce88d1080e13e4064882f0f661f4c34e843d0872145c07b93448177006c1ba86f30afe02ec6308cb502362b6a0dfc01b06ea1bcc44240bb8036449c1ba839d128e137c379857f001e1b5c5ec8bd517a21ad42f786db09f220bc4e6869d03e22f2409981cb143606fccca401b816204b42bf85c1012220bc3f682f3003602ec04f82b509be162c27c821f104a07b44e6801317910ad605d801b056a0b9c191c0b117890b9e0968091105a478441787d30fda170405882f72fde0a149eb835b034e4a3c97686470c82101c9d5800d277e4e8c41242b581760bcc096801b012220bc3e980b119620bdc9eb81a7150a4efc1a296ed001902ee05882f30122006c05d8831178a0bdc23881d703b3300435a859683af0cac5e240bb812220bc3f685c132761a5c1ce82e68037006c05882f31a2232ac68a81d71a1a1ad40488831025a0bdc2cb8d0f2fde076443a401b85e6303c1798a5f178e0c8c00d800d08e2024441782370746304a00dc2f314be2f1c19182f7012220bc11b87d30fda170400d80bb12aa358c2b2944708124214026839504e20ad41ab848d2cad02ee04888350e0e20bc2e080bb08e1006e1798a5f178e0c8c17b8091106a1c1c41787ed0b8215fc36b913f0b0a501c6ad8d630ac21a5cb988d3d15fa006c21992bc86470bdc096935b012220bc3e987ed0b824f5c0f693bf034e0d1410f800d080e54bc2c242f38de61704048882f0fda0bcc10f80b10646162c2e08091105e1fb441691e1025a15fc4588a5d21ea4b64329876686471704048882f0fda0bcc10f913f025a20b48f094071162297c87a894d0ca611c2179c6f3025a02c44129027012220c445882f703da43d41d5847105e613c4191972700190c8e17b8091105e08dc3b9958685e720bc11b8bf12ff2136c006877317e5091e89f8a6a84873ed483040b18a860bcc058812d048e0eac538824306b65fbc52c40b18de60bcc1238543025a15fc96c80b114b10bce9a1812c848f150c048882f0fda1d9c10f823708e204b42b285c11b82091c1998d4714e109ee9848240848f091c2a18091105e1fb43b3821f046e11c409685651b8209ec1d38a5884f70eac048800d14b20bdc53897f90a62297cb2a91b2848f))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3634283801e0aea13dc00f1899099e0078b34848f003c6994241801e291211cc00f312508d600786828453003c4c241f3801e2e320ecc00f169d06ee00788e08367003c46d41a9801e141a0b0c00f1841054e0078bfe8297003c5eb40f7801e2efa07ac00f182102f60078c5a815b003c537409f801e2b12048c00f18b6155c37f402b869a4f2200dcc8f0019004e248800c801f003c048801b02c208a4015856d2ae6628c491400f8026003c5e34013815a003c009809f17a22f6416e84e0815b003c5ea86f3122d006e00d800f179d02460078b3880e3015447f400f817a00ac007807132160244187856d314606ec056841f05124b349ae805303e61f3cca98ae6815b0c3c07b98a3231e493422486992c7a4b3c3a640918dae02f401580f500e101cec18824d0bda5a62038c24700e2003c05e802b050a01cc04882e325424efc9a186ad324e4ef426b868f07f50246142943529ce06949df888080e71b5c0098b1f00361874038817b013e0cfc61f93910ba2325c8c19823063d01c605e801300560bdc9ad80710de601cc9df82850b5a4f5cb0099c30362054a039c6d707aa01c6015801b002602f4048882f0fa6091c9ad82f7277e0a142d693d7001a5804ce181a70362054c45486611b1621f432086ab278a101c9d585151ab201ae2988c06801f02f4009802b013e006c36b80cf0c02052c310800f01224d6c41a876b00d64efc14281ed0b5a580410f9515230a670c82082d304ce09bc039807102a61bcc9a193ad015a3764355943a82a735b4c118e0d0c0658f481240ad8c4e4eb44ef911525923c82035c14b001e0bdc01586d70026006c03586f3015a15ec54b815308021e4a0a9c14b001e0bdc00980bd005602b42bd8a970af21b5c03586f3045e4d6c310809f0036054c0d988e9144d054e0a9802b015a15e435580bd0296003c36b806b0de6024441787d305ee004c00d864120820d5c20381a7036a53a4a1d800d13be14520a9c0ad0d4a1aac0a5800f05ee191c91b835b02a502b605e802b0296003c36b806b26b60bdc00981a90042007c54b81d90c8e198c33081530d320d6c05684011ea6050479741d98296003c17b8013017a06a40108a9700561b5c03586f3045e024441787d30c42027c00d863d0c7e101c9fa81b32e660d4c200800d2c96277c0d390e50a3235f20d9c021283a653c380923d1c7d06a6015814b001e1b5c03586f305ee006c0d4863f05123fc43c941a9817a00ac0a5800f0dae01ac379935b05ee027c06786010036191c0a9835b2e6644eca8289df19222d420a9c01b251e2e720a5c0bd002600ac36b856d2f6e130205ec0bd03b1025ea2c91fb012d02f60158a47017a03362cd9368817b00ac52380130bee2962058c2dd1741004e05880bd035202f4058801b0ca200ac0098feb069d004e05e80b1045e02c400d80cd00261944015882502965ebc6cb861130625274353971f179d052e05e814a819b006c0588bcf005603343348573315e02f4058801b0026194404f86d7045e0cfc03597af0cbe1844c18869531c2390a066c573315e037c14391c6817b00ac2b9801326ae054c06680bd324d033601581530ae664f414280cd003602c48c28dd9277e299a066c1bf005502f620c8cf511aa44c203fc57304fe5e7433582d08027004c17b8152802702c405e834f002602c401586f30da215cc358985b080e1214048882f0fa6006c03f85c5019a00320a5c0b1069d02f6058802b017a08d40d9814a846b00ac2b986d102a61ac46c59927046a5e220a9c01b01622f3a05ec02b002602c400d80bd02a6321211ad927050a586a0a9c5730da21ac400d85c50926075c6ec8a78819b277c28840bd80564d5c00985730da21ac42428091105e1f4c05886d70cd201fc24a80550b8a656400680cd2316054c05e823482a702c400d89de819b0a0c1cf857680ff006c64240138056004c03f81b302a619a42b998af2896003436886b1090a024405880ed249a20b48f0882f0fa6006c06641b38ae662bc06f827f238d054e015801300fe02c40a5c6690ae662bc00d8bcf14ce21d4bf785ad113e4d242af407f805615cc058944b0da21ac424286d700fe0f5400d8b9680ff00ac2b9800d012202c400d8e1b1739004e00980b1048d004e009802b0ae6512cc60950500fd033654f8e23075501fe01585731bb222c2009c02b0ae6512ca8298c12d3e1b4435880b1019a4d5c6ec8f35107609fc51281530de601fc05c801305da052c152415381620b9a066c1a9016300ac2b998a301620d643688d17019a05840a995050d62512c73293df05f64254966805301a5054e05883590056628c9b785730d5e0bdc0a988e3078a5f0c06785011399054e17b9573167103360158573019a165402b8448819b00ac05883593216345cc518573019a0be447187e11ad50336c51936f26d246b4507820d121216e406940b1813e4dbc06786010dae0cfc05880111cfe0fcc8bd40b1a6de033406796150056027c30084f5068220d43b586d7067e02c410f857302a608e448485b9298e09bc0d9986e84730334067809f09ea06cc966986f00a6399a0d9c0cd019e13d420e802a82a7033c174829502a666249a34153af3a53f43b140b1b2720ab204ac031003e00cc58d402b812a1b5c01580b102a63e5404383ab08fa05b6be58a4082a7) (q (ReplayFast.packedGroup 6 0x244a0786a0810f021c0598152810f143421780bd010e052a05ec14b017a09ec3268067001e18bc0a981b3015a033407a823908e214ec66c91db23ba57cc23b846f08f207941598314815b054c05e867900ce003c06684710122159498481611c82027e9fc800c810f4fe405e8067001e054c07a80cd08e219e4043816d019e02b450d83ab08ee4b0404f40ad81ea058435f8487015a15941d1880710061ff442382f10eae4ffa043c64710ea0242033c0bd037602cc0a9814b01e61bfc08d856b019a11c4048815901ee0bdc043826b072603d4033800d18a2512c115993907160582033c09f08124dbc03380cf26da1edc11641598ad6163c36086ff02a6176430680cf08ea0d748df40f3829602cc0dd8181004e03cc2f593ba823709ec0a580bd0cf205ac238809f0c9a19e40f9813100520bdc07b40c98ace1af426684090912201cb8795bd1009021e2b586d1245d019e2ec85e71d2a09ea013c0ad017a009c37983ab019203d408d87f5001a019c1aa8351034e0bdc27b80f680cf009c08d87f5001a1bcc06480f50fb60eac2388087001e159405e827125de019c07b86c106ba177c95782f1034e640a033c02702361fd400686f3019203d41d58471010e003c2b280bd29065afc0d3806702a5046e01386f30fb611c4043800f0aca02f420381f72bca0e3c1c3852d29d257741a98355290609ec35492ef01ee4f843608f70819b06ec142811b0dfe009c056882912a64d0c232945311525dc4066411b815a19e40ac811b080e0d149654159817a205c187800f050a05645ad809e8237065400687d3017a57dc0b09309023603d20cad3bf015906262968531077105b62f88475017a4db440a91e1073256ec238816d06b6577c0a597ef01ed05b62f88475301a1a5c8df40cdb15e265a053cb0b06ba2b32050c045000102761fd83e1019d024e6f5825d1e8d023e202812c804f009c04786f30191023e01393090de6027405997af04f6023c9ad82f706ae10ec0d3800f0ac6024cce18ea305ca22a477f821f01b61c3c4cb85790c8240ec2038421001a08a428a90e50faa1764a8c4093813a009c059808f05ee0d5c1b1935b0b5a3b249c7829b00ae02840db8093201e339410599250d1a2c3c12040a1804e0274059808f26b616b476482f708760d8cb18408f8de6009c05996072662044404780a1277e029c46840a1ac323b22047c0272c0e027405985a51d464a84356834b0c8653cc079930e804f02b404e808f004e0a7c81381ed2ea9023e04e8027053e0a8c05082e305ca409c0598471010e003c066800d26be069c07a81530812023a066d7551d5202b438983a0818f11cc067402781660274379835b004e033405e97af04f6003c10f856304720eac2c480ad0fd64efc8f0999b0019009e04380ad004e06d4915994d0465009e059821f08e2021c007800d004e069c07a81530912385a013c0ad013a009c1ab80c701723e6a09bc2ff2345031e04382fd046502ce9a180ac813b027414b834d004e065204ec0ad018e0034059834d004e02740e640c7850a02cc04380c7019e0a0401380ad001e11c41388137054a02840c4815281670d34013816c813b0a141a48281069a0b1c04e86f310ce367405980b9094a202463c892708c6119c1c84195839a02b20c4c565081242141cc93d0818f0d3401380c702db352c05640c7815a05b41428471010e003c140834d013a09c4379802706b604dc15280b30172031c0c48ea90d2a191c9ba86651dae402413d88071006197400687ef108e666c1238267110d0626262833f1b7e027a0b6c285010e0a0401380ad02da04de14c823300b204da0b6c0ad050a0a041a682c70de60a9405c85d9010e003c2388f5d0d1a0a0c29690092bca11b41de8228804f05b4baa86f302da0b8c172814b26b603b417b82d303ce0d6c41580270312003c05e83ab08e2031c1bb819501ea1e2cb5f84db0fa608dc0a981610ee6567c006418985ee4d6c142899727ae362c0f6864103621754029846101a505b60a5816d068e05b40c482a1069a0dfc0564189846a0d8c379816d06320c6c05692970312003c05988a30b5a070c05c81ff08e2031c9af819b050255243e684050bb21a34141852d201208a211ac33f02d906263798189004e07f408399c3010d06260c0818882db05b40a54189a5ea1a520b6c0ad03120b1c1b185a5053e0694079816c83131bcc0c481ff020e670c150834926624d0c0a98235243a588c433944a846b579466a4189a52e23ccb0384830de64a5c0f7802711e6581c9a1818908e2031c0ca82872a5a003411a8291045245cc204842885230ef4ae74235819e08d48af83f31ce90a1e00792970a5a225423386950bb2178c141cd6104f6404405e4195952a10420c4d3430de64a5c6a888f32c0e0bdc01381952a1612d41418081050e184467c85af03864d7c1408a2503110a1e1fd83f907bd0a0e067823522be556c1ee86d3249e19ec8ad8043284505b60e1937c819302b4063d309018e052c1d385492bca5afa063c14b02a605b498480c7001e11c42b28161050e0324238800d0452122c204937f05e20a0a0b6c14b018e11c4007856502da4c2417b80c904520a0e0068471050602f40a987d70fb21afc204880310921baca0c863082db4c240b040c782da031a007c00f188905660078158850f) (ReplayFast.packedGroup 6 0x3c377801905d2447ccb18b4c8033003c01d80451b8e1bbc00c90ff1e4a000404b811f030e45f4336932b12624fdc14290f30566454c0c0963f1591061e0078045158e1bbc5618dc70c9a2afa08fc00f008a2b1c6e386ef04fe0b24065917c812f42bc129877b1d86447a00cc00f007642bc02281670dde40c41028019012e000403182530ef6447c04183f929fa047c8af9169058201341bd915305261dc4a9d4097801e00ec0228dc70dde01ea00cc00f007601146e386ef0032000403dd09702f50066007804502ce2b1c3778ac3007642bc10285d92062028403181870e161d540258e7b01060fe408f915f22d201341bd82271d2600641d2985e809700fc03d403b801e011430c85d90dde02847da91852a2a08bc04b8809006e0804106820b21fe00040258e7b00762b0c56381870e1601f480b80fb1e0e0a6c88f41878eda49dca9d900710ba4982025c00f008a18647da9515230a025c01b820b0002018c10690ff041e0804117880902ce40c404183f922be45a41bd811f00960a4c17087710f3e54eca4c915322f20d9c1b486f1249e4922025d031008a059c041811f05620284023804b1e0e3d9414d818b24da447c7eb907301fe12fc9628f270612454c8bc845d29ea45f208fc119022e3f5c0428f64807701140508e7b2c72447c14d92bf1e0e454c078803b2a764b7c03b4097808a059c818808100ae016473d915f1e0e3d940788eca80eb0034b458194808b003c02286ef26a2061ca2c807520d2003c02286f124021bbc1748b45223e13bc0138aa326122a9203ac097045d01160c3811f02ce0944000839f215e01141818075079e0f34b03803302e23f5203ac00f073e047c37782f5001e03841e5979100e90e7e007811f27ea0e7c1d786f1302a1bbc90b844128b201d433a8cd527aa45f465e84ef2b4a34821d7c3cf01c21ca2128c00f318e60545028250808b003c37794591e0e087c17a810d008a447a17ac00f023e0e7c044915f004601441e694751eca01d48be84a9321632f208fc11f22d1061e73d826722bd059e05081dc823f08d48af40a1823e02840b382f52da105fe2988ac682cf003c050816726121bc4b7d416782ce0ebc8394167823e061c73d40a1823e39ec050818720e50286007811f1cf605fc181817307660ee498486f1302a059c91686a32a86184c451911f030a3c1c7b297151072092c05090ae87730ecc1d7c11f1cf651841d743b390a2047e1d9907302e605f40c18fd71eca047c98d930930510ece0b9831f1aa105fe0c3907302fe3f5c93783af830a3d921d6c03507450e9e7758b5305390e8e46a879a8743003c46a94cf25410e7e9848fb0873b2edc5de8cd917710e66007800b067605949a88f2b19f21b5217fd51700010b9e35e86bf183509c607b83530d5e0652093c1b50936049c26c423994d208ec52b40938f5e024a09ec271057604f4120823904d70b9c7164241a34a143c81c413d84d6090409e42bb857609ac1208e8c85773a6c11c91aa84e30aec427827105fd0e5611b868715d90e4eb3b82851d46254ca7383550d2210921c8d5bf001d0e3e5668ad109b62b2a1c1cfdd097a46021bfc001294a12f4ceb4025983632246bb8d7b004a2c12195c32b2ae228b2195c53506550dd660d8c930a6632721b1c2b92202529427443618a5e136c65e918086b33b8c636434f8dca44821a6ce0f1cee055c1a4c4bf18350d1e0e081fa868b1bbc00743439cc6099c88c4341801e184c7ba433f89ce56a2199c66d0c0e639a195c53114290ca60ad812c86470bdc4e6431f8de2003a09cc73102710c6e9248a9483f34c24009892f013607e40fa42e3802608c20b6d3df01da18cc0ca411b9d5e392a079cc1b0a6a3c0a076c2e3032902de15283bb016e046c07980ed02da065218ac0e72c110c3e7e8812926150c160b5844085ff41248e7850f23890bee6fe81f71f050bd67eb817f02fa39ec909907285e700c4c22922a85cf3a5c2878e9a85cb423c846850f20150b8eb64800c83b300c401a857b006e0a24672864301eb119436c400f801e076204cc0991f3d006e00d800d01ea2022064c357282a0d52035c409019201acaee42b3856645c216fc0f703650b1e07080e522950aee7508e991c5d0ace8bc850f20610ab62ed8abe855303dc1ab429985322b5464d85f319290a6614c85e70bc2325a14ccac30bb62b4a14bcf8f0a1e3f62148c3d308fd01ee1e9807a80ef0f4c03b407d87a601f20d4c3d303510a1e1e983ae85070f4c1d6427b87a60eca067c3dd019d09c61f480ce84d70fd4067426787da033a123c3f1019d09061f380ce84730fbc067423788f6033a11ac3d7019d08b61f580ce84530fcc06741f787ee033a0f9c4eb019d07b62ff80ce83cf17c406741bb8a1a12820dbc50d0a9506d62869252801b149400641b38a4e00320cac52900190606295800c82db104c006416b883600320b0c5210019056628d800c82a7105c006414b8a3a003208dc1b7001903de0da800c81eb127400640f3893e0032073c497001902ce17b80b281c70e4c16f4087810e17b2066c4690c2d02f60c8874a81675eac29f400381c6000a056d8af233d02462cc8546810f0b2c194406781ce3f12013c4e3019d003e00786ff0296009c066814a801f052c0598153010e003433c8067001e02b406680f508e2))) (q (ReplayFast.packedGroup 6 0x13bc04881111e810246007801906765d5401586cb0c4a002c4298a46809301040248a5f0122136c007855100320cec99881fd06ce581c0b9835b14ae298405094311c721c1417880ab8e5e0d5a050c35b255e05e42774091809201042a881dd03f6139c05085510606558480592d51f45012600d80410aa20124b3140758aa214c40db8f811ffe05d40bb908f1aa23a6a024c00f003601042a8801902e60cecb0380490a6206dc7c08fff208e0454a1880ab09b604e43a34049801e0cec1b398c30aa2073c0e596d70d5e003403a818b009202e459b401b801e01042a8801901221dbc0ae81dd06760d9c0908167030e04ec0a098c303160b7c006801b071a129c10c418b801e581c08893030d96039c26a838715d1061e0b3809100321dbc0208a5f09b613bc1ad8a6102f3003c07386ef229228e4534982514d9059e0078091003205740ee833b2c0e4cc4397800f012200640ae81dd06760d9c02085310242581c0cb81990ede15441ab86af0d5261d4377836b2eaa06dc15382cf0f8a3ffcce7904721ce44448e88ac30232081c32587488243003c048801902ba077419d960726620d9c0cc80410aa20d2c45c97550596048407b81c50a6206dc74d8f1f0f8a3ab2090c00f012200640ae81dd06765d5401581212a0e5e7c973415d8032010404884e7001e05cc3b7835b020213cc60186ef181e0cf455a8317304a0d046054091808200640488173029a0404279811f89ce300c089c00f0dde303c0b9833d156a002c16e8c090be62cfc5e397ef29061a2c23881a701ee20543258b8681e305cc050c33d00310246007801903ba0cec048803b008213bc0cc86e1080901e689d80788123003c0ee8091003206340cc833b1fc6028402586e1232d0286007801903ba0cec0208ab5155a136c51c9431206e025e95780f681232abc007801906762ea40cc804b232e0166370800e80973a0c0fb826504ba012c894925921b5015e0ee838f06ba37d2022c0451f45013682b8e3b04b2418a025ce83001e42dc12f825504c644a486d91970c26545a022c17902fa3cfa020c31f075500ee1ae8bae803302840ee800f00ae45f4022803b008200640258613068a313c62c864905ba11c488f94e300021dec2d383f922d10066007804b008a00ec3098345008242bc02c8019009a45f202cc34505d2487c88f4019801e0d14022803b0c260104857804b00b256448e186470446088400c809b1f2202440008063012e1dec87f863f01020fe480385d522be45a43b8811306f60a4a048c00f008a00ec30980411a9d01660078045007618641a280571886003c8be804500761864309864d187d015e007804b008a00ec3098345008242bc026c66d3046447c12980010bba606c10b8a9c8097003c1a2804500962b1c01d86130bb2010455f800f0d9a2b0c4258aa1155e0d6c03d951a80972ab4007804500b21bc49848ac7068a2b0c01d86190c260104550805700f6000402580d3010602140c7915f1eca41cc2548c0715f62be42aa985e8097010485782030076011405083f922be39ec026804b044a1c3202cc00f008a0064a10803b0c2618641a28ac3158e3f5c02b8ad3159a2b5425e84bf0bc9015e0078345008a00ec309804100322a8403d8fd506da5d5414f403b801e0d14020804522f61bc4c0a80571b8e1b8c01d86a50b21015e1a28041215e09841318257223e39ecc1680008083003c377800f008a371c00780190136011408f917b0c3254541178091096e05748bc804122d21f3cada845b0466039c100820d041606d487f8001075a0ac413987710f420a0c13d83810b4e45c4c4a917c8083003c0489309008a1b2c08f917b0c32545400c83f922be39ec0208233241e131c02b814f2d6a557202bc0a103420772020c041008a12dc050805700b23c1c7b280f1095201dc6eb81a882bb003c02286f10d964c2425b861900320284a74917102ba132c26484c322be1104119984900ae64d47b28cd513f1057602291690f9e11541c0823305060804106820b0f3e43fc0009299056209ca048c00f008a047c8bd8619230a006404894210de21b340ae917926ee4d9c3e7814b266505760078045023e45ec30c91850142057425d916907f20f448af8e7b01d6112c70680411d8a447c0009639066e14dc563415d9836057488f8c1f05ba2ada0aec00f008a047c8bd8619230a608c77f8e0d22fa00041e883a8812302840ee800f008a047c8bd861902ce54440008fd7230a0064c9a8233041a08440ae917926ee267c8b484bf01223304336415da1fe00047eb80a103c612f4048866d0c4e401cc8f8771059e1cec7ea815c8123306c8be863f030e08ec0484187835a18146454167801e1b340b39935266608cc1058ac082cf003c366951501420c8c90c411f801e1764c9f800f0bb26054378870900325084a888fd70002047c88f98231c1a45f4baa854d0b3a3f541ba9178823f003c2ec9815165245f4c7391690b3e0d2200cc00f008a059c3778dc7003260548bd8a05023e1c24a888001030e447c12d8b2922fa639c8b4859f157d061e007804502ce371c00c8a05023e544400086e30d5245ec37782e930460a548be8357257e16745b19152823f003c022816700321b8c3528a050de245ecc0a8dc70dde42bc2c8803b04c2095c17f911e80772b0c15689b08033) (q (ReplayFast.packedGroup 6 0x5a6a05dd3090032065c9168d132a865cec05080d52e060ff202fc00900de017c00c819926d64c6405d93a525a208ba05dc187003200240cc8d13067a0234984931b003a5cec19c9323263249b418f805126d626e49968923039a442c015829d043102360048019017602320c3c00900de017c00c986b030e0664991936b00a2007498c80df0316193cc14833d1a2657b4b8a9487062e092c47d996d053a2ce20c5c0190012061c99181992632038406f936b24da01bc02f986b2612015418f818b062e063c792824b30a20a74018803500265a64a6b81b50db20b948f889b4835b09048d5418f801200640cc801d00a246e20c5c009030e4ce400c4187801201bc02f801930d6391c0c38e6b04c2016474e418780be0064c3582bf030e045c18e83451c3247e471d817d03b9061e15f9831068a32e41744185868a32ca007d743001d02a6054800e825f04bc00741838e6a003a0bfc72b001d002e005800e82f31c640074177a6a2003a0bacedd001d059e193800e82bb6704007415584d2003a09ccdc7001d04d6502800e824760540074121a816003a08fd201001d045e19d800e82031b7400740ff8d9a003a07cc6cb001d03c6364800e81b3182c00740d58c26003a05ec619001d024e371800e80bf003c30c83270016024c05e820b000a3a74384805e817b003c37780bd1d3a391c1308e6b057e0ba465997c93066663a05ec0192646037c0cc9829067a5c5409281231ba1024e0078019064e186404980a1017706643d440a19d3a395c12d8e6a812700649b5840481234c24344970280bf4dbc02f83fe80c343dc5db403f84b203ec01f80611bf101be037808d80c6101202fc3d101d6092a004c00f00be003c3788345012602ec04684b71f062b1c06c80f11eb23cfc004854d1f021554048409381763e0c7068f5901b22b1a046c0a1008a3e0c05e80d91eb200240498345011a36042f98d8c811b003c7c180bd01b23d641a28e0d00320cec004808d1f02631436586f1036e039c79c8f4f04ba095c6fe8f490e125454a364093801e3e0c05e80d91eb21bc437795431c1a0ba479f89a703a250444118b3305de024a046c00f0dde14b47c1808d017a03647ac800901aa1544aa280f181b23d6400c954323f2066c15f8dfd04ba3d3a06ac00f01aa17842f9831f1b5a35dc36483c1080655dcc1685d281ab003c07886f11b4a179c6d1997d01aa5aea078c31f1ae1036612d826504c23d3c6fe80051e9102f656380bb808a0286007808d26120c9c05d86ef00c63e0c37893671f02028405e80d90be605fc58240d9aaaa363205ecd810a6235c2050c5350a5e2b1c048cda90be636e2046c00f0032023405e4009801e1bbc004408d845a3dda004ce95001210140464009811a3834004858f0d5a1a94b8183fa811b103417d4045801e0064020804500920cec0ee808d14be047c080408d801e0064024833b03ba012e27980408093010400d80450092012c01d84db1b36003c00c84ef1752002c3778091011a12a405080bd8dc23e0a050c35d0531024600783410782184c1ec8666811b0d741ce404da2761f6a025c00f0092011400d80411ede012c55a84db09de12a455b800b0dde2af45618cd9157e2a841a091490782184cb5d888d306260b414f404b809a12dc022801b1ede01247f180f103ba006408a8063232e012c0cd907b1bde1ce493388d3230d018e007805f8dc20062026c00f0082011400d8f6f01e20774ab1804d0c361864309998b09b612a460c8c1b19b2307a026c0190aa2465c0258083033659ac924834505da44a412d826125b90126022801b0082154400c80490322542c0ee914317523dbc0c28e8280930124022801b00821544026805f007601342a8805f03962ea41c281a71f5e1f4c3f283710ab5017e00c8f6f20f646540c181dd03263a0c02f80f9007a023481b81d3022e018c09a81b726ce1cb4398844b08ce11ac23184b70f3a0b548c69199232619641da408da8423814a7484b7231a37dc8c94063822e21846ee404d8a5a14c41c28ba92cd50126022801b14be295c1ae8f6f0952461a022c01b00820064022831906d64cc4baa82cb017a01240319797032602340488a390aaa0132048c7c51471023600c97970326508426580d280c7006418c9331017a0d9c1b582cf05960a9cb03872f2eaa05541ad80630122023429696d705e21c1452b40919f420d5a046c0e70019018e2a88531036e411c8478f81228a439c88891d103a603fc988811700c6081c3a4927f0cae0362024c019008a0c6499880bd06d60b2cb03975506ce0d6c00d8041061e064c02481cb0aa2069c07b8531255e06dc3e28aac80930064022831906ce0c3c0c99331017a0dac16596070e5e5d540aa835b008215445d78ab5009a15543e28705036e0bc415440458036010402480450122023407b8bc6811b003c020855100360124022809106b60064050833b03ba139c60181eb062e01d419680e1245a302c42a83410119028600781a706b615441b39607175e03dc29881b72fc25abc4218c030fa61b2c12284d28123003c01581a706b6154400c84db012205cc19d83672c0e0dac07b82a7059614c40db92af1f023ffc87391113116081c2a28738812313cc0ee40458092006c020855114be02440ee81fb2ac20112048c00f00320cec2a8933103fa) (ReplayFast.packedGroup 6 0x22e00b8013004202242b88035006200b407f88e3011604d42c9831f02be1ac4048806d2c9a38ac234833903fe3aa43dc40918116057c0108035005a238c00b8571079a024404c408b804200d401688e301fe005c00980890ae200c41a280d90796060c1e680eb1c1a0c7c04880990d6251cc1099247098e022c08b814f03fe1ee2048c017004200d401688e307960f3418f818301fe004c01890f32cba024426383990112053c0ff8ae51341026607f8339098e1ac2048c34501c60862045c66d063e0064048829f08a632f41a184ef03a901d66078a911516609451e406397522f6200bc013004202240694013868a004c08680630042005c03a8105107a00d401688e3019a03840458099318e493c1e4409980320c7c086809901ae033c88d40d781ae2a9204cc0ff02ca467203ac1170115018e03a8063002d01d618f809900ea031e2ac83aa8133031c01a8021005a235418f801701c20f2c1e485b301ce4cc41d1809880eb01d41f280cf2101013601a802d0042013206bc38b004e301a063c013020a04340a340b595862b246dd40a38232427a021c31f0169005e070803501de028c06b80130042022c08b9331032600c40668017020a043403a80e101be00d401680f115260c7c0e8883d037202741e480431eaa19cc08c83ab2cd63c4c145928d036e05acbcc80c7149a461a051c0d70026008404581170062033400b810500ea00d401688d5020e03c454986b103a2028cb6b4107806a0384077c3cb0139035e070803502460f2404e40c794fe031c11b8a82819b004c18f8105096a056c00c80bb889206aa052c229019e39da04cc035004200b446a80df00625b5c950984505120a3a009c0e1006a004c1e580d2802700d407080d3079201d404c8013098e029205ac44904d9029602c80a183461cca04cc035004200b40188a9301e21ac446a8a59006a00840168031152603c435888d51dd6483c59c80e101be02641514013805a00c40108a93068a03c401a831f014233bc92886b11dd6483cb2688d50b224c2406f8cd305d238fc09f801281430d1407080df006a028405180a50aee01b41e484c70ce6438c240932c814b0d1407880a101460c7c016803100422a4c07080b501ce06dc05282131eaa28fc31c813c814b03c405a93090d5e028408f802d006200845498075014a174c10e84c72a0e646a052c0e1063e02d407381b7068a0284051803501a60334b8c80a5027902d60788345014200b401880211526038406f803507925934446983119a6291a051c02d0062008454980f101c2037c01a862506f20f24b2685cd0aee60c49ac40a18d5e03c4016803100422a4c1a2807501c2037c01a80a101460f24b2685cd0aee60c49ac92a129d5028e01a80750142039c01881b5063e0d140168021014649340ec40a381e2038406f8031005a008433982191eaa01b404c99153309028607081cd016a034c1e484c301ae04f40734075820e043c07080a3006a02eca76883d07924c2418f83cb01be0d1433985c9005a00c40108a93242a042c077859104365e649a3821f241e0c542038485098e052499382f3034e07040f785170faa1da40be80751bda271405081f7228d01d656381dd00ea0eaa0becaa11bda2714123822904dd0526083810f028f20f459c41438232394209fcac3046e2aea08cc17f09de4012077c83d16a208bc2248e3f15860e5402240bb806a038405183cb068a041c085810f017616fc06c80ee81e709b400940ef863e0164224883d003208bc487840a817700d407080a3079248541e5810b006200b40108f5500da60c49288fa526622464b8c80e7036a3ad409e40a38216034a048cac7019608a4740408d811a14c460b408d8a5e5daa037c2371585017e0fb8e82808f07cc0138a28804b0d9c633860f0049004e1b38013230e006e80284ef18cd004e1b3801304ce3a0a009d005073631a2004c0130032016419480088027002402f801300362b1a00ecab70bfa2ad2009c05f00120064984805500de0664936932300a24c640ee80e1003a12b4092801309261b64023808d0291011e0be9089210612fcca18aea803b0064004806f2646066498c80ef01c249b418f805f03ba0074984931b00a24dac7d18ec1133a04fc4918d13006a02347fb80470e361e8404883a723e10246984801329ae3fbca4c8ffe808f028c0238fee811b0064004806f03320cf4028801d12460be401a83451a264c8c07080df063e4c2498d805507f206a404884ad031e01b40fc8673218e07641b4406f80de0024046818b1c310236037930900be002400c831f011a0464c678e9f01e63a6c56380bb0dca38ec74181970d460d1c16d935e81e74c2407980d5068a2b0cb11924905da3e7208cc01900b2100a046c31f2612006472b808d1c7605f40ee8117028628ec1838e830176044474d40bb897a1554582408d9cae0c7c9848019032e07ec1a3922d028e59cc716833d124604640ed83032a86080473582ab047a1d743b087450b7a06bc9c294d71d35017e0378009030e023402f831f017503ce23381a88177062c70c80bb01e638ea0c5d3090032063486f40f39cae4c24251801902fa062c0e787650352119c74d82e301e612f42aa832b0476045c64441cf81aa10120d4d3091c9a0f420c5c17d1d22100c25f80d50352306c3e3823b0e6e)))) (q (q (ReplayFast.packedGroup 6 0x20e05d802b26120d1418f8061018a020c09183f901f202140e2805d066a5b5c5ea40818102020c07c81d108920734042813b013604bc26894a309aa00dc620946b107a330410c40c59aa24c649138a6c80c3048c05d802b00320fe418f930900c235443d4931900cf12dc03385590081019e8368f3d20de3b6c25483b080c302ec091802b07f2018492786af2f85018606280bb0056020c00c813901120c7c060800101de01840208477026a156477182dd20b62d2493681fd00ce2fea030c13902ba0182077c31f00320eac23b8ab315424d0c51c40c5805602ec040815d01123ed48c28233020e083c10680c501f20574a8a8fb5230a51b4073812307f20c7c55d8019063e030423b853101de13442ac950b20e903be18f80c1036e03ac235960708c64a846dd84412019031605d815d045e04e40448109000100ae05d815d027202241a280c5317e03bc4878001230a00ac0838373021301841a28139063e030402081351dc62ee416e84cf22422f448e185a129d22342015c0bb02ba0224077890f2a2a031418f8345261220e4084802b14da02fc9da81d0805702ec0ae802b13b6057418f8c3302ba4c2408c413f875604662798c0880570224077890f261202ec0ae95151072030402081351dc600ac09f4109811203bc487930901760574a8a8839068a0c7c08c8109027f4c2c6f981dc8233303c4f0810b89e60eaa084c0ef017604e409180c10212010409a8ee300570224077890f261202ec0ae95151072087c06281390246176418f80f9018229a45e896632a3603dc0d3835b0056540412288528213057418f9309181230cc0ae85d9026a13cc51789fd08ee6172083d24f02ca64d447140ef817604e455f83451586031405d815d0112048c2ec831f0182193455e810b01de087c1b7912c81df0a7c326930902162abc51c82850b9603bc3f697ed0b6a44bc57740ef90860dbcab640c58176057404480c4817702ec04540c5845e46d205dc345063e0064a2c80ba81670c7c7ca4089868a02cc016c019005a383404440b3868a04e400080c506e62f540628139068a0ba4706831f01f24c2404a80ef2a3602ccaa18a6d2dca00ac0848d950601031608c810705a60c7c060940d102a478406295b8826b154c00c4119820e0b4c09185d9068a0c7c0608ac302171934342881523c22abc51c8abb031256e2083c139157e057409c8c3f068a04e46259309068a04e4c1182e9063e03041d58c0b17a213cc0ee80ef2eaa2ee44a991c3099d040e2798c1281df5a1cb7992be81c708d488c40d9897e318a060c34516a2006418f8c3d18b211dc0608c0081af0c7c00840cd8002058c0ab85a72921031e60d875909b632f2032c4070c8e1904000801102720d1403280b10cfe43bc88c8629200e1dd418640b19a5a34c432a8d2880cb10c487d862908e1017e323844d080e004409c83452242040c33f82af00ca0004792805f10ae440432080d91b9e26441af82d7253209da032c67f1586191c594825922fe39f41fc94a522c210c4694405fa30244847928ee50c82470c124402180220d1409c804d018a033400c8103089e02c4010805f00725a2c8bb405fa30245cca298931323d0086008834502720334010800105560194924918122e619b449898950c4e44048aa8207270240cc02f94211fb2078413a405f81fe546c198809305f202f47258b388043008492482cd2301008609c8f25068a092c1278021006200d407f809300be33948bb96c9230102c600c8011068a04e402680c5019a19fc56180c701ae000406c8ee501622a9425f80ee81b34924165915481af19fc2d38c4a818f004409c8019018e035c1a2867f15860d6c06c84bf01de02c46e480e306ba326c66380ff2a3503be00c80c701ae19fc1a285a700022d34071c01102723b949248fd92a16034a06cc35b0c8e306c5528d8d197619544a98d8681af41d4b459070819b4474b459120818b0064051c5530755026602684bb068a00642a992ea809b006488d8011068a040c04c86810cfe45b48b780d500be00e4000916b08a2154c013804d0cda189c498989521fa453c0f292828133446c0818011068a0eac2a9916b2c464d9c2a681690636112c8b79167027201341488d290f761eac20786551a6101368b3843122b5009e69182dd15d900460458345013200641238011019e0f94a2c915b223248346678cd5009a19fc68d80271a4502660459459018a028c04c40c5a41a110a051c0cf003102668ad83e50031022e0168018811304348fd94591c0101be1998e6080bf3c942ee82cd042e647a026c3e522c9010e2ac9074807349249fb402d87ca08a473a401ba4de329a00bd1590706318a009c31f002e00d402f9779004200b400988d5041e3fd404583cb01d60dac12783451c1a006c1d5966b00720064051806e8027022c00b803500be0f2c075836b079a03e41a28e0d002600840448571006200b4358945b00860eb418f804d02a207f40ce8145067a0d0a048c1ad04ce09aa021c09100be005c9fa8013313a016400c8021068a110406280428123022c00b803500be0f2c075947506d6093c1a28e0d1d1e004c0108089063e050c5638ac9019604fc8cc405f8116004c01080890ae200c4016834501e2036418f97c905d2057c2c8821b1eaa083c942835102862b2409f805f232d) (q (ReplayFast.packedGroup 6 0x282021c31f002a001400880bb009e254c000802d000e0d14009834d0a9a0096060804302c609641a74015800a004405d804f12a600040168007068a004c0608e0d004a23141a886a9063e15341a680430126095405e845f05360052021c0130182032c1c180a6804b0d147068013021e54246658019063e004c2a6804313cd00561a28e0d000e00140008011002603044628d3906a21abc35482fd063e38043f18233309264d402b84230471001e05d83450022001400a8e0d30460434baa88c5000e0094028804f06a21aa417e80931c0202f471a4051800e005408680bb068a38347dc83f900a63802027c3450002004c060802d18c62d8c564842706fe08ec05e852d06b231a2016c0131f9e5ff41a4914e804b001c00a810d068a3834baa8013263650849788171039234e452c4007802a04341a28e0d118a5d54a7e801130463ee400980c1009e007418f802526364c5ca1081711ece0d5401897a7000e12a460390052cd5003600980c1084e306c5b1958d0019009605d8015021a4c6402783451c1a53f400e831f2eaa0044c11829b118a0014000801302aa00b404983f900a201549a1801903fa067c0a889b31a72189c012855306c5014605d8015005a024c1fc8345021a4c640278e0d29fa007418f975501820044c1188c5000a0004009989f0032019c1b98355004a005c2a9864b06c500b600a83450022608cbaa80c11c1a53f400e810d118a004c35486a506a218fc8e18016803b004c18f9248802b0c7c05d801d00320fe4009802d00a200840268407002a4c64082804f0186019c03a806526ce0652032c4070026060410a82970862019203ac013002a4c640278051020a030c033931b262e072a00ac0150549019625f8bf280a3112405d801d26860144009801907f20d1400a9061000a0004008804f00ca0a7c03d807504fa539c040808314ca004c2a98361294a306a041c44102a602da040d36702221104c478153119501d6009801906ce02049b3830500e902061b3801301825e9c00b845f004a154c8b58fd9224212fca32407b80260d1400880390cda4cac4b48ee10086009203ac07b0101019698c802d0176007405e801500ca004ca1086a92dae0482032c011053e110477580650d6218ecae3406580265dda016c0510176007400c83f9068a00548308011000a030435386ab0d5e0a7c1529319020a013c03284412686518c498807506ce020c042811d005902161b38013068a030418d97a7004a3d9c2a984a9057229ca041d48702a101d614f827d07760a040fe8365024a067a032c015054a013c08293190d5e014400980bb068a00741fc80bd000a004406180652dae019ea108e87038a067a032c0130042101c02686ab003203041b38065198204ac012855322c20ae4218838f18fe0d64640406586ce004c060866d00ba01ec84f931b023a4c5c0bf8f412001014600980bb003a0fe41a2801520c200440028055095a12d402686a70d561abc249931b00a261f47db999d06ce19b403d401d802a00140098093063e36fc35384ad0039005600a929700a7004c04986a50d4e014c008809d0b1e60dc8c2820d07a2019c82c401580a602ec1a280110026030405e83f904864614a8a82330422083418f810110a620f482c8105002a01542209343142606ec0b0815902d620243368367005b00b4bd3401580320d1400280010022004c01080c3080e591c32181bb0cda01941b9912522ca02642189181002a49240a580c880cf03ac1d08120805b3d9c254900500e900ae1b9801586ce43046dd4011868a047c06a802d063e047c06a8013002100160028015306200ac041817700cd020e0028015005660c4a88829e810303048e1916e80f703048e1801322b203647ee405d8182032c02e40678f920a7a015c2bf030900560028345002a38345994015800a005407f8093063e004c08d80bd0021005607f834501260c7c0098f2505d6035400840058026005407f831f01260d140028f2501aa16fc008982d0bc5001615182a1000a0afc77f9473003203540524015b0621c540bb99150235004e1a2802b002a60c4009817b02ee018608d8e0d16666452009c02b002a048c18f834526120ba4030963b09de004c0ea80e32235004e2df861f00260932030c015005604e412685ed248e2ce200ac02b068a0c7c98480f901020054033807b010604e4c89824b0d561abc0738a9d00c259049ec90dd024e5c54b318a468107020c033802b02460d14984824b0026187a041c07b010200ac09183450b76006417480cf22de446c33f8b4c80f7019c0158123068a01ec06a808329fa0c4a03dcec500f5020e04085e280cf00ac09182bf058a019c041808880cf0c7c04098dd02ca1a8c06f80852632019c00c408980560b14b008b38810300ac18f812301f216fc04081650996131cc8980190d46021e1d58043826a010a040c123005616fc04a8f25318e0d1467c8a9d00c205d415f80810107046c05e808a810300ac09185bf068a33e454e80b280c33c9416580870642495c1b480e700f60d5c007984480bb2b248ac402b82460d1418f80f9017604e401583f900c20004040950b00ba0cd41b94081805602ec9848345063e0184062800102720204654837281034c241a2831f005601840628001024602ec1fc813901120204041817906e5) (ReplayFast.packedGroup 6 0x606400bc001063e045c91681fb000e005c9a18345317e394c256930901e21abc0eb995903d1005e000800701e20d14c5f831f022e07ec729922d0d460154b9d86b11d7222440eb867300d9001e0038017096a49b420240178036001c4e39707002d006e0008007138e0cf2003cb3f063e008c012922d003e006c1ed96d5000d006e18f801b03f5009618f8b4500020c7c0cd80232d76100c1df854d0322007c1a2802500020d1418f819b00465aec201802d077e15340cb819102e600aa016caa509b661c2015c34505d2154c7368fc91eb603f401e8115298a01da012c04905d209247e39145097a2e3a011c01f068a000418f82e9273a00840118025158661bc27783aa804b08dcb67402385d200840248248804300848a381f71cd5008611482471cdd007e18f96e300020c7c08b81fb003b00142024019868a2d3200bc001063e045c91693090a9a12d41a381f5013a483409e401589e62f1a009c33d0001004607b80ec801b60c40304005a6321ea45ba40018002004c0028345023e035417480d6800b02ec18f8019015200041a28005154200045a68001168e00040608ee31691001e18f8b44800b00042a98b448003004c0608005000e0c0c07f831f0002024c1a285d9017604e405e82e7001a112c70680150c8e11a4235866d0032189c00b8021009a0e0405186e72242210c42282ab0fda007425c801125ea0cc417887fd0b4608240de82868023362ca73857b002100761c08c1b0506168c3cf87a50f564994ad98df90b0e306200bc015001a11942204015817604e400980150a5a005c00c80231391005e00a852d068a00347068013063e005c010840708d9005e00a800701fe0d140068e0d017604e4009831f0126001400080c10eca0fe400c8553003a005c8bb81631d02459425892a8803b003400380bb076e04e4002801320760b1c14290f33241005e3ac864d1b65005600380ff068a003470680bb0272024c18f8013002a1d941fc846722e600648c089c900bd005618f8013003e46049b3809f000e03fc00680e1003a43cc00f918101b6118c009800505ee0cd4220917700320c7c9b380152a164c6c8b283850862297200ac00701fe0d140068e0d224a00741ad80c1002602ec09c82e7012602f42ec800500020c7c18180171d0200fc00a401f800e030405d8139003a003487980e1068a007c8e180db1469007e0038345001a383407080bb0272004c18f80c10042006402f80db2385007600380ff068a003470680eb012602ec05e831f000a004ca8d963f3242214cc79863d080e1054010400d801a007400f80230031007605d8139068a608c00e4023800e02ec07f809307f204e4009831f000a000401180a3294a45ac1a48fd880470c7ca858086803f0c7c009854c803b001c07f8093017602f409c8345000a4c94995963f10a500463e78232801b003400880d2802f02ec09c834500260c7c002800102c603340634015958626c414690c8802302ec09c8345063e001400980c10eca01bc1e88389005a181c2a68abb019608c42989180801b006400380ff012602ec05e8139068a0014000831f0606004c06098230a9a034c3b283d12e06110401a803300460e24303918505ee08c47e192bf036a0bacc4f832f08be389415b8caf01fa05cc4474007800a004c00080bb068a001c00a9421002e00342258e0d02de4d3c0b8817302520d4c0088ac91ce640ac88b8f61055603ec01e832503be455423580b48023243c58780bd2a290036009801502de005c00a8007068a0014000801100260094015802f304605c401983d1001a0074564805d21f25ff43138810803b000483e82d916c500360098011002a02ec1a2802f02e200cc1e8801f0062001ca8491f90256608c012801728420014119801d017a0032017c02b004a05cc00b8015000e02ec00280010022004c017890f161e02f4a8a8170805f0d145648e73222e43e415580fb040e01f4385876d04f2189c336805c8057009400b8015000e0d14008800500264cac015803306220f4406e802f00ba2b2413f88a300d100be000842d019a2d8a015c01302e1009600b8013002a5084bbb8352802f004c00a94212c0e4cc47d080ab06cd005600380bb068a004400280152c0e4cc49928ce3002e0284012872f034200ac0fe81c7054100ae0f88a38804b028418f81fe802f0004009802d07a203341a68c1b04b2663200ac007068a004400a831f002e2e2c05040178026004400a8345063e00e4336806f3046001c0028001018206840d18025002e2ea42164025960e670c0e38cd6802f068c0d08173270e2b247398fcf222e40ac8a79155055603ec7934015863e0054009801100560f4401981a90eca001c1a280c1004a153401795090342037441598090c825afc0e0835519aa005c2ab80b0805f550c050402580260054008802b07a2008c01981a9000e02ec00280c1005a0284012814f00ad00b6587890f017a4612012c0150026004401583d1005e06a400380050342661c47982d104fa0092015c015000e02ec1a280e501c238341db831f00a202840ff81a1038204ec0a08809004b0d1400880130eca0014000934320a633540154015800e02ec1a2800500020044009802d009e254c00a8043004a0d32021c04301c2001400880bb009e001c0098463063e4d9c138805183fa))) (q (ReplayFast.packedGroup 6 0x440d8800f1cca302455a862d33150046915801080331d4c0054011b29a630c00b803711f64fec09b400d804e002c0028001002e2d34006857f1f6a54548c28bbd181e0d745368bd5063e0eac007994d1011003e0d38096801b000400b8bbd14da310c0008ac30016001400b822b0722312c1b9835d00323a9418588450d3e0bc43fc86c517aa469c504400b801e2d345369343004e002c0078a6d169a2f540118005188611c45fe94bb0b220c7c62591c30d5615bc03580108017003c5368b4d17aa008c00090611586001400b8bbd08e20df462580f10006002c05f85cb10be42848c899150ad1002e013800f14da00045a68bd5004611c40028ac3002e2ef41be8c4b063e30e42bf9061181e136c60f800d001606ac024400f804e00140008017003e0084238864b001e17cc5ad84cf166e205c52b8baf0fda4d0cc4c8bac801f0084238801f000a000400b801b001e2f3c03194bb304a2f4200dca6714ae52ec0988a68801f003c002802108e2192c00f82dd0002005c01594bb2686164418f80730ce21ab41d5801b003a00a41c2965b17f500ae000800f20c2001401084710c96007c16e8017176e1b041ae862b006a18540f680f100060c7c619800d08ee464402d8bf91eaa02fc42f8931088900869dd80af0042003c0118bce8043009c057801f000a000400b802126860c7c1d58023004b2f1423b80488047000400b94e719c60e4a010c027015e00140008017166e2ce41ae84cf304a191c5a480030ae60c7c0568b45167a11dc022400f968e2ce452393bb001d007e0028a3915422abc00f8abd27764d0c18f847115660eacb2d80f702d9007e2bf8001155e2a84002801715ae2ab4011831f0756007c01040238032005455f40218d822a8451c91bf0c5611dc16988b71565007e0138001002e2ad42bf8aaf1472630c55081e70bb62afc006805b01a2136c55b40158c8e192c50c400b800203441e08eb280130d745dc4005800a002c62c8001158e311c2f98b51002e0c7c1d582dd14e2002467185cb180211dc8a3400994e2001462c8001158e002c62385f3001211c400b8bc10262313c18f8bd90756000c3ed90671c1a4acc00a83710f7e007c84d40159f9600741c281b7086900160008ac718b200242388017178204c4627831f17b2002c62385f316a20eac00188e7043e44fc3f68a71102e00143a08c00801700045638c59001211c400b8bc102620e446274009a6d22f6462c8001158e311c5a8801717820094142864716b620643fc8a712116313c00191310ae619ac17e83d90b52649c0df8cb323d20e1c07a802c800b00048c28017282202fc85093a500f2338c41e400183ba009c005831f00120eac002835b0096303c609802f000211dc5f89343167d0026013831f00120eaa005c31f004e042c19f8c02800b009c18f83ab0056009c18f83ab000a00262798a5e800b009c18f83ab0206009c004831f004604cc0b9810b2df6002ccc58ab5000a000c2f980208027009c01d8c1280130c7c013801502e6004c01c800900620eac01997ef06b613cccc54035957a609461f4033804e0eac01a802700120eac01984f3181500ce0198471001200e48e1801502e6004c17b82dd005100e6013810300810026013831f0756002401ac4f315690026019802f063e0eac0f58003001217cc005c02707560cfc279813f0016300a004c02702e600c40198f43029a00249a1847709e62fc200ac31f004e00541d54033804e012c6074031804e012c59f402f863e13f2016c0f70399009e013802d004e08fc009402d938e004a013c02700aa005c2848007011d009e0168027068a4c2460f402d806200b2013c31f004e00bc0164031863e00be27383aa805b005c0ee4027802e4c2461181dd2612009c18f83ab156e2fcc0f585f305ba11dc3a08821103e29845e4878f0fce0bdc1bb855b0569009e01393091832005c4ed831f09ce30ca013c017000e059c784812c804b3e44142802512a500661a2831f0c9a00645de83ab002e193401381dd005713cc60740278c9a166401580272386059c121807114d9009e01380170c9a0c7c9848047183d00ae3268b4c804f00643268bbc803319543268647060611c400c8345015e23645ea8953050a4ef409b86ad0baa44f416081a4804b338c725402382e6004a000c113000100862c18000803f064c000401d8332000200dc19b0001005e08b8000800f0164000400380020164000831f0036001c001819b080a297c2778a64800f000400d81970969000e000800701e20d1400d98bf032e064400b9667003a383467191f925ca0af400182c300fe1ab42b5835100c60d441a2847117b22f3c5578e7917a900760038345002e00741c8800c803b000400d8197000e03c41a298bf0322007c0e180b916fa02fcb33819b063e00742e785d32c1611a44c7930301e20d14c5f8b7d0ba628fc1aa960b03660c7c1a2840504da024200fc001003603c40c881972cce001c1a298bf002e0a84c18801d147e15ac2ba809d0002006c0cd8405000203c400382a50036461400b82a130620d14c5f8191032e599c00e8a3f0d56066c18f9343003e0f1c479827d01e5007e010960b268208c4ab18c07187a009c0468397057646c200ec0f10ae6475200dc001067a005e000801b063e045c0fd80170039006e0008117063e) (q (ReplayFast.packedGroup 3 0x29a400a86e910861fb41c88a670be644fc2c591bf0b0a29ac52e82370ac219bc4a740098002000c00b8a5706ba0012001c5510016000c11793691f29000e013800d000a000400b8009155e018cc128bd10006003c6a58024801f000c1c88001002e0024031812106ce2abc006800b179e17cc215919b28d603a2004c005001a000400b800f15ae004c00881a701ee3ebc29887d70fb21c1c42495b90012005437386c11d2a2d6c5db4011801600043a98010801f009c002800d0016000400b800f155a2ebcc128bb9002a00640088391230900660d380f71f5e14c43ec88490dd9003e01398c3001a002c00280010032) (ReplayFast.packedGroup 1 0x1a280070082009c006800b043e001400080170006291c52c8a3914be295c3608009304a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39901 : (runProg 6 (evenMask 217) (s39901,get4 s39901 0) p39901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h79 h84 h90 h96 h98 h104 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s39901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R Z7286 u104 104),(R u1 Z3 1)⟩,⟨Z811,(R Z4858 u127 127),Z811,Z811⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R (R Z5372 u26 26) u90 90) u127 127),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2686,Z6747,Z2686,Z2686⟩⟩,⟨⟨Z182,(R Z4142 u84 84),(R Z7461 u98 98),Z182⟩,⟨Z1054,(R Z5005 u14 14),Z1054,Z1054⟩,⟨Z2055,Z5459,Z2055,Z2055⟩,⟨Z2897,(R Z6847 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z343 7),(R Z4379 u29 29),(R Z7649 u28 28),(R u7 Z343 7)⟩,⟨(R Z1282 u90 90),(R Z5155 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2262 44),Z5705,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3326,(R Z6992 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z557,Z4665,(R Z7767 u28 28),Z557⟩,⟨(R u1 Z1672 1),(R Z5274 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,(R Z5806 u127 127),Z2576,Z2576⟩,⟨Z3574,(R Z7164 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3832,Z7340,(R u65 Z22 65)⟩,⟨Z868,Z4876,Z868,Z868⟩,⟨Z1911,(R (R Z5388 u26 26) u90 90),Z1911,Z1911⟩,⟨(R Z2716 u84 84),Z6767,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z247,(R (R Z4255 u26 26) u90 90),Z7499,Z247⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2131,(R Z5507 u127 127),Z2131,Z2131⟩,⟨(R u57 Z2947 57),Z6881,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4485,(R Z7694 u28 28),(R u65 Z418 65)⟩,⟨Z1378,(R Z5179 u84 84),Z1378,Z1378⟩,⟨Z2339,Z5734,Z2339,Z2339⟩,⟨Z3380,Z7034,Z3380,Z3380⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4735 u14 14) u26 26) u90 90),(R Z7801 u98 98),(R Z596 u108 108)⟩,⟨Z1734,(R Z5304 u22 22),Z1734,Z1734⟩,⟨Z2626,(R Z5837 u127 127),Z2626,Z2626⟩,⟨Z3645,Z7195,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7382,(R u1 Z39 1)⟩,⟨Z943,(R (R Z4915 u14 14) u84 84),Z943,Z943⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R Z5404 u26 26) u90 90),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6795,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R (R Z4283 u26 26) u90 90),Z7579,Z294⟩,⟨(R u71 Z1163 71),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R (R Z5571 u29 29) u127 127),Z2207,Z2207⟩,⟨(R u57 Z3031 57),(R Z6912 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z477,Z4554,Z7721,Z477⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5199 u22 22) u26 26) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2429,Z5759,Z2429,Z2429⟩,⟨Z3430,Z7079,Z3430,Z3430⟩⟩,⟨⟨Z679,(R Z4778 u22 22),Z7831,Z679⟩,⟨Z1799,(R (R (R Z5326 u26 26) u90 90) u127 127),Z1799,Z1799⟩,⟨Z2651,Z5860,Z2651,Z2651⟩,⟨Z3696,(R Z7240 u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4046 u127 127),Z7437,(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,(R (R (R Z4943 u14 14) u26 26) u90 90),Z983,Z983⟩,⟨(R u71 Z2016 71),(R Z5421 u29 29),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2854,(R Z6824 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4308 u26 26) u90 90),(R Z7611 u98 98),(R u71 Z322 71)⟩,⟨(R Z1205 u22 22),(R (R Z5109 u29 29) u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2246 44),Z5670,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u128 Z3115 128),(R Z6941 u104 104),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z522,Z4595,(R (R Z7745 u28 28) u98 98),Z522⟩,⟨(R Z1579 u29 29),(R (R Z5228 u22 22) u29 29),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2507,Z5783,Z2507,Z2507⟩,⟨Z3503,(R Z7128 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4796 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1826 44),(R (R Z5355 u26 26) u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2670,(R Z6726 u104 104),Z2670,Z2670⟩,⟨Z3756,Z7258,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,Z7300,(R u1 Z7 1)⟩,⟨(R u1 Z827 1),Z4863,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,(R (R Z5376 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2693,Z6751,Z2693,Z2693⟩⟩,⟨⟨(R Z190 u84 84),(R Z4163 u84 84),(R Z7469 u104 104),(R Z190 u84 84)⟩,⟨Z1067,(R Z5015 u14 14),Z1067,Z1067⟩,⟨(R u57 Z2089 57),Z5474,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2903 u64 64),(R Z6857 u98 98),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4386 u29 29),(R Z7666 u98 98),(R u71 Z363 71)⟩,⟨(R Z1362 u28 28),(R Z5160 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2267 44),Z5710,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3339,(R Z6998 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z573,Z4679,(R Z7775 u98 98),Z573⟩,⟨(R u65 Z1700 65),(R Z5278 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5812,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,Z7173,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R Z7348 u104 104),(R u65 Z27 65)⟩,⟨Z897,Z4886,Z897,Z897⟩,⟨Z1921,(R (R Z5392 u26 26) u90 90),Z1921,Z1921⟩,⟨Z2735,Z6772,Z2735,Z2735⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4266 u26 26) u90 90),Z7520,(R (R Z271 u14 14) u22 22)⟩,⟨(R u7 Z1132 7),(R (R Z5066 u22 22) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2151 44),(R (R Z5531 u29 29) u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z2957 121),Z6889,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4498,(R Z7700 u104 104),(R u65 Z427 65)⟩,⟨Z1385,(R Z5184 u84 84),Z1385,Z1385⟩,⟨(R (R Z2346 u110 110) u125 125),Z5744,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3386,Z7039,Z3386,Z3386⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4751 u22 22) u84 84),(R Z7807 u98 98),(R (R Z620 u14 14) u29 29)⟩,⟨Z1765,(R (R (R Z5313 u26 26) u29 29) u90 90),Z1765,Z1765⟩,⟨Z2634,(R Z5842 u127 127),Z2634,Z2634⟩,⟨Z3661,Z7201,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R Z7390 u104 104),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4923 u14 14) u22 22) u29 29),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R Z5408 u26 26) u90 90),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨Z2826,Z6804,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4291 u26 26) u90 90),Z7586,(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R Z5088 u29 29) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2232,(R (R Z5580 u29 29) u127 127),Z2232,Z2232⟩,⟨(R u121 Z3046 121),Z6921,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z487 u90 90),Z4563,(R Z7726 u104 104),(R Z487 u90 90)⟩,⟨Z1484,(R (R (R Z5203 u22 22) u26 26) u90 90),Z1484,Z1484⟩,⟨(R (R Z2450 u79 79) u127 127),Z5769,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3446,(R Z7090 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4783 u22 22) u127 127),Z7840,(R Z699 u94 94)⟩,⟨Z1813,(R (R (R Z5331 u26 26) u29 29) u90 90),Z1813,Z1813⟩,⟨Z2658,(R Z5867 u127 127),Z2658,Z2658⟩,⟨Z3727,Z7245,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4058 u14 14) u26 26) u90 90),Z7443,(R u71 (R u65 Z125 65) 71)⟩,⟨Z993,(R (R (R Z4947 u14 14) u26 26) u90 90),Z993,Z993⟩,⟨(R u71 Z2022 71),(R Z5425 u29 29),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,Z6832,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),Z4322,Z7630,(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5136 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u44 Z2250 44),Z5678,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6965,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4618 u127 127),(R (R Z7749 u28 28) u104 104),(R Z540 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5251 u22 22),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u57 Z2521 57),(R Z5788 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3510,(R Z7135 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z765,Z4807,Z765,Z765⟩,⟨Z1831,(R (R Z5359 u26 26) u90 90),Z1831,Z1831⟩,⟨Z2674,Z6733,Z2674,Z2674⟩,⟨Z3763,Z7264,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R Z7310 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z4867 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R (R Z5380 u26 26) u90 90),Z1898,Z1898⟩,⟨Z2698,Z6755,Z2698,Z2698⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4186 u84 84) u127 127),(R Z7481 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,(R (R Z5020 u14 14) u127 127),Z1074,Z1074⟩,⟨(R u121 Z2115 121),(R Z5487 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 Z2913 128),(R Z6864 u104 104),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4399 u29 29),(R Z7679 u104 104),(R Z386 u104 104)⟩,⟨(R Z1366 u28 28),(R (R Z5171 u84 84) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5714,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,Z7016,Z3355,Z3355⟩⟩,⟨⟨Z578,Z4709,Z7781,Z578⟩,⟨(R Z1706 u98 98),(R Z5286 u22 22),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5817,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3620,Z7179,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R (R Z7357 u28 28) u104 104),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z4893 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,(R (R (R Z5396 u26 26) u90 90) u127 127),Z1925,Z1925⟩,⟨(R (R Z2744 u54 54) u61 61),Z6778,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z286,(R (R Z4273 u26 26) u90 90),(R Z7528 u28 28),Z286⟩,⟨(R u7 Z1141 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R Z5541 u29 29) u127 127),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6901,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z436,Z4506,(R (R Z7707 u98 98) u104 104),Z436⟩,⟨Z1389,(R Z5190 u84 84),Z1389,Z1389⟩,⟨Z2404,(R Z5751 u127 127),Z2404,Z2404⟩,⟨Z3415,(R Z7043 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z631,(R Z4762 u84 84),(R Z7815 u98 98),Z631⟩,⟨Z1789,(R (R Z5318 u26 26) u90 90),Z1789,Z1789⟩,⟨Z2640,(R Z5846 u127 127),Z2640,Z2640⟩,⟨Z3671,Z7216,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3988 u26 26) u90 90),Z7409,(R u65 Z63 65)⟩,⟨Z969,(R (R Z4930 u14 14) u22 22),Z969,Z969⟩,⟨(R u7 Z1986 7),(R (R Z5412 u26 26) u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2833,Z6809,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4298 u26 26) u90 90),(R Z7591 u28 28),(R u7 Z310 7)⟩,⟨Z1177,(R Z5095 u84 84),Z1177,Z1177⟩,⟨(R Z2237 u108 108),Z5656,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4579,(R Z7735 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R (R Z5207 u22 22) u26 26) u90 90) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2454,Z5774,Z2454,Z2454⟩,⟨Z3472,Z7105,Z3472,Z3472⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4788 u26 26) u90 90),(R Z7847 u104 104),(R (R Z704 u94 94) u110 110)⟩,⟨Z1817,(R (R (R Z5335 u26 26) u29 29) u90 90),Z1817,Z1817⟩,⟨Z2662,(R Z5871 u127 127),Z2662,Z2662⟩,⟨Z3733,(R (R Z7249 u28 28) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z157,(R Z4094 u14 14),(R Z7447 u28 28),Z157⟩,⟨Z1023,(R (R (R (R Z4951 u14 14) u26 26) u90 90) u127 127),Z1023,Z1023⟩,⟨Z2038,Z5448,Z2038,Z2038⟩,⟨Z2874,Z6838,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z335 7),Z4347,Z7634,(R u7 Z335 7)⟩,⟨Z1235,(R Z5145 u84 84),Z1235,Z1235⟩,⟨(R u44 Z2254 44),Z5687,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z6973,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R Z545 u79 79),Z4627,(R (R Z7754 u28 28) u104 104),(R Z545 u79 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5261 u22 22),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u121 Z2542 121),Z5796,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z7143,Z3521,Z3521⟩⟩,⟨⟨Z797,Z4842,Z797,Z797⟩,⟨(R u44 Z1835 44),(R (R Z5363 u26 26) u90 90),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2678,Z6737,Z2678,Z2678⟩,⟨Z3780,(R Z7269 u98 98),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R Z7333 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4872,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,(R (R Z5384 u26 26) u90 90),Z1903,Z1903⟩,⟨Z2706,(R Z6759 u104 104),Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4207 u22 22),Z7488,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5040 u14 14),Z1108,Z1108⟩,⟨(R u121 Z2123 121),(R Z5498 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),Z6872,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4418 u29 29) u127 127),(R (R Z7689 u28 28) u98 98),(R u1 Z398 1)⟩,⟨Z1373,(R Z5175 u84 84),Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z5719,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,(R Z7022 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z586,(R Z4727 u127 127),(R Z7790 u104 104),Z586⟩,⟨Z1724,(R Z5293 u22 22),Z1724,Z1724⟩,⟨Z2613,Z5830,Z2613,Z2613⟩,⟨Z3637,Z7191,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R (R Z7372 u98 98) u104 104),Z35⟩,⟨Z917,(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5400 u26 26) u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2761,(R Z6783 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z290,(R (R Z4278 u26 26) u90 90),Z7537,Z290⟩,⟨(R u7 Z1148 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2191 44),(R Z5552 u29 29),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u57 Z3021 57),Z6906,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z463 u14 14) u26 26),Z4527,(R Z7713 u104 104),(R (R Z463 u14 14) u26 26)⟩,⟨Z1393,(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),Z1393,Z1393⟩,⟨Z2422,Z5755,Z2422,Z2422⟩,⟨Z3424,Z7051,Z3424,Z3424⟩⟩,⟨⟨(R Z646 u79 79),(R Z4772 u22 22),(R Z7824 u104 104),(R Z646 u79 79)⟩,⟨Z1793,(R (R Z5322 u26 26) u90 90),Z1793,Z1793⟩,⟨Z2645,(R Z5851 u127 127),Z2645,Z2645⟩,⟨Z3689,(R Z7233 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,Z7421,(R u65 Z69 65)⟩,⟨Z976,(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),Z976,Z976⟩,⟨(R u7 Z1993 7),(R (R (R Z5416 u26 26) u90 90) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,Z6816,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4304 u26 26) u90 90),(R Z7596 u28 28),(R u7 Z317 7)⟩,⟨(R u32 Z1191 32),(R (R Z5104 u29 29) u84 84),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2241,Z5663,Z2241,Z2241⟩,⟨(R u44 Z3079 44),Z6935,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z515,(R Z4587 u127 127),(R Z7740 u28 28),Z515⟩,⟨(R Z1499 u125 125),(R Z5215 u22 22),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2472 44),(R Z5778 u127 127),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3491,(R Z7123 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4792 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,(R (R (R (R Z5339 u26 26) u29 29) u90 90) u127 127),Z1821,Z1821⟩,⟨Z2666,Z6718,Z2666,Z2666⟩,⟨Z3739,(R Z7254 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4123 u22 22) u84 84),(R Z7452 u28 28),Z164⟩,⟨(R Z1049 u29 29),(R (R Z4973 u14 14) u29 29),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2046,Z5452,Z2046,Z2046⟩,⟨Z2878,(R Z6842 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z339 7),Z4359,(R Z7643 u28 28),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5151 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2258 44),(R Z5692 u127 127),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3318,(R Z6982 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u44 Z550 44),(R Z4647 u127 127),(R (R Z7760 u28 28) u104 104),(R u44 Z550 44)⟩,⟨Z1659,(R Z5269 u22 22),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z5800,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3545,(R Z7153 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z806 u79 79),Z4849,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1854,(R (R Z5367 u26 26) u90 90),Z1854,Z1854⟩,⟨Z2682,Z6741,Z2682,Z2682⟩,⟨Z3787,Z7277,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,Z7292,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4859,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5373 u26 26) u90 90),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2687,Z6748,Z2687,Z2687⟩⟩,⟨⟨Z185,(R Z4154 u84 84),(R (R Z7463 u98 98) u104 104),Z185⟩,⟨Z1056,(R Z5009 u14 14),Z1056,Z1056⟩,⟨Z2056,Z5462,Z2056,Z2056⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6851 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4380 u29 29),(R Z7650 u28 28),(R u7 Z344 7)⟩,⟨Z1341,(R (R Z5156 u84 84) u127 127),Z1341,Z1341⟩,⟨(R u44 Z2264 44),(R Z5707 u127 127),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3327,(R (R Z6993 u28 28) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u44 Z559 44),Z4666,(R Z7768 u28 28),(R u44 Z559 44)⟩,⟨(R u1 Z1674 1),(R Z5275 u22 22),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5809,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3575,(R Z7165 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3833,Z7342,(R u65 Z23 65)⟩,⟨Z880,Z4877,Z880,Z880⟩,⟨Z1914,(R (R (R Z5389 u26 26) u90 90) u127 127),Z1914,Z1914⟩,⟨(R Z2717 u84 84),Z6768,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4258 u26 26) u29 29) u90 90),Z7500,(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5063 u22 22) u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2136,(R Z5508 u127 127),Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6883,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4486,(R Z7695 u28 28),(R u65 Z421 65)⟩,⟨Z1379,(R Z5180 u84 84),Z1379,Z1379⟩,⟨(R (R Z2342 u110 110) u125 125),Z5735,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3382,Z7035,Z3382,Z3382⟩⟩,⟨⟨(R Z597 u108 108),(R Z4741 u14 14),(R Z7802 u98 98),(R Z597 u108 108)⟩,⟨Z1735,(R Z5307 u22 22),Z1735,Z1735⟩,⟨Z2629,Z5838,Z2629,Z2629⟩,⟨Z3647,(R Z7197 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R Z7383 u104 104),(R u1 Z40 1)⟩,⟨Z954,(R (R Z4916 u14 14) u84 84),Z954,Z954⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R Z5405 u26 26) u90 90),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6796 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z295,(R (R Z4284 u26 26) u90 90),(R Z7580 u98 98),Z295⟩,⟨(R u71 Z1165 71),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2226,(R Z5574 u29 29),Z2226,Z2226⟩,⟨(R u57 Z3032 57),Z6916,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z479,Z4555,Z7722,Z479⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5200 u22 22) u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2432,(R Z5760 u127 127),Z2432,Z2432⟩,⟨Z3441,Z7080,Z3441,Z3441⟩⟩,⟨⟨Z680,(R Z4779 u22 22),(R Z7834 u104 104),Z680⟩,⟨Z1802,(R (R (R Z5328 u26 26) u29 29) u90 90),Z1802,Z1802⟩,⟨Z2652,Z5864,Z2652,Z2652⟩,⟨Z3708,Z7241,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4047 u127 127),(R Z7439 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,(R (R (R Z4944 u14 14) u26 26) u90 90),Z986,Z986⟩,⟨(R u71 Z2018 71),(R Z5422 u29 29),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2855,(R Z6829 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4310 u26 26) u90 90) u127 127),(R Z7613 u104 104),(R u71 Z325 71)⟩,⟨Z1212,(R (R Z5112 u29 29) u84 84),Z1212,Z1212⟩,⟨(R u44 Z2247 44),(R Z5671 u127 127),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6943,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z523,Z4607,(R (R Z7746 u28 28) u98 98),Z523⟩,⟨Z1590,(R (R (R Z5234 u22 22) u29 29) u127 127),Z1590,Z1590⟩,⟨(R u57 Z2509 57),(R Z5785 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R (R Z7129 u28 28) u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4797 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1827 44),(R (R Z5356 u26 26) u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2671,Z6730,Z2671,Z2671⟩,⟨Z3757,(R Z7260 u104 104),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3808,(R Z7302 u104 104),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),Z4864,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R (R Z5377 u26 26) u90 90),Z1893,Z1893⟩,⟨Z2694,Z6752,Z2694,Z2694⟩⟩,⟨⟨(R Z191 u84 84),(R Z4167 u84 84),Z7473,(R Z191 u84 84)⟩,⟨Z1070,(R Z5016 u14 14),Z1070,Z1070⟩,⟨(R u57 Z2095 57),Z5477,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6858 u98 98) u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4388 u29 29),Z7672,(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R (R Z5164 u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2268 44),Z5711,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3351,(R Z6999 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z574,Z4683,Z7776,Z574⟩,⟨(R u65 Z1701 65),(R Z5282 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5814,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3615,Z7176,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7353 u28 28),(R u65 Z28 65)⟩,⟨Z909,Z4887,Z909,Z909⟩,⟨Z1922,(R (R Z5393 u26 26) u90 90),Z1922,Z1922⟩,⟨(R (R Z2740 u54 54) u61 61),Z6773,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4268 u26 26) u90 90),(R Z7522 u28 28),(R (R Z272 u14 14) u22 22)⟩,⟨(R u7 Z1135 7),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5532 u29 29),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6890,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4499,Z7703,(R u65 Z428 65)⟩,⟨Z1386,(R Z5185 u84 84),Z1386,Z1386⟩,⟨(R Z2347 u125 125),(R Z5746 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,Z7040,Z3390,Z3390⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z4752 u26 26) u84 84) u90 90),(R (R Z7809 u98 98) u104 104),(R (R Z623 u14 14) u29 29)⟩,⟨Z1773,(R (R Z5315 u26 26) u90 90),Z1773,Z1773⟩,⟨Z2635,Z5843,Z2635,Z2635⟩,⟨Z3663,Z7202,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R Z7391 u104 104),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R Z4925 u14 14) u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R (R Z5409 u26 26) u90 90),Z1977,Z1977⟩,⟨Z2827,Z6805,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4294 u26 26) u90 90),(R Z7588 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5092 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2233,(R (R Z5586 u29 29) u127 127),Z2233,Z2233⟩,⟨(R u121 Z3047 121),(R Z6922 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z488,Z4567,Z7732,Z488⟩,⟨Z1485,(R (R (R Z5204 u22 22) u26 26) u90 90),Z1485,Z1485⟩,⟨(R (R Z2451 u79 79) u127 127),Z5771,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3469,Z7096,Z3469,Z3469⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4784 u26 26) u90 90),Z7841,(R (R Z701 u94 94) u110 110)⟩,⟨Z1814,(R (R (R Z5332 u26 26) u29 29) u90 90),Z1814,Z1814⟩,⟨Z2659,(R Z5868 u127 127),Z2659,Z2659⟩,⟨Z3729,Z7246,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4059 u14 14) u26 26) u90 90),(R Z7444 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u28 28),(R (R (R Z4948 u14 14) u26 26) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2023 71),(R Z5426 u29 29),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2864,(R Z6834 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z332 71),Z4327,Z7631,(R u71 Z332 71)⟩,⟨(R Z1231 u84 84),(R Z5139 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u44 Z2251 44),(R Z5679 u127 127),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6966 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4619 u127 127),(R Z7751 u28 28),(R Z541 u79 79)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5253 u22 22),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z5790,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,(R Z7136 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u32 Z777 32),Z4838,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u44 Z1832 44),(R (R Z5360 u26 26) u90 90),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2675,Z6734,Z2675,Z2675⟩,⟨Z3775,(R Z7265 u98 98),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R Z7322 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4868,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1899,Z1899⟩,⟨Z2700,(R Z6756 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4187 u84 84) u127 127),(R Z7482 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R Z5022 u14 14),Z1075,Z1075⟩,⟨(R u121 Z2117 121),Z5489,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 Z2922 128),Z6866,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z387,(R Z4407 u29 29),(R Z7680 u104 104),Z387⟩,⟨Z1369,(R Z5172 u84 84),Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,(R Z7017 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z580,Z4711,(R Z7782 u104 104),Z580⟩,⟨Z1715,(R Z5288 u22 22),Z1715,Z1715⟩,⟨(R (R Z2610 u98 98) u122 122),Z5820,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3632,Z7182,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7359 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4900 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,(R (R Z5397 u26 26) u90 90),Z1928,Z1928⟩,⟨(R Z2745 u61 61),Z6779,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z287,(R (R Z4274 u26 26) u90 90),(R Z7529 u28 28),Z287⟩,⟨(R u7 Z1143 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5542 u29 29),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3018,Z6902,Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4510 u127 127),(R Z7709 u98 98),Z440⟩,⟨Z1390,(R (R Z5191 u84 84) u127 127),Z1390,Z1390⟩,⟨Z2407,(R Z5752 u127 127),Z2407,Z2407⟩,⟨Z3417,Z7044,Z3417,Z3417⟩⟩,⟨⟨Z632,(R Z4763 u84 84),(R Z7816 u98 98),Z632⟩,⟨Z1790,(R (R Z5319 u26 26) u90 90),Z1790,Z1790⟩,⟨Z2642,Z5847,Z2642,Z2642⟩,⟨Z3672,(R Z7217 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3996 u29 29),Z7412,(R u65 Z64 65)⟩,⟨Z971,(R (R Z4931 u14 14) u22 22),Z971,Z971⟩,⟨(R u7 Z1987 7),(R (R Z5413 u26 26) u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,Z6811,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4300 u26 26) u90 90),(R (R Z7592 u28 28) u104 104),(R u7 Z314 7)⟩,⟨Z1182,(R Z5096 u84 84),Z1182,Z1182⟩,⟨(R Z2238 u108 108),Z5657,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3060 121),(R Z6927 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z492 u90 90),Z4582,(R (R Z7736 u28 28) u104 104),(R Z492 u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5208 u22 22) u29 29),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u44 Z2459 44),Z5775,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3475,(R Z7118 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4789 u26 26) u90 90),(R Z7848 u104 104),(R u7 Z707 7)⟩,⟨Z1818,(R (R (R Z5336 u26 26) u29 29) u90 90),Z1818,Z1818⟩,⟨Z2663,(R Z5872 u127 127),Z2663,Z2663⟩,⟨Z3735,(R Z7250 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z160,(R Z4099 u14 14),(R (R Z7448 u28 28) u104 104),Z160⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z4956 u14 14),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2041,Z5449,Z2041,Z2041⟩,⟨(R Z2875 u127 127),(R Z6839 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4350,Z7636,(R u7 Z336 7)⟩,⟨(R u57 Z1250 57),(R Z5146 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u44 Z2255 44),Z5688,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z6976,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z546,Z4635,(R Z7756 u28 28),Z546⟩,⟨(R u32 Z1614 32),(R Z5264 u22 22),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2544 121),Z5797,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3522,Z7144,Z3522,Z3522⟩⟩,⟨⟨Z799,Z4845,Z799,Z799⟩,⟨(R u44 Z1836 44),(R (R Z5364 u26 26) u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2679,(R Z6738 u28 28),Z2679,Z2679⟩,⟨Z3782,(R Z7271 u98 98),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,Z7336,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4873,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,(R (R Z5385 u26 26) u90 90),Z1905,Z1905⟩,⟨Z2709,Z6762,Z2709,Z2709⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4215 u22 22),Z7490,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5041 u14 14) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z5500,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2941 57),(R Z6875 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4471,(R Z7690 u28 28),(R u1 Z404 1)⟩,⟨Z1374,(R Z5176 u84 84),Z1374,Z1374⟩,⟨Z2332,Z5722,Z2332,Z2332⟩,⟨Z3375,Z7024,Z3375,Z3375⟩⟩,⟨⟨Z589,(R Z4730 u127 127),Z7794,Z589⟩,⟨Z1726,(R Z5295 u22 22),Z1726,Z1726⟩,⟨Z2619,(R Z5831 u127 127),Z2619,Z2619⟩,⟨Z3641,(R Z7192 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7375 u98 98),(R u1 Z36 1)⟩,⟨Z926,(R (R Z4906 u14 14) u84 84),Z926,Z926⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5401 u26 26) u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2764,(R Z6788 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z291,(R (R Z4279 u26 26) u90 90),Z7566,Z291⟩,⟨(R u7 Z1149 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2194 44),(R Z5556 u29 29),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3022 57),(R Z6909 u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z467,Z4539,Z7715,Z467⟩,⟨Z1430,(R (R (R Z5196 u22 22) u26 26) u90 90),Z1430,Z1430⟩,⟨Z2423,Z5756,Z2423,Z2423⟩,⟨Z3425,Z7052,Z3425,Z3425⟩⟩,⟨⟨(R Z647 u79 79),(R Z4774 u22 22),(R Z7825 u104 104),(R Z647 u79 79)⟩,⟨Z1794,(R (R Z5323 u26 26) u90 90),Z1794,Z1794⟩,⟨Z2646,(R Z5852 u127 127),Z2646,Z2646⟩,⟨Z3690,Z7237,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4021,(R Z7434 u28 28),(R Z87 u98 98)⟩,⟨Z977,(R (R (R Z4940 u14 14) u26 26) u90 90),Z977,Z977⟩,⟨(R u7 Z1995 7),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,Z6817,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4305 u26 26) u90 90),(R Z7600 u104 104),(R u71 Z318 71)⟩,⟨(R u32 Z1199 32),(R (R Z5105 u29 29) u84 84),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u44 Z2243 44),Z5665,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6936 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z517,Z4590,(R (R Z7741 u28 28) u98 98),Z517⟩,⟨Z1553,(R Z5218 u22 22),Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z5779,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3498,Z7125,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4793 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R (R Z5352 u26 26) u90 90),Z1822,Z1822⟩,⟨Z2667,Z6720,Z2667,Z2667⟩,⟨Z3750,(R Z7255 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z165,(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7456 u104 104),Z165⟩,⟨Z1050,(R (R Z4977 u14 14) u29 29),Z1050,Z1050⟩,⟨Z2047,(R Z5453 u127 127),Z2047,Z2047⟩,⟨Z2884,(R (R Z6843 u28 28) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z340 7),(R Z4366 u127 127),(R (R Z7644 u28 28) u98 98),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5152 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2259 44),Z5695,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3319,Z6983,Z3319,Z3319⟩⟩,⟨⟨Z551,Z4651,(R (R Z7761 u28 28) u104 104),Z551⟩,⟨(R u1 Z1663 1),(R Z5270 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z5801 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,Z7157,Z3550,Z3550⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4850,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5368 u26 26) u90 90),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2683,Z6742,Z2683,Z2683⟩,⟨Z3789,(R Z7278 u104 104),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,Z7296,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4860,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z5374 u26 26) u90 90),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2689,Z6749,Z2689,Z2689⟩⟩,⟨⟨(R Z188 u84 84),(R Z4161 u84 84),(R Z7465 u98 98),(R Z188 u84 84)⟩,⟨Z1058,(R (R Z5011 u14 14) u127 127),Z1058,Z1058⟩,⟨Z2083,Z5468,Z2083,Z2083⟩,⟨(R (R Z2900 u54 54) u64 64),Z6854,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4382 u29 29),Z7659,(R u71 Z361 71)⟩,⟨Z1355,(R Z5158 u84 84),Z1355,Z1355⟩,⟨(R u44 Z2265 44),Z5708,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3333,(R Z6995 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u44 Z561 44),(R Z4670 u127 127),(R Z7769 u98 98),(R u44 Z561 44)⟩,⟨(R u1 Z1677 1),(R (R Z5276 u22 22) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5810 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3579,(R Z7166 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,Z7346,(R u65 Z25 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4882 u127 127),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1919,(R (R Z5390 u26 26) u90 90),Z1919,Z1919⟩,⟨(R Z2718 u84 84),(R Z6769 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4259 u26 26) u29 29) u90 90),(R Z7512 u28 28),(R Z269 u14 14)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5064 u22 22) u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u44 Z2138 44),(R Z5521 u29 29),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u121 Z2955 121),Z6884,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4487,(R Z7696 u28 28),(R u65 Z422 65)⟩,⟨Z1381,(R Z5181 u84 84),Z1381,Z1381⟩,⟨(R (R Z2344 u110 110) u125 125),Z5736,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3384,Z7037,Z3384,Z3384⟩⟩,⟨⟨(R Z598 u108 108),(R Z4749 u14 14),(R (R Z7803 u98 98) u104 104),(R Z598 u108 108)⟩,⟨Z1736,(R Z5308 u22 22),Z1736,Z1736⟩,⟨Z2630,Z5840,Z2630,Z2630⟩,⟨Z3649,Z7199,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,Z7387,(R u1 Z41 1)⟩,⟨Z958,(R (R Z4919 u14 14) u84 84),Z958,Z958⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z5406 u26 26) u90 90),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z6799,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z296,(R (R Z4286 u26 26) u90 90),Z7582,Z296⟩,⟨(R u71 Z1167 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2228,(R (R Z5576 u29 29) u127 127),Z2228,Z2228⟩,⟨(R u57 Z3033 57),Z6919,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z481,Z4559,(R Z7724 u104 104),Z481⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5201 u22 22) u26 26) u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2438,(R Z5767 u127 127),Z2438,Z2438⟩,⟨Z3443,Z7081,Z3443,Z3443⟩⟩,⟨⟨Z683,(R Z4781 u22 22),(R Z7835 u104 104),Z683⟩,⟨Z1805,(R (R (R Z5329 u26 26) u29 29) u90 90),Z1805,Z1805⟩,⟨Z2655,(R Z5865 u127 127),Z2655,Z2655⟩,⟨Z3713,Z7242,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4048 u127 127),Z7441,(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,(R (R (R Z4945 u14 14) u26 26) u90 90),Z989,Z989⟩,⟨(R u71 Z2019 71),(R Z5423 u29 29),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,Z6830,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4311 u26 26) u90 90) u127 127),Z7615,(R u71 Z326 71)⟩,⟨Z1224,(R (R (R Z5114 u29 29) u84 84) u127 127),Z1224,Z1224⟩,⟨(R u44 Z2248 44),Z5672,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3231,Z6945,Z3231,Z3231⟩⟩,⟨⟨Z529,Z4611,(R (R Z7747 u28 28) u98 98),Z529⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5248 u22 22),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 Z2512 57),Z5786,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R (R Z7132 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1829 44),(R (R Z5357 u26 26) u90 90),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2672,Z6731,Z2672,Z2672⟩,⟨Z3759,Z7262,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,Z7304,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4865,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R (R Z5378 u26 26) u90 90),Z1894,Z1894⟩,⟨Z2695,Z6753,Z2695,Z2695⟩⟩,⟨⟨(R Z192 u84 84),(R Z4178 u84 84),(R Z7474 u104 104),(R Z192 u84 84)⟩,⟨Z1072,(R Z5018 u14 14),Z1072,Z1072⟩,⟨(R u57 Z2102 57),Z5479,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2909 128),(R Z6860 u98 98),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4391 u29 29),(R Z7673 u104 104),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R Z5167 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z5712,Z2295,Z2295⟩,⟨Z3352,Z7003,Z3352,Z3352⟩⟩,⟨⟨Z575,(R Z4691 u127 127),(R Z7777 u104 104),Z575⟩,⟨(R u65 Z1703 65),(R Z5283 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,(R Z5815 u127 127),Z2590,Z2590⟩,⟨Z3617,Z7177,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R (R Z7354 u28 28) u98 98),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4888 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1923,(R (R Z5394 u26 26) u90 90),Z1923,Z1923⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6774 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z284,(R (R Z4270 u26 26) u90 90),(R Z7524 u28 28),Z284⟩,⟨(R u7 Z1137 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R Z5534 u29 29),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2962 121),(R Z6896 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4501,Z7704,(R u65 Z430 65)⟩,⟨Z1387,(R Z5187 u84 84),Z1387,Z1387⟩,⟨Z2401,Z5747,Z2401,Z2401⟩,⟨Z3412,Z7041,Z3412,Z3412⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z4758 u84 84),(R (R Z7810 u98 98) u104 104),(R (R Z624 u14 14) u29 29)⟩,⟨Z1787,(R (R Z5316 u26 26) u90 90),Z1787,Z1787⟩,⟨Z2637,Z5844,Z2637,Z2637⟩,⟨Z3665,Z7204,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3985 u26 26) u90 90),Z7398,(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R (R Z4926 u14 14) u22 22),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z5410 u26 26) u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,Z6807,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4295 u26 26) u90 90),(R (R Z7589 u28 28) u98 98),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5093 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2235,Z5653,Z2235,Z2235⟩,⟨(R u121 Z3048 121),(R Z6924 u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z489 u90 90),Z4572,(R (R Z7733 u28 28) u98 98),(R Z489 u90 90)⟩,⟨Z1487,(R (R (R Z5205 u22 22) u26 26) u90 90),Z1487,Z1487⟩,⟨(R (R Z2452 u79 79) u127 127),Z5772,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3470,(R Z7097 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4785 u26 26) u29 29) u90 90),Z7842,(R (R Z702 u94 94) u110 110)⟩,⟨Z1815,(R (R (R Z5333 u26 26) u29 29) u90 90),Z1815,Z1815⟩,⟨Z2660,Z5869,Z2660,Z2660⟩,⟨Z3730,Z7247,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4060 u14 14) u26 26) u90 90),(R (R Z7445 u28 28) u98 98),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z995 u28 28),(R (R (R Z4949 u14 14) u26 26) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z2024 u104 104),(R Z5428 u29 29),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2872 u127 127),Z6836,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4335,Z7632,(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5141 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u44 Z2252 44),Z5680,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6968,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z543,(R Z4620 u127 127),(R Z7752 u28 28),Z543⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5257 u22 22) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2538 121),Z5793,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3517,Z7138,Z3517,Z3517⟩⟩,⟨⟨(R Z780 u14 14),Z4839,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u44 Z1833 44),(R (R Z5361 u26 26) u90 90),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2676,Z6735,Z2676,Z2676⟩,⟨Z3776,(R Z7266 u98 98),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,Z7326,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z4869,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,(R (R Z5382 u26 26) u90 90),Z1900,Z1900⟩,⟨Z2703,Z6757,Z2703,Z2703⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4190 u22 22) u26 26) u90 90),Z7486,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5029 u14 14),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z5494,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2927 u104 104) u118 118),Z6867,(R (R Z2927 u104 104) u118 118),(R (R Z2927 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4411 u29 29),Z7685,(R u1 Z389 1)⟩,⟨Z1370,(R Z5173 u84 84),Z1370,Z1370⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5716 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,Z7019,Z3359,Z3359⟩⟩,⟨⟨Z583,(R Z4719 u127 127),(R Z7788 u104 104),Z583⟩,⟨Z1718,(R Z5289 u22 22),Z1718,Z1718⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z5821,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3633,(R Z7183 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R Z7360 u28 28),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),Z4901,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R (R Z5398 u26 26) u90 90),Z1931,Z1931⟩,⟨Z2757,Z6780,Z2757,Z2757⟩⟩,⟨⟨Z288,(R (R Z4275 u26 26) u90 90),(R Z7530 u28 28),Z288⟩,⟨(R u7 Z1145 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R Z5548 u29 29),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z6904,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4511 u127 127),(R Z7710 u98 98),(R (R Z461 u14 14) u26 26)⟩,⟨Z1391,(R (R Z5192 u84 84) u127 127),Z1391,Z1391⟩,⟨Z2413,Z5753,Z2413,Z2413⟩,⟨Z3420,(R Z7045 u98 98),Z3420,Z3420⟩⟩,⟨⟨Z635,(R (R (R Z4768 u22 22) u26 26) u90 90),(R Z7818 u104 104),Z635⟩,⟨Z1791,(R (R Z5320 u26 26) u90 90),Z1791,Z1791⟩,⟨Z2643,Z5848,Z2643,Z2643⟩,⟨Z3675,(R Z7222 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,(R Z7413 u28 28),(R u65 Z66 65)⟩,⟨Z973,(R (R Z4935 u14 14) u22 22),Z973,Z973⟩,⟨(R u7 Z1990 7),(R (R (R Z5414 u26 26) u90 90) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z6812,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4302 u26 26) u90 90),(R Z7594 u28 28),(R u7 Z315 7)⟩,⟨(R u32 Z1187 32),(R Z5097 u84 84),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2239 u108 108),Z5660,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3069 u127 127),Z6929,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z493,(R Z4585 u127 127),(R Z7738 u28 28),Z493⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5210 u22 22),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2461 44),Z5776,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3488,Z7119,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4790 u26 26) u90 90),Z7852,(R u7 Z710 7)⟩,⟨Z1819,(R (R (R Z5337 u26 26) u29 29) u90 90),Z1819,Z1819⟩,⟨Z2664,Z6714,Z2664,Z2664⟩,⟨Z3737,(R Z7251 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z162,(R Z4114 u14 14),(R Z7450 u28 28),Z162⟩,⟨(R Z1046 u22 22),(R Z4964 u14 14),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2042,Z5450,Z2042,Z2042⟩,⟨(R Z2876 u127 127),(R (R Z6840 u28 28) u98 98),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4355,Z7641,(R u7 Z337 7)⟩,⟨(R u57 Z1251 57),(R Z5148 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u44 Z2256 44),Z5689,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z6979,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z547,Z4639,(R Z7757 u28 28),Z547⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5265 u22 22),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u121 Z2547 121),Z5798,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R Z7145 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z802,Z4847,Z802,Z802⟩,⟨Z1837,(R (R Z5365 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2680,Z6739,Z2680,Z2680⟩,⟨Z3784,Z7272,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7337,(R u65 Z20 65)⟩,⟨Z859,Z4874,Z859,Z859⟩,⟨Z1908,(R (R Z5386 u26 26) u90 90),Z1908,Z1908⟩,⟨(R Z2714 u84 84),Z6765,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4231 u22 22),(R Z7491 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5042 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5502 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),(R Z6876 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4474,(R Z7691 u28 28),(R u1 Z405 1)⟩,⟨Z1375,(R (R Z5177 u84 84) u127 127),Z1375,Z1375⟩,⟨Z2334,Z5723,Z2334,Z2334⟩,⟨Z3376,Z7026,Z3376,Z3376⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4733 u14 14) u84 84),Z7796,(R Z594 u108 108)⟩,⟨Z1729,(R (R Z5302 u22 22) u127 127),Z1729,Z1729⟩,⟨Z2620,Z5835,Z2620,Z2620⟩,⟨Z3642,Z7193,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R Z7378 u104 104),(R u1 Z37 1)⟩,⟨Z938,(R (R Z4911 u14 14) u84 84),Z938,Z938⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5402 u26 26) u90 90) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6791,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z292,(R (R Z4280 u26 26) u90 90),(R Z7568 u28 28),Z292⟩,⟨(R u71 Z1158 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2196 44),(R (R Z5558 u29 29) u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3029 57),Z6910,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z470,Z4543,Z7717,Z470⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z5197 u22 22) u26 26) u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2426,Z5757,Z2426,Z2426⟩,⟨Z3427,(R Z7072 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z649 u79 79),(R Z4775 u22 22),(R Z7826 u104 104),(R Z649 u79 79)⟩,⟨Z1796,(R (R Z5324 u26 26) u90 90),Z1796,Z1796⟩,⟨Z2647,Z5854,Z2647,Z2647⟩,⟨Z3691,(R Z7238 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,Z4022,Z7435,Z88⟩,⟨Z980,(R (R (R Z4941 u14 14) u26 26) u90 90),Z980,Z980⟩,⟨(R u7 Z1996 7),(R Z5419 u29 29),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2851,Z6818,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4306 u26 26) u90 90),Z7603,(R u71 Z319 71)⟩,⟨(R u32 Z1200 32),(R (R Z5106 u29 29) u84 84),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u44 Z2244 44),Z5666,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u128 Z3102 128),Z6939,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z518,Z4593,(R (R Z7742 u28 28) u98 98),Z518⟩,⟨(R u32 Z1560 32),(R (R Z5223 u22 22) u29 29),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u128 Z2490 128),Z5780,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3500,Z7126,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4794 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1823 44),(R (R Z5353 u26 26) u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2668,Z6724,Z2668,Z2668⟩,⟨Z3753,(R Z7256 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z166,(R Z4130 u84 84),Z7458,Z166⟩,⟨Z1051,(R Z4992 u14 14),Z1051,Z1051⟩,⟨Z2052,Z5454,Z2052,Z2052⟩,⟨Z2885,(R Z6845 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z341 7),(R Z4367 u127 127),(R Z7645 u28 28),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R Z5153 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2260 44),Z5696,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3321,Z6985,Z3321,Z3321⟩⟩,⟨⟨(R u44 Z553 44),Z4659,(R (R Z7762 u28 28) u104 104),(R u44 Z553 44)⟩,⟨(R u1 Z1666 1),(R Z5271 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,Z5802,Z2556,Z2556⟩,⟨Z3551,(R Z7158 u104 104),Z3551,Z3551⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4853,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z5370 u26 26) u90 90),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2684,(R Z6743 u104 104),Z2684,Z2684⟩,⟨Z3795,Z7282,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,Z7298,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4861,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R (R Z5375 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2692,Z6750,Z2692,Z2692⟩⟩,⟨⟨Z189,(R Z4162 u84 84),(R Z7467 u98 98),Z189⟩,⟨Z1064,(R Z5014 u14 14),Z1064,Z1064⟩,⟨(R u57 Z2086 57),(R Z5472 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6856 u98 98),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4383 u29 29),(R Z7660 u98 98),(R u71 Z362 71)⟩,⟨Z1358,(R Z5159 u84 84),Z1358,Z1358⟩,⟨(R u44 Z2266 44),Z5709,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3335,(R (R Z6996 u28 28) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u44 Z564 44),(R Z4671 u127 127),(R (R Z7771 u98 98) u104 104),(R u44 Z564 44)⟩,⟨(R u65 Z1698 65),(R Z5277 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2584 u58 58),Z5811,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3606,Z7171,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,Z7347,(R u65 Z26 65)⟩,⟨(R Z887 u22 22),Z4884,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1920,(R (R Z5391 u26 26) u90 90),Z1920,Z1920⟩,⟨Z2719,(R Z6771 u98 98),Z2719,Z2719⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4260 u26 26) u29 29) u90 90),Z7516,(R Z270 u22 22)⟩,⟨Z1129,(R (R Z5065 u22 22) u84 84),Z1129,Z1129⟩,⟨(R u44 Z2140 44),(R Z5529 u29 29),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u121 Z2956 121),Z6885,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4494,Z7698,(R u65 Z424 65)⟩,⟨Z1384,(R Z5183 u84 84),Z1384,Z1384⟩,⟨(R (R Z2345 u110 110) u125 125),Z5741,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3385,Z7038,Z3385,Z3385⟩⟩,⟨⟨Z599,(R (R Z4750 u14 14) u127 127),(R Z7806 u98 98),Z599⟩,⟨Z1738,(R (R Z5311 u22 22) u127 127),Z1738,Z1738⟩,⟨Z2632,Z5841,Z2632,Z2632⟩,⟨Z3651,Z7200,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R Z7389 u104 104),(R u1 Z42 1)⟩,⟨Z961,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),Z961,Z961⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z5407 u26 26) u90 90) u127 127),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2825,(R Z6801 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4288 u26 26) u90 90),(R Z7583 u104 104),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2230,(R Z5578 u29 29),Z2230,Z2230⟩,⟨(R u57 Z3034 57),Z6920,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z484,Z4562,(R Z7725 u104 104),Z484⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z5202 u22 22) u26 26) u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2449 u79 79),Z5768,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3445,Z7082,Z3445,Z3445⟩⟩,⟨⟨Z689,(R Z4782 u22 22),(R Z7836 u104 104),Z689⟩,⟨Z1808,(R (R (R Z5330 u26 26) u29 29) u90 90),Z1808,Z1808⟩,⟨Z2656,Z5866,Z2656,Z2656⟩,⟨Z3725,(R Z7243 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4057 u14 14) u26 26) u90 90),Z7442,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z992 u28 28),(R (R (R Z4946 u14 14) u26 26) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2021 71),(R Z5424 u29 29),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2858,(R Z6831 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4312 u26 26) u90 90) u127 127),(R Z7624 u104 104),(R u71 Z328 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5132 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2249 44),Z5673,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6961 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z535,Z4614,(R Z7748 u28 28),Z535⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5250 u22 22),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u57 Z2518 57),(R Z5787 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3508,(R Z7134 u28 28),Z3508,Z3508⟩⟩,⟨⟨Z758,Z4806,Z758,Z758⟩,⟨Z1830,(R (R Z5358 u26 26) u90 90),Z1830,Z1830⟩,⟨Z2673,Z6732,Z2673,Z2673⟩,⟨Z3762,Z7263,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3821,Z7306,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4866,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,(R (R Z5379 u26 26) u90 90),Z1895,Z1895⟩,⟨Z2697,(R Z6754 u28 28),Z2697,Z2697⟩⟩,⟨⟨Z194,(R Z4182 u84 84),(R Z7480 u104 104),Z194⟩,⟨Z1073,(R Z5019 u14 14),Z1073,Z1073⟩,⟨(R u121 Z2112 121),Z5486,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2911,(R Z6861 u98 98),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z368 71),(R Z4394 u29 29),Z7675,(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R Z5170 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z5713,Z2310,Z2310⟩,⟨Z3353,(R Z7009 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z577,Z4698,Z7779,Z577⟩,⟨(R u65 Z1704 65),(R (R Z5284 u22 22) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z5816 u127 127),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3619,(R Z7178 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R Z7355 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4889,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5395 u26 26) u90 90),Z1924,Z1924⟩,⟨(R (R Z2743 u54 54) u61 61),Z6777,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z285,(R (R Z4271 u26 26) u90 90),(R (R Z7526 u28 28) u104 104),Z285⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5539 u29 29),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2963 121),Z6900,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4502,(R Z7705 u98 98),(R u65 Z431 65)⟩,⟨Z1388,(R (R Z5189 u84 84) u127 127),Z1388,Z1388⟩,⟨Z2402,(R Z5749 u127 127),Z2402,Z2402⟩,⟨Z3413,Z7042,Z3413,Z3413⟩⟩,⟨⟨(R Z625 u29 29),(R Z4761 u84 84),(R (R Z7811 u98 98) u104 104),(R Z625 u29 29)⟩,⟨Z1788,(R (R Z5317 u26 26) u90 90),Z1788,Z1788⟩,⟨Z2638,Z5845,Z2638,Z2638⟩,⟨Z3668,Z7215,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3986 u26 26) u90 90),Z7400,(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R Z4927 u14 14) u22 22),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2832,(R Z6808 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4296 u26 26) u90 90),(R Z7590 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5094 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2236 u108 108),Z5654,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3058 121),Z6925,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4576,(R Z7734 u28 28),(R Z490 u90 90)⟩,⟨Z1490,(R (R (R Z5206 u22 22) u26 26) u90 90),Z1490,Z1490⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5773 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3471,(R Z7102 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4787 u26 26) u90 90),(R Z7846 u104 104),(R (R Z703 u94 94) u110 110)⟩,⟨Z1816,(R (R (R Z5334 u26 26) u29 29) u90 90),Z1816,Z1816⟩,⟨Z2661,(R Z5870 u127 127),Z2661,Z2661⟩,⟨Z3732,(R Z7248 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z141,(R Z4083 u14 14),(R Z7446 u28 28),Z141⟩,⟨(R Z996 u28 28),(R (R (R Z4950 u14 14) u26 26) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2033,(R Z5429 u29 29),Z2033,Z2033⟩,⟨(R Z2873 u127 127),Z6837,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z334,Z4343,(R Z7633 u28 28),Z334⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5144 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u44 Z2253 44),(R Z5686 u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z6972 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R Z544 u79 79),Z4623,(R Z7753 u28 28),(R Z544 u79 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5258 u22 22),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u121 Z2541 121),Z5794,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,(R Z7140 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z795,Z4840,Z795,Z795⟩,⟨Z1834,(R (R (R Z5362 u26 26) u90 90) u127 127),Z1834,Z1834⟩,⟨Z2677,Z6736,Z2677,Z2677⟩,⟨Z3778,(R (R Z7267 u98 98) u104 104),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R Z7327 u104 104),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z4870,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,(R (R Z5383 u26 26) u90 90),Z1902,Z1902⟩,⟨Z2704,Z6758,Z2704,Z2704⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4191 u22 22) u26 26) u90 90),Z7487,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5039 u14 14),Z1105,Z1105⟩,⟨(R u121 Z2121 121),Z5496,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),(R Z6869 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4414 u29 29),(R Z7688 u28 28),(R u1 Z392 1)⟩,⟨Z1372,(R Z5174 u84 84),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z5718,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z7021,Z3372,Z3372⟩⟩,⟨⟨Z584,(R Z4726 u127 127),(R Z7789 u104 104),Z584⟩,⟨Z1723,(R Z5292 u22 22),Z1723,Z1723⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z5827 u127 127),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3635,Z7187,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R Z7365 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4902 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,(R (R Z5399 u26 26) u90 90),Z1937,Z1937⟩,⟨Z2758,Z6782,Z2758,Z2758⟩⟩,⟨⟨Z289,(R (R Z4277 u26 26) u90 90),(R Z7534 u104 104),Z289⟩,⟨(R u7 Z1146 7),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R (R Z5550 u29 29) u127 127),Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z6905,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4523,(R Z7711 u98 98),(R Z462 u14 14)⟩,⟨Z1392,(R (R (R Z5193 u22 22) u26 26) u90 90),Z1392,Z1392⟩,⟨Z2420,Z5754,Z2420,Z2420⟩,⟨Z3422,(R Z7048 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z644,(R (R Z4770 u22 22) u29 29),Z7822,Z644⟩,⟨Z1792,(R (R Z5321 u26 26) u90 90),Z1792,Z1792⟩,⟨Z2644,Z5850,Z2644,Z2644⟩,⟨Z3677,Z7227,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R Z7418 u104 104),(R u65 Z67 65)⟩,⟨Z974,(R (R (R Z4937 u14 14) u26 26) u90 90),Z974,Z974⟩,⟨(R u7 Z1992 7),(R (R Z5415 u26 26) u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2839,(R Z6813 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4303 u26 26) u90 90),(R Z7595 u28 28),(R u7 Z316 7)⟩,⟨Z1189,(R Z5100 u84 84),Z1189,Z1189⟩,⟨(R Z2240 u108 108),Z5661,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,Z6931,Z3071,Z3071⟩⟩,⟨⟨Z514,(R Z4586 u127 127),(R Z7739 u28 28),Z514⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5214 u22 22),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2463,Z5777,Z2463,Z2463⟩,⟨Z3489,Z7121,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4791 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1820 44),(R (R (R Z5338 u26 26) u29 29) u90 90),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2665,Z6715,Z2665,Z2665⟩,⟨Z3738,(R (R Z7252 u28 28) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4120 u14 14) u127 127),(R Z7451 u28 28),Z163⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z4969 u14 14) u29 29),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2044,Z5451,Z2044,Z2044⟩,⟨(R Z2877 u127 127),(R Z6841 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4358,Z7642,(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R Z5150 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2257 44),Z5691,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3317,Z6981,Z3317,Z3317⟩⟩,⟨⟨Z548,(R Z4646 u127 127),(R Z7758 u28 28),Z548⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5268 u22 22),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u121 Z2548 121),Z5799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,(R (R Z7147 u98 98) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z4848 u127 127),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u44 Z1838 44),(R (R Z5366 u26 26) u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2681,(R Z6740 u98 98),Z2681,Z2681⟩,⟨Z3786,(R Z7273 u104 104),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R Z7338 u104 104),(R u65 Z21 65)⟩,⟨Z864,(R Z4875 u127 127),Z864,Z864⟩,⟨Z1909,(R (R Z5387 u26 26) u90 90),Z1909,Z1909⟩,⟨(R Z2715 u84 84),Z6766,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4254 u26 26) u90 90),(R Z7496 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5046 u14 14) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z5505 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),(R Z6877 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4478,(R (R Z7692 u28 28) u104 104),(R u65 Z415 65)⟩,⟨Z1376,(R Z5178 u84 84),Z1376,Z1376⟩,⟨Z2336,Z5733,Z2336,Z2336⟩,⟨Z3378,(R Z7028 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4734 u14 14) u22 22),(R (R Z7798 u98 98) u104 104),(R Z595 u108 108)⟩,⟨Z1731,(R Z5303 u22 22),Z1731,Z1731⟩,⟨Z2623,(R Z5836 u127 127),Z2623,Z2623⟩,⟨Z3644,(R Z7194 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7380,(R u1 Z38 1)⟩,⟨Z940,(R (R Z4914 u14 14) u84 84),Z940,Z940⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5403 u26 26) u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6793,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z293,(R (R Z4282 u26 26) u90 90),(R Z7578 u28 28),Z293⟩,⟨(R u71 Z1161 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2198 44),(R Z5566 u29 29),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3030 57),Z6911,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z473,(R Z4551 u127 127),(R Z7718 u104 104),Z473⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5198 u22 22) u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2428,Z5758,Z2428,Z2428⟩,⟨Z3428,(R Z7077 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z651 u79 79),(R Z4777 u22 22),Z7830,(R Z651 u79 79)⟩,⟨Z1797,(R (R Z5325 u26 26) u90 90),Z1797,Z1797⟩,⟨Z2649,Z5855,Z2649,Z2649⟩,⟨Z3692,Z7239,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R Z7436 u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R (R (R Z4942 u14 14) u26 26) u90 90),Z982,Z982⟩,⟨(R u7 Z1997 7),(R Z5420 u29 29),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,Z6823,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4307 u26 26) u90 90),(R Z7606 u98 98),(R u71 Z321 71)⟩,⟨(R u32 Z1202 32),(R (R Z5107 u29 29) u84 84),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u44 Z2245 44),Z5667,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u128 Z3104 128),Z6940,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z519,Z4594,(R (R (R Z7743 u28 28) u98 98) u104 104),Z519⟩,⟨(R u32 Z1563 32),(R (R Z5227 u22 22) u29 29),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z5782 u127 127),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3501,Z7127,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4795 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R (R Z5354 u26 26) u90 90),Z1825,Z1825⟩,⟨Z2669,Z6725,Z2669,Z2669⟩,⟨Z3754,(R Z7257 u98 98),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z180,(R Z4131 u84 84),Z7459,Z180⟩,⟨Z1053,(R Z4995 u14 14),Z1053,Z1053⟩,⟨Z2053,Z5458,Z2053,Z2053⟩,⟨Z2888,(R Z6846 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z342 7),(R Z4374 u29 29),(R (R Z7647 u28 28) u104 104),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R Z5154 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2261 44),Z5703,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3323,(R Z6987 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z555 44),Z4663,(R Z7766 u28 28),(R u44 Z555 44)⟩,⟨(R u1 Z1668 1),(R Z5272 u22 22),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z5803,Z2560,Z2560⟩,⟨Z3572,Z7162,Z3572,Z3572⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4856,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5371 u26 26) u90 90),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2685,Z6746,Z2685,Z2685⟩,⟨Z3799,(R Z7284 u104 104),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39901 ok39901)
