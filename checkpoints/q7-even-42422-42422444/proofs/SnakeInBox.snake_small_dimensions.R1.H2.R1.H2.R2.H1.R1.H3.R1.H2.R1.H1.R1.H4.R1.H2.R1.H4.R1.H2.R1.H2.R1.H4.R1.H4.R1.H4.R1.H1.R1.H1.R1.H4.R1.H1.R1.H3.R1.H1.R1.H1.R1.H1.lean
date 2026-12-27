import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s22166 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264916047727113371672) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 864791188308705334) (lf 1368103) (lf 1368103)) (node (lf 1794259) (lf 108861718052886) (lf 1794259) (lf 1794259)) (lf 206716307046488)) (node (node (lf 80999653353768227677749252) (lf 98960878764060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1144050653250650170) (lf 16040452267) (lf 16040452267)) (node (lf 990912328639266970) (lf 127555160834096) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522869)) (node (node (lf 810731505810817156) (lf 1144030862041055260) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 532509) (lf 1080990361923141704) (lf 532509) (lf 532509)) (lf 1062977070777794724) (lf 3506553)) (node (node (lf 2080595991) (lf 8412697176895033917484) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 96766150443016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856929895) (lf 9060286522))) (node (node (node (lf 1335443) (lf 1008889885857628184) (lf 1335443) (lf 1335443)) (node (lf 15637733513) (lf 981884780365283382) (lf 15637733513) (lf 15637733513)) (node (lf 990909030104334484) (lf 104464342564896) (lf 990909030104334484) (lf 990909030104334484)) (lf 140203706269886)) (node (node (lf 1302663) (lf 1026920777309929500) (lf 1302663) (lf 1302663)) (node (lf 132504104607917) (lf 8486457142587358347328) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101321375) (lf 1654858) (lf 15101321375) (lf 15101321375)) (lf 3440973)) (node (node (lf 6715326495144419672198) (lf 1080990361923141660) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551833775) (lf 9371954912317672259668) (lf 140200551833775) (lf 140200551833775)) (lf 131407277777095) (lf 1008889888475185176)) (node (node (lf 53328528777241) (lf 918833285130829876) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745161) (lf 111059801817096) (lf 57730333745161) (lf 57730333745161)) (lf 1080995317645164718) (lf 112159514787912))) (node (node (node (lf 11074117765) (lf 9371864807339775852568) (lf 11074117765) (lf 11074117765)) (node (lf 95669055742090) (lf 105557948629050) (lf 95669055742090) (lf 95669055742090)) (node (lf 1108004269683425430) (lf 8560054952304818077732) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195149)) (node (node (lf 11879456909) (lf 105557948629020) (lf 11879456909) (lf 11879456909)) (node (lf 819754100241744018) (lf 981896874993221704) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123710025179297) (lf 118760409858116) (lf 123710025179297) (lf 123710025179297)) (lf 3490145)) (node (node (lf 119307280507029) (lf 7084369473998944649260) (lf 119307280507029) (lf 119307280507029)) (node (lf 1597507) (lf 8855473108646722584676) (lf 1597507) (lf 1597507)) (lf 62129454243941) (lf 9060286492)) (node (node (lf 2617548835) (lf 9150449850652492824628) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 90169349013516) (lf 42336231399437) (lf 42336231399437)) (lf 974899) (lf 1026932874555457612))) (node (node (node (lf 9740205138888510980100) (lf 94561892663324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 136347495497786) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564368537) (lf 118758396592166) (lf 14564368537) (lf 14564368537)) (lf 3162395)) (node (node (lf 7748434236364146507923) (lf 7114129436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1035947767908483144) (lf 105015642841239) (lf 105015642841239)) (lf 1035953273856082082) (lf 3408241)) (node (node (lf 50031738724379) (lf 864785691287486508) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 76974940848136) (lf 55531042086981) (lf 55531042086981)) (lf 16175145189) (lf 1035922481624170540)) (node (node (lf 11611185315) (lf 9371864822732938641460) (lf 11611185315) (lf 11611185315)) (node (lf 6375989319) (lf 84672327663636) (lf 6375989319) (lf 6375989319)) (lf 8523800631) (lf 819738698689249304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822230218754297856024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290339) (lf 1080963973643714614) (lf 12282290339) (lf 12282290339)) (node (lf 1744981) (lf 87971265249306) (lf 1744981) (lf 1744981)) (lf 1941725)) (node (node (lf 774698310208405636) (lf 1008905279020367900) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 1008911876090298432) (lf 1450033) (lf 1450033)) (node (lf 14832853197) (lf 111062486171696) (lf 14832853197) (lf 14832853197)) (lf 3244351)) (node (node (lf 954862087250813060) (lf 1144034160575987740) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 136347495776328) (lf 1564735) (lf 1564735)) (lf 61029942616103) (lf 3416479)) (node (node (lf 10805829783) (lf 9150593961442522431532) (lf 10805829783) (lf 10805829783)) (node (lf 15503777987) (lf 1114120) (lf 15503777987) (lf 15503777987)) (lf 69826572574823) (lf 125353654517818))) (node (node (node (lf 872488965) (lf 8265006119719660945432) (lf 872488965) (lf 872488965)) (node (lf 15637815433) (lf 1080963973643829302) (lf 15637815433) (lf 15637815433)) (node (lf 14967054535) (lf 1310752) (lf 14967054535) (lf 14967054535)) (lf 3252619)) (node (node (lf 1695903) (lf 1144014369366392860) (lf 1695903) (lf 1695903)) (node (lf 16174686353) (lf 8412697187890150195264) (lf 16174686353) (lf 16174686353)) (node (lf 17114587355) (lf 1900648) (lf 17114587355) (lf 17114587355)) (lf 3424597)) (node (node (lf 48929945346069) (lf 810742494819418156) (lf 48929945346069) (lf 48929945346069)) (node (lf 1144019871287656606) (lf 9150621005030519259220) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 131407143526567) (lf 83572212711448)) (node (node (lf 87045020344130017658339344) (lf 1035926877187293236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 8560262102494514708488) (lf 1663051) (lf 1663051)) (lf 202317723713640) (lf 119856096297032))) (node (node (node (lf 13221798021) (lf 8855392002071987912728) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1026926274868150330) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332425) (lf 104464611000356) (lf 53332287332425) (lf 53332287332425)) (lf 3162383)) (node (node (lf 1204243) (lf 1026926274868150300) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 1080976068271767624) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709958095008) (lf 118760544075846) (lf 123709958095008) (lf 123709958095008)) (lf 3391845)) (node (node (lf 88520954912905) (lf 9371765739143089799212) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161584323) (lf 9150666049822886068324) (lf 14161584323) (lf 14161584323)) (lf 62129454243913) (lf 116557561364508)) (node (node (lf 11476967587) (lf 981883680853655604) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 7969759128750899150860) (lf 112713566560397) (lf 112713566560397)) (lf 2023651) (lf 1008922873824018516))) (node (node (node (lf 684626317392527492) (lf 954857684640038940) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719399) (lf 1008922871206674490) (lf 3288719399) (lf 3288719399)) (node (lf 123709622493337) (lf 1392682) (lf 123709622493337) (lf 123709622493337)) (lf 3178785)) (node (node (lf 46732801155093) (lf 954875276826345500) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 1026943867054456904) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1603336999258325028) (lf 3506545)) (node (node (lf 119857170497674) (lf 918828887084433452) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377182403) (lf 8559964864919107715080) (lf 125908377182403) (lf 125908377182403)) (lf 61030076604459) (lf 98965375107124)) (node (node (lf 125906229436579) (lf 8855392017465150701620) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966972619) (lf 7969714097152671875092) (lf 14966972619) (lf 14966972619)) (lf 2040055) (lf 954846689523630104)))) (node (node (node (node (lf 1335429) (lf 8855247886883911794712) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 7822284278442500816950) (lf 15503646887) (lf 15503646887)) (node (lf 1531272257522401300) (lf 96767358402586) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1720444884563640414)) (node (node (lf 1187979) (lf 1080962874132037660) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 1080969471201968192) (lf 11879702701) (lf 11879702701)) (node (lf 1008927827197329612) (lf 130854635290686) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3211591)) (node (node (lf 10256632912558071889926) (lf 1080987063388209180) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823350956087) (lf 1144050653250650184) (lf 69823350956087) (lf 69823350956087)) (lf 108203214782563847118798918) (lf 3441023)) (node (node (lf 12819095707) (lf 8855473077860397006892) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 104462731952136) (lf 57729259987013) (lf 57729259987013)) (lf 132507192058063) (lf 139647305891898))) (node (node (node (lf 1409392645) (lf 9371810764144247308312) (lf 1409392645) (lf 1409392645)) (node (lf 127554490237064) (lf 9150539923744552026166) (lf 127554490237064) (lf 127554490237064)) (node (lf 14564253847) (lf 104464342564896) (lf 14564253847) (lf 14564253847)) (lf 3482023)) (node (node (lf 1140957193) (lf 116553870163996) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 9150593972437638709312) (lf 3691421747) (lf 3691421747)) (node (lf 9371954918371161129118) (lf 130857453863016) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359067)) (node (node (lf 18143619751945) (lf 7822230229749414133804) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 9372063002007264231514) (lf 35738356162593) (lf 35738356162593)) (lf 135805189808295) (lf 1143997877564981272)) (node (node (lf 106113677861009) (lf 1144013269854797876) (lf 106113677861009) (lf 106113677861009)) (node (lf 120410282221763) (lf 81373255860236) (lf 120410282221763) (lf 120410282221763)) (lf 132507192107185) (lf 126452897726536))) (node (node (node (lf 319495) (lf 8412724187497681911832) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 112155286896698) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972287513) (lf 108862791794726) (lf 48933972287513) (lf 48933972287513)) (lf 3227925)) (node (node (lf 10134659219) (lf 1116998268757737500) (lf 10134659219) (lf 10134659219)) (node (lf 99517749035156) (lf 1026937269984591944) (lf 99517749035156) (lf 99517749035156)) (node (lf 6913040483) (lf 127557845188696) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 720660063086346376) (lf 954857684640153644) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235342531) (lf 9372063008604333998182) (lf 15235342531) (lf 15235342531)) (lf 66527500738633) (lf 125351036682247)) (node (node (lf 12013854883) (lf 1080962874132201524) (lf 12013854883) (lf 12013854883)) (node (lf 1062970472097464516) (lf 104463000387596) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1859763) (lf 1144037459715145824))) (node (node (node (lf 352267) (lf 1035922479140667420) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1026943867054456890) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 7453367404769078444074) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 83418980840614172431630340) (lf 1035940071326973980) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 1117015860944044104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 125909316706469) (lf 3473779)) (node (node (lf 15944730714125) (lf 1026915279751938092) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 87970057289736) (lf 125908377182341) (lf 125908377182341)) (lf 16175177957) (lf 981883684142137396)) (node (node (lf 12148056197) (lf 9150593965840568942644) (lf 12148056197) (lf 12148056197)) (node (lf 16040845519) (lf 118757188632596) (lf 16040845519) (lf 16040845519)) (lf 17114783927) (lf 83569997479960)))) (node (node (node (node (lf 1597575) (lf 9371765728147973521432) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 8855301946572114755638) (lf 11208532105) (lf 11208532105)) (node (lf 121510330671253) (lf 127553684439066) (lf 121510330671253) (lf 121510330671253)) (lf 140203773386943)) (node (node (lf 1695889) (lf 864791188308672540) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 8412634137495366893632) (lf 12953460909) (lf 12953460909)) (node (lf 15101321435) (lf 127556503011396) (lf 15101321435) (lf 15101321435)) (lf 3408201)) (node (node (lf 10671562903) (lf 125351439925276) (lf 10671562903) (lf 10671562903)) (node (lf 106115691372703) (lf 1117004865827848268) (lf 106115691372703) (lf 106115691372703)) (lf 131407277777123) (lf 83572212318232)) (node (node (lf 14966841503) (lf 8412535051706494795828) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 8560172030501967134728) (lf 57729259986953) (lf 57729259986953)) (lf 140203773452495) (lf 1026926274868150283))) (node (node (node (lf 10000343173) (lf 1080947480969412632) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 9371972910223507357750) (lf 58827831877675) (lf 58827831877675)) (node (lf 16577519767) (lf 8560262115688654241824) (lf 16577519767) (lf 16577519767)) (lf 3178761)) (node (node (lf 3288473609) (lf 7114014748) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 9371972915721065496640) (lf 12148170915) (lf 12148170915)) (node (lf 1585320401457315872) (lf 122058542137406) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163)) (node (node (lf 84628054144109948558278664) (lf 810742498040643628) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953567408) (lf 9150621011627589025888) (lf 12953567408) (lf 12953567408)) (lf 9076843046387410583718) (lf 3892543495)) (node (node (lf 1008894837821472912) (lf 8265006135112823734324) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 981897982156300426) (lf 87970325725196) (lf 981897982156300426) (lf 981897982156300426)) (lf 132507124957360) (lf 136348502523976))) (node (node (node (lf 1368199) (lf 1116976278525526040) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 125351037042746) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769369) (lf 130853024677926) (lf 66526963769369) (lf 66526963769369)) (lf 3227927)) (node (node (lf 10403111059) (lf 119852807815196) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 1117009263874179144) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15369789635) (lf 3441003)) (node (node (lf 972865490711134344) (lf 94565114003500) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 55530505150531) (lf 6051162634893771505672) (lf 55530505150531) (lf 55530505150531)) (lf 15638257893) (lf 94567328596012)) (node (node (lf 1351717) (lf 8043699249423435006004) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 130851279847436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523817079) (lf 1117024658312331376))) (node (node (node (lf 1400971) (lf 1144008871808172060) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1080990361923141690) (lf 12819243183) (lf 12819243183)) (node (lf 1558295504352788506) (lf 130853293113386) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211569)) (node (node (lf 99516071190661) (lf 1008922871206674460) (lf 99516071190661) (lf 99516071190661)) (node (lf 483373) (lf 1080989262411497544) (lf 483373) (lf 483373)) (lf 1062977070778040516) (lf 3408249)) (node (node (lf 2214846491) (lf 1116987273641525292) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 91268592222216) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906676909) (lf 864791193341919286)) (node (node (lf 125906229502117) (lf 9371972909123995729972) (lf 125906229502117) (lf 125906229502117)) (node (lf 1745107) (lf 84672461881366) (lf 1745107) (lf 1745107)) (lf 2039929) (lf 6641602569237720039448))))) (node (node (node (node (node (lf 286725) (lf 9150359763266782461976) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 100060390441014) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728707) (lf 1228822) (lf 1728707) (lf 1728707)) (lf 16712122600)) (node (node (lf 81000833945388945089052676) (lf 918833285130780700) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 918839882200711232) (lf 12819226791) (lf 12819226791)) (node (lf 999919527894007962) (lf 130853695766576) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359031)) (node (node (lf 954846693886673028) (lf 1008926169741606940) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 434221) (lf 1117019159478976584) (lf 434221) (lf 434221)) (lf 1892455) (lf 3539321)) (node (node (lf 4228112411) (lf 8855419034664868462636) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 104462731952136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 69826572574827) (lf 9328721978))) (node (node (node (lf 1597587) (lf 1143997876692008984) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 1008906378532159542) (lf 11879620745) (lf 11879620745)) (node (lf 14967054547) (lf 107762877497376) (lf 14967054547) (lf 14967054547)) (lf 3162371)) (node (node (lf 1433735) (lf 1035927976698888220) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 8855392024062220468288) (lf 132503030833297) (lf 132503030833297)) (node (lf 140202833862863) (lf 127556905664586) (lf 140202833862863) (lf 140202833862863)) (lf 3457357)) (node (node (lf 1253401) (lf 1144040757645852700) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 8855464092651374805076) (lf 140200551833759) (lf 140200551833759)) (lf 131407277777063) (lf 1026904286984699928)) (node (node (lf 53330676293661) (lf 954862082686664756) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101532535098123534404) (lf 8560199052099731406856) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1144046262788145326) (lf 116553870278663))) (node (node (node (lf 13221601413) (lf 8265096191712208519192) (lf 13221601413) (lf 13221601413)) (node (lf 94569476931722) (lf 918839882200645690) (lf 94569476931722) (lf 94569476931722)) (node (lf 1108007568620961942) (lf 96768029491236) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3244301)) (node (node (lf 10805715081) (lf 918839882200645660) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 1026932871938015304) (lf 1482805) (lf 1482805)) (node (lf 123709890961569) (lf 122058944790596) (lf 123709890961569) (lf 123709890961569)) (lf 3514795)) (node (node (lf 88520954929289) (lf 819749695013699628) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033746499) (lf 9150621013826612281444) (lf 5033746499) (lf 5033746499)) (lf 66527500755045) (lf 9328721948)) (node (node (lf 2885984291) (lf 9371810779537410097204) (lf 2885984291) (lf 2885984291)) (node (lf 182524098199620) (lf 7969732107153134878732) (lf 182524098199620) (lf 182524098199620)) (lf 811091) (lf 1080976070084001868))) (node (node (node (lf 9731907717) (lf 864785690750451740) (lf 9731907717) (lf 9731907717)) (node (lf 1062944631225090188) (lf 139646433034298) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711950553) (lf 96768432144426) (lf 16711950553) (lf 16711950553)) (lf 3244315)) (node (node (lf 1220629) (lf 131948912115740) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 119853881704520) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 3441009)) (node (node (lf 85231410240267290920763402) (lf 8412580083304722071596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505150469) (lf 81372987424776) (lf 55530505150469) (lf 55530505150469)) (lf 16712016101) (lf 94567328989228)) (node (node (lf 12148056227) (lf 8265096207105371308084) (lf 12148056227) (lf 12148056227)) (node (lf 7449731143) (lf 7010456383720266088468) (lf 7449731143) (lf 7449731143)) (lf 7986798647) (lf 83566776254488)))) (node (node (node (node (lf 1106053) (lf 8264952076524132401176) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 1116992771199549494) (lf 15503515811) (lf 15503515811)) (node (lf 1531272257522516036) (lf 7010483408616565243930) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1933532)) (node (node (lf 918813498284261508) (lf 1026919677798285340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215908654132681342992) (lf 1026926274868215872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305045) (lf 1556542) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 1237015) (lf 1026943867054456860) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 139646433312840) (lf 35738356244535) (lf 35738356244535)) (lf 57731273252903) (lf 3359103)) (node (node (lf 12819112095) (lf 9371954890327439704108) (lf 12819112095) (lf 12819112095)) (node (lf 15503843527) (lf 118756383326216) (lf 15503843527) (lf 15503843527)) (lf 69826572574799) (lf 131950724382778))) (node (node (node (lf 1409359877) (lf 8412580072309605793816) (lf 1409359877) (lf 1409359877)) (node (lf 96768164659336) (lf 1116992771199664182) (lf 96768164659336) (lf 96768164659336)) (node (lf 16577716441) (lf 118757993938976) (lf 16577716441) (lf 16577716441)) (lf 3260675)) (node (node (lf 1695919) (lf 105557411708956) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 8855419045659984740416) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967070879) (lf 1949806) (lf 14967070879) (lf 14967070879)) (lf 3473749)) (node (node (lf 18143619768329) (lf 7084360466799689891884) (lf 18143619768329) (lf 18143619768329)) (node (lf 1144019871287591070) (lf 1117009263874359380) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 127008828350631) (lf 1080947482513244184)) (node (node (lf 106113677910169) (lf 98963160514612) (lf 106113677910169) (lf 106113677910169)) (node (lf 58829979623499) (lf 8560289124092278980616) (lf 58829979623499) (lf 58829979623499)) (lf 1657386792662138928) (lf 123154362794056))) (node (node (node (lf 1105927) (lf 9150539907251877609496) (lf 1105927) (lf 1105927)) (node (lf 3288703019) (lf 105560230330426) (lf 3288703019) (lf 3288703019)) (node (lf 66526963769429) (lf 1343524) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 1543675923) (lf 1035933474257109020) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1117004865827602504) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709958062240) (lf 127556637229126) (lf 123709958062240) (lf 123709958062240)) (lf 3424613)) (node (node (lf 119307817394325) (lf 864785690750566444) (lf 119307817394325) (lf 119307817394325)) (node (lf 15235326147) (lf 9372026978707803340900) (lf 15235326147) (lf 15235326147)) (lf 66527500755017) (lf 119856096296988)) (node (node (lf 12013838499) (lf 1008905279020531764) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 8560054939110678544396) (lf 121509793849485) (lf 121509793849485)) (lf 2023635) (lf 1008926172627337306))) (node (node (node (lf 1138699) (lf 981879282806915100) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 1080980466318344250) (lf 4228259887) (lf 4228259887)) (node (lf 136903762026649) (lf 118758665027626) (lf 136903762026649) (lf 136903762026649)) (lf 3211553)) (node (node (lf 46732801187861) (lf 981896874993221660) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 1035951066443415624) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1603338648727093284) (lf 3359091)) (node (node (lf 981871590588432522) (lf 954857684640268332) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 84671522357256) (lf 125908377247941) (lf 125908377247941)) (lf 1630363545429098570) (lf 98965106786356)) (node (node (lf 12148121765) (lf 9150539922645040398388) (lf 12148121765) (lf 12148121765)) (node (lf 16040714443) (lf 6493992585651732906004) (lf 16040714443) (lf 16040714443)) (lf 16712130743) (lf 1008889885857382424)))) (node (node (node (node (lf 1597573) (lf 9371756720948718764056) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 8412580088802280210486) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510599237829) (lf 104463939911706) (lf 121510599237829) (lf 121510599237829)) (lf 1720444884563640382)) (node (node (lf 1187975) (lf 1116991671687872540) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 1116998268757803072) (lf 12953460911) (lf 12953460911)) (node (lf 1826911) (lf 108864805060676) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 10256632915856673923078) (lf 1117015860944044060) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823216705591) (lf 9150539935839179931724) (lf 69823216705591) (lf 69823216705591)) (lf 108203214782563847118798886) (lf 3473791)) (node (node (lf 14966579355) (lf 1116987273641803820) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 7305793433487435923464) (lf 40136939708425) (lf 40136939708425)) (lf 132507192058031) (lf 105562176553024))) (node (node (node (lf 2483134469) (lf 954846689523990552) (lf 2483134469) (lf 2483134469)) (node (lf 127555161342088) (lf 9371900852629469298742) (lf 127555161342088) (lf 127555161342088)) (node (lf 16577667223) (lf 107762877497376) (lf 16577667223) (lf 16577667223)) (lf 3514795)) (node (node (lf 2214731789) (lf 123151745237020) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 9371954901322555981888) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 107764890763326) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 48930482233365) (lf 8264952087519248678956) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362477601) (lf 9371972933313251541088) (lf 4362477601) (lf 4362477601)) (lf 9076870068535266394310) (lf 94567328481308)) (node (node (lf 123708011454617) (lf 864790089333997620) (lf 123708011454617) (lf 123708011454617)) (node (lf 120410416439491) (lf 82472767504396) (lf 120410416439491) (lf 120410416439491)) (lf 132507124990184) (lf 9060565064))) (node (node (node (lf 581639) (lf 8486511163792654336024) (lf 581639) (lf 581639)) (node (lf 3288703013) (lf 116553870278714) (lf 3288703013) (lf 3288703013)) (node (lf 66526426865689) (lf 1359910) (lf 66526426865689) (lf 66526426865689)) (lf 3277077)) (node (node (lf 10403094675) (lf 1144019866924613660) (lf 10403094675) (lf 10403094675)) (node (lf 12148048020) (lf 1035944469373550664) (lf 12148048020) (lf 12148048020)) (node (lf 7181475939) (lf 130856380121176) (lf 7181475939) (lf 7181475939)) (lf 3424615)) (node (node (lf 7969714099905612644488) (lf 1008900880973905964) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235375299) (lf 1117024657037197418) (lf 15235375299) (lf 15235375299)) (lf 66528037642313) (lf 125351036682251)) (node (node (lf 15235080355) (lf 1116991671688036404) (lf 15235080355) (lf 15235080355)) (node (lf 990904631520952460) (lf 1146892) (lf 990904631520952460) (lf 990904631520952460)) (lf 1728691) (lf 1080989264223535204))) (node (node (node (lf 614411) (lf 94565113888796) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 123152416636986) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275530) (lf 107763548586026) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260711)) (node (node (lf 99516071190675) (lf 1080976068271767580) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638576050203) (lf 1144037459110920264) (lf 34638576050203) (lf 34638576050203)) (lf 130307766132933) (lf 3506547)) (node (node (lf 1946378261) (lf 1035922479140896812) (lf 1946378261) (lf 1946378261)) (node (lf 1026937276964839618) (lf 8560009900915381501960) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16175177933) (lf 1008905281637974068)) (node (node (lf 15369412773) (lf 9371954894725486215220) (lf 15369412773) (lf 15369412773)) (node (lf 1728595) (lf 107762072190996) (lf 1728595) (lf 1728595)) (lf 2023655) (lf 1080947480969052184)))) (node (node (node (node (lf 1204363) (lf 864774695634288664) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 9150449851752004452406) (lf 15637733541) (lf 15637733541)) (node (lf 990910679573217476) (lf 90170691190816) (lf 990910679573217476) (lf 990910679573217476)) (lf 140204243271902)) (node (node (lf 1302667) (lf 100060390408220) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 8855355995265201438784) (lf 11879686289) (lf 11879686289)) (node (lf 140202833862875) (lf 1622086) (lf 140202833862875) (lf 140202833862875)) (lf 3457353)) (node (node (lf 12282175639) (lf 1080989262411497500) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117047) (lf 9372062994310682837068) (lf 140200686117047) (lf 140200686117047)) (lf 128108608643271) (lf 83571943997464)) (node (node (lf 1318945) (lf 9371765743541136310324) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 108860778528776) (lf 57730333745221) (lf 57730333745221)) (lf 140203773452463) (lf 1026926277485690944))) (node (node (node (lf 11074084997) (lf 1116976278525247512) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 9371981917422762115126) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1108007568621060294) (lf 93469494558756) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3211529)) (node (node (lf 3288604689) (lf 131948912001052) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 9371981922920320254016) (lf 12148170899) (lf 12148170899)) (node (lf 193520556769312) (lf 8781695118660283990078) (lf 193520556769312) (lf 193520556769312)) (lf 3375457)) (node (node (lf 10330573015638421454856) (lf 8855247897879028072492) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953567392) (lf 9371981940512506298464) (lf 12953567392) (lf 12953567392)) (lf 9076870068535266164902) (lf 9328607260)) (node (node (lf 1008911880453079192) (lf 8412580087702768582708) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 981896882577490058) (lf 7010483400919983849484) (lf 981896882577490058) (lf 981896882577490058)) (lf 132506990739632) (lf 136348770959432))) (node (node (node (lf 1630343) (lf 9372062965723380514840) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 126450682888250) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426767385) (lf 107763280150566) (lf 66526426767385) (lf 66526426767385)) (lf 3277079)) (node (node (lf 12013723795) (lf 123151745351708) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1144030862041055304) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369789603) (lf 3457387)) (node (node (lf 972865490711117960) (lf 1080958476085575724) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 46734412161093) (lf 6272523563778688778248) (lf 46734412161093) (lf 46734412161093)) (lf 136905372803303) (lf 94567060275244)) (node (node (lf 55528894341157) (lf 8265060178308352278580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097415308) (lf 107761535320076) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8121147495) (lf 1144050654123114616))) (node (node (node (lf 1663115) (lf 819754091852234780) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 136347495776314) (lf 16040468655) (lf 16040468655)) (node (lf 999920078253867210) (lf 104465416306736) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244337)) (node (node (lf 117108257235077) (lf 1026937269984591900) (lf 117108257235077) (lf 117108257235077)) (node (lf 483357) (lf 1117018059967332424) (lf 483357) (lf 483357)) (lf 1062977070778040484) (lf 3424633)) (node (node (lf 2214846487) (lf 8265096202707324796972) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839556) (lf 7969741112153366380552) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15906480301) (lf 100064618414134)) (node (node (lf 125905692565637) (lf 8855473082258443518004) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698586323) (lf 87970996813846) (lf 14698586323) (lf 14698586323)) (lf 1693419988264484952) (lf 7084324427007554584600))))) (node (node (node (node (node (lf 286739) (lf 810731499703140376) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 954863182198292534) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728659) (lf 118757322850326) (lf 1728659) (lf 1728659)) (lf 16712122584)) (node (node (lf 112711552868493) (lf 954862082686615580) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 954868679756546112) (lf 16040452263) (lf 16040452263)) (node (lf 15101305051) (lf 107763951239216) (lf 15101305051) (lf 15101305051)) (lf 3424567)) (node (node (lf 954862087250813074) (lf 1026940568519524380) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 434205) (lf 1144040757645852744) (lf 434205) (lf 434205)) (lf 65428391796839) (lf 3187075)) (node (node (lf 4228112407) (lf 8486511174787770613804) (lf 4228112407) (lf 4228112407)) (node (lf 13893165251) (lf 107761266884616) (lf 13893165251) (lf 13893165251)) (lf 62129856929871) (lf 119856096297018))) (node (node (node (lf 1597603) (lf 864774696171208728) (lf 1597603) (lf 1597603)) (node (lf 15637815461) (lf 1026920777310076982) (lf 15637815461) (lf 15637815461)) (node (lf 14564352199) (lf 108862389141536) (lf 14564352199) (lf 14564352199)) (lf 3195139)) (node (node (lf 1695879) (lf 100062672109596) (lf 1695879) (lf 1695879)) (node (lf 12953460881) (lf 9150539929242110165056) (lf 12953460881) (lf 12953460881)) (node (lf 140202833862815) (lf 1769560) (lf 140202833862815) (lf 140202833862815)) (lf 3375445)) (node (node (lf 18143619768341) (lf 136347495776284) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144030826654) (lf 9150611997831264501844) (lf 864796144030826654) (lf 864796144030826654)) (lf 128108608413863) (lf 1026904287253135384)) (node (node (lf 53328528744465) (lf 1008905279020417076) (lf 53328528744465) (lf 53328528744465)) (node (lf 12101460469257547055112) (lf 118756383326216) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1144045712428351662) (lf 116557292929096))) (node (node (node (lf 11074183301) (lf 8412670144302153367576) (lf 11074183301) (lf 11074183301)) (node (lf 95668988559498) (lf 954868679756480570) (lf 95668988559498) (lf 95668988559498)) (node (lf 1108007568218308758) (lf 7969786163542802956324) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3260685)) (node (node (lf 11879456905) (lf 954868679756480540) (lf 11879456905) (lf 11879456905)) (node (lf 3557187621) (lf 1035940071326974024) (lf 3557187621) (lf 3557187621)) (node (lf 123709958095064) (lf 127556503011396) (lf 123709958095064) (lf 123709958095064)) (lf 3539297)) (node (node (lf 119307817394327) (lf 8264961094718503436332) (lf 119307817394327) (lf 119307817394327)) (node (lf 13356277955) (lf 1080989262411546724) (lf 13356277955) (lf 13356277955)) (lf 57731273498697) (lf 116553869918215)) (node (node (lf 2886000675) (lf 918833285130944564) (lf 2886000675) (lf 2886000675)) (node (lf 182524098199564) (lf 8560027917512914272268) (lf 182524098199564) (lf 182524098199564)) (lf 811059) (lf 1117004867103031372))) (node (node (node (lf 10268778629) (lf 94562832187420) (lf 10268778629) (lf 10268778629)) (node (lf 1062946280693858444) (lf 954875276826345530) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272217) (lf 7969786166841337839658) (lf 15101272217) (lf 15101272217)) (lf 3277083)) (node (node (lf 29139004497941) (lf 136347495497756) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 1080983764853276744) (lf 105015642742935) (lf 105015642742935)) (lf 1603338648727339076) (lf 3457393)) (node (node (lf 85232590831888008332066826) (lf 8855301941074556616748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 8559955857719852957704) (lf 117111747289283) (lf 117111747289283)) (lf 16712081641) (lf 1080958477897957420)) (node (node (lf 15369281699) (lf 8412670159695316156468) (lf 15369281699) (lf 15369281699)) (node (lf 7449862223) (lf 87970862596116) (lf 7449862223) (lf 7449862223)) (lf 17114800375) (lf 864774695634042904)))) (node (node (node (node (lf 1138821) (lf 8412526029114077249560) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 1144014369366425654) (lf 12282355879) (lf 12282355879)) (node (lf 1531272257522515988) (lf 8560009910810986151962) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2089087)) (node (node (lf 918828891648401546) (lf 1035926877187244060) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11216124826914795126800) (lf 1035933474257174592) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101305037) (lf 118760007204926) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 1035951066443415580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956091) (lf 1117024657037197384) (lf 69823350956091) (lf 69823350956091)) (lf 61029808136231) (lf 3383707)) (node (node (lf 14966595743) (lf 8486529189186280128556) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177349128326) (lf 122054918258696) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826438324327) (lf 136348502523962))) (node (node (node (lf 2483101701) (lf 864774698452910104) (lf 2483101701) (lf 2483101701)) (node (lf 127555161342116) (lf 1144014369366540342) (lf 127555161342116) (lf 127555161342116)) (node (lf 14967054487) (lf 122056528871456) (lf 14967054487) (lf 14967054487)) (lf 3326211)) (node (node (lf 7600842271574581133446) (lf 4832313372) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8855301943827497320592) (lf 9371927879724791709760) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 17114587343) (lf 130856380121176) (lf 17114587343) (lf 17114587343)) (lf 3490133)) (node (node (lf 48930482233367) (lf 810742495758942252) (lf 48930482233367) (lf 48930482233367)) (node (lf 1144019320927797406) (lf 9372062998708729348180) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 135805726941383) (lf 1116976279532273688)) (node (node (lf 123705863954585) (lf 1080962874132086836) (lf 123705863954585) (lf 123705863954585)) (node (lf 99740291233317385788735498) (lf 81373255860236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 202317723664432) (lf 125353386082376))) (node (node (node (lf 73735) (lf 9371900836136794882072) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 1080969471201902650) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287332377) (lf 127554355527716) (lf 53332287332377) (lf 53332287332377)) (lf 3178773)) (node (node (lf 1812111379) (lf 105560230330396) (lf 1812111379) (lf 1812111379)) (node (lf 12148162724) (lf 981901273039798344) (lf 12148162724) (lf 12148162724)) (node (lf 123709823844512) (lf 8560262136579375169606) (lf 123709823844512) (lf 123709823844512)) (lf 3457381)) (node (node (lf 119307280490633) (lf 94562832302124) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624729795) (lf 1117019159479009382) (lf 13624729795) (lf 13624729795)) (lf 66528037642341) (lf 123154362794012)) (node (node (lf 15235063971) (lf 1026919677798449204) (lf 15235063971) (lf 15235063971)) (node (lf 121509793800333) (lf 7969786150348663422988) (lf 121509793800333) (lf 121509793800333)) (lf 2023603) (lf 1035951068658057312))) (node (node (node (lf 106507) (lf 1008900880973791260) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1144030862041055290) (lf 7449485359) (lf 7449485359)) (node (lf 1117015867454554264) (lf 127554758180906) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3195173)) (node (node (lf 83417800140907063963435012) (lf 1008918473160097820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986125593821334) (lf 123152416637000) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 128108474425541) (lf 3391859)) (node (node (lf 18143888236565) (lf 981879282807144492) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 8559982879317617229832) (lf 117111747289221) (lf 117111747289221)) (lf 1630363545429098538) (lf 98965375221812)) (node (node (lf 11611185285) (lf 9371900851529957670964) (lf 11611185285) (lf 11611185285)) (node (lf 14966972615) (lf 104463537258516) (lf 14966972615) (lf 14966972615)) (lf 17114783975) (lf 1026904284635299864)))) (node (node (node (node (lf 1204359) (lf 819738698957897752) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 8486367065097252634678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510599237781) (lf 1261594) (lf 121510599237781) (lf 121510599237781)) (lf 1720444884563509310)) (node (node (lf 1302673) (lf 1144013269854748700) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 1144019866924679232) (lf 16174686383) (lf 16174686383)) (node (lf 69825498701915) (lf 1605700) (lf 69825498701915) (lf 69825498701915)) (lf 3342663)) (node (node (lf 100615582834835) (lf 1144037459110920220) (lf 100615582834835) (lf 100615582834835)) (node (lf 96111964126363120197550110) (lf 8486529206778466173004) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 108202919607636519910162470) (lf 9328607239)) (node (node (lf 12819095703) (lf 819754092120686644) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745223) (lf 107761266884616) (lf 57730333745223) (lf 57730333745223)) (lf 140203907735759) (lf 105562444988480))) (node (node (node (lf 4630683653) (lf 981868287690866712) (lf 4630683653) (lf 4630683653)) (node (lf 127555161325704) (lf 9150593966940080570422) (lf 127555161325704) (lf 127555161325704)) (node (lf 14161600663) (lf 118757993938976) (lf 14161600663) (lf 14161600663)) (lf 3547567)) (node (node (lf 3288473613) (lf 125351036928028) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 8486529200181396406336) (lf 3959873587) (lf 3959873587)) (node (lf 53332690018337) (lf 108864402407486) (lf 53332690018337) (lf 53332690018337)) (lf 3440987)) (node (node (lf 48929945329673) (lf 8412526040109193527340) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691323553) (lf 1035951066711900256) (lf 106115691323553) (lf 106115691323553)) (lf 9076870068535266394278) (lf 98965375057948)) (node (node (lf 123708011454609) (lf 7527136372163099492404) (lf 123708011454609) (lf 123708011454609)) (node (lf 8043708269824413548682) (lf 84671790792716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1085498367919587504) (lf 9329000520))) (node (node (node (lf 1122439) (lf 9150593950447406153752) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 119852807815226) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769417) (lf 118758396592166) (lf 66526963769417) (lf 66526963769417)) (lf 3162391)) (node (node (lf 12013707411) (lf 112155286896668) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 116555346772040) (lf 1499191) (lf 1499191)) (node (lf 7181492323) (lf 130857453863016) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 972865490711134356) (lf 1026915279751823404) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8338874188302428700867) (lf 1144050653250650218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132506789404901) (lf 136348770959388)) (node (node (lf 12013887651) (lf 1144013269854912564) (lf 12013887651) (lf 12013887651)) (node (lf 1062962225558880396) (lf 118756651761676) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 135255098540210) (lf 1117018061242564708))) (node (node (node (lf 1155211) (lf 1080958476085461020) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1080989262411497530) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275482) (lf 108863060230186) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867)) (node (node (lf 117108257235091) (lf 1117004865827602460) (lf 117108257235091) (lf 117108257235091)) (node (lf 532539) (lf 1035953265466703944) (lf 532539) (lf 532539)) (lf 130307766132901) (lf 3252619)) (node (node (lf 18143888187405) (lf 94565114118188) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284410613892) (lf 6272631650169745866760) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175177901) (lf 1026919680415924276)) (node (node (lf 15369281669) (lf 8486529193584326639668) (lf 15369281669) (lf 15369281669)) (node (lf 6107603027) (lf 111060607123476) (lf 6107603027) (lf 6107603027)) (lf 16577781943) (lf 1116976278524887064)))) (node (node (node (node (lf 1335435) (lf 83567716024344) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 918834384642572342) (lf 11879637129) (lf 11879637129)) (node (lf 990910679573217428) (lf 91270202834976) (lf 990910679573217428) (lf 990910679573217428)) (lf 140204243271870)) (node (node (lf 1433739) (lf 954863182198259740) (lf 1433739) (lf 1433739)) (node (lf 16174686381) (lf 8265096213702441074752) (lf 16174686381) (lf 16174686381)) (node (lf 15101321423) (lf 127556637229126) (lf 15101321423) (lf 15101321423)) (lf 3195211)) (node (node (lf 12282159251) (lf 1144039658134208540) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117039) (lf 8412724220483030745172) (lf 140200686117039) (lf 140200686117039)) (lf 128108608643239) (lf 954846692946640920)) (node (node (lf 53328528793625) (lf 864790088797077556) (lf 53328528793625) (lf 53328528793625)) (node (lf 48933166948361) (lf 7969885227341442498568) (lf 48933166948361) (lf 48933166948361)) (lf 1144046262788341966) (lf 1116998270033264704))) (node (node (node (lf 13221568645) (lf 1143997876692123672) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 9372026953419035902006) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 999917878626533526) (lf 93469494558756) (lf 999917878626533526) (lf 999917878626533526)) (lf 3227913)) (node (node (lf 9731940489) (lf 136347495383068) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 9372062987713613070400) (lf 12282388643) (lf 12282388643)) (node (lf 123710025212121) (lf 7969885260326791331908) (lf 123710025212121) (lf 123710025212121)) (lf 3408225)) (node (node (lf 88520954929301) (lf 9371756731943835041836) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115624206496) (lf 9372026976508780085344) (lf 106115624206496) (lf 106115624206496)) (lf 9076870067985174806694) (lf 105557411463175)) (node (node (lf 1008911880453079184) (lf 8486367063997741006900) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 981897982089117834) (lf 87970325725196) (lf 981897982089117834) (lf 981897982089117834)) (lf 974947) (lf 139647037456456))) (node (node (node (lf 1122313) (lf 810742494416699420) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 7114129466) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101272277) (lf 108862791794726) (lf 15101272277) (lf 15101272277)) (lf 3490073)) (node (node (lf 12013756563) (lf 125351037042716) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 1008926169741606984) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15504007363) (lf 3285391)) (node (node (lf 1269787) (lf 1116987273641410604) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 6493884492663606050824) (lf 55530505183301) (lf 55530505183301)) (lf 16175145191) (lf 94567328710700)) (node (node (lf 10773132750418740527108) (lf 8412634130898297126964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5302214727) (lf 127552744914956) (lf 5302214727) (lf 5302214727)) (lf 8121147447) (lf 774702701744455704))) (node (node (node (lf 1155085) (lf 98959939239964) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 139646433312826) (lf 11745452199) (lf 11745452199)) (node (lf 999920078253867162) (lf 1441840) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391797)) (node (node (lf 117110136316053) (lf 1035944469373550620) (lf 117110136316053) (lf 117110136316053)) (node (lf 532533) (lf 1144039658134208584) (lf 532533) (lf 532533)) (lf 1044961022799544484) (lf 3449251)) (node (node (lf 4228128799) (lf 8855392013067104190508) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (lf 1080994217999302828) (lf 1144014370239397942)) (node (node (lf 125906229436549) (lf 9371981916323250487348) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295916739) (lf 104463671476246) (lf 14295916739) (lf 14295916739)) (lf 206716307161192) (lf 774702703623634968))))) (node (node (node (node (node (lf 548899) (lf 7084360455804573614104) (lf 548899) (lf 548899)) (node (lf 10847144912192639614982) (lf 1026920777309962294) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698569923) (lf 122055857782806) (lf 14698569923) (lf 14698569923)) (lf 16712007896)) (node (node (lf 112711552835717) (lf 981883680853491740) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 981890277923422272) (lf 16040583343) (lf 16040583343)) (node (lf 14832853205) (lf 108863462883376) (lf 14832853205) (lf 14832853205)) (lf 3522871)) (node (node (lf 954862087049461892) (lf 1117012562409111580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 368669) (lf 131948912394312) (lf 368669) (lf 368669)) (lf 61029942616135) (lf 3219847)) (node (node (lf 10805829787) (lf 8855446056262632734764) (lf 10805829787) (lf 10805829787)) (node (lf 127007486173379) (lf 108860778528776) (lf 127007486173379) (lf 127007486173379)) (lf 62129856929839) (lf 123154631229498))) (node (node (node (lf 7158066364012550996100) (lf 7822284261949826400280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 100062672257078) (lf 15637717129) (lf 15637717129)) (node (lf 14564352151) (lf 111061412429856) (lf 14564352151) (lf 14564352151)) (lf 3227907)) (node (node (lf 1433759) (lf 1080963973643681820) (lf 1433759) (lf 1433759)) (node (lf 16174817457) (lf 9371900858127027437632) (lf 16174817457) (lf 16174817457)) (node (lf 14967070927) (lf 1818718) (lf 14967070927) (lf 14967070927)) (lf 3391829)) (node (node (lf 13745439023113) (lf 1144046255204073500) (lf 13745439023113) (lf 13745439023113)) (node (lf 1144019871287656622) (lf 9371972926716181774420) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 131407143526599) (lf 1035911486239457304)) (node (node (lf 53330676293657) (lf 1026919677798334516) (lf 53330676293657) (lf 53330676293657)) (node (lf 99135754527523827993837576) (lf 127552476479496) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1974385) (lf 116553870278667))) (node (node (node (lf 13221666949) (lf 8486457120597125791768) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1008911876090232890) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 8560081973902582349860) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 11879587985) (lf 1008911876090232860) (lf 11879587985) (lf 11879587985)) (node (lf 3557072917) (lf 112157300195400) (lf 3557072917) (lf 3557072917)) (node (lf 1013431976714764448) (lf 8560262135479863541828) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375461)) (node (node (lf 119307280507017) (lf 8855256905078282829868) (lf 119307280507017) (lf 119307280507017)) (node (lf 13624713411) (lf 1117018059967381604) (lf 13624713411) (lf 13624713411)) (lf 66528037642343) (lf 116553869918219)) (node (node (lf 11208532131) (lf 954862082686779444) (lf 11208532131) (lf 11208532131)) (node (lf 182524098150412) (lf 93467883945996) (lf 182524098150412) (lf 182524098150412)) (lf 1666396739890462770) (lf 981901276328181844))) (node (node (node (lf 10268844169) (lf 918828887084204060) (lf 10268844169) (lf 10268844169)) (node (lf 3288719403) (lf 1117004865827602490) (lf 3288719403) (lf 3288719403)) (node (lf 16711884953) (lf 8560081977201117233194) (lf 16711884953) (lf 16711884953)) (lf 3293467)) (node (node (lf 46731190542357) (lf 139646433034268) (lf 46731190542357) (lf 46731190542357)) (node (lf 855784546461073558) (lf 1117012562409111624) (lf 855784546461073558) (lf 855784546461073558)) (lf 1603338648727339044) (lf 3482023)) (node (node (lf 86871821664394) (lf 9371810775139363586092) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311491) (lf 82472499068936) (lf 125907840311491) (lf 125907840311491)) (lf 1117024664621465828) (lf 819754097556504628)) (node (node (lf 125905692565667) (lf 8486457135990288580660) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 7010483405318030360596) (lf 13893198023) (lf 13893198023)) (lf 16712130791) (lf 83567715778584)))) (node (node (node (node (lf 1204357) (lf 8486313005409049673752) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 864791188845625398) (lf 15503581351) (lf 15503581351)) (node (lf 1531270608053633044) (lf 90170288537626) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 69826438225983)) (node (node (lf 81605370723245044590002182) (lf 98963160465436) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 105560230395968) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14832804045) (lf 127556100358206) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 10256524826167014998022) (lf 123152416636956) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356211759) (lf 1144046255204073544) (lf 35738356211759) (lf 35738356211759)) (lf 65427854647335) (lf 3408255)) (node (node (lf 10671579287) (lf 8855464070661142249516) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 127552476479496) (lf 48933166964805) (lf 48933166964805)) (lf 140203907735783) (lf 136348770959418))) (node (node (node (lf 4630585349) (lf 9150449835259330035736) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881714614408) (lf 8265096208204882935862) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16577667271) (lf 127554087092256) (lf 16577667271) (lf 16577667271)) (lf 3449251)) (node (node (lf 1187857) (lf 112155286781980) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8412724209487914467392) (lf 1466419) (lf 1466419)) (node (lf 17114587295) (lf 127558247841886) (lf 17114587295) (lf 17114587295)) (lf 3539285)) (node (node (lf 48929945346057) (lf 7527082324569524437036) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 9150621008329054142554) (lf 1581121) (lf 1581121)) (lf 131407143297191) (lf 1143997877296545816)) (node (node (lf 123708011454623) (lf 1116991671687921716) (lf 123708011454623) (lf 123708011454623)) (node (lf 120410416455883) (lf 7010429357724455305228) (lf 120410416455883) (lf 120410416455883)) (lf 132507192107241) (lf 125353654517832))) (node (node (node (lf 188423) (lf 9150566928849641881624) (lf 188423) (lf 188423)) (node (lf 3020251173) (lf 1116998268757737530) (lf 3020251173) (lf 3020251173)) (node (lf 66526426865737) (lf 107763280150566) (lf 66526426865737) (lf 66526426865737)) (lf 3195157)) (node (node (lf 1812127763) (lf 1080969471201902620) (lf 1812127763) (lf 1812127763)) (node (lf 12148162708) (lf 1008922871206674504) (lf 12148162708) (lf 12148162708)) (node (lf 1859683) (lf 118760812511306) (lf 1859683) (lf 1859683)) (lf 3506533)) (node (node (lf 119307817394313) (lf 918828887084318764) (lf 119307817394313) (lf 119307817394313)) (node (lf 14161600707) (lf 9150666050922397696102) (lf 14161600707) (lf 14161600707)) (lf 62129454227529) (lf 123154631229468)) (node (node (lf 11476983971) (lf 1035926877187407924) (lf 11476983971) (lf 11476983971)) (node (lf 130305886822541) (lf 8560081960708442816524) (lf 130305886822541) (lf 130305886822541)) (lf 1859795) (lf 1117015861950873696))) (node (node (node (lf 221195) (lf 1026915279751708700) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1080983764853276730) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 130853293113386) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 83418980732527781374738436) (lf 1026932871938015260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974220062870) (lf 1080987063388209224) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 128108474425509) (lf 3424627)) (node (node (lf 18143888236557) (lf 1008900880974020652) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 87970057289736) (lf 125907840311429) (lf 125907840311429)) (lf 1630361895557480490) (lf 918833289358835764)) (node (node (lf 15369347237) (lf 8412724202890844700724) (lf 15369347237) (lf 15369347237)) (node (lf 16040714439) (lf 1212436) (lf 16040714439) (lf 16040714439)) (lf 2089207) (lf 1035911484024258584)))) (node (node (node (node (lf 1335431) (lf 7084369463003828371480) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 864791191127326774) (lf 11879637157) (lf 11879637157)) (node (lf 119311307415701) (lf 118757591285786) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884026638398)) (node (node (lf 1433745) (lf 100059450884124) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 7822338327135587500096) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701903) (lf 118760409858116) (lf 69825498701903) (lf 69825498701903)) (lf 3375433)) (node (node (lf 100615985504407) (lf 1035953265466703900) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115691372719) (lf 9150611993433217990732) (lf 106115691372719) (lf 106115691372719)) (lf 108203214755541699262988326) (lf 83572212072472)) (node (node (lf 14966579351) (lf 7084369478396991160372) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 7969876220142187741192) (lf 48933166964745) (lf 48933166964745)) (lf 140203907735727) (lf 1026926274868150279))) (node (node (node (lf 9463472261) (lf 1008889885857742872) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8486529194683838267446) (lf 1400875) (lf 1400875)) (node (lf 14966907031) (lf 127554087092256) (lf 14966907031) (lf 14966907031)) (lf 3383707)) (node (node (lf 2214731785) (lf 126450682773532) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 8855464081656258527296) (lf 12282405043) (lf 12282405043)) (node (lf 193520556818520) (lf 118760007204926) (lf 193520556818520) (lf 193520556818520)) (lf 3473755)) (node (node (lf 48930482233353) (lf 8486313016404165951532) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115624206496) (lf 8855473106447699329120) (lf 106115624206496) (lf 106115624206496)) (lf 8781695141208057757862) (lf 100064886702108)) (node (node (lf 864779649745617040) (lf 7822284277342989189172) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 927853687049044106) (lf 7010456379322219577356) (lf 927853687049044106) (lf 927853687049044106)) (lf 132507124990128) (lf 131950724382792))) (node (node (node (lf 1237127) (lf 9371954879332323426328) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 123151745351738) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287234073) (lf 127554489745446) (lf 53332287234073) (lf 53332287234073)) (lf 3211543)) (node (node (lf 14161191059) (lf 116553870278684) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1080980466318344264) (lf 34638307581975) (lf 34638307581975)) (lf 15504023779) (lf 3391851)) (node (node (lf 972861642219094152) (lf 1035922479140782124) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 9372063014101892137072) (lf 1613893) (lf 1613893)) (lf 136904835916005) (lf 139647305891868)) (node (node (lf 15235113123) (lf 7822338320538517733428) (lf 15235113123) (lf 15235113123)) (node (lf 1062970472097464460) (lf 127552744914956) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023543) (lf 136348770959466))) (node (node (node (lf 1269899) (lf 1116987273641295900) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1144039658134208570) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224209946) (lf 118758665027626) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178801)) (node (node (lf 117110136283283) (lf 1144026463994478620) (lf 117110136283283) (lf 117110136283283)) (node (lf 483381) (lf 125351439925320) (lf 483381) (lf 483381)) (lf 128108474179749) (lf 3375481)) (node (node (lf 2214830101) (lf 1080958476085690412) (lf 2214830101) (lf 2214830101)) (node (lf 1026932878448541828) (lf 6493992579054663139336) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15906676941) (lf 100064886734902)) (node (node (lf 99517413499013) (lf 8855464075059188760628) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107586579) (lf 127553281785876) (lf 6107586579) (lf 6107586579)) (lf 2023607) (lf 1143997876691763224)))) (node (node (node (node (lf 1597579) (lf 954846689523875864) (lf 1597579) (lf 1597579)) (node (lf 15637815463) (lf 954863182198407222) (lf 15637815463) (lf 15637815463)) (node (lf 972894631594852500) (lf 96767761055776) (lf 972894631594852500) (lf 972894631594852500)) (lf 140204243140798)) (node (node (lf 1695883) (lf 1008906378532012060) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 8412670166292385923136) (lf 106114751766673) (lf 106114751766673)) (node (lf 17114603743) (lf 130855172161606) (lf 17114603743) (lf 17114603743)) (lf 3391821)) (node (node (lf 12282224791) (lf 126450951569436) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117023) (lf 9150593983432754987092) (lf 140200686117023) (lf 140200686117023)) (lf 135805726957799) (lf 981868290979348504)) (node (node (lf 35736342732825) (lf 98960878813236) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259970569) (lf 8560181037701221892104) (lf 57729259970569) (lf 57729259970569)) (lf 1144046262788341934) (lf 1144019867797536832))) (node (node (node (lf 10000375941) (lf 9150503878454858579992) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 9372062982216054931510) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1108007568621060246) (lf 7969759141945038684196) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3260681)) (node (node (lf 10805715085) (lf 139646432919580) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 954875276826345544) (lf 12282388627) (lf 12282388627)) (node (lf 123710025212065) (lf 8560181070686570725444) (lf 123710025212065) (lf 123710025212065)) (lf 3440993)) (node (node (lf 84122774184073) (lf 819749694074175532) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953452704) (lf 9372063005305799114848) (lf 12953452704) (lf 12953452704)) (lf 1908841) (lf 105562444922908)) (node (node (lf 1008911880453030032) (lf 8855301945472603127860) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1679437) (lf 90169349013516) (lf 1679437) (lf 1679437)) (lf 974931) (lf 139647305891912))) (node (node (node (lf 9739988966106397196292) (lf 819749693805658140) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693907620) (lf 131948912115770) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16711885013) (lf 111061815083046) (lf 16711885013) (lf 16711885013)) (lf 3522841)) (node (node (lf 14161240211) (lf 126450682888220) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 1026940568519524424) (lf 105015642841255) (lf 105015642841255)) (lf 15504007331) (lf 3375473)) (node (node (lf 50029859676187) (lf 1144008871808286764) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042054213) (lf 76974940848136) (lf 55531042054213) (lf 55531042054213)) (lf 16712016103) (lf 1026915282369413164)) (node (node (lf 10773348927598900822020) (lf 8855355988668131672116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731147) (lf 82473304375316) (lf 7449731147) (lf 7449731147)) (lf 8523800679) (lf 810731499300290584))) (node (node (node (lf 42334217805837) (lf 864790088797028380) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 1117024657037197370) (lf 12819226795) (lf 12819226795)) (node (lf 999920078253801626) (lf 118759067680816) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473717)) (node (node (lf 117110136283269) (lf 1080980466318344220) (lf 117110136283269) (lf 117110136283269)) (node (lf 532525) (lf 126450951569480) (lf 532525) (lf 532525)) (lf 1062975421309026468) (lf 3473785)) (node (node (lf 6375612447) (lf 9150539918246993887276) (lf 6375612447) (lf 6375612447)) (node (lf 12027628456416746422278) (lf 93467615510536) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1957999) (lf 105562444922938)) (node (node (lf 8412526040113556504708) (lf 9150666023434607001652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916691) (lf 107762206408726) (lf 14295916691) (lf 14295916691)) (lf 206716307161176) (lf 7822194189957278826520))))))
set_option maxRecDepth 524288 in
private def p22166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34060cc8d009b3f03140344d9d8206042406a82cc9b3701241ba466b8c8219aa6ccc6ef06f134061438d009b2f020407686510c85196632c80ec9b2b123c20e4d93868a0dd26c8c02506ed196632a864c809f013c32c81648e0f1c1c1924d67891e182a686c3ef03f91c3601d80688e130c9c19285ef0e0f0a1c30d47058bde186a37ec0d102411bd601080db059e07fa379c4f706f11ac635884728de30d141bc46ef86960d242ea46e78bde127c30d46d384d2192605a803304aa1922177c5f705e10b9e17385cd05dd19260368d66887b00e4034438384d219221c0c43d087d08ee038823a80c314fc686404d809a018202fc04d00bd058e037816282cb01bc0b2405380a60e02040c06d01010dfe029837e840f014c1c1410f80a2081a027c04f021d044602781108227013c089410d809e0432041c06d01050eb603983ac8d971bf437746c38dfa1b4a34fc6fd0d951a36384869e8c4f1bd431346518dea1942047c705011d188e38286228d031a34340465f8d1a197a360c6c30d811ab636186ac8db71b9c36d46d58dce1b52351c6e70d451a6e373869a8d9b1b9c366462d8e1a18b2368c70d0da1189638386248cdb1c1c33645c78de6171a375c6f10b8d18b637585c6801318b4004462b8c560022313c6270011189631280088c47188c004426f80a209ba6b1c0cf009e358a6a0c5e91a81347603c8d1c847b01e411e4d15808a34521dbc07b076d0eee03d83ba842b016410a424580f2091211fc079047d090603c8240848701e4121438d80b60e32090c0570241022e03a808a811301d4044408d80ea02320b3c07702cd05a603b81689b1f00f467e4cd780b2335a339c5770c1504f60c48057027a19ca6b7c0b91add352e2bd825e8d1300dc02a8d4a8ce3063426081b8862b12c4138c4010901080e138805103060c5410186710dea1a22330c7050cc13636011800f06f1362e0c480ac840b01441024d8985f222aa034c05500d1361e44b831111551b7614a80ac8ca71b74329469d89821102325c64b0c711926026864884df09bc10146918d221c1c34e43b980f60ee2685c0c703710ef603d83bc8c930a3c6858202811f192404746ed8e121bb42e346b9809a1ae218ac2f3062918f631e867a8d7300b402f46598cb2198a33ac6b90ce91a5613d85a484af072412b468b8d161a526c2c27b0b6509f603c827c84af01e412b824284770bcc11d4d8384f20caa6b5c0710475191e33a86b90c8d096e03a80c104b635aa13ec1cf04fa09126c0c445028a10ea69dc3f508a634ea6bfc5d90bf91ace38486b28df71bf437d46a78e121a9a6bec21705d135ee05f8d648e171c3438586149af30fc42584d69817a35a26a7c0950136353a6bbc0c3036d35d637a86708c7b1bd431e4d6f80a235ba6b9ca7905ee27ea6b8c0a9065935be015805e8c831c1c3204d6d99be1b1a6acc5c71ab21b1a6b5c041011135a603a803701111a4e37a86929a0b00e46824d6781020a2c32087070cf1196637a86589acb01d46a746558e0a1952332c6dd0cc93576196818b067d19be6ae866e9ac706040864d6185060bb26afc26104ca01e413f81c904891a3e05f833e8c971c143474629811e192c314869306fd354619a832a8cd302ec0d4808f1aa219a2339c0d10241196e32d86dd0ce5357638286389ab706a4076866b0c9f1c1c3274d598e1a1baa6abc0bb0ced354e03c8d529aab344c22246d78e121b5a6a9c27f048105ae03b816a84070714101416b81b205aa33bc28b011e19dc6a8c7050c91353e01f80889a9b025c19646e58e2616ac318c6310dc9352e05e80689a9317643098ce10bf5351e0f982cc9a8b01dc0b54ce5887e11041f681fc8653176467243278652029c1934d43854e16ea68dc58f0c391a1e22a85531a3518d631a86869a83117c3024d3f83a2074c2ea42d984020b6269ec2fb10dd34ee20686338d5a17fc31987009a73349431bc6370e1534de0d084b89a6b046c17646158bb21852699c6f90cfb1c2433e46378c6e1bdc2ff4d31856e0b3a697c96305ea2552696c5eb0c0934ae2b286029a5317642ff4d27839a009a692c5e10c291a0e38686828ddf1bbc2e346a98dfa1aa232ec6330cb9348e35286b18e1a1ac2342c16110dd18be317868505b5348668f85d4852f0aac14b80ac9a3f008401184e0847b09fc11e4d1d84fa08fa68dc5fb096e1afe37d86fd0d7d3466007802306e9345e24581bb0372062c19c4d158596035408043b5869a0ed2689c07b07ce0d341de4d1181a20402687c51b0ba934365d28ba7072a2e6a685c66f0e0a19da684c099015206e2683c05b0be60e32682c055018605240344d03813e029401341cd839607342ea443d8be610f402d83e7071934061f880ac99ff17242e7843e8287030c0c48143037133f60618055029e01a267dc14b08d933e609e83db81a2040a0dfc48d07b506ee0df8095037533de2bd860a99eb17943024cf3814e06f2678c0c705590ed603d83e70769110e22185cb087933be0f9850083fb016c1a2838c83d3100c20285d3059a07f40f4802699db177422c85fe99d717f42738ce98df21b2638486c899cf174c2e5821105d911e61d5847899cb17f4671c61319c31bdc66fc70d0e1533762ee85fe99b7336c17a83011175336e46782fb149933661fe83ff004d335e0e7827d0429) (ReplayFast.packedGroup 6 0xb4a5bcc339051216aa3b4cb79189e0e4c628473b8d3e1b8a39bc7330e6e07ac3b483050e751cde399807500f21cda672cce50e65346e03a80790af207e41314ce580ea01e414c8c8183d60972613c1eb05a511ae23586048e671ccc3ac83070e75302e6368bd7049a32025f3c5ed1a352f8e12a8bc6975f12245d74bbb8bd234aa5dbc5e70c052ebe03d8075003e00345d7837907a52ebe03d80750aee0f5a3e5c4631bf11cce17c87328f8f06cc0aa479f83660cfa2e3c5c70f3b1ab420547858ae2182a3bfcbe517c205bc5d6473385f61cca3bec1ef04b91de603a807905421c423bbc60904c11d9e245845d1bc51d3e18983288e9701ec03a83d68e93134c273473f8ba20b4239ac3f50819051603d8077090e0512357c4d304720eac2b746818d021aba0a2c3fb090101ae04d806b028a006c090830f0e691cde14c825c8a3314642ea473585f61d5238ac16118251c462ba82608c5318a43be830d0ef118a618583130f3d10ce304807900ea18a20a2c14500d61f2c219860900ea01e417c86290e6518d603d80770c5f100425484828c530a64130461583d6098a219c2fb00d50b6e3148714828b006c04d81210c2a10b42198141088e01ac0858711028a1cdc16d83090626187c3ab414580d6006c04d81210c2a050431781450c691c4615782b505660b3c3b3462f8f3a18ba16dc5dd05b51c0e0d98bb68c5318a45f38171177518be03582fb0e951856035873f0136006c035812102161c0c0d984c7176e124c3e382fb0bba0ad43ab83130c2a18bc38847158e2a302a381c73500d6042c6f182fb0e6e1d3c3a4844b0e060c243bb47038bba0ad416d463582c201d403b8c09176a05d45f042db85b617fc31a87028ee3088c19f47358136006c3ce806b0242027409e8baf065a2edc3b8873501c61dfc3c282fb0e9d1e1622582fb0e911dfe3e382fb0e920fd471a47718e960bdc3b880fd0f0a1dfa5dbc49f098d2ebe09e833b0f951cd607e82fb05ee1cd23e5c73f00d51f1e17d87368e7f0bec17a873e88eb125423a479d80f601dc13847858f8e112c3e5477780f201dc60b8c6b05e63232348c2f50f3901ae39d87770036026c090810b00d60c3c3c785dd0d22111c0a081450bfe1bdc34187851c060b6a3c2c2af05620b3c3b4469180d61a441838e110eb11dfe03a8077182e2f540b78c2a8d23026c00d812100d60c3c3c7807500ee06cc09e87870d2211543c1471597c605d45db462982da05bc5d7406b8036026c090806b0f1e0c3e2f484670c09057e24a878480d71dfc3bb801b0136048404e832500f601d403b830f19ca01ac0af840109060c442548790861f1dfc3bb809b013a0c94048807500ee04f40de8da50f220c446098bd102e22fb2035c07519ca057c185806b0f09057e5e8816f184101ae672815f0e2a01ec03a806b061e0c443c88da50f0e068c5dc8c2702e211c45f28c2d027e050421b8b6f18563094058845506860f743144ce580ee302460981a306160c443c38da50f211a465f88c1702e22f521d6c11b07f2339420d41d583aa075c2ea420787ba0d0c10386910759188e02881c10c45394607c82d29c9f177c3094e4d818e392e0c580ac9c93031c0c680ac9c8f15442a68b009c8b0bfc55b4e438a8e152c2a18af88e171c2c37b4e4187ea11d271fc54d09d638f667485fc9c63015c71844e989a613a271dc5dd0bf5371e6e3856c9c7316ac71bc6310dfd38d666e8e338df21a9c2064e3180b6110a6b5c3ef0c35149e21483510c36149c1c64647849a02043238d6a9c5f0a0c1924e2d85860b02715c07904fe02b2714c2790649389e02480269c4b1374711c5f50ba90a7e14f857b010a0982700c3e71c0134e61898d389c4309e41964e1f99be184270ec9b10606257a70dc1b31c33122c2664e179c2e0bd417d82f903d6218a70bce1711560bfc0f588609c2f0c0418381eb1295385645883011489384e26884e69c230a6419f4e0f83d60b32706c0fd059d382e245860a9c13122c20d4e07880211f2084c0d302cd0416084800f020938162c186129c070c2419d4e01869a0e326ffc4e51bfb1a7c36c437b8ae216ea1b9c37300260dea6fdc5d109fd37e62f486049bef125425c4df5890e0fec20e4df38d4e1b2427285c3081537c61fd84209bdf07e41684ded823637ae2fb84449bd317dc1754de787f2107a6f2c1f305a50d262e784fb09f201241a483749bc70fe420e4de1856e0b426efc36b09fd37762fb811b05d5376e35e84b69bb317dc08d8461087d375e26d80269bab0a9c19f4dd389b613640134dd187f611ea2cbc5970159373e14385a09b9b11742624dcb854216da1e2c1c9047d01b6039806d0789372603980711b85371e37d86d89b8b0a6419c4dc389a615ba1efc07307be023a6e0c075017e02b2335c489090106a60d4866b010136fe021808a837f0ee41de8347037d192e325804c806f00dc04544a7894e36f6200847a9b77063c06c81669b7303740b34db78802121424c847a9b6b034c6d9c18702cd14b6293852d0ba9196e27085d484df0d441a785d4821b0b5c065826f0cb604326d8c6ef06e936be24f84c49b5b0fe420d4dab8b2a186a6d4c2b7059935960608d649b4f015c0ca80ac9b4b17bc24f861e832f065c0904d8b80ae362a014c0b10052017a6d1c5730c153686179818302c5)) (q (ReplayFast.packedGroup 6 0x71c10a43cf8b3a02ac2cf43c98086022212cc03d00d108162ed84d11cd217f20efc4b30bf906a6286820481e3123c21040ef891a182a052c3f50815028631b8610812702cc0d4404f88e2013a039c19b0975006602b805b088602940508df51d0a12c200bc0170032015402b80730d762d9a039c0170032049c393407181421caa00cc05500322e22025c469036d00663b9805b0846012c0588bd300320f3c04940198032002c1e686248097005c015805f03be0e64654863b0e42012c00b80571806032c32786410056028400c8015001601cc1ba809308122f4c077807080e7028400a83bf07922f4c041817100e3059c60a404b802e077c02b8c030196016462987730c76193c31c802b009600640058ca100e60d0c3118071189631a435c84f70812104c1bb80f1058609646ed83d68127024c005808a8c4b104c1ba42598126002c12c808880e301c40e2862481df00c40b880ee973f12346d14b9989f22e4e2e78420970f3a4c2364017802e1c9a5c2ce370b51005e00b872096f7117408147d18dfe1802287c5890a21005e3e88017082e2fba00bc50f00b61c9c64d800b0fa2104c00b849300b6015c00a839917de32a408386b9059a2d862e985cd08890e5e5c3839d19250e3e1cb838f17091f4600b84931c610e561ca839b17251dce02d872719360e5c65246f38de632f41d08cbe8de70e741cf8ccc8cf30e4c1cc8397198d12f61cb839919a1005e5f78017097a1c9c0ef8393072e1bcc33c8cc08de71c9c0ef84bd072e0e641c98cd11982182c74484f30ee61bca1d6c5f707591f3e3858d7e8cf300640058419091a0dd2336c66d0cf11f365cf838f17311f262ba860a8ee7300473a8566897b12f4393467397420f045b044bd897a0d5c39044bd802e329c25e867308d2143c64a467397de19cc64a46f38032002c1bc857706e919ce20b8e2c8a1f006400583790ce60dd200bcbef002e028c3e781df0a1e111c3b987cd0a96176c2fd86f90d4e1c9c1c986f3088e118420887c88ee72fbc0ef850f0e4e0e64654801900161c8420b8e908e43016c211450f83be005c3b9872107320e5c3e880590a1e3182390c773002e028c3e7805516f630043e6854b0e422ea25bdc77303be005c02c80550a7e1c845bd850f0fa330043e6450f81461f3c287850d0bf63a1437b8e1f0fa11dce00b80a30f9e01543e4844f174a005c05187cf0f92113c0ef839307321f2474a8600885714fc215474d891e36b2390c01701461f3c5f7845b0e4203f43a683050ee53a5e66483a119953a5637c86a708213a4e24783f908413a462ac8378896718b437b40178966005a747c39117293a3626b84fa9ce7173c2e48440802f005c3934e2d802a002c0814c018be639ca29dc393198914de29d85c90a6d2ffe2478de2802f2fbc00b8bff02961bca5ffcca500b61cb61cb8c9a8de7028c02d86f2802f028c02b80170246115c60083930e5a11b420b8bff0256308a396cc05025630aa00bc0a300ae015400b81590e5a115465240178146016c00b86f388da105c211442b88560e7c1c98c9c8857324c1cc8c988847326c089c3931929005e02c805700320054005801708c2077c1c98399194e314c6018c29192a32a42158423016e05ec1bc86b909c613b462581130ba91ae600c800b0de5077e02d8c9a822700b435c81c10c7218ec32a866d0226077c16a8e2c879f0f3c3054e8b8bb21842744c019001615cc2b883769d0f174c2224e858bde39ca741c4870c153a062b983b69cff17943014e7d8ae213e273dc2a1067d39e6244860a9cef0bdc3c04e758bd239ca146c63d051939ce02d805707f21102051c0a31bf1199e5c5812d16cd028e33380a2985b04945b3472f8e5e04ac0988bde8e5f2f940938bfa8ccf199c05081230e57024c0dc472780aa2e2235dc1271805199620a860a8ab704ac61640a38ab639c4051844708ce1c8439785df096e1aec66f86110b121594395455b9ce2111c23387270ab6155c6a086649ce317a430145eb8bd6180a6edc00b002e15dc2bd81fe9a0715cc6b340a39a82028a600c05b00ae01546008b8702563092391c57903f21c766fd82cc8ceb016402b82b705d9028e2f286030032002c2b2856306f201640518c528ccf015c02a8c03171204ac61446658e361cac39087230c8a1c72323c4d70a71028e02a8b8900b6326c05280a3192a0e4c2af87b10a1a168465546459cae376a253c05900ae0c6c173423b8bee09ba102c2730409058e681838c800b0fbc1c640038be21872000c2f3049a000c0b18001000a129a001c6670cca19d4322823b00060202253c2670c8d0ebe20183530ba906060238376819f12241d784a6809f0604067816d024a013a504c5dd093e39c466d8d33141139c66d285dd05f6229c18d8cda9cdf0fac1a983b69cdb127c6e64e6b8db61ada422ce6b108a1fb407488fa908b039407588449cd7203444580e713c939a637c86c909c9399e2c78e658bda186a731c5db0bf539861fc8e5f8bee175272ec35f1cb7134c2724d338be20c6c30f467f880211ec70084448b8b0d742a884e48b8315342e086cd09ce16f42e285fd1a660b222e0c67f0dfe0b242e085fc9c57062c7154e598bb217ea72bc4490a9e39561af8df29ca717dc21d4dff89a637fc2b54e35857603dc1684e038b0213542b54c4f81c6) (q (ReplayFast.packedGroup 6 0x39ac2b546a98d5239024d9cf251ea226ca792c2fd1e493d061b08f409f0b10fc22083ed0961338e11184fa8bff338c2ff445788ae2b627c1c57f09263c72374c6e9096d3e061f483b89eff07cc27e4f7d88061752354c6b50d520292374c6c10dd13dee2c18eec9ef317343014f778756380a7bac5630c052cee2c08b3a9ee70fa41db4f599eb238dc7314f71841614e27b7c4d709f93db62b88f088d470fd41d5844906b6102c1e186a30d553dae1ad80a485df046c1774f69802200941ba4f67807a08ba711c4d71c4511d61fa84749ecb15840fa85009d0b0d9c27f445188a220ea6e3c44b089e114c41b4b219b8e17f2228c44d08a22bc254ecb2108aa2b6a51acb2108b22132517ca35089228aa4f8ca2f153927ae2ed89fc9397272c4e989f1089227aa4e5c9cb1d0a11544e349cb9396113c4f14a2f88aa2a12425ca2f089e288a41dc855107611244254f63802e1c6a51dc5d90bba176c51d4f6189b6079427f4cb98aa6273a618ccb9096a30c2779cd1307723bcc2224f5f8aa618027aec5f50422135c2ac85349eb70fcc20d4f598b12151c2d44f57868e0eea7aacf550a9a154c57b4f55968a15445834f3f82421112447cf3f111d24e62bf85b4911f24e44474f538bea137c2ea4f51860625827a7cce90bf53d3624383fb083637d41a381809e97136c0f284fa8aab15c426b855509f13d262f985d48097132402584c49e8f121c1fd8049008a10827a2c55d0b71372e2ba8dca9c7b38f472d4f438afe1b9a7a0c79d1cb53c6e1af8e5d0f3b1e74367487f90fe24ae17e83051e3521be182886e90ff24ac43f4f3f86060c144394f3d81d2103279dc30310d93ce61b08df29e03039c4094d859b0a3c0279bc48d09892216498830711093c3e78786ce9e6b0c1c4454f338da21bda6ebc50109f60dbc6eb4f31854e0ce26c2cd850b753cbe2b085ba8d2b1a542dd4f2d889e3cae22588da9e5317d41764f278802394a792c2ff12593c8e2fb811b087d3c8615385b68dbb0aa436e4f1f8aa2397278ec5e50c353c6e181886290ff217417f887e9e0b176c7824f198afe16da263c1b3098d24ae180892a9e2f0c0c434486f860621ba49cc307127124ae183892a9e2b01040454f1385fa22224dcc30513713c462a889b29e1f1ab42084f0d86a61382785c2fd11953c2626b855509f526d6441830113693c1e2ec8f058a8617f2781c29d0b750f9e1a683e7076d3c061f585a49dff07bc12f47ab802e1eaa77ec5ef0ba921460d1819f10a13bee2f9853c9df30bec4404ee18a9a15444e849c19dc2270277bc54d0aa2238a5dbc07b004e04045db4eab9d56232235fc4b90d7e17ea77ac54d0a9e2c22734ce6905fa0bdc52047b9802e1ee23c9c0170f253bce05481209de3064419542c985fa2ae2158c2b105913bbe20180269a7703a469d4eed8bc20c4430941df89aa176c0ef4eeb8d5a1b3a0ebc1d7039213ea774c88d060226f2731c5471cc53b9e225844f15dd3b962a985fa9dc7135c771416b831e05aa771c5590a653b8618282fd11a12706449830113813b7e37c85fc9da71be430049c39da6270a76ec6d71db71b842d44ed98bbe1624308414f829e06e276bc30511cd3b5618781b89da70c1417e88d29603160c2c68b00966f160c2c68b369da303ac07487f68e4f10142ea406180c21c9a767c405023a37aa766cdf30df13b2e07580e90fc93b2618288988c6718cc2084ec788961042762c4bb0d7e1802761c70b0bfd26ae74a89aa9d830a6413244bd897a2c1a75fc55909f53af62c18d489d77224418089be9387225418089c283f70dbc0fd84fe9d731b2c36c4eb78b12393a0c3c187015937f66fe84e69d6b23942a688e29d67112422588e49d6311242258afa9c7f0d7c71f4eaf8bb233aa756c6f90bf539d64558e749d5706844154ea985f621fa753c9bb1d4b0c0444549b7936e0c1417e88c4936f221418089b69d47069c3ef49ad935a0bec4484ea18bca187a74fc2f70fc53a7614d8264934b26941828e9b85ee22ca4d2c9a505f6222274cc2f7060a22c274bc88505f6268a74ac30505ee22e2455c2fd060a0bdc455499b8bb217744cd4e759cea3a4618082f510f93a3e00b876a9d0b112422589d2935726ac17d888e9ceb21fc17d899c9cd326cc726c2f5133d34e644082fb133d000613580008a4f10bc2934baf8bc234e237ac0d10de908162a182048a1f177c28743ad828a2eba0c2c461075904360c2810c870702e41c146f387323a3a33cc6790de5391e2a18e469c8709e4726470388ca1c0a00cc767003138c62a08e1298e7117c73a4b7f98ea31cc1c98b7e9c5b15741c64e1f87720edc1fd8bb7868e10822afc55f176d000e18d80029c2b1b842d54ddb8bde18726d6c0d1001e008c1bc8bff06ed34762e88538999b174c1764cc787e2066430c84b0997f17bc20084a9087532f62548e06994f0bdc17a88069927385417a82fb118931866518cb10ad231b25d0c7e90fce113c3fa4b43891610723b9c54f0a92154c5a1472b897a2c142c08b0a897b16242c18afe80c312f40304727974e12f625e8e968e4317dc21b82ec8d7715042a7854d1605193e57d8e4315e900de05e80368c6f00e4068813f02051896433886f06c221a2311c3fb08f9167e0c981088b3b175437784b389be009a238c5210009073e0e78d1c8847) (ReplayFast.packedGroup 6 0x3c14488853f1afe244c2af8563121a242c46d84d10b122f1c14482290b561b8437186c90d861394287839317112f1e78289110a7e35fc489855f121a16242b1890b1daa35b480385ab201e21b40ed82550492222416682d306720cfc15c8d7b047a2f1a803c6df19be3adc797c30906713c16782853f0aca35fc4894f059ada38c448582a71daa3c1446d85450aa224342af89129e0b21b46bf8913200e08d46b48bd69c630a9c7974d6d9daa21b4804890d1ada244471889131e0a404a718c2a703b221b480790129adb402448681d91daa21b42c4901112162de62a08e311ada1b2418486e116f1405e2a38d7ea02b101422050099daa21b48049013921640460f9900d86062222804c55f20193b5614c900912163b540ec900f201b4034489500f8abe243419c83091ada24442b285ba9adb3adc6b68e309dab0a64132900f12260ce419f80bf03163b52803c55f200d403e804890b201b35fc805c55111b5402614c81ef04be40244898d7f0a7e13ec26b890d0a96236a804c55f0ac6401e2f5900599ae08b27fcc4d30d9a1b6c7fc84e6867b0a8419e4edd9dba15aa6a8c0491791103e286850919390b1e36486a709d60b1c2074c07831635421eec52503f90d0e1ee834306fd188e2438622971b4014178455b980e156c5c6500586123b0a801c335046539de74780171ced3ffe2008ffe8ceb17dc33a500189261c2a7ffc4a9088938de71b85fc9ffb17442e482ec9ff7121c23d4e339c6617ea7fcc6c503b208dc12f4ff78aea0a842da4ff5811609922abc4d700b601642ab4ff385120ce27f8c19906593a460ea8244852b157414a41fb8af607ea6efc5771bbd30b617e8e9087ab121461641e78af2079a1e9c3d50c120f4a7f7c29d03d608d27f6c0471a32040a2cdc5ed0b3618727f5c04706e93fa615d82ce942f06d47f1459788d22d0a2cac5950b2d22964528301142d3f9e7f1861d0c3e0cec19c8fe584f639227f1c31f063a02b2736c48b1cd91a5634a85b29fc32fc45c5812718091c2e3858e589a4b12546924fdf812e02642d14ba9814e02a42d14b9783e63efa1ecc07500f60f621c8c679172e0e445d44fdd9c020f427edc11d08822a0421f4fd9823a0bb27e0cacf1f81045608a82ec852b0a542c985b89ecb15c41b78f649faf15846a1c5711a853f5626c836909f1000605a80009fa7140427d84d906e93f462b883711ec93f362e885c905d5205618688149efb15c47974f098ac215c478484d704222af40fa8d9298cb06641954abd8bea14e2517c9cb05fa27c2425c84b145d079e26d81e709f5075e0eb8244947f28fc55e4c6388060d52622c5f71ef930fe58f85b6985b12647034bd7989a2f5c1288c6c8e5f1cbc5b78c2d16c530ee4fe854b13a92f8e1b483fd08411c9e2f98726979b318c5f18c3a979301ec7e64bc3978631945e6825118892f0e5e1824904aa2f225e1cbc3049a30fa7e7c311061a24fa72fcacf18f7100472f447f862a11fa624ca311ca509d613a823e97a331ec5e882551891063e2588e5281b3063c06c81209f9b0d1c0134fc59f8a295c2278a689f8b112c7e24b31877613641a384fe927b0be417b893c8d472cb43518b3e96370a8413246a396aa2c4458d86a31661288e13f82449097212c22a8a22973b0a1c2d24a8187da0e3251fca81061628fa5c0cb81190a0e4c643439187222e727e5c0050b71288e50f8a23089628aa505c5f5159e175222bca0b08ad3f261868a029f8f0d146f64fc588aa294a7e1c097012a0caa7e0c5f70e4d3efe27d85d10599393e4b7844b12d537b615c82bb004d2b3e15e8ace889325e44c4844912fd2c7e04b80990b492b3e15f8026943716942dc4833943620cc22c8ace9437114c22588368bff17642ff40a18bb2028241dc5bf0815115e527831314351146228883b08ae2c7a59cce3505a20ae40134af38bee101415f85d4953b2bcc522ca451539185e30b8e4f165e125459c4aa582360b9a518cded08d928be5178a3093e327c45498aa508922ac24f8c9f11513113c2258a8895e72c445968449167d2916227844b15e5208e1858822942329141898a1094170c441868a0a9f7b047c6f545e781aa035c2ea45578aae179c29c4fbb83160caa4f5c5fd1afe27aa7dcc1ef04c53ede1848e049f6b0c0c4e847fd9f6a113c22987fc9f6b25ac22d87fe9f6717cc29a4fb18882065c21d4faf89a6171251ec5d90bba28f27d6c13d08813e5e7cb89fe9f57134c2b54fa984661c341164fa78a8a2d3a7d2ca3b0bf53e8e2ee8e3c9f433e341664f9f8b0638e472c4f9986c23e627cec49f1ccd3b6e3648eda96772cec0524f9b84360bb27ccc35f159539ae2a08581049d11e673584789de73e0477944778ad639ac23b4f978a9e274a7cac5f30baa12ce26e84b29f271a942064f7189be3dc27adc3571eb53e461b284209f1f15fc30d4ec38bb23b0a3e8c7d109cd3e360f181f1004d3e2e0ec82cc9f1317dc69a4f87880638924ccc2fd13313bae2a88a8899d3163c2d947d18d9a1f42129c1f105a1093e12986e10d921b5c3a4824f0d892cf62fd8ce90e912cee77584e88d631ac43634b37966e2cec59e4645889219127a8cd6d0e9137f6181899084a7134c2d5824b04a637f4362c4d30ad9197e29f8602827704ec25d865f0d89395e2a78e571db53c9629f8e7e9c83)))) (q (q (ReplayFast.packedGroup 6 0x1d9230ac6150eea1d7c17e879a8ebf18543ba87650ef20c0c3af46158f121d9430a82f90ebd1d963b287d28f1708441194765a0762d643c58764a0772d642a7855320760be43c1503b8a9e154c3ae47d3a076153c2a885530fa540ee2a787b70a9a1eba348c29d0d210f662bb83d89f730fd4073840c8c2b01d403c85750c29390603a80790c292fae3a182fb0f050f66247836b07b11e2e17c878a828b051400d800d02052dde1d58e4108e511fe04f809b00f601dc23f478f84a209345f547558eaa0bec3c74b5d8b9a17442994b5b853a1c4603a80790e2104ae610812b17f9200618d83388a9f20042a74b598af201d403c8fb8900301d403c87330af23ee23becb5b0efa2d641248b5c8efb09341288b768d2301d403c877c8a9f20043ea87bb0a9e1f6480c86909a3b173468e5039812200340345037813a026c19546918d221e3a81ac3f908ba1102819c41706f12df62fa8b75842214e42e882e896b72d6c5ba825516f940c620084829baf15dc6eb502f8b9a0b32626c02500460b025c9c48f06d62e4c6ef44078046101c3358c4d08f540b67a78e5aa057154479750298af2182a813c2630182022a812c1eb04bd408e2548704a0430d8472d501f81861c3280ec2110acd406e29e8566a0331de4399463d8c7a0a3a087c1c1021d405e36484ea9ab335642725013829e2452808c229067d403e10a822aa01b06cc6ea4dab895a36aa805c2670b6511de1d584769ea33d447024b2189aa16042a38b20a01316042d4500785123fe27f9c5e7004d3f9618d8dc48b3f167c23d4fc19be63ab27dbc7eb05f620826c8c0111b213de606181b89ee7123c1b5841a8cdb3f04013428b863634cc001833b0672099e1f88fe483bb17bc257861e838702e413381c3005a0924145866d03b91926198826b0c913dc61fc8f3b8bee046c2204e8b892a3a2a6ecc3f91bb11ac61fa84d306c213941d586b09e5f3c7c2278f4e9e0f1d9c245845d1db7011c20d4e1587e2199a6decedb1b7a3852782c5770a013b6e0ba8e149db317cc7b886e3004d3b561e785a107e2187a75fc28104893ade108822c9c6f3f8c30f4e3186ba139270acbb902da2ed26dec171181130360ba81711819301671b85ac8ccf0a1c2d141378cce04dc0958c049b1f007c1bb423f83aa08fa688c1d5047933ae0b3816f801e05ba65bc2f712b531360c9816682df008c1bb403382de00cc041490d921a1fbc0d388ca9863239c46d849511b12f1e6188cb6956700e468847f78fee2acc41881a111a51fde3fb8915033e215a3fbc1a703461fda1a3c3471ee50f961f284b68b6b15c42da4b798a8e145a4bfc4d71d7d24be344822a8b1715d412f44978b16125c30849118366127c265490f82360562481c0fd05a523b6182892e851b02e4146804c913f1b8c5678f889007164429a48018a7e39c239dc1f31ef20b32387cded004e03cc16746e389ba0e2429c46df8be20adc6d48d310636383402282eb19f20cea1a5c57103e63d2c67784fb05a20d2c02380f3004d18362e7847d09020d4c7b946078ba6173421f45658aca200422587fe8adb25fc4c4844d1005159622c845312f50ca62c485470e9d092e2c18edb0e91076e2d4873b09c9053e46381db0dc618341258913029e0ca4488414f854e15946ea8f310c0e08d40c580c3029d0ca6486858906520a2414c886d0ada23b42bb890b121e15045e38e148adb0efc4868329053221b42d3857d0ac6180c2e68d4720190ca619c833f06123adc38983291216158c3018607046a17246c784fc8497183448681db0c12231c5bc89110b12227c2bc857710da243c47684d50dbe0a2419c83091d6e1c3c36b824b0ad91b7e2a385890b561b8436f86d719be380c76c83a90756124c6de8902913f183448688c703b6242c5bc889f12212de62ba857110da242c487858d178e1be4783460d83b61b8c463860d16f20a9c2ae8dd51e6208b40c5820f04220cb25bccb79118d2f1e36b86c5047222ca5bcc9110abe244c5bc890b0ab2236c2a98ca896f3244c44fc5d90a9a35fc37b8cdf113e21b414c83391f6e243a44fc2f911651b8e46381d90dc6242c44f890d0abe244c2ec890f09a6402c675489f8c1a2de4488857510da227c4898bc720192de62c48b788dc715e43714bc78abe0a9c6ea8f310aca180c30385cd059e052c6848b9d0b71227e2a18e130d9a1bfc78345c583560c6419b43298b12150431885a883b7231c0ed86ff0dee18c466f83290abe24342e2890b177624442a085891d6e3a6c2d545c58ac6180c2e685c91a8e171427d4329865222ca2e2c88903de3cea2dac2a70ac216d2194c5c51216231c5e38913113e0ca47188ed51221227e2e2890b0626227c6b68c4c9dab160c4874d6d83e636a22e2c5c51ad93a6e1848ff29adb22cc17c886c8b8b231c2e28911178e076c37f8299121e160c7fc4c4d9d3622222e2c1db0df21b2462688db1226157448684d10b8a23b4102835f1ace23e2626c2a7122617640ed86f719be31325e3c9130bb2076c37b8cdf0a7e2f1c485854d12220a9c626c5b50afe3cbc3094bc792262f1c7188910978f14fc2a3890d09ae13ec0f786e383e6143e806886c83b73b544368d6d1e0a244428781db122635fc80b854d121a3a3448541db8abe180c48685cd0b920b3427d88891216076c2a08c4c8a1f) (q (ReplayFast.packedGroup 6 0xc4c44c481f9346207c40249a381ca039c4d14e0987f23822770cee11f2d0c36186830b1151416e6dc8d2102cd0e062008380a0b3069c0cf88b2903f207c45880e90fc5207e07580e5103d0e061c0847a997b10042548cbd0bde36ec21f4c21956e0bd453a4bfd951e1d945854bed97da30840928bfca0af087c82ac27d04b9414e18288c2870310041c08e06a0a300dc115504f8b9a1102826c401095232f42f7861f1dfa412e0c88db8a093252433f5047956e0bf44fb4949885a36ec703483190622522822ca49060222d2821c5cd0ba63a42820cef7123526b64d682f7060a22ea81fc54d0aa63fee52c8f9185f623726b5c4ad1ad53dc62e885cd0ba6075413e8ebf0a693d4e0b48480880f03d407d802687630ec42034033816600ca000c18300013c1e2bd8e789afb0b946be4bb18be62ec270ac48f1f21186630c8e149c3704fc559458b8542162a6e8c4611ee1301e13c8c068dc717cc3714b1b8aea2c6a6dfc4871ba136ae2f78daa9a8b0fe4783473b8ac61cea234c4691c351bd600786f49a4f0af47a9434f868a0d3c2104423884608ca671c3450c12055c01e80c306ee341c05481bd067208a46714ccd817e36fa664c3f91ff63512419c0451a4d172e24684cc872f172c666438f872e0e3c4194397872e33227e0c36108963f0281ec0fd14ed0cce1998ec49d9b3b34300503b8bca34aa819ce551da53dae26b86470a660a1477f4f09841a08442d04e399c7217f277fc3f10b45320e10882e698df113c7b54bd9891637325c1cf090aa92d5e232844296ab15e414c8efe969f31bc5ec824d19052d365a68b4f0b1a2d4a5a6c5830b122d325a8cb5116ae16045aa412b82562e0a385c5f3088105f60bf817d0e150b0606d82c0a017402c2dd5025891e106a7f0c04720650e066dd83809e93135c7a4492d85ee24b27e7c44101a23ec27e4c57109f53f1e1158fa7850608527b9c2fb10c93d3e16685cd0c0911e61d584790ad53c0618d8b5a9ddf099c30f4ed18afe408a725c1b114fd391e6de88768ddb0ad43764a7f854a0cfa4ffc9ff05ee29fa717c619173b0fc45ce45b18b62182a462c0e501d22312713c25109c2347c00881009bf73f8c0ee8594894717b42518dc78b32186a133c33b0672099c30e48639b12218c17a88609b130bfc6c44dbd860e0bec4ae419380b63f1a0b4c16702d2064c23d407d80fa09345e649e78022008408149c7804200947b48dd706f1211e4e689c506c2271a407c0471b311e563ca884701ce03ac4074847908e03944f34d8b817e0232383c7070c3d35f60ca8e2e8c970c2c1898a9486870e4c32583429aeb024404d81bc9a6b035c7774ca7841a0c5c5524c6d893a132a633c1b31cf5167e2ba8e8284e3167c1384c479ba607e44bf4c41817e30ae01f808a975b0c144f94a6d83f218245368dfb05a12d263fb81bb18551dce2f982111a6a2a9408d85d30ba210fc2208fc307da06641c480ad141609e40328bad0455193e3278773169215442a58b4096931dcc5a484e30ee63e9a40cc8190aa23d3a1a9c353077530662ba8bf5854216ea5efcded05a11cfe39f84fc979f0d8427240f186da03c25e5cda9008a34c25e2c2b71bb92ec626e83890a652eb6022803b02ad2e5e15b8f8885e7323c63682f318312d8e0f58da896b70adc6d48d7d06712d6618d8da496730bd454349e9895e3ef2128c0230026040209ac13501ce03a4448413591fe03944f4412f84a22f3c5e282491795049e6018bef024e2e22094cfe102522f7c09a8b66825304bc0948b629467172c2e982ea8a830a8419c41db8a8213440ed410f80b2043a09bc13714652a9e1fc8f7294ef11846f14a6d86d20dc420c8b38947f16042a485a892ff15e427f48198aa213aa0fbc1f701fe0b4206ac2cd05a6035401f808b091e040a3c4c57903de25fa35dc2871c9519263c4881906220c4c40d425582ea1922128c25518ce0944623425584aa0934620464f8c9e391c35d8b0c821f071c029404d821e00b402645218a421682421c34508e1037e06e80df0d251a761de83b7091211f2349c52b0a6217521dac3bf076919be0638d8a8a1b0a1c23883ef003e02b2026c66f009906a602a80c50159014e3778e26800f14341f186931aea014c00381a88a3f1a7422245198a3e1462419ccc107262e92228c4511066371c22d8455108528e63f487eb08961fd2503c2cd1a62011408146178c26176430b49678aea0a74812477f9b7a1dfa4a4ca3915720c2c53b48319062284c1898a4890630c441868a06884b10bc21285d49047208c4a0894b0626259a411cfcf12920c2c4af48198f12208c4184807900e0c143f24423884608d23c4c789103128ce6158b6f025e2fea2b6c457147d15962b2856c92631dd4426488d959e37a240ac11f0fff17dc21f47ef8fde1ffc43480e910b91ffe07280e712611fbe3ff87dd01d61fe23e9cca710360bf4402479b97ea0f045d8478f9b7a2f343c78bac835b06b426547958fde23f4074888c8f13205440b47759da23c0444a476d896211fc056476586223f223afca3314da0c2c553469186020bd44564615951a0bd452d454f8a9e1d942b8853f172e153c3b286150d2221fa3aec3f91e91185680c87648a9f153c30a85510ebe1d7418187750a9e18542a8879519ca1db23bac75f05ea0bfc3ac475f96b6) (ReplayFast.packedGroup 6 0x88c19f814308810d06801815a86630ce4112822300c20c3617c8f7282eb17442e6830d06620894111821702b614e40ba8ed4866317342e983390c3210ea194c2f912e10c36055827b01b90b5e13f90428503375479881b108763404790407f88d238342e980fd00fe118420f407f81fa309c07e82d300921cdc70682bb049a01fc1408027002e0b5a140c36904ab255418388b480ff03f4169804906ae095439b8e0d0b9a11ac0ec82bb0ba60934140895d0f1a009c70a8a67117a01fc1e386a10d3e13a453d42d78f02009a140c0fd05a634c414082b3929a0c1c456428186ae076422a88190bba24fc183889684ab0954135c0fd184d0956459830712a5093615c8e0c849315dc1b5848f1731084e2c285a8841717bc831844083a70c8c0ee41d19bf63f8c6ed41cf88ca06b20c3c27d04bd04be7aa8b471dea2d4a07ac077030d037e42389e506b6277203ec07d01be084410e807d01be0d1401e82210432015421880f502ba01a404a86fc81bf00f41a2838d087210d4055809900d2046c69f821480fb00f41a28221043201540e7821d01be04bc66b8a81071a38046868fcb013e02ac0548215004207440e989c719920fe42308efd087e0cb42f4820b029231b403e836b0c9e0bcc6578c8f196231843078a7c80fb0cdc6c8803703ce01f41098985131225144a9898b0652261a109cbd117ae2d3c59b83d7166a152c5fe407d866e2f1c63e882300fa2f341248bbe8417118453b876702aa2ffc671412f81be087401e82210432015407ac34501d614c429783f908c2057407a8d3f004e2f2403c80750a9e09740978c610ec5037e0e7821d007a0d14110821900aa01a43448091012e025404c80c31a0e0e34295820b011e057421480de82bb03ac6f18bff0c123a341bb40df868a0e3406f80eb86f20dd4070c5771d19037e1a28027080a341c21f838d0a5e105c06f815d01c2410c12e80eb0426186c196421397da0b6c5e887dc81d7097418483370c4203ac3c7882281bf0d14013838d0426037c5f08bb51822302412a8c0e84270d14013838d01be0cfc3848c12839f00f40e7806900aa00f410483450422058c15f801b043a34340bd84cf080a08847e5838d150217dc1ab837d0432080402e8f231bb2111c0a6846708ca36c46f080e1019e057412682131ae60e9434c869b0d4e1bfc1358f5f165109ae0528b2f081616fc772425785ee29e2109c21313fe152c2ed83a70a2e1b4434b4213842615241d386990d2e1a9c36885150a2e16042df840b1655093612689d313a2084c4e7424d849a2b4c5758ae10d52125458282fd05ee000c520424d849a2b945868ad707ea176c2e382b314bd09361098ad915ce2bc4354849516220bf40018a928427176c7318f3316f1073e1a2803d00aa024404c8acf071a084c295817a838b0bec3c841838bee110473985d302f731143364179880e107a0bac0c7066a0ab20b8c5db164105964da82fd20a5049617d82f71125043618289f681db0fac1db40eb91a60c3445f40dd86720cfc0d886ba819b30f45e0824d1885032e2a185db205902f666e8ce11dd902d64d18cfe8167113c225896e811f015401c8ff2810732c42078c56810304d43f980eb102101be17d830712a101466de88bd05f221da020cb2d089a2cfa000cbef008236ec60a8057058634c416982cf00d60aec0008c7d04b6095c10b8bd318d2314c0188171038a014403783411f1901be066806f0c4e18ac33186531b4203b4645812300570654090400185a607ac69882cf057601040008c8b032a048409185cd0ba60b4c5f78dbb182a0334161802b1a222f4c634803102e202d41268d9680030b3c15d82d31a622fbc0208dbb182a033403782c304d6060c613802b17a600c40b880b5000231a40e783c518a6029c1408051024232ac09180ed0c9a1944330808f07be190c0b283e31942020c23783b51935010602080bd05a5010616981eb17de02cc601804118fa095c10b8c6918a60204065810d1915032e0c5833504f2301c19282b70be20bb2040c223024d01065f78bd3006202cc60182c3051201040e481cf078a08f462980a719160b5c06e8c1502e2032c19c80808197032c32c8d6281bb36e4167404197a62fbc05982c318d201040b88c151b6603741674081824635dc0934041849a02d45f780311806032c04086430ca203b4091901f024d00ae020802b011102ce5f78c0318520b0c16980b317a602f6020802b03d60222059c17b024a032c0188175016603b46ad8651065e190c6c48080805702fc6148bef017a2e24098802b018231f405782c3169a300c6dd8c15019a05b40bc80ed1ab6194c19783310c7e322c6b78d7d18a52d3605f8c2917de02f45c481310056030463e80af012a025c0bd8bef01960b0c69882cf1b7230540b68d5b065e0cc41928c8a87af2d345a842679a660c6c13343c9891a16ec1eb80c10791419e1b08f0f179d14d62e685d10a690f261eb83c907a115162a284d11c614196190859aa0c717bc1a28d6b071941861fc8a7708c2374420383450835417e3b28a62a0bb15746744d8f801a363a6c3c38d1f79358614e8f7c9263128440a477580ea0972072c7751262240407289ec950f2a1c2a88aa893472a04739409d813a2b3c6b048d39b0e0c3618689a311a535862fb8d6111193e5e04e832a9347))) (q (ReplayFast.packedGroup 6 0x90414b83ab09a611cc63886b50472250c15a85dd0d950a5e7fb82f912e907060058be7063e163c00185ed0c561ed451385dd1f822bb425182971e890026005832900121ea45668ae715c213442a185db1f822b746d581d1093e06d426588d908ca107c41a400986520e9456c8ad30a86176c004816185f2372c4b5400995aa134c1d587a30f4e15fc3288fab06b20d8c36c869f0d86384c2888513038211ac1fb80090d160dfc1f0847702c2235a235c63f16ed0e961fa83a516122c0c26983a70a7e11ac2bf850500063fdc5158979056a3ae4357446b89a60eac5bb8fab09261b646998a2b056a178c36543a789a60fd41b08e5b0c561b1c2eb85f10c5a0ad451543a5874a14fc2a18aff074e15fc7fb846a874f134c1fa847902c2237a1d2c3f50b0a0d8457f84d10bb635647e082b515da2d64513432995be2b4457d83f515ee0eac1d28af50b1e399c001864d0926289423986b50df638ec29f8ff706510e961d583f515f613542ed83a50afe000c3268a25056a1bb437586f90db615bc11c89710bf614fc7fb43a587562ddc2b584930db234cc36582b51449032e3138b390c4e13d41d283a707ea032c733849305ea2a3c1d586b108e614fc35b8ce90db615d435789608ca71abc4bc40cb86c20bd45498a8f151a032c2a189f11e8619461d58dfe874b0e94313464d9d621b9c574462789ea29645298a5514c20d841fa8a5d0756189c52d858f1cce14e424980a51a4611ca313c5430b0b17bc31545578d22290227ac00b0aae13d45608a51158e0bd45418abf07ea2b0c26987a10bca0be417b8eef12d2271467a831b088e287415a855f158a178c613862d01c63e4a2abc4f50b0a189c2ab8acd15c6134c17c82f712da272467a8e7f088e14fc833864381c6309a31fc6cb09260ad46998a1e8aaf13d4313863f0aae14542c2463f89ea161417d88e08c4f13d47c8858594ba29645298a550aaf3c941b083ab0d623e0c6ff44f589ea2b045658a5115922b1c55f8ac307ea134c2a687a105ea2a0c1458a1d0bba1bb476f428b80160a2a0efc2b503bd13d628b83730aae16147c884f505ea189c548462b87560d84315462795ca0be417b82fb12ee2744310863e89eb161427a83730aae16147c882f50c4e0be417b82fb0c7e14fc2a68ee10b8e25e231fc3610bda23841d5862b8d62024c6ff462786c22a3c54983ab0a9a37fc358857f09263992310c53f0b8f07ac14c82d3046a165e682833e8b0b297452c8a5514be29841d5836107ea15346ff8f410afe14e22abc64f0ace155c2c283611989161656f8af715f22bd41fa858109aa11e40b088dc8aaf297452c8a5514be296c1d583610b0237fa29dcf391da514e63738fc48a630bec46a451794a6145617d88d689eb0bec46c44e994b229845018a570bba3f02253ca5f05f225da237ca5b08d70be44b9440d881a10e617c82f512c110364a682ff1481102e17c896c876b294c17c896a874f0bd454243a585ea2a2a1cbcad91f322bea1a0c4870c190ac624d84c482af002c7d040a386c22a12038c5ef1c0e036433f405b890a01662238cbc80af12a421f40179dca154c5c2400b802e1f2c00540178016028c24980171cee10e4166401780161f2c00b800b0146124c038815700b2076402d80570ef631cc2f48445087239c43d283f3059e14fc071840d0d561a943668781056a0ac43d885e30c5a134439d87ac8563002c2ab87ad0e921eca038c15700e201640ec800b00b6015c3e58c730bd2028c249844507e6005c38d87a50ef61dac0748f3d0d020ac20abc00b0f96002c1cb80a280e30c3c0054059888e37e4005401583f215e47df400b802e002c1a087410532005202ac1b3067500660fc82648017002c00c848b00b2015403884470c1608cc11584f518023824744856680e3002c00c848b1b9a00641a0833f0982329200cc00b02ae006403883a482af1ee400580170032038c3d5805900aa1c6c119822b08b214fc0ec846f0ef6337437c867d05623a3c1d38741002b0c1c3ad400b82ae005400583b50206119420543b58f72055c02c80550f560ed423587a5046608ac0f98675089614fc0ec87ad0ef6177459e87b288d7055c1da805b00ae0154235838f00c21ae416685d3209d11ae1a08157089b33ec19f43b5802a002c083439789260e5a0abc7b900b2015c02a83b50f5611ac0ab8151088e066c00b8741046614fc237877b0bba1afc2498439059e1132237c34100b2015c17384a7072e0c2480087bc88d70ed402d805900ae015423681290e3608cc11586b9071d0ed600b8741076a1136182876a876b0d0402d8057059e0cfc2e985cd0a3d006623083b50031024e2498f8e806300c4049443980b6015c5b043e387c60b4220fc45301ce419a1d3c34100b2015414c83a6881f0764627440b8682015c02a81b302b10f8e2e98b4287bf121c6f843c58a8e176c2c08e38876b03f473b43a783d608aa1cbc05b00b2015c1cb8dea874b015c02a81510e5e3d8a1a0c793002e0bd43c0433190de3cd449a407f88c201fa140c2fb208109365d3853b199505d61eb8cba80ff03f40ba8ce500fd05d602a805702ad01fe07e82d31c1a174c20f8049083a0aec2cb807f0b9a11ac126802706d20b4c69885d30b9a1824024819305021744613817506620d041bec21b20350d062998fa70682) (q (ReplayFast.packedGroup 6 0xc144cf82b505f61aec53046bd9daa187235dcffb0a9a0ad417d830703be25343c1828b140617742fe86f70d061aec2f682d983d60b3415782d8856b0ad420588ac856b3fec75a88e50e86077c145889b0bba17f437b8683115a0c3415a86bb0bda0b6614c81eb184e197c19f8d0506120b6411546bb83be159c2e346b99c9619b235bc3f90c551ad647287e708b2236a02dc4a900b51ac614d80ac8d5f025c1428069045d1a8604b8cf28d3f026405481b68d3312b405646738ce62e521e0cbd319420f0464a44a5894a187a0d2c5ef095a371a0cec19d034a19da34bc45f1a590fde1fb894c83b7076c5304691832a1112345c2311b3e08b2340c231045a00f46cf435986b229820d4c22d035208c233ed01d046919d6736800883a3279c16840f59b560742005c00b01e9060e00581828cdb002c7f3417b801605ea0bcc00b02f1198e00590608cc3002c41944078016101a04ec00b0139197e0058eee8cb3002c805465380161b72328c00b14d919360058bde8c7f002c6234635801634d2259c00b096518ae0058f948c4f002c3b945e58016227a0e8c00b03a11436005850c80a7002c02945e3801635422e1c00b111916760058a0a8b2b002c6e9458580161db22b7c00b1db115ae0058fe28aaf002c50b434b80160d2a29dc00b0e1d14e600585948a63002c5e445178016397a28ac00b1bd913d60058ace896b002c7c6449b8016375a239c00b176d10e6005859c87e7002c7154397801639221bfc00b1c850aae0058dc0852f002c68041e9801607a2056c00b0159009e0058026849f002c66c40dd8aea33a2065c397198101c617e8e4c80b30d8446a400980b240ec0048059049e002c02c8009019601c420085ef095218d46d590230c3e38dc733831f0556416c24183e7197e0374236407180b2002424d84851cce016e2f790491979016600480590912016c67b830c80b311cc02d853100b20c3c14b807119ea39fc223853f07e613d441c88e301ce419c2e1837e87e720dc46d80e720ce134c576407180b201c4004437f9e822c1a02cc05b00b20dfa0edc2f5152501660ed805b0012016417c8f0712ed01660ed829700b6002421c84a90912016469982f907e61774783894287e70be417d854d0bf61be436b84891e0e226c4ba84d30dda0fcc23d83a9204615fc7d544398012076c02d8f070871076e0ed84738a2a016a0edc00b01960dcc14b800908e6145c3dd8b0d072e2bc40ed8cc108a217bc2549023197e330c1f784b51c6e06c461941db80161eec23685ef0952408c2bf81db160616647258e368a2f11cc065829700b6145c5648aef1dce058432785ed0f6e14e413385dd1451145e28b844b05f6236a28bc2fb0a2d11ce065829700b60024158844708e62b245868a090a732c3417c82f7053e25dc31089d085631214158447380120a5c02d82fb11ca1214239851791aa14462a6853a8197032c02d44a3801617b42518e36852f3e4402dc2972076016a282c5c3179d0a5e02d8a590012297c529850514a23c1c14b45058bca197c0388a5709ea111c30244f586c237cc35e86e1096e3e0c2d44071890a118c158405b8012016c038824f8ae639e2038c00914b2016c2ab8a6114a62944127849b090a399c699870300e1093e52b8fc502c2150c52d858f204505861b08fc10b7a16fc3ce84e480b7298452c800914be0d6402d8f07129a2974768824e80b70584530835914a60024528805b09a312a4699405b94c229642748a030bba016c14fcf391d5905867348a4100120a7c7838160853f294c528829f05fe2d8c4a644b988a614ea14fca5906c229841ac8a030bba072671e8a5c81df3f1453040098566002407781df00161de46d581d1012e0a7c042824503922c6a23cc2451d7e09fc30e447785fa2732239c4471b5d03be28b80ef08d7297c17d88e2881f0be449640ef81de0ace18682b287ef0c0c4cf429794ba2534735855f14b503be14b800901de0fdc205c2f71df10fde004829703be33d41d3857b03d6309c76080871b390fd6182899e81df03bc187881c874f0a64613814b067d03be73f853f19ea111c2bd80ef14ae29644568a551f72068435586a70d7a12e42498f1d0afe070452e42978a2e0e9c14b42678016099a1d3c3a707c30dfc53043a786b20e967c882fb1ded0d6652c854d14bd0a5e0ef80091ff60a5c1ac837f85f623921acc00903be3fec14b82fb11b20bec17b800911020d641b1c5f11e010d661fa82fb11360c342ee82fb0af603bc47088db09a6112c3768eac852f297c5308a5507ea0a5c194c99f060a22b214bc7830516280c2ee8a5d06522534127857f0a720a5a194c7830516280c2ee857b01de3f1414bcb3d081e38ca0efc0cb0aad070631890070b55058617f894c81970bd417d88c08013002481d84f4801313d40048ac114a22afc0658a8302c2163c17c8dcb12d105860e083f515862b2c56284d10a86176c56381610afe000c0ef8a1c83831e8415a828b14390586365862d0db21b1c3628749046e08e40ec858b12d1032e17a8a50801313d41b9862701960ca4004858f1cce000c7c08161159a2b9c51085dd038214fc7fb840a83833f047ce8adc82c3163c0b08e670926163c1fa81c116120eac1d384730a7e1adc7fb86db0ca507061fa836117ce0c7473384930b1e000c0e0853f1fee) (ReplayFast.packedGroup 6 0x172e1fd848704e116462c8838b0a6514d66dd90308a5f0fdc296c551066114a61fd85d487ab093c2ce42f190c60c0418382fb12950b8e07f86d8852b15cc2d9411781ee12ca050cd450eb5023e29785290e16047c1718c7b1af1019676d841c80170d6429f821100ca002c153822d0f16407c19f400b86b2023c005873705ea1cd2047c065042214fc15b86eb0b1e399c390853680170d64032853f04221b8c2a7800b088e0bf408b845908a61c0c14a8d451c120ddc2b98f370cb2172a005c359001641742ba892a80170d6403282c30a7e084437185f505fa1bec2ec8117011e002c29a853707161d3c0508db7150e34ec3a1829481433a042d9400b85fa023c1ac8065022e1bec2ec853f04221b8c2fa854f0afe0284249800b150e34ec14a83f91a8a117470484f50c5636b421f4295950a154454f400b8b26164424283d51b6e0edc26484750552002a047c6fb06b2019429f85f5042217e4381808f1f6614d429b85cf0e9e14b4236843105e20c247618495150e121c14a871a8a5b17d410883590a7e023c29a85370e9e0e2c7d985cf0a9e20540b3c6530b71045e41585511049023e381835900ca34a437b8cdf0bb214fc10886e30bf215fc30980a11d160c242498a870802045c236808f02cd045e29f82110dc6153c296811709e91d0e22e87428eb70ddc704474f892610dc5c64743842214fc29b838b1f66173c37185f50a9e10fc40a811d0ca612cc2d88de70cc2386c11744358b9e10d455e452d880214b479347418cc210820b3c3f90c4614b47678fbd02cd16c60248f66822f164c2c882110a9e14fc173811f015a194c031878a811f153c27a853f0422347415e85d10bea36fc7a3848707ce03c404785b1045d019610885f50a9e14fc08d8f890bca2a9408b853500ca163c2c982311f7601140a847379e2226ea39ac99f0aa2269a375c2110bea14fc375471b9de211f208bc53f054e1e2c75b803b042217d42a78115022e171403384b3062e200c05646eb856e1baa387c9d50aa227e2381ceeb155d1bee54a855115711bb617686f5140d1bae17482ed1f8606546c18fa8822f08442fa854f0a7e0ba45ba82e70a6a0fbc08b8593015a194c033878a89d30a7443f43598bf2193c2fb84e90aa217e42a7853f04221b8c205835905ee3b8236ec305119d1b6e69983f100051b6607b80268da30a9419b44c7898e222c17b88b48d970bf47534115857e045235ac2110dc51ace17e8ea48bff17fc524462185f2258a307c307131913a6274891b0aa623722ffc2f7137513a681f82fb14e9131e17d8305134d102e15b8d3108160344176440b896a36a2086c10d12350c4e1898a0e87eb100c31543e19f6a25da1d2c1b514fd0cf61b08e3c86270c0444d430b81de0f820edc0ef03b506b615385b882db062c6a681b881df06b40ef830b074a03bc0b68313067a0bec52b8459103a01fc1fa433d862606b407782fb09160c1c3e4894c862706b40ef830b074a03bc0b688ad06261ad403f840a86270c4c5ec84930f9e14fc19e44758ae616ea19ec2f910ca171c205416d801205b417d800902da34a438086c10dee337c52c847514ae0c1c4a6859f14aa34946fb830903360cf223acd290df21b24183894d14ba134c182899f0c421394207c35706531174704416d915a2ebc2498bd9081e30c2077c1ad03be05b419482fb14a603bc229881d060e319c4a6432991ae22b419484531742319c186416d874a0c2c0ef81ad098e0bec0d681df06160e942638d290e021b0437c86b30d4e29645298305133e0c1c4a685750bfe295c31084e914a239e452a84751bee05b439a45ff98ce20740738fb9082229541b08f0714a1131e45683130bfe15fc6e5830c874b002432543299e56235a0d6c3e10d7e0024325830b035a0bec47188dd1dee1b2c3a741c9853224bc76041ad835a077c03f830b0bba29641ac881d0652111c22c8a571c120d5c0e44329865200243258359061606b40ef807f103a35fc38086c10df21b5c4568a59074a295c69b84950926183c52a8dbf07523eac52e43a58bba11747048357205a2972194c0090c960d641858d7f0dee337c52f85dd1c0a29720d6c1ad08160ca40d6c3e1074a0024325830b03be06b436882fb11ae238c36c84470896114c46d8ba1090a126426346d986263af447046d18012077c52c8a5314be22b43688511060e2944783894c8d8b160c0e041ad87c206b41d2c3a506b106b600481df0d8a111c36882fb11ae3acc22988db035a2e82368c44714a63f14229881d035b06cc02a833f1c4212840d646c58012192c18586c506260bec6a488e30d97160c47046c7891a33da362c30b0bba17ec37c86a714a622b452a83070e6a190c4a6464b94c60bec473430b8d8e280a15ac2b5141e0ad43258a40856b417c18587651459002615a903b001119d60ea8242801300241f0440f8b3e0c32004c1df0d8a00247f28363081d0b664e7830312e50026004840b0d890026362830d056a077c80c86c50d8e0bec2ee81df001219d403f88db0fce33b437b85ef0d060b62363c2fb11351b160ef87830516280c45683f50cea295c45685dd0f06077c004807f103a33b437b83070d0625342f782d887ef103c1fb461f8bde12a430f42b580120ad4361c45f19e91afe2058328856b0ad423546bb8556097215ac2b505f6))))) (q (q (q (ReplayFast.packedGroup 6 0x35b41ea40eb8016153c29f84d704222bcc37182a91ede03ac01e823080a7002c2a7829500a60fe40df837106d213d473085950b6a104c814804b00a6075c29f800b037e153c1b8836909ea3984278829506ea0f8417541d780a60fe400581bf06e2153c1b484f51cc2165414a85b508261e12029c00b052a012c2f8854f037e075c6d286e716b2127c191906306423b3c13385a103ea0794154805308060b846f541f583ea3b3c29f8249052e37ac1a486090d3e132214bc2e50d01099e2a7853f04cd07d608d8b5683af06fc00582950586074c0fa81d703de0b620ebc5f908da002c29f829707d63f4c02181d687d70fac00541d7801614fc16c826304ca0a440eb43e18db60c6c6ed8f090d010a5e1b38249080a16d20fac1bf00160a5402585f90a9e0f840f781f503ca13c40bd85d309ea0d1462489e9095a0a5c17543e18236074c0df800b052a0b0c025854f07c20dbc1b385c3063622aa1f0c00b009614fc1f083eb8af20b621f0c11b0be213ec7e983491f9a011c01e804306360c840a882351d22098c67842498aee09220e9c04b0016153c29f81d304cf36ac329837a837f012c2f8854f037e099c0058579052a0bae161834b0a9626ca0dfc00b0a7e140427c85d109b2153c154804b0be20474175831b03de24aa047c08f1ede1ad40df408f86d2023a14ac00b0096153c2f8878904ce24aa12bc49f0991012e12b804b001635b414a83d587aa151c65c424f83e6093a12bc2570aa6151c025800b052a1aca12bc2570a96012c17b8a5e84af012c1f0825686eb11840c283750c123f521f0c04b052a002a1eac9fb0a9627421e4c93705f226a21a5c30305ee255a16fc2df12760c1c44842df860632da16cc2df0a8e154c16c42df85be152c1f042df9bfa27ea14bc54f0a7e329c0568067054a06c436882df04650a562fb854f0a7e135c1088f5d0c8e1b8c1c58af3052a0aa414b85a2855307d40f28026852f09ec7b785b10d5d0a5629f85f70422191c1c58f5d0cce2a9200cc5790031093e2a7853f09fa1cfc106c4d909b60b8a0dfc54f0a7e13e43048740811f135c1b883d4809706fc005808f0ae214fc2dd85b3037a0aa4106848b01520fc4025420d8a7e15c434a8571091608342a7853f1e96093c7ea8294841b003c1b8820d052d0a562a784d70b39083629f8fd50a9e13e42e785c90e8106fe0058d61001615c404781bf041a13a40de887e841b14fc14a41bf8aaa2e0c1b38f6d0a7e15c42dd825b0aaa01242fb84d70b22153c24d8517037e0f22047c00b0ae2023c106834b037a13a42f283eb1385179629f800b0ae23d2c2fc854f088e11447ea8fd1049e16d401344e98a7e3d2c2a782b703e633bc27d82d109b20b8c7f543eb801606f473485f900160d2c04781bd0a7e15c47a5854f0a960fac7ea8fd1049e13d427480268b6b17dc7ed44e98ae217e41f58fd5023a13a41848de887d706ec23681050f2a0fac5f4890d033e068c429434b801606f41a5853f10fe15c414e81ef04be09f4116434b8a9e14fc15b834a89d33b0c2498deb09d23f2a24dc5711cfa366c27d437587f23c8c5408f3a86d73c5413042978a9e14fc28084fb06e21652106c20d011e002c2b8854f0a7e3d2c7b28297023a009c2ca83671cf90a5e7b2853f0ae23d2c2a78435030639f41a285e48493153c29f850106ce126a106c20d011e17e400585710a9e14fc223846d1faa0dac24782490bee3c1427c8fdd008a345426d859505c604747678493052e0bac1848ec306ea0bf461d4297823a17dc17585b5163e0a5a36cc53f18310836005820d08c22a9a106c00b011e046c2b8854f0a7e083421a8e7d06ce0dbc7a585e5030510d626c80b4841b002c04781bd0bf215c42a7853f086a0d9c1b784f51e963e24013820d1bba10142f28c651461179600285b2886b046c2fb808f001615c42fc853f1e0a13e42e785d109b23e2417582171f9628c45ce85b886eb2aec2a58a94837b14fc6a1410f813202a40de408f8bf2002c2aa8f6d0092135c2b8854f0a7e043c21a808f1faa0fe42ce408f8bea0dd41a4846d0dc62ec41c4808f087510d67b685f50a9e1554024853f0bca085c1bd410f8a9e15547b6804906ce13d426b853f0bea388c579810f086a0bb2252cd1f0bcd0c8e2f8832309491ace17b8a5a852b0a542b98d850791188635985fe87d70fac46546159a3e2bca2a1cb6305e114be18087ec898b0bec4644475860a22d2237c2f71491082617c8a488017002c10482fd05ea269c5b182ff12a908261048a4905ee26ec5b1862087d70c144de400b801615442a182090c290d66242860a84130d64005854f0a7e082436c831706320a9c60c8475201a37540da8d8b015a16ec2dc86091c5e0fac1f784c50a5e34c4375841708de1c2c2a583c115851c2e1e08b1488df150c2a8846e8dd70adc7678a0684130d6436c82090dd6002c2fc853f054e0c5c18d85f70e16169458f83ef07e21c0c1728fa88e1714fc15383170636169458f83ef07e211b47d482e5088508261ac853f041201fc38542098bf21bac38d8d3101e60adc6d48bcb0a9e17dc5cb8bc50412392c25a8635052e09bc624471b86b214fc385cc190a5d1bae1ac853f03590c3618686eb14b11c0e1fc84448dd7150c2a888df05f6296a311c62307d2172a36ccf3106b119661ef8ceb0c45) (ReplayFast.packedGroup 6 0x410a084c5cb076e02a408486228d2b35fc36286fe85b315d414e82d88cb302a432c41bf83d606fc6404599846a3dc401b8c808b1f166433642978aba0a9c79882970b1e16e20d6cf311baa062c153855d03591a0e227845b1099199e1af835d14c90c463af8a1106220bd45024253901e094c6cc4653895a129a30cc3890a79183e6d481d9056e17d410882e90bb20c2400a84470816183c22d87291ea21c92205cda903c62f2c69886350815183e3da8f510f5d102e5e582b70bea0844174840b09660e2472986191df517b66d487bf0bcf0adc2fa821105da04747c384b48bcb3af474d8f9e832b1194672824f0f3e01542748e21071206522e7c1930c55171e672819302ad16ce0f8804705a516c60d284a68b2731f43e88c6903862e222c8c2e3096a0b4a2c6c38905b9155e15c82e301e214522aac45508b63eda2a5c5dd0bf61bfc31885478b0616a2273c4cf0ba23e2c27344e98a2a13a208bc5ed07fe0b3416785d503e2045a1ffc5d307fe0ff40ab40dd81ba2212296c8ff06022a8a12ac25505f234f2262c4c5208914a65d48eff1e7d145e28b88bb05f221d228bc2fb060e256a240c57b0901131617a84c489f7197c18f86191e7d02f62c180bc89d314ec0108156894f17bc35c44a381fa1d9a24dcb4516822d2c2c680bc890307ac14c8e0f1ee2097a127c1f11ca1075e0eb824f10b9056e0d9815a88f70a643cf44779b4a373c373446f9dd20c14785442b82b603440ac428d84d20a321f8c4af0e090fae4f7844b13c908be2ee85db146d061e0c3822e83c300440f08ff486d715d41b5858a87c30f8443882fb12ad0f8618382f9116d0f56593844b16650f2650a830111450ed6183895e87331004703847b1b760f9c2214191a096064408482ce861b24f470e42dd8ba60aec7d8419583320654221426188a623e20e8c2b903a1093e17c887c83af0c1c17d892881bb0c1478b405386061f7200ac5f90a7e03740eb82610c9e005406e826100a6093c2a384a6849f25cc17c824e80a7037413085f90c9e075c29f801504c203742a9854b13220be4029426183ae098429f82dc84c3075c13080dd07320c32130c0dd03ae09841ccc00b0a7e0dd64b381eb053a4012130c53f01ba09840eb82dd83e63f242e88d4684c3152c2a8860f122d075e06e82dd03ae0f54182826086970dac12f42dd81ba154c2a581d713f60bdc02941d785ba075c1fb426191be151c471424f80a6151c52d41d781ba152c1a583c881bb03743c481d6825f02fc13040dd81ba04bc00585f90616093c09783f68693172c6fa43238ece094405041d7825e075a190c57b1acd06f65048a3c825f04bc3c4812f01ba06f4127c54f049e37946a3824986d20ae417141bd8aa606f416f412f837a154c2a88249184206f42a9855114ea06f42a985510a7e04ba124c1bd0aa209220dec1bd05bb15d429f8f0285b306fc13242c988561bcc5cd429597120e6464d41bf8d1208d20dec1bf1eda07cc43f81bd037d099e1fc848708f6120429484ab1b7108e63b380a107123f3a0dfc2950a5a037403f800b0a7e0a9c6ea8f31031606b60d682d90b1e0cb206ec0dd0f1208e41da8239037e154c4be82f914d508e61598239037e154c13382f505fe256a133c96505f2293211cc0dd037e08e4005826703e60b3415d853f1ede135c2a782cd05a640bc0238103032601543cf853305260a9430c84a3055f2ea419642678aa608e40df80dd0016099c0f9853f1d1a15dc7b78d191ed218241ab85dd089e135c2a782cd05a640bc2e982af01c6011c08184110a62064c35282710a663474341820105020c2466382dd02161112140c33901d608740304267928e0c1c45340e183e6038211cc3f7037e154c16f41bf81ba1e240df41f5890a3d4a0dfc0dd1eda07cc0b3c16705f20bec17b885c82cf059c494830510c1059e183830310f904be2e382f713ed03760df80090aa2154c06e844f08aa2c8c7ce8b1c81bb06fc00485530aa214fc09780dd021a171c61040dd8a7e0372097c1bf0012154c2a885f90a9e059c097898f03ea39144c785f3034a197c53a866d1aa608e41528c6b067e155c23641f58be629d417a81f5156d059e0df854f0a7e36ac2c78e67095e059a0fac1a50d7106fe00585f9061607d42a981bf050229d20dfc267037e14fc0f589671ee20b320dfc267037e1c3c1908afd0aa62d2c36c82c8864315342a88b0f0db20bf437d41bf84ce002c2fc81bf03ea0c841858553089e2c8a190c1f50db20bac23b844f05fa2792175ca9f089e2a2a0dfc267001617e40fa8321037e0c2c2a99046837f07d41338321037e14fc2ba829d05d6099c0fa832108de1cda0dfc00b037d0c8600585f90db20c2c2a9810c85d724e405e426784ce07d4005853f049208247988dd5054e062c19682d9812e083c7d44209841234ba124c00b0bf203bc2a9824884cf002c2fc80ef0aa6154429f826704920a5e1938dd503560cb42c981ac84cf099c00585f901de0a562a88d2f001617e4077855104130bfc1044267801617e407785530aa23cc4124c98f05f229d20fac00b03cb17e42a8830a83af002c0e9c5f901dd06fe4cc8a1281d7052c19d408f84320bb2029ca790a96297a025c5e70205002e0e9800b009617c4075805307f2153c29f84d71a4e2bcc04740eb83a603ac005805380a6)) (q (ReplayFast.packedGroup 6 0x2f610080bb026a00542ee8171038217ec37f86310df21a9c05e872306ae190c2084201817615e409a8e4103e607dc1b883691c6a14540ab4171826a02ec0e0837505e104d643f8201002a17742fd86ff0daa05c405d4081810204d4424417183de1e242a5830105fa11bc0b88890840321fc00a80bb03de1e242a585dd0bf61bfc36a82010a6502f65519009154102ee05d8237041102ee2c182370b0e07042df80bb093602f4180891c817716fc2c381c1046e02ec20480150bf2159c2e38da5093e11dc05487088b8f11b40dd8195187116fe2c381eb0aea0a744b380bb0812074475f85b68b0f08dc3658583817600542ee82370bf61be435388c91056039c2088fb915522a2c1ad8f07153116062ee83a88aaf177481581d2878b40ac54143a9a056002211bc0bb0bba00542fd86f90d92045e78f81d28177324c08b82f1098a005405d85dd0bf6067637c86c91cb60d5c194873703a502ee00a85dd0bf61bfc31881c101762ad40ce83c520122ada0cec5dd0bf61c043608aaf032a12ea05dc0150bf61be43648e5b06ae0ca436b8dc90e021b0437f870f03be1c6c7d786eb091e15ec05d8cdb12ce08dc6e183a907a1045e43f89b7002a067436585dd0bf61be43648e5b06ae0bf41948117037630a216ccfaf02c908e62f983f908ba08e20cec015100e091c2ee85fb0df21b242ff874903b2155c16c81d3033a0c840b24561895e1a622abc6f90d921d240ec85f90a96084e2b38ca8833b1c0436086ff0c621be43648faf0f321e5c55b82130b5215fc2c185870b5a2ae43738aaf033a12ea2a5c29d0aea0f62299c6dd137d0dd62b083748a4f335c115452185a61c8c07183570c6509de13b82148a270c0417a889685ff0c0417f885e89ab0bf4180887a89030c0417f87dc87b3097c1328cd7125d08366ef83d9041a2e4a1e2c48b0f910806237817189aa05c42c083c5046e144c144825d040224ba0fbce35038a25fc2e881f6832b06544288eab155d11261fe8526886b174c2ab440b89ae10d20b0c44b02c1073e25081ce87fb17bc6b543b189120ec21f7c3fd1c290e9e1f7852086870adc503402f805e0d0a138c40104e10a5e2328910816702cc22442819a3619420e2cd1b0c7d065646487ed034e242a08bc3011d462222077c11701de0adc1088f8881df070408b807f049e339427481c5088e17cc20183890876194c07781951f8a0be4059ce4f016611544bd41c5822e070414b824f19ca13a41c485f300fe0054077859900de145c0e282550ab237943238ee3041e392c2f2858f0c962ea4196828081df045c0e0824f19ca13a41c484030be601fc2fc8789184e1b640778373074e110409f838e822f07042998d31022e15741538dd51a0a1e2a08bc533056e17d40e0821105da34c406882e9063635b408b84470902145c205860f0bda116c3984533822e120429987fd060e0be4456844f116114ce08b8447038214cc2a584d70b7e15647bf45bf83e638d46f28ce507fe0dc42e3454b8bf21554077453399ca0ffc3b38d451c1203dc2e341178902045c299854b0bea0adc10886ed1b51164e37a82ec8a97120408b853304aa01bc2cc8015038914ce2ac84d703e63dfc6f284fb808e36720e2c5f909c616fc077406f80de22c417c8868822f12042cc81c1002a17cc08b82b7042235b46d482e904aa076418d81c51679045e24085990382005467281ad0a2e13ec0ec81f303e209543a48b3d0d9217642ee86e10b5215fc29981170a2a186410d8bb08a6722a417d8a0c89f712040e081ad0a2e33941fc85f30b320cbc1618015059a0b4c71a85d1057219d417183891f9e105c33b8c6304aa0ea42a5865f034a13ec2b585330a7a0a9411084d30b25152e26985cb05f60c1c49f854b12bd172e76e8583117e0be443c41c58bb2179c0e287568b8f17cc7e783890b8d16662cc830705f222e22ccc95905f621ca240c1c1037f0a6461381eb09021ae40df8d9c89030a6470781eb090216620dfcc2701fe0a6431185cb0d1e09f40df41c183821c9417885f90f1207ac5b189031926113c0ed472585e2070400a85f90f1207ac5b189030e0a324c26281db0b7f3cbc2df8f1a8d0f1a1c229844f10491a1e413845b150907060e082f08cef15647b741c18e361c143c484c50e4a2d8c0f5801503be116c39b870f0e4233b42ee86f90dfe1c0481686d70d820d746e486eb0af602ec16c8cda817718c422d824704261a1c0e085ad097605fc2c380bb03421cf433b47378e36116c18082f520b23b1445947258e6e324c39284530e371c6c18082f50fc51c966498789098a2d8c00a85f90c021c9437c473796c607ac3c485f30ece0fe471a80ff08ba3f3c704838906ee15ec72085ce8e6b1f9418387fa8e53226418389408e4b3954077472194020bec44c471b8fca0bec40d470f918e0bec52340e18ab20382385c6eb053e324a375c6eb14860bec46147058de61bee52582fb11990b662ae82d88de70c0417a88b88dd70c0417a88ae8db3383c61381eb0532352c13e82d70456052419b46d1841e0a4411540858af6021474e46b9807e00e482b822a8d1f0a6461381eb01fe172c82b868f011518662f985d10c32145235ac57b03d6309c70782b91b3a1ace04386af84ca098c352c2910489188e0f58d4b04fa172e70781eb04561a240348c81012e) (q (ReplayFast.packedGroup 6 0xcfa139c51504e5131611b830a897b12f4284850b193d12f6628850718b10f162af83c4894b207417d87e687b7074c1ed44a38fe61fb43fa87e10fd2177471f449b849a0c2a24ccd0505a5011e023804a890b011c1bc4129825200a20a4c22302920cfc19c80671a6206ac67285b9050e14e41964481859a0ae41e24029854e169c197802888ef02c405b8bb888df2cac1ad8b18803315e400c44358046004c081441d9b3a0b4a206c097014e06e21ffc57706ce1c721f2c6f90d4e104403743e38bf203bc2b343db91ca0c1c4bc401985a603e40b2801904be022c04b8e90878f253c17d8866855f0a1c15740b98e5602e2164c2331f4e0ce2126c2c904990f167e3833881af040c15d80d71a410e665ee839f17b50d960b68338867b19e43e64295852a32a2199c2290b2e0b4a044cd7b14fe0222089cc9b02262e220e0c41706ca0702189ccab194215a46344157891e0ffc812841d06ca03dc21a815685ff1cb45c442eb87fe37940f982850836182438e42d986763a8419c80c70ce10b5e2e884dd09be09ce17182ce81cf039c1af8f0f1cb902e65808b0e805332b45c58c7f18aa2f5413980b90c7a00a2055c0ab1ae10b1e37485ac85630b34167804507b50a8e13d85a0829305243b8428589ee11da140c925060e264a135c1f90b3108de6548b89073e32520fbc723082e07da0fcc72303f207ee27d82d283bf39c40ef85988127395c049864483bf0a6461381eb0d7236720e2c4bd161505fe2ca84f51cc105de71284b30b3902ee00489d4802f005c05d4135850a187205dc5130e41005e00b870480af10042f780568147141416340318b5212ec25b85ad07ca09b40bf8668802f0bc400b80bb0146059401840a3802e02ec01880a3026a324a018cc2d006103f603c807504c500c617880bb002e00c407e81659a36059407c80f3038a0d9c274416583f215ec16881650ba23a120b2c1f91a360b4432685d103f504d62ab84c4822f122465e40fd8176005c01880fd098a177481581de81fb324c051c48f207901c6230874c806303f4455899c802f0bc405d8031002e01c408b80a30bba00542fe86f905ea119411b86f719be1bfc31886d7060204d40bb816511ed05de7bd88ba82cb249c48483ab0f12380c491413588ca09ac45d411780e2177400b80150bfa1bdc66f86f90dae02ec018846501460c0417e81651d763dec4e182b1110e0eac3c48e0308dd028e6b080718bba00542fe86f9017600c403884a319261b2408b84c480e3177400b80150bfa1be401880710d920bfa038c9b702ca17742fe86f90d924084365401780e202ec01884650bba005400b80a3026a08dc64981df0dd6113c2fd844f06b6005437c86ff0d4e18c40bb826b0a8e0294556426b83f215e4373849f1b4a15fc2d582890032097c26582d7188237ba09ac017006204d405d4237890a12641cc401780e200c42ee8015136e059411b85ff1cd2113c2fd86ff0c6235842998547002e3d0c4e14237936e177400a833c82ef2a8c5488a9b18de2aaa051c0710bba028c54c83c5152d028e01880bb00e211942ee801506e6028c54f82eb15160d6c64b40a39c7a0d74051407180620ca41ab80bb094600547d185ff0af2382a018c2f100e200c405d817706020bd418988b30896324a0bbca8904d6324a038c03102ee0a8c22a807082ef00c411b84551cd103f617b8ea880630bc401885dd01fa0bd418088b3002a0ccc6b08cda81fb0f8c01885dd05b2005417e82a30666358475d403185e202ec206803101fa177400a85fb05021be2018c5dd002a17ec38086c10dfe18c437c86a70d1a091c20680bb02460594734823702ee26dc1ad8031082105de0b28e690af202ec23084810f1207bc6b0846f166228fc66783ab155500c625b84bb078e05dc01844818af23a0a018c17f0061103617882d907c702ec00a84c50bba09ac38542d98bba005416c40fd81fa07da1e4c5cd1d7e0b5c30e43338666301209ac575184e07ac14e8e0f173e03e4132813501150dd626984e51eb618b2140c6a703f21c8c169835701c6104464941f78502346c0fc81f71bde2f8c1b88514862709ac05d42d98bf61be43648e6905b21882100c1770975070621a82ce817702ec1e4882d06021fc205dc1c10176205c18087e0817702ec22d8313038308040e0848103821cd4100c1c10176116c20641c1817617e41e481c104020c045d0420181761a1c0e0c3750176111c10081c103f2346c1f181f708ef092416641c184020f242ee8015038217f437c86c906520d5c72d852e838308041e485dd002a0702204c19305b908061e480bb04020c043f584550fcd0f2605d845b03bd0dd63e980bb08b639a217fc32906ae396c36542a386023c4a11bc9b9118d0826404844b101507060e0882a840320a422a88248383103c71e419d88da3ec20b8cecb118a209a09ac575012e0a8c821825e817702ec45280bb040202ec0b88135038200540ce8a151432398c37f86312011080617f8728833b180437f863106020f2480488a682e304d40e080bb002a0dd4390860102e21be43648301113a045c4504171817604d439081c106ea0054180819d114104d605d84d51d92265a05dc0bb0de602ec37d40bd894a040a05dc2f1002a05c405d8135017a08040e083010bba17ec37f863103e61484296900911f9) (ReplayFast.packedGroup 6 0x174c0e88df90bd21cec1e28293054a0a6403082d90cda0c7c25686fd088901862f4830f031e02b42be83b70c161244255844501b2120a015c00700560a246728293054a0a640758267011a08fc0f981e303e208940a8827100c2032c0e98507016509c6236842506a214ea0a8c2cb0a2a0c2c1c28061015a11b421881ab02a108fe7008ce505a60b3414285d30b9a0ae4012853f0ace1c743048271047e03e429d8385015a129c08c81ab06760564184844705021a8c1eb86170e2618c42d58516847f11b46ce801315020e342ab843e811b00ac6728267011a078c0f88273068a07cc11284c4811b0fe407582671c0200ac14c82a5011a0a4c6728289000e0b4c166828501fe17342e880250a2a14fc2b383a7047e14bc1c284470cda0a04189850485033e9437f86310b5a145a133c0eb00560a64149826705020a140f9837307b50a0613380eb00560a64152829319ca0a24003853f044a159c16982cd03d2038c2e682bb057208fc0ce80f90282124c329828706ae14c414080b9058e212c54e85e10c221c4c31885ab08d50b1e16b8b0d058e2bc2140cce5059a173415d819d05a605043298eff05fe038c22382d706260a0216bc3e51f490a1e16981e9059a17340a082b901f214ec2e88c630e3a1824143414182821112143c65307d23e04255858484cf00ac14980eb000e099c14281f303890a16166823105720852133c3f900fe0a941498ce5044a159c16982cd05d60a1407f85cd0ba2105428a8c6307760ecc4a480ad09561c0a075cce50056001c0758389046e099c14381f303c607c41b9830b0a7615da143cce505a60b347f585150cee03e42bb830a84cf33941c48237052617cc14c82250ab2087c1d382d3059a0dcc18586190ba603e411f846d08a203bc1f38cd3198231dc667856908dd08de16b875d05760ae42c840eb80560a94003823704ce0a1c0f985f319ca0b4c16685d305762d740ce858f1ed60abc075843a850f0dcc24d42678ab20dcc27d423799ca00ac16b875d05760ae42c88013046e085c112856e846f339416b875d0be601fc16e82d3082e19dc27d402b800e00ac13382871bca0c2c1b98567046d0a3e51d850a850f12040f983730ace108c1198283066e0c2c67d839084cf3394015826705a60b3c6f281f106e60c2c28a82698712044a133cce504ce011416581f303c618d431580f308da11441ca80ca84cf17cc16682350456174c292833f041733ec7d64141828210ea015c00700fe082c1698de503c60c2c26a81ad05a607c467282cf0a2a0e2415d85d10b9a078c03f826904362ec412685e304ce0ce4663802b0e0509a61678515057617442e682d300fe09a42f18267067209fe28a82bb005614ca134c38907be0ee4631420b80fe001c10582b9059608ac1348fa7052a0852134c00704160b2c07f823519ca14542e680f707f201fc2ac838906163ec420b8112841703dc07f8ce5059a351c35b81b183c606b62b382c8800f2eec003418f8156342419d4007854e001a09cc0af059e174c2e68d80815f04f467d8442805317cc259853c804b16cc0c94007867e0ce400380250dbe36a46988bcb056e2e5c08d8317029604a404f82110436286a012c33f000e06c403f83390316406407a832d050e16dc2b88373000e0cfc19c81b1203203d40c5832d050e09fc14180010b6e15c418581b106d60234091814b0b0e00a2003c339067e062c0cd85a7065e103468481b9055602440578025088e11b41fc818f05aa36a46988bcb056e17dc1458e61039a038c20b8db501ee105416b85950c1a0d4c27083510f92169450d8d53096214fc10d8deb021604e40d6800718b6317c0178c5c800f082c134828f070619ec63c800718e9082e6448c85005e321a0d6c76916fe0e0c5c041398ce6095427386cf0d9a197437f81391082396441f418f804a063c1cd8000831f009423683f9067e103419c818b065a17bc0c78d3f035a3e9a0c7c339004a11b419f818b081a0cb42f783f9037202447be822b061607c40e68273022609bc0c1c2cb0001009619c833f031606e40488d09004a36a46988bcb056e17dc1458db5025233e408e83f91cc219841a88341031d04a62fb82ed038e060c31a821b04de1a4c7e5402586720cfc0c581b90122103419685ef0b3a00942d9812908120b3a094c5ef1fda0fe407b8fcf0b9e082a012c339067e062c206832d0b3a015c2f78d09055616fc22884910f0a182c185839f071e16bc2ae8e2d004a008c0098fa7020604a22dfc3f9083610fc30485b9998e16da2cec13d1fd204822c3cb89073a32522bbc46d07210eee779802307750e6e20b8fec872b17cc6878fce809f2eac5b2804f16e501860308d93072315dc1cf83a107362e5219ec3910cf20e5419e458399662e441c98cb481970dcc06543f58e4e0fd401341c38f362fca027cb6d1746013c5b440cd8efa2e045bf81c3019915de1cf8cc5073a2e9a2abc0a90df914e62b985bb108616da299c5cd0c320e2466387028a5f106c30484fe81970e7c0654499a03e1262296ca7f00d114866d4832c8a2709dc11a40cb83a6032a1cfccc1174a0e7c668450b8b322cf412a45099aba0ce21edc24d07b5141e18388e485ff0bfc652450587822c6227dc113061513de0b684dd8226002214ac40d066d071614a830a817302e40e244d59a12)))) (q (q (ReplayFast.packedGroup 6 0xf8c028402b800a17dc015833516b500ae00280070056013c232890e809f17dc15b8da90562085c17640478f0a15c41bd84c3097e16dc2868442800b001c027879f067e06bc2ce800501e62e7c03781f303c607c402a82cf0c6a011c003879f067e06d407980f506721f2c055830b010a07f41cd82fe810b001c3cf83290206035c0118d0702250156003804f030601ba027c2a7000b00140f58005000e1ccc027879f067e06bc2ce8055059e174c2e682bb0572147c3e581f3096a0e240d64055800e013c3998005008a1e7c19f81af0b3a1f2c0f981e30c6a06b4023c5f3008d013e3998085000e013c232815a809f001c16783a50526001415d84b500aa0cd482581f3044a085c371825b03b21f2c1858767009e0dcc246825709921284710404f8c9e0e44126842908623804397804f09460e646068bf680ab17342e98055067606bc056859d070a147a042c005008a0b2c399800703e6021419a802b0112094c1bc85ef004638840e781028113001c002822503e61f2c2624085844a0a4c00383a503e601143e58055067606bc056849d17b2040c011837909890016003806f05320012037cce5059a17342e982d3067e120409e804781c2147a002c0070526001419a804708ca0a5c0ac81190a41011e0038005066a00ac14982d3059a17442e6804700de13fc304825709921284290406f800e1f2c04480d88057117470c400585260b4c16682b904ea001c1d28ce5057617342e987cb00aa0cec09e81af0a3e02b41c58e01070a001414285910ace0c4c135400780560c3c2f48d410c06001c6d482b70165001e0158bbb005617a46fc830f000e02bc03783ad0912033c02d89490cfe12ac042840d072e0d92042c08d067d01be015873b0056350405785e90c0614fc6fc8447061e001c04280eb06ae07ec0ec8225067e0ce426a840d02da1684004861b0926024c06a806f0b3209543228b3b14dd03560738a7281270be400485e901aa01bc07781291306024c4c0412996761a1435440ef861e077a073c82114e222cc0738a6881ab0bec436408599ee07ac2bd8ec1010a0352075c02b015e37e4187800701d60b6418e831f01de0cfc26a82ab07a6380427b40ef99ca17a4301830f054a089405682d3059a12b41fe86fd1d0d03ae67285e90c060c3c0c780ef081a05b419c82a5044a0e5c33781b905a60b346a780ea81df33942f48603067e0cec14982a5044a38846d382d3059a353c0cc80eb8ba635541e940af8abe00ae0158b63005617dc15b8bcb1a6236a400380891ada02bc6ea82a71a0633ec67c8d9902520bb400f8beb04363f2c19e40af811200ac1b185f7056e2f2c6988da9000e35b40f180af1b3218541a18bc5172e046c18c8191042e03bc03a80ea81df17dc0bd86351e1a19ac2268f8481d701ec1e940af811200ac6b685670c9e36a40f18363056e398478682430b320f3c630408981de0142015c007015e03ac2b9802b0a720cfc19c818b0112380409c85bb0a1a16da09cc0bf07a503e6147805081e71c4439940eb8056022424081f303610226003802b011202bc1c480eb05a60b3c15d84b4811301e403a87330eee0222075c0af0056038606680450596078c1fa851b0a5608ca066c2350a4a08aa015c0af0056001c07580cd05a60b3c12d82bb004a0f4c1a684b4819b001c01580af01d6033407040eb801a01d403d873307a6346c37840e19c020a646b280e103e607c437883d281c33804166802507a50336057838b0be600ac00380e105260a9414c830b015a359406682cd101e078c0f8822504e20e42066c007015e0e2401580250a2a0f4c127846d1a2612242558380815f001c0158ce5019a15cc73c8dd5054e3cc40c580af059e174c2e682bb033a04e432980ea815f15cc2dc80ae81d702ac25840cd80563394066800701d6351c07940eb857617342e9819d049e13a407581f301e7159c0e240eb89020ffc14980d98ace0a12066c007019a15cc6ea82a71e62157482e818b04660a0c19640cd8be600ac00380cd03c607c406c82cf0ba6174415d819d0b6203ac68e8217041e1422075c5b101c217cc112837d055e0ce206cc5f3059618d431580f308da3f3a066c5f305a60b342e982bb0416067407c81410ca6036414980cd1dfe2d7206cc22b066e083c7f840cd8526087c77f802881130224399402b8056001c2478da307f201fc6728157038210bc5c380f7019a036433082cb04dd0366166820d0572159c1648293050903361c48236811315ec3a5402b800e123c6d18ce502ae070401580cd03e60222066cce502ae070410680898616159c126402b80fe001c672815703822e1c07b80ff091e368c1fc82c301c218ac11b830b05720b2c1d881bf01de090c0158089043e0932044c30b065e02240668e46805717cc67283f900fe08ac13f80290526197c2944007805636a415b85f7000e0c3c6a085eb01670ac47cd4061981602ca003c02b1ada001c03080cb8c9e084a030c3631ada36a40ec85e70a9e03bc3ec87d70fb6092c3ea402b8056018406585e90c063504187855f044a07c419f8d09071a008c0818000819737e421485e90c06350418782d31b3a004c238861b031e157c1c6408d9c420cea030c061005617a43018d41061e1cec1128373067e13dc19c40618056001c6a0830f05a63674009800d059a) (q (ReplayFast.packedGroup 6 0x982000c0010abe033200cc0430d5d0006066830f0002013c6d48001009e006406685e900fe00ea00ccd410199000606685e90e7639fc67a86c308ce000400c8b63056e018c0f8821b0b26040a031cda90033001470b80cd19ea119c3618001086a1cec04280091cfe0064031857b07b201ac11484710225018e0668cf508ce1b0c00089e70bd234ac39d800500c602f203fc21b0bd501be2008efc80d7279c2f7800501aa0fc430e841d064a09e401c822a8033001400c8543009d0186037816f03e900ee02782b705620bb200cc0611c1e0ae400c83c912cd00660308e0f0572174c61381eb16c617bc002803b003201ac67a846701aa02f403f822b001a0a4414d86bd0ac20c9478e80a9054501ae030803b0032030400483730c9e159c0358cc4803300640fc403b984e383c0f580c10d86240c07f8755007607dc0464063807217bc06a806304561c1c25682a31c52187201dc2b70572159c01d40d5842a3e9c09a40cf9b221bbc27040cd8182001404440c1800a01845b180168167009c31a80d1087d02be0608c3e815715140e940a78bba0a7a050c55303a5026e7a6834880cf019c04d81a71225026e417806711a1024e5848acb07562b9a044c08905ea0bec4684089917a0c045274085882e021202ac0550fe9016646b805911b9021621a848480df3d5c1a386591c3d01465b78093184500ee042868b011200ea027c04f00c2014400cc24f03d605942bc80911c1e0ae42e685d30d4a0062028c06103d601447a7804f08ce014603080510d8e01ba048d02704bd01460308c27009e07ac70782b90b9a174c127806f00a2024414e896704fa091411580a7029a04fc7c2409180c2383c037800519ee013c127857b1c8213a415c81eb1206309c071832703b6024400b809b013f0f34357409b857217442e981eb0136027c2b3864f02e9027e2bd8e410ba2174c0f58389176218641aa83cb20ad026e2bd83cf1d7e097c13182910796168c1c38354812320c42b68311012215441af84110d561ab436687010bf616f4272406f809e01840f58903000a0c9c00b856d06e6076c659806b80d601bc5924095806e149a048c56d089e0c42042c23504ee08c2028c0510762006c29d406f86b60d7c58b406b86ba0d7c58940678342067c5584063814e0254033405590aa068c417404f800a013c01d806300aa385c20e405580aa013c24c8e19009e00ec031809f083a07ac030404f809e001404d8091036e0c9c037814500d601dc04281370c921c6438b87150e3d021602a804f001a006c0028327013602440db8b7b00dd013e02a80a1009e018470781eb184e174c2e682bb086a021430384a11f620fb454086d10d620332042c0ab032e132a027c0a1000a01540308e0f03d6309c2e98d9d03f6004c01f80850d3e13042618db519ee11f41de80170f96013a042c0550f9607ac0fd81f9010a111c002832700aa076c36380af0e36160c218812a815f20c42b68cdb1926144437540ab83121672050c055091601847078c270ba6173407f809f0836064c7e7409f88ba0152049c3931849015600281bb00aa024481b803b00de0514035809f013606ec25880930256156c314878702be1e42049c71905f61c5a037c06b00ea01dc397864905b61c5a02ac005002e018470785cd00aa01bc30280a080df018461381eb00aa367401f8e0f0ba6173403f80850d6a07ec002846d0abe024c03781131c0202ba049c431079e0c9c089809280ab018470781eb0ba6173403f80850572309c07f82e30156023430282b900aa17342c640ab80c2309c70782b905c603fc0f585d30b9a01fc04281f7082e117c05540af87821baa055ce0f057207ac00281db04d20152050c451064e323422b8b48812702e415a8c9080df0c9c0dd806e811b17442e982490a5d022604b8214810b07ac2a5855d1fdd01fe01d8689018a025c015406f856a04ac2524067855a403a030c00505e101562b385130d1501461d8848908fe009a027c3c114ce0bec47a404b85260a52020c45310ad0096020885a800b009400283a5007601fc3cf84650366088c10e822905260b4c166863719ca181c63684a1035100ee386806900720b4a015ce9104b9009600280251b52012c6984025804a37540028d0509320b4c1138148804b00ac0028ce51a8e07cc6f281e90b9a1744682803b029a04fc2208025202213f201dcd05007214b2015c02b000a0a642cb8c26805700140158219044600ec0ec87331ad2089c0f18e71009e0b3c2e985cd0a2a1b8c327805100fe019c19c823d00aa0e142b5806f19fa0182037ce710c9e35a40378155088e03e2037c14700c301846684055867e050c67e844080a300141118499067d013e002802b0097088c2cb404784de1102015c00505a60b3401c85cd0ba200ac1878d41009500ae00282d31a0a0cfc399802b059a001416980390a2a0874371864f195100ae1998004800f01ec03a83c10f41001600380051b520adc015879f06720cfc18c81b516c6013c0288785008e122c1584051973e17dc15b805106860ac4011840505da147c10d82111f95014622e83290dde0282027c0051ada00146d485f7056e001c015804f05da071c698879f1796084402886150685014619480f7206a1bbc0b1404f86720cfc0da879f1b520adc3e582b105ca0ca473084f11f52) (ReplayFast.packedGroup 6 0x1be405188ff0e8e1d14018406180b20184050c54d01f1018600085f900a601844e585d9000202aa030c9f313da05844f040598096005402c806102bd01ce18290131e5a115446b406180a6005402c832f05ee0c148098e9902c222ba02cc053000217e44e5804b00c227bc4fc888b1cb20c1c38089350d8201cc73d403b80b20284005803a814300040828053009617e406c800100b2002c05085d901a903661f5884508da2fc2060c51112010186000805302a1016600a80610077014c1978305202617e401d80010096180437c86a70182211447d88ef1d8e0d6c02c40c18bf2014c182803b0c021be419790130182036405189008183012c18286010e021b0437f869b0df21a3436480c111d204dc46b40c18c021be47668e5500b1018600a800113360004029804b0bfa1c04360806113de0fac406888b034212ea030c00101a9014e0308da900a611ec0b340a7822a041a029c0a700c2012c2fc80c100a601846d4804b0661014e02980611b52012c22e832280a7029c030800b1b52012c2fc805301830a646e283a5018219f411540c1853200dc034825d0022288a053c0611b52029c0b3405381ba014c81983f6814f0a9c2ba858b1b8a0e940f08a22814327b44f088950182204a030c001014e05d4025806102be02844fb40a780c2012c0f24061814e11a40538061009608e2053c1750096029c23d800102120382086c3f30d75035608680ab9d2e0a7c0a240a78002012c26380ab05ee0c1408c81491d32029c45740ab800205140a384b91d2d01860a180f508f6000402580ab02da01840c185fd0df21b5c06a830502f2246448b88ef1eee24120bcc305030617f437c86c90dee122c223818502f21d220c2c91f081e081206ac16d000226ac0558175030617f437f86311cda03520c1ce6d147505b60a180f508f6000408681499d32114c0b1410d828e114c74b40ab800205d402581bd0bfa1be4055810c828700040ba804b028608bc2fd86ff0c6204340a48305122e402448c41498bf61bfc31889f5201226aa0a1c1750096050c00086010df202ac73686010dfe18c437c86c900020524182816d03a505e6162837482db26ac51f8faf11e1052630086ff0c621be436489ab0a8e05b206ac14901a902ae3648179060a248405588f282f327ec05589de8287000402584c70002180437c86a702f20c1417b8e99028622ba0bcce970d4e050c0a240e185be037419885111d9a03843128303110505d615381750aba03d42ba8b1b08f61a240c3417581ea11ec2a5416d93c227f42a280ba81cf039c8094165860a0bdc45f413f9afe1c0436086ff0c620c1448587510ea6246c47d844b006103fe73d85411a1202fc1f9406189160fec07f8061027d028e36480a282c70c1474f415f85ee11d20adcdcb0afe3fe20acc9d902af3c6474541558d9226ac7d7854713a105460a28e9702c226920a4c5471359051e3ef82fb1009051644182fb1341050e1b0883b053d04de2a28455096e0d747d784950786081c1d140a386c2028a081cc4d075d001e089800681e717e451740d5a01227f2061c03f01a902f623080c2814b0fe42308178812b0c14457404b81ae025402580030be20c6c0a180951002012e05282990096000405e80ee81870fe46ec8dd102362a0420583690a5d02f60a2804b000211a407940a5814a040c0258447012a00040a3813707f217dc05e812b090e0ce419f83191a2e3e1406182e5045504de00081470206025405e8136828f012c000879f01dd040e0a2857904be02540818dc4828b012c0008108828709ec1538ed50ab2084433b8aa50d01012e025829901e9050660b8c6b0406323209fc0ff07bd012e04a804b017b156475b404b814a012c04a8001027e02f418d85f1066e04dc2068f7d0d7902f60008fd7017904fe04a8801012a1714025879f030a121c09ec3f908c217dc08d8f8482570fe46f18065025504de3b38d4507f21174095c2510b6a0402081c3170255012e02580a58af2097c132827d20a1012e0008095014a17dc7be8103017a0c6c001804b1da9040e04a8ca71efa005400085f7020502f64d680bd1eb20f82081c10306361af2052c0950002005405285710af20ce418d810385be040c0eb40a5814a025427f85d10b92136c09b825f04fa04e651182e8826f04dc6c5833e826f029427f809509b60d6400081371662090c082860b067e130c5e187ef03860f1a09bc11b08ca102a052c0a50af204d2052c0a509e61e7c1d282590469029604a8b5900020d5c00a830d1cb21be435380a503ad04d61328ccd067d04ae1228f691ec104a638086c10df21a9c22582011d8d029606e830506060d640524119860a0bdc44b40a5814a21aa084c3f7089e0372062c0c504c903ce07983f68207223c1828303067221e41848ebc81ff0944084409581ae03d42bc8ec116aa1e2414c809481f300044d6405380a6114c06e40f781c2220a07ac00102cd03ce22d805381e60c1402940f38ff20c1c3ef40ef87ee1154075c50f01cf0c1c182893281c30c1c47640d9860a23da06bc0011ce90106225804081ab02446158097048903363418adb08a620f2060c41f08a616f414f40bd817a0ed445f40bd85f20bec43c408d8dde01aa042c84f075620fa03fc4611bcd01ae0e6865a80c7075423c404f863a166a01dca3908b2))) (q (ReplayFast.packedGroup 6 0x11400781ef01fa0dc408380191cc20fe47a480bd0d2e123c243801706a6328464a80d701260214024816b182a015420a8039194a0e745c4405582e62fba024c5f708160bb420a8221024d01162bc81ef01fa006473084d909b605fc08e8de92052123c5118090806713840358023802202a200cc0191c220adc73a4019857a008c00c83f90af6021c07880450d5d006615e80230066012400c845f056e03e2019c0231a8a0af400c845f056e11841fc80550066108202ac60900be06ea00cc013001a0fe40328609003202946f38d15006d008e15f82bd056e015401380230ece037c1284023857a015401180670c12198c0dd40678046015419081bb0d42043c6ec9043072e0382011c05506420a2c0118e8300da017e206904301ce3712011c05505160af415f8027056e0fe4304866308e605a40808d0900460d3c068831516c1015603c80551aea2d5419080551aea1a5c00f82b707f210cc1bb842101c61de403d8075053201cc1e081d90f861f143e085c10edd015600f83210ece0ca42459029030100ce02280f8805b1a2406280688047047c17080d88043019c02a401b803600040828417083202ec095401b8042006c01184071a323634019802d189500ce007801b00420372016c1d9005a0afc08e8de901aa008c007809d0042006c2fb901501660fb41ee807d033210ac05680c7046900b608e81d90042006c01184070246034c06482d51fc2052c0a68d19077e2bcc2768235005a2d9c5b78b6b0222195c3208033025e2d7a016c3bf01a6047406482d5005a04d423b805f0c7218ec32a864102222fec5fc8033176504d60ec8af309da08d4097c3cd2052359206ec0dd09e205ea094c4a90a6a3ffa03bc54f00ea01e403b82f318161d62092c31b16f9027e04f833882330ce404f833e81632dc40588bbc822b002c2fe407f800201fa086c005028d03460c580d0808f100c023401783de005c025410980022692083c50109f2136415440ef9a6639d206bc925120e0eac47a4085810a2162041c4bd0105027e0c58f7881371234018408980020402020cd5f0671005e2bc81ef002e3c140f3809f0c15005e02080ef002e158c04440178082136c0f7857901fa035c077809b002d03be26d8b551446371206bc57903de03f402084db0b9203bc23c8b551a96005c10f80d4808307bc2bc897f0082182c1e6826480830a6406b4015802a3aba012c041004903fe0e582c0817f02fc78a40198092006207cc031015503de04080e50b121e52077c5790b2a13bc35940d981b20cea073c33501c304bc1a5409b83de15e43c4809b0d5e021c2ca8e85004d03562fb80d481bf122c331409b801e008c08e84050136170a06ec36706de13d206ccd0b0671035615f8fd881a3047c0c68a331bd5030e12883ee81830d7c4eb40bb857e034405140ab824a26bc18288bc8153075404840a384223ca2050c5f91395026e04e832b18ca02a46c34095842217dc232811b154a339c21f8931093e3e5c313407380f21dd2020c04114690186104845308b2278a029c0011cea014c2a884e303a5014e000805300c2123c67b816680c301844d5807309c6046474c858102c901864d584e300c23a5c2ee83a900b201ce000807301ea35fc37f80530af61b144d6857b0542056a039c0011355018608c807280a7138c000809500a6018204ac14500a700540298305012a014c17d803103b2026c2fe86f90d9213ac1ae80ba813717744ca4053802a00c40ec809b02321774029409b802a21ec2ee803103b2014e02985fc812b00c40ec8d7f00a71be436484eb06ba074a01bc0c30d5d00c60008e75009600ec0188001006e013c0298e4b02ce0a646e2833f063e06940864073932a0bec43d40378062012c2fc805301ea392c14c8dc5006e0c742ba858b03c20912029c00100a601cc4d2845900ff058c0a34073802a00c4000804b001218044d586f909a61b24718814500c30bdc04a403b8002131a018c0310002012c2634031806200ec03084551dae01ca036c1ab02790186018805300022eb448a4031807601fc22a80610532111c01880530096026c0e985c500d900de2b38036813700ec03f845902c601ca03fc07300a60cbc182814e806f0a6411a822d006e4152039c03b000201cc22a8d3880e7000402989a480db026c09e40618076000402980ee8077005401d81650076000402cc89505f626c201dc053065e00ec17b830520260164457830506060bdc72c87010d821bdc66f86ff0c621be434685d9065e03e40368497097616b42d4873902fa09b46ab405980a60cbc01d830520260c0c72c86f719be00c4153805910ce15d42cf815711d500ee00081450076396437f86310df200040aa403b9cb21bdc66f80310002014c153805901ee276c2ba803a80b30a9c72c87010d821bfc34d86f90d1a1b240188053065e01846ea80590aea2c6c09a8c4100fd0166000805880c3014c030858b01fe2c6a030ce590e021b0437f869b0df21a34364800100a60cbc02cc0e7026e0fda01dc59f02b100c600a803100b200ec091800100a60cbc025806107d604fc1ea40618062012c0af803100a6000402589ef13f2222c4f28e5901be04a2018c05901420184029832f00e6018402980590076048c19782f7060a404c0188927018223da018ce59115e1c0436086ff0c62) (q (ReplayFast.packedGroup 6 0x3406d812105c20ce2006c0090bd2000c2ea800d001e3662002c0091bf20c3c2168431084e000c6998005024236340064017801217a4301800b021600646fc84630212111c02e8229067e066c09d401598961b4c63e400b80120064004830f0002000c0828df908c617a4301800b0e5e08a408c400b80120c3c0008003020a049c004830f1bf2118c2f486030452027a001c0011a82000a004c0010005001e00080e50f2a177c6ea833f067603dc04082890612184c00486e4800b17bc01040038156001c00084c700a6000c00280f48007014c02a801b0df2002c00180010062076480b801505ee199a001c0171d2a000a00bc003060a014c00d86f901ea1b2402a8f1f002e0014458401785ee000a008c2f7002201fa001c0011cea00044d5805301ea0004005801b0dfe005c4d680030af61a5402c40178af60a640008f210afe3fe44d54013828e0bf40b84011903e22c4074887c801f004400984e0801b044c02a40098a920152001c003000f005c07a4003800e000400180530661000e145800306361b6c007800900020074006801f00ea01ec0ff803100ee0f4c1bc848f0e9615cc151400f801e0024699831b190610dc09240098012008c1978025009e009c00782d5063634cc001852305ce3f94216816b16b2314c12085550281009e00780250636000c2918aa4804b17e42b382a71002003a003c0011fca001a011c4a91a66014c00084c700461344811861f063e009c012848900b6135c82640278bde18bc0948db9089201ba012c5ef0002040c0764023800213448118057095214d408b804b1cde03fc0374021895e1a440ee401b80360084736800b1afe0004002830c8043006c0028021000203aa010c00b0c02115400d80050565006e00586010042006c00080f28043008424f800101dd008600d81150bb6002c6bf802115760bf401140218036002c3008d7f004202540664023801600044f5401b822a176c01180250236009c01480010636320c145801b06061d82014c0230041009e011800b0c0235fc2fc8fe515390096011800b0c0235fc2fc8025000201841818fe50ac9008e0058d7f16b21804066800b0c02111c08a85d70366046c3e3890f0072008c5cb80a68047243c26682190135008600586011afe291200dc00b0142180200cc30f021900561ae80c0801f014c01d400780a6131a002c0070046006c0078697003217dc1fc80051cc20734035808d099e3c341a883290376000471380c308420f7c304801504461c343448227011e086404b809902d616ec1e085a10efe020c47840158376076412380210436159c1128c530b4e009c26e8014804f01446118b6f17ca307c01a828c804306ec013864f053a0082013cc2f171e3274651802f1931008630485bb0c9d001600380050046006c00780190bee0fe4730808d1c4e006c1fc84211d2618240134007803607b41908006802b00840ca80150fed001e011800701760222003c3f90032389400783771bce0fe400c8e25001e0ddc10880230146035421886b72072001a013ce11053202fc02040238032008c6e883f90d263e22011cdd91ba20fb411d838c8037009c00d802308c2046c00c85f707f2379c20d80fb0c1203f4048804703aa101a013c01b004637646e883ed08c2046c007801907f236440b78d8f068a198c2038027150218243498043007a0bbc132837f02a5006e011846102360fe42bd80711b2a0db400d402387f2008c014802d005610843048211039100ae015802904221a02016c6970032008c168802d0af60122016c023005a1a5c00c82d11d260122016c02b0052140c00c80230ece1a5c16a83f90c16123c2098e25037600c40ae8021008600f410880b1186a30dc5b88c1b183a0e84026402b8052008c00780190bee0fe4712802d0c1215ec2108377008600cc14c8dc5062e00aa019c02300320b4434b8048805b00a400c802305a21a5c07e802d04be0a6402480191cc214742fb83f91d2603c406a8438805b00a400c8e610a3a0fe469380190bee04e2014c0190046003c34b85f707f200a42b38575053a097c13280630bee0fe473081d509c2004c1f780af011500a6190801900460b4434b80290aea2fd40244029801e1a5c3278029001200da014c023001e00642fb83f91cc2033c21080290c1209bc019402980323984011800f0bee0fe4210824d0c1200b400980328047003c34b80230aea00a4065403781720f3c66a40298422008c2bd8575001e0fe400c803f1c4a06040148037008a14dc7ef843d049a015600086be805300fc00780230af60fe400c8e25030200dc28c8055007240e405d802880ab00041158113053239a2022c0230af6003c1fc80191c4a060401b85f700124194089803900d21a2414d802a807f003c00c8e610002389a01bc3f90bee00640078e61006e09bc69f869309c100de1fc85f70032003c011857b1cc218241378181083610c47fe4023807e00dc022801b00aa017c00c8e61001e13841c583f901fa009c06985f700460fe4247902507a210a434e405f808a0064730803709be199405a4055808a17dc1fc8665088100de00c80450bee1994023402f816e00ba00dc0fd003217dc1fc841708821ffc1a28a8107f2006c0bb4023804600da022c045007f004401f86ae809300c44e04045823a0222007d0290af2) (ReplayFast.packedGroup 3 0x120c3c002800b17de000400180070025002e00080030209001e00487cb0006001400080071712048c0dd8105185204c45f740078012002c0038c29024617a423181090d1206840d38bd30c0608841138229002a314a005c001000e30a40918ca5025a04cc6018ab317dd001e00487cb000a048c0dd4005800e000c000810517de000c00280010021001e1878008800b0024000830f0bd2000c0058f75002e0014082800d0312001a006c009061e00040018df908c6002c2f48f75002e0414002800d1a16001e5f780090006157c1878006801b00242f48f750abe37e41878431084e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22166 : (runProg 6 (evenMask 217) (s22166,get4 s22166 0) p22166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h78 h84 h92 h93 h100 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R (R (R (R Z6550 u28 28) u40 40) u92 92) u104 104)
  have u125 := (R (R (R (R Z6552 u28 28) u40 40) u92 92) u104 104)
  have good : Claims4 f s22166 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4777,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z5418 u93 93),Z917,Z917⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7250 u28 28) u92 92),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z268,(R (R Z4940 u78 78) u100 100),Z268,Z268⟩,⟨(R u71 Z1171 71),(R Z5586 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2346 u125 125),(R (R Z7695 u28 28) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3570⟩,⟨⟨(R Z487 u78 78),(R Z5020 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5699 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R Z2612 u122 122),Z3863⟩,⟨⟨(R u7 Z716 7),Z5286,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R (R Z6834 u40 40) u104 104),Z1788,Z1788⟩,Z2826,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4819 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1006 84),(R Z5446 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2187 u122 122),(R (R Z7444 u28 28) u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z327 71),(R Z4960 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1223,Z5612,Z1223,Z1223⟩,⟨(R u107 Z2434 107),(R (R (R (R Z7754 u28 28) u40 40) u92 92) u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3674⟩,⟨⟨Z540,(R Z5048 u78 78),Z540,Z540⟩,⟨Z1597,Z5773,Z1597,Z1597⟩,Z2645,Z4022⟩,⟨⟨Z771,(R Z5329 u93 93),Z771,Z771⟩,⟨Z1838,(R (R Z6869 u40 40) u104 104),Z1838,Z1838⟩,(R Z2874 u117 117),(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5509 u93 93) u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u107 Z2239 107),Z7510,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3373⟩,⟨⟨(R u71 Z363 71),(R (R Z4979 u78 78) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u93 93),(R Z5655 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2487,(R (R Z7808 u40 40) u104 104),Z2487,Z2487⟩,Z3762⟩,⟨⟨Z576,Z5209,Z576,Z576⟩,⟨Z1659,Z5854,Z1659,Z1659⟩,Z2667,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨(R u1 Z814 1),Z5350,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,(R (R Z6954 u40 40) u104 104),Z1931,Z1931⟩,(R u57 Z2941 57),Z4532⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4923 u78 78) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1126 u94 94),(R (R Z5530 u93 93) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2272 107),(R (R Z7623 u40 40) u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3441⟩,⟨⟨Z436,(R (R (R Z4998 u78 78) u100 100) u117 117),Z436,Z436⟩,⟨Z1379,(R Z5682 u100 100),Z1379,Z1379⟩,(R Z2556 u117 117),Z3827⟩,⟨⟨Z609,(R Z5235 u100 100),Z609,Z609⟩,⟨Z1729,(R (R Z6726 u40 40) u104 104),Z1729,Z1729⟩,(R u84 Z2705 84),Z4236⟩,⟨⟨(R u84 Z891 84),Z5372,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1995 7),(R (R Z7058 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3031 57),(R Z4736 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z945 84),(R Z5428 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2136,(R (R Z7297 u28 28) u92 92),Z2136,Z2136⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z294 u78 78),(R Z4945 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1182,(R Z5591 u100 100),Z1182,Z1182⟩,⟨(R u126 Z2382 126),(R (R Z7718 u40 40) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3609⟩,⟨⟨(R Z492 u78 78),(R Z5035 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1553,(R (R Z5703 u100 100) u117 117),Z1553,Z1553⟩,Z2620,Z3875⟩,⟨⟨(R u71 Z736 71),Z5296,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1805 107),(R (R (R (R Z6843 u28 28) u40 40) u92 92) u104 104),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2830,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1015 84),(R Z5451 u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u107 Z2220 107),(R (R (R (R Z7448 u28 28) u40 40) u92 92) u104 104),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3322⟩,⟨⟨(R u71 Z331 71),(R Z4965 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1227 84),Z5626,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2439 107),(R (R (R (R Z7761 u28 28) u40 40) u92 92) u104 104),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3710⟩,⟨⟨Z550,(R Z5194 u93 93),Z550,Z550⟩,⟨(R Z1602 u93 93),Z5781,(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2652,(R Z4036 u117 117)⟩,⟨⟨Z779,(R Z5335 u93 93),Z779,Z779⟩,⟨Z1871,Z6879,Z1871,Z1871⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4865,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5515 u93 93),Z1077,Z1077⟩,⟨Z2253,(R (R Z7522 u28 28) u92 92),Z2253,Z2253⟩,Z3382⟩,⟨⟨Z387,(R Z4985 u78 78),Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5660 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7823 u40 40) u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3776⟩,⟨⟨Z583,Z5221,Z583,Z583⟩,⟨(R u65 Z1694 65),Z5860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2672,(R Z4084 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5355 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6978,Z1957,Z1957⟩,(R u121 Z2955 121),Z4562⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4927 u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1135 7),(R Z5544 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2281,(R (R (R (R Z7647 u28 28) u40 40) u92 92) u104 104),Z2281,Z2281⟩,Z3469⟩,⟨⟨Z456,(R Z5002 u78 78),Z456,Z456⟩,⟨(R Z1389 u92 92),(R Z5687 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2585 u54 54) u58 58),Z3831⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5247 u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1746,Z6762,Z1746,Z1746⟩,Z2735,(R Z4260 u93 93)⟩,⟨⟨Z899,Z5379,Z899,Z899⟩,⟨(R u71 Z2018 71),Z7078,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4741 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4796,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),Z5433,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7343 u28 28) u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4949 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),(R Z5595 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2396 u78 78),(R (R Z7740 u28 28) u92 92),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3644⟩,⟨⟨(R Z517 u43 43),(R Z5039 u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1560,(R Z5707 u100 100),Z1560,Z1560⟩,Z2634,Z3883⟩,⟨⟨(R u71 Z745 71),Z5304,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,(R (R Z6851 u40 40) u104 104),Z1821,Z1821⟩,Z2857,(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5471,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u107 Z2224 107),(R (R Z7456 u40 40) u104 104),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3335⟩,⟨⟨(R u7 Z335 7),(R (R Z4969 u78 78) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z5636,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2451,(R (R Z7768 u28 28) u92 92),Z2451,Z2451⟩,Z3733⟩,⟨⟨Z557,Z5198,Z557,Z557⟩,⟨Z1614,Z5837,Z1614,Z1614⟩,Z2659,Z4048⟩,⟨⟨Z801,(R Z5339 u93 93),Z801,Z801⟩,⟨Z1902,(R (R Z6896 u40 40) u104 104),Z1902,Z1902⟩,Z2908,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5521 u93 93) u100 100),Z1082,Z1082⟩,⟨Z2257,(R (R Z7590 u28 28) u92 92),Z2257,Z2257⟩,Z3415⟩,⟨⟨(R u65 Z415 65),(R Z4989 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5666 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u57 Z2509 57),(R (R Z7844 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨(R Z593 u92 92),(R Z5225 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1701 65),Z5868,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2680,(R Z4097 u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z5360 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1971 u104 104),(R (R Z6992 u28 28) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2962 121),Z4670⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4932 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5566 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z7661,Z2310,Z2310⟩,Z3501⟩,⟨⟨Z464,(R Z5007 u78 78),Z464,Z464⟩,⟨Z1393,(R Z5691 u100 100),Z1393,Z1393⟩,Z2596,Z3839⟩,⟨⟨Z657,(R Z5252 u100 100),Z657,Z657⟩,⟨Z1758,(R (R Z6788 u40 40) u104 104),Z1758,Z1758⟩,(R u126 Z2809 126),Z4284⟩,⟨⟨(R u84 Z904 84),Z5401,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2023 71),(R (R Z7133 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3057 121),(R (R Z4747 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4812,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z999 84),Z5440,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2180,(R (R Z7360 u28 28) u92 92),Z2180,Z2180⟩,Z3257⟩,⟨⟨(R u71 Z322 71),(R Z4953 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1219 84),Z5602,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2428 107),(R (R Z7746 u28 28) u92 92),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3653⟩,⟨⟨(R u107 Z526 107),(R (R Z5043 u78 78) u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1585,(R Z5748 u117 117),Z1585,Z1585⟩,Z2640,(R Z3996 u93 93)⟩,⟨⟨(R u71 Z751 71),Z5321,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,Z6861,Z1828,Z1828⟩,Z2868,Z4447⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4846 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z5498,Z1032,Z1032⟩,⟨(R u107 Z2235 107),Z7484,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3351⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4975 u78 78) u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),Z5642,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7788 u40 40) u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z568,(R Z5204 u117 117),Z568,Z568⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5845,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2663,(R (R Z4065 u78 78) u93 93)⟩,⟨⟨(R Z806 u78 78),Z5345,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1921 u117 117),(R (R Z6936 u28 28) u92 92),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R Z2929 u104 104) u128 128),(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4899 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5526 u93 93) u100 100),Z1108,Z1108⟩,⟨Z2261,(R (R Z7596 u28 28) u92 92),Z2261,Z2261⟩,Z3425⟩,⟨⟨(R u65 Z424 65),(R (R Z4994 u78 78) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5670 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2541 121),Z3805⟩,⟨⟨(R Z597 u92 92),(R (R Z5231 u93 93) u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1718,Z6717,Z1718,Z1718⟩,(R u84 Z2696 84),(R Z4200 u93 93)⟩,⟨⟨Z864,Z5365,Z864,Z864⟩,⟨Z1975,(R (R Z7000 u28 28) u92 92),Z1975,Z1975⟩,(R u57 Z3019 57),Z4724⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4936 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5578 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7681 u40 40) u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3546⟩,⟨⟨Z480,(R Z5014 u78 78),Z480,Z480⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5695 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R Z2607 u122 122),Z3859⟩,⟨⟨(R u7 Z707 7),(R Z5256 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),(R (R Z6808 u28 28) u92 92),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2816 126),Z4320⟩,⟨⟨Z908,Z5407,Z908,Z908⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7178 u28 28) u92 92),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3071,Z4768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),(R (R Z5419 u93 93) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R (R Z7252 u28 28) u40 40) u92 92) u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z269,(R Z4941 u78 78),Z269,Z269⟩,⟨(R u71 Z1172 71),(R Z5587 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2347 u125 125),(R (R Z7696 u28 28) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3572⟩,⟨⟨(R Z488 u78 78),(R Z5029 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5700 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2613,Z3864⟩,⟨⟨(R u7 Z719 7),Z5289,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),(R (R Z6839 u28 28) u92 92),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2827,(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4825 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),(R Z5447 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z2216 107),(R (R Z7445 u28 28) u92 92),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3317⟩,⟨⟨(R u71 Z328 71),(R Z4961 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,Z5614,Z1224,Z1224⟩,⟨Z2435,(R (R Z7757 u28 28) u92 92),Z2435,Z2435⟩,Z3675⟩,⟨⟨Z546,(R Z5050 u78 78),Z546,Z546⟩,⟨Z1598,Z5776,Z1598,Z1598⟩,Z2646,Z4026⟩,⟨⟨Z774,(R Z5330 u93 93),Z774,Z774⟩,⟨(R Z1839 u40 40),Z6872,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R Z2875 u117 117),(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5510 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 Z2240 107),(R (R Z7517 u40 40) u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3375⟩,⟨⟨(R u71 Z365 71),(R Z4980 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,(R Z5657 u100 100),Z1288,Z1288⟩,⟨Z2493,(R (R Z7809 u40 40) u104 104),Z2493,Z2493⟩,Z3763⟩,⟨⟨Z577,(R Z5210 u100 100),Z577,Z577⟩,⟨(R u1 Z1672 1),Z5855,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2668,(R (R Z4076 u78 78) u100 100)⟩,⟨⟨(R u1 Z817 1),Z5351,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6955,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u57 Z2945 57),Z4544⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4924 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1127 u94 94),(R (R Z5531 u93 93) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2274 107),(R (R Z7633 u28 28) u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3445⟩,⟨⟨Z440,(R (R Z4999 u78 78) u100 100),Z440,Z440⟩,⟨Z1381,(R (R Z5683 u100 100) u117 117),Z1381,Z1381⟩,Z2560,Z3828⟩,⟨⟨Z620,Z5241,Z620,Z620⟩,⟨Z1731,(R (R Z6738 u28 28) u92 92),Z1731,Z1731⟩,(R u84 Z2707 84),(R Z4240 u117 117)⟩,⟨⟨(R u84 Z892 84),Z5375,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1996 7),Z7059,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57),(R (R Z4737 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4792,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z947 84),(R Z5429 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7298,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R Z295 u78 78),(R Z4946 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1203 u20 20),(R Z5592 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2386 126),(R (R (R (R Z7736 u28 28) u40 40) u92 92) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3613⟩,⟨⟨Z493,(R Z5036 u78 78),Z493,Z493⟩,⟨Z1554,(R (R Z5704 u100 100) u117 117),Z1554,Z1554⟩,Z2623,Z3880⟩,⟨⟨(R u71 Z739 71),Z5297,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1808 107),(R (R Z6844 u28 28) u92 92),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2833,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5452 u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u107 Z2221 107),(R (R Z7449 u28 28) u92 92),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3323⟩,⟨⟨(R u71 Z332 71),(R (R Z4966 u78 78) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,Z5629,Z1228,Z1228⟩,⟨(R u107 Z2440 107),(R (R (R (R Z7762 u28 28) u40 40) u92 92) u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3712⟩,⟨⟨Z551,Z5195,Z551,Z551⟩,⟨(R Z1603 u93 93),(R Z5784 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2655,Z4038⟩,⟨⟨Z790,(R (R Z5336 u93 93) u117 117),Z790,Z790⟩,⟨Z1879,Z6881,Z1879,Z1879⟩,(R (R Z2900 u54 54) u64 64),(R Z4486 u100 100)⟩⟩,⟨⟨⟨Z88,Z4866,Z88,Z88⟩,⟨(R u30 Z1078 30),(R (R Z5517 u93 93) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2254,(R (R (R (R Z7526 u28 28) u40 40) u92 92) u104 104),Z2254,Z2254⟩,Z3385⟩,⟨⟨(R u1 Z389 1),(R Z4986 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R Z5661 u100 100),Z1322,Z1322⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z7825 u40 40) u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3778⟩,⟨⟨Z585,(R Z5222 u93 93),Z585,Z585⟩,⟨(R u65 Z1695 65),Z5861,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2674,(R Z4092 u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z5356 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z6980,Z1959,Z1959⟩,(R u121 Z2956 121),Z4624⟩⟩,⟨⟨⟨Z194,(R Z4929 u78 78),Z194,Z194⟩,⟨(R u7 Z1137 7),(R Z5548 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2284,(R (R Z7648 u28 28) u92 92),Z2284,Z2284⟩,Z3470⟩,⟨⟨Z459,(R Z5004 u78 78),Z459,Z459⟩,⟨(R Z1390 u92 92),(R Z5688 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2586 u54 54) u58 58),Z3833⟩,⟨⟨(R Z651 u93 93),(R Z5248 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1755,(R (R Z6769 u28 28) u92 92),Z1755,Z1755⟩,(R (R Z2740 u54 54) u61 61),(R Z4266 u100 100)⟩,⟨⟨(R u84 Z901 84),Z5380,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2019 71),Z7084,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121),(R Z4744 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4798,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z5437,Z958,Z958⟩,⟨Z2173,(R (R Z7353 u28 28) u92 92),Z2173,Z2173⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z319 71),(R Z4950 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),(R Z5596 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2401,(R (R Z7741 u28 28) u92 92),Z2401,Z2401⟩,Z3645⟩,⟨⟨(R Z518 u43 43),(R Z5040 u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1566,Z5715,Z1566,Z1566⟩,Z2635,Z3884⟩,⟨⟨(R u71 Z746 71),(R Z5308 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z6856,Z1822,Z1822⟩,Z2858,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4839 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5472,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u107 Z2225 107),(R (R Z7463 u40 40) u104 104),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3337⟩,⟨⟨(R u7 Z336 7),(R (R Z4972 u78 78) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),Z5637,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,(R (R Z7771 u40 40) u104 104),Z2454,Z2454⟩,Z3735⟩,⟨⟨Z559,Z5201,Z559,Z559⟩,⟨(R u30 Z1620 30),Z5842,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2660,(R Z4056 u78 78)⟩,⟨⟨Z803,(R Z5340 u100 100),Z803,Z803⟩,⟨Z1908,(R (R Z6907 u28 28) u92 92),Z1908,Z1908⟩,(R (R Z2925 u104 104) u128 128),(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1087 30),(R (R Z5522 u93 93) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2258,(R (R (R (R Z7592 u28 28) u40 40) u92 92) u104 104),Z2258,Z2258⟩,Z3417⟩,⟨⟨(R u65 Z418 65),(R Z4990 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5667 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u57 Z2512 57),(R (R Z7845 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩,⟨⟨Z594,(R Z5228 u93 93),Z594,Z594⟩,⟨(R u65 Z1704 65),(R Z5869 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2683,(R Z4099 u78 78)⟩,⟨⟨(R u65 Z853 65),(R Z5361 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1972 u104 104),(R (R (R (R Z6996 u28 28) u40 40) u92 92) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2963 121),Z4684⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4933 u78 78) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7662 u40 40) u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3503⟩,⟨⟨Z469,(R Z5009 u78 78),Z469,Z469⟩,⟨Z1461,(R Z5692 u100 100),Z1461,Z1461⟩,Z2598,Z3840⟩,⟨⟨(R u30 Z658 30),(R Z5253 u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1759 u100 100),Z6791,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 Z2812 126),Z4286⟩,⟨⟨(R u84 Z905 84),Z5402,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2083,(R (R Z7147 u40 40) u104 104),Z2083,Z2083⟩,(R u121 (R u107 Z3058 107) 121),(R Z4748 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4813 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1000 84),Z5441,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2183 u122 122),(R (R Z7406 u40 40) u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z324 71),(R (R Z4954 u78 78) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1220 84),Z5605,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2430,(R (R (R (R Z7749 u28 28) u40 40) u92 92) u104 104),Z2430,Z2430⟩,Z3656⟩,⟨⟨(R u107 Z529 107),(R Z5044 u78 78),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1586,Z5752,Z1586,Z1586⟩,Z2642,(R Z4002 u100 100)⟩,⟨⟨Z758,Z5326,Z758,Z758⟩,⟨Z1832,(R (R Z6864 u40 40) u104 104),Z1832,Z1832⟩,Z2869,Z4448⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4847 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,Z5502,Z1044,Z1044⟩,⟨(R u107 Z2236 107),(R (R Z7502 u28 28) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3352⟩,⟨⟨(R u7 Z342 7),(R (R Z4976 u78 78) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z5646,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7796,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R Z571 u28 28),Z5205,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5846,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2664,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R Z807 u78 78),Z5346,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1922 u117 117),Z6937,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z2930 u104 104) u128 128),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z5527 u93 93) u100 100),Z1114,Z1114⟩,⟨Z2262,(R (R Z7607 u40 40) u104 104),Z2262,Z2262⟩,Z3427⟩,⟨⟨(R u65 Z427 65),(R (R Z4995 u78 78) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5671 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2542 121),Z3806⟩,⟨⟨(R Z598 u92 92),(R Z5232 u93 93),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1723,Z6719,Z1723,Z1723⟩,Z2697,(R Z4206 u100 100)⟩,⟨⟨Z882,Z5366,Z882,Z882⟩,⟨(R Z1976 u104 104),(R (R Z7011 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z3020 57),Z4732⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4937 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5582 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2342 u125 125),(R (R Z7688 u28 28) u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3547⟩,⟨⟨Z481,(R Z5015 u78 78),Z481,Z481⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5696 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R Z2608 u122 122),Z3860⟩,⟨⟨(R u7 Z710 7),Z5270,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u100 100),Z6814,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 Z2818 126),(R Z4322 u100 100)⟩,⟨⟨Z909,Z5409,Z909,Z909⟩,⟨(R u121 Z2115 121),(R (R Z7192 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3092 u58 58) u64 64),Z4771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4785 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z5421 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7253 u28 28) u92 92),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z289,(R Z4942 u78 78),Z289,Z289⟩,⟨(R u71 Z1174 71),(R Z5588 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2377 126),(R (R Z7707 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3575⟩,⟨⟨(R Z489 u78 78),(R Z5030 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5701 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2618,Z3866⟩,⟨⟨(R u7 Z722 7),Z5293,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1802 107),(R (R Z6840 u28 28) u92 92),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2828,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4826 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1009 84),(R Z5448 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u107 Z2217 107),(R (R Z7446 u28 28) u92 92),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3319⟩,⟨⟨(R u71 Z329 71),(R (R Z4962 u78 78) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1225 84),Z5615,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2437,(R (R (R (R Z7759 u28 28) u40 40) u92 92) u104 104),Z2437,Z2437⟩,Z3707⟩,⟨⟨Z547,(R (R Z5052 u78 78) u117 117),Z547,Z547⟩,⟨(R Z1600 u93 93),Z5777,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2649,Z4028⟩,⟨⟨Z776,(R Z5333 u93 93),Z776,Z776⟩,⟨(R Z1840 u40 40),(R (R Z6874 u40 40) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R Z2877 u117 117),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5511 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u107 Z2241 107),Z7518,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3376⟩,⟨⟨(R u71 Z366 71),(R Z4981 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1293 30),(R Z5658 u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z7810 u40 40) u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3764⟩,⟨⟨Z579,Z5215,Z579,Z579⟩,⟨(R u65 Z1689 65),(R Z5857 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2669,(R Z4081 u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5352 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6957,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u57 Z2946 57),Z4548⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4925 u78 78) u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1128 u94 94),(R Z5532 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2275 107),Z7639,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3446⟩,⟨⟨Z452,(R (R Z5000 u78 78) u100 100),Z452,Z452⟩,⟨Z1384,(R Z5684 u100 100),Z1384,Z1384⟩,(R (R Z2581 u54 54) u58 58),Z3829⟩,⟨⟨Z621,Z5244,Z621,Z621⟩,⟨Z1743,Z6746,Z1743,Z1743⟩,(R u84 Z2710 84),Z4244⟩,⟨⟨(R u84 Z894 84),Z5376,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1997 7),(R (R Z7072 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3045 121),(R Z4738 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z948 84),(R Z5430 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7305,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3211⟩,⟨⟨(R Z297 u78 78),(R Z4947 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1205 u20 20),(R Z5593 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2388 126),(R (R Z7737 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨Z514,(R Z5037 u78 78),Z514,Z514⟩,⟨Z1557,(R Z5705 u100 100),Z1557,Z1557⟩,Z2632,Z3881⟩,⟨⟨(R u71 Z740 71),Z5298,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1814 u100 100),(R (R Z6845 u28 28) u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2836,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4834 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5453 u100 100),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u107 Z2222 107),(R (R Z7450 u28 28) u92 92),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3327⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1232,Z5631,Z1232,Z1232⟩,⟨(R u107 Z2444 107),(R (R Z7765 u28 28) u92 92),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3713⟩,⟨⟨Z553,(R Z5196 u100 100),Z553,Z553⟩,⟨(R Z1605 u93 93),Z5788,(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2656,Z4042⟩,⟨⟨Z791,(R Z5337 u93 93),Z791,Z791⟩,⟨Z1897,(R (R Z6891 u28 28) u92 92),Z1897,Z1897⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4867,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z5518 u93 93),Z1079,Z1079⟩,⟨Z2255,(R (R Z7529 u28 28) u92 92),Z2255,Z2255⟩,Z3412⟩,⟨⟨(R u1 Z392 1),(R (R Z4987 u78 78) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5664 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7828,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3780⟩,⟨⟨Z587,(R (R Z5223 u93 93) u100 100),Z587,Z587⟩,⟨(R u65 Z1698 65),(R Z5864 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2677,(R Z4094 u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z5357 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1968,Z6988,Z1968,Z1968⟩,(R u121 Z2957 121),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4930 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5550 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2294 u100 100),(R (R Z7650 u28 28) u92 92),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3489⟩,⟨⟨Z461,(R Z5005 u78 78),Z461,Z461⟩,⟨(R Z1391 u92 92),(R (R Z5689 u100 100) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2589,Z3835⟩,⟨⟨Z653,(R Z5250 u100 100),Z653,Z653⟩,⟨Z1756,Z6777,Z1756,Z1756⟩,(R (R Z2741 u54 54) u61 61),(R Z4268 u100 100)⟩,⟨⟨(R u84 Z902 84),Z5381,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2021 71),(R (R Z7128 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3055 121),(R Z4745 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4799 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5438,Z969,Z969⟩,⟨Z2175,(R (R (R (R Z7357 u28 28) u40 40) u92 92) u104 104),Z2175,Z2175⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4951 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1215 84),(R Z5597 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2404,(R (R (R (R Z7743 u28 28) u40 40) u92 92) u104 104),Z2404,Z2404⟩,Z3651⟩,⟨⟨Z522,(R Z5041 u78 78),Z522,Z522⟩,⟨Z1574,Z5738,Z1574,Z1574⟩,Z2636,(R Z3918 u93 93)⟩,⟨⟨(R u71 Z748 71),(R Z5313 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1826,(R (R Z6858 u40 40) u104 104),Z1826,Z1826⟩,Z2859,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4841 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5492,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u107 Z2230 107),(R (R Z7479 u40 40) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3339⟩,⟨⟨(R u7 Z337 7),(R (R Z4973 u78 78) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5638,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2461,(R (R Z7777 u40 40) u104 104),Z2461,Z2461⟩,Z3737⟩,⟨⟨Z561,Z5202,Z561,Z561⟩,⟨Z1640,(R Z5843 u117 117),Z1640,Z1640⟩,Z2661,(R Z4060 u78 78)⟩,⟨⟨Z804,Z5341,Z804,Z804⟩,⟨Z1919,(R (R Z6922 u28 28) u92 92),Z1919,Z1919⟩,(R Z2926 u128 128),(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4887,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R Z5524 u93 93) u100 100),Z1088,Z1088⟩,⟨Z2259,(R (R Z7593 u28 28) u92 92),Z2259,Z2259⟩,Z3422⟩,⟨⟨(R u65 Z421 65),(R (R Z4991 u78 78) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R (R Z5668 u100 100) u117 117),Z1341,Z1341⟩,⟨(R u57 Z2518 57),(R (R Z7848 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R Z595 u92 92),(R Z5229 u93 93),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1706,(R Z5871 u117 117),Z1706,Z1706⟩,Z2693,(R Z4116 u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5362 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1973 u104 104),(R (R Z6997 u28 28) u92 92),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4934 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5574 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7668 u40 40) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z470,(R Z5010 u78 78),Z470,Z470⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5693 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2599,Z3854⟩,⟨⟨Z663,(R (R Z5254 u100 100) u117 117),Z663,Z663⟩,⟨(R Z1760 u100 100),Z6794,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z2813 126),Z4292⟩,⟨⟨(R u84 Z906 84),Z5403,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2089 57),(R (R Z7158 u40 40) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121),(R Z4749 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4814 u93 93) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),(R Z5443 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2185 u122 122),(R (R Z7418 u40 40) u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z325 71),(R Z4956 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1221 84),Z5610,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2432 107),(R (R Z7752 u28 28) u92 92),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3663⟩,⟨⟨(R u107 Z535 107),(R Z5046 u78 78),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1588,Z5768,Z1588,Z1588⟩,Z2643,Z4010⟩,⟨⟨Z765,(R Z5327 u93 93),Z765,Z765⟩,⟨Z1833,Z6865,Z1833,Z1833⟩,(R Z2872 u117 117),Z4464⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4848 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),Z5507,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u107 Z2237 107),(R (R Z7507 u40 40) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3353⟩,⟨⟨(R u71 Z361 71),(R (R Z4977 u78 78) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z5652,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2481,Z7799,Z2481,Z2481⟩,Z3759⟩,⟨⟨Z573,Z5207,Z573,Z573⟩,⟨(R (R Z1656 u94 94) u128 128),Z5851,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2665,(R Z4069 u78 78)⟩,⟨⟨(R Z808 u78 78),Z5347,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1923 u117 117),(R (R Z6941 u40 40) u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z2939 57),(R Z4510 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4921 u78 78),Z141,Z141⟩,⟨(R Z1123 u94 94),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2269 107),(R (R Z7613 u40 40) u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3437⟩,⟨⟨(R u65 Z430 65),(R (R Z4996 u78 78) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1367,(R Z5680 u100 100),Z1367,Z1367⟩,(R u121 Z2547 121),Z3823⟩,⟨⟨Z599,(R Z5233 u93 93),Z599,Z599⟩,⟨Z1724,Z6720,Z1724,Z1724⟩,(R u84 Z2699 84),(R Z4208 u100 100)⟩,⟨⟨(R Z885 u20 20),Z5367,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1990 7),(R (R Z7029 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57),(R Z4734 u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z4938 u78 78) u93 93),Z247,Z247⟩,⟨(R u71 Z1167 71),(R (R Z5583 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2344 u125 125),(R (R (R (R Z7692 u28 28) u40 40) u92 92) u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3564⟩,⟨⟨Z482,(R Z5016 u78 78),Z482,Z482⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5697 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R Z2610 u122 122),Z3861⟩,⟨⟨(R u7 Z713 7),Z5274,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,(R Z2821 u117 117),Z4368⟩,⟨⟨Z910,Z5411,Z910,Z910⟩,⟨(R u121 Z2117 121),(R (R Z7248 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4772 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R Z5425 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z7254 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z292,(R Z4944 u78 78),Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z5590 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2380 126),(R (R Z7713 u40 40) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3579⟩,⟨⟨(R Z491 u78 78),(R Z5034 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5702 u100 100) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2619,Z3868⟩,⟨⟨(R u71 Z733 71),Z5295,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1803,(R (R Z6841 u28 28) u92 92),Z1803,Z1803⟩,Z2829,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1012 84),(R (R Z5450 u100 100) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u107 Z2219 107),(R (R Z7447 u28 28) u92 92),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3321⟩,⟨⟨(R u71 Z330 71),(R Z4963 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1226 84),Z5616,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2438 107),(R (R (R (R Z7760 u28 28) u40 40) u92 92) u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3708⟩,⟨⟨Z548,(R Z5055 u78 78),Z548,Z548⟩,⟨(R Z1601 u93 93),Z5778,(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2651,Z4030⟩,⟨⟨Z777,(R Z5334 u93 93),Z777,Z777⟩,⟨Z1842,(R (R Z6876 u40 40) u104 104),Z1842,Z1842⟩,Z2878,(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5514 u93 93),Z1076,Z1076⟩,⟨Z2242,Z7520,Z2242,Z2242⟩,Z3378⟩,⟨⟨(R u71 Z368 71),(R Z4984 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1305 30),(R (R Z5659 u100 100) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2503 u128 128),Z7813,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3775⟩,⟨⟨Z581,Z5219,Z581,Z581⟩,⟨(R u65 Z1692 65),(R Z5858 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2671,(R Z4083 u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z5353 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z6972 u28 28) u92 92),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4560⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4926 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1132 7),(R Z5540 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2278 107),Z7641,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3447⟩,⟨⟨Z453,(R (R Z5001 u78 78) u100 100),Z453,Z453⟩,⟨(R Z1388 u92 92),(R Z5685 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2582 u54 54) u58 58),Z3830⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5246,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1744,(R (R Z6754 u28 28) u92 92),Z1744,Z1744⟩,(R Z2713 u100 100),Z4256⟩,⟨⟨Z897,Z5377,Z897,Z897⟩,⟨(R u71 Z2016 71),Z7073,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3046 121),(R (R Z4739 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),(R Z5431 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7310 u28 28) u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3231⟩,⟨⟨(R u7 Z317 7),(R (R Z4948 u78 78) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),(R (R Z5594 u100 100) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u126 Z2391 126),(R (R Z7739 u28 28) u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3642⟩,⟨⟨(R Z515 u43 43),(R (R Z5038 u78 78) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1558,(R Z5706 u100 100),Z1558,Z1558⟩,Z2633,Z3882⟩,⟨⟨(R u71 Z742 71),Z5300,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,(R (R Z6846 u28 28) u92 92),Z1820,Z1820⟩,Z2856,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4836,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1019 84),Z5466,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z2223 107),(R (R Z7451 u28 28) u92 92),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3333⟩,⟨⟨Z334,(R (R Z4968 u78 78) u93 93),Z334,Z334⟩,⟨Z1235,Z5632,Z1235,Z1235⟩,⟨(R u107 Z2446 107),(R (R Z7766 u28 28) u92 92),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3715⟩,⟨⟨Z555,Z5197,Z555,Z555⟩,⟨Z1606,Z5830,Z1606,Z1606⟩,Z2658,Z4046⟩,⟨⟨Z794,(R Z5338 u93 93),Z794,Z794⟩,⟨Z1899,Z6892,Z1899,Z1899⟩,Z2905,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1081 30),(R Z5519 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2256,(R (R Z7589 u28 28) u92 92),Z2256,Z2256⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R Z4988 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5665 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2507,(R (R Z7833 u40 40) u104 104),Z2507,Z2507⟩,Z3782⟩,⟨⟨Z590,(R Z5224 u93 93),Z590,Z590⟩,⟨(R u65 Z1700 65),Z5866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2678,(R Z4096 u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z5358 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1969,Z6990,Z1969,Z1969⟩,(R u121 Z2961 121),Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4931 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5563 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R (R Z7651 u28 28) u92 92),Z2295,Z2295⟩,Z3498⟩,⟨⟨Z462,(R Z5006 u78 78),Z462,Z462⟩,⟨(R Z1392 u92 92),(R Z5690 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2590,Z3837⟩,⟨⟨Z654,(R Z5251 u100 100),Z654,Z654⟩,⟨Z1757,(R (R Z6783 u28 28) u92 92),Z1757,Z1757⟩,(R (R Z2744 u54 54) u61 61),Z4272⟩,⟨⟨(R u84 Z903 84),Z5397,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2022 71),(R (R (R (R Z7132 u28 28) u40 40) u92 92) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4746 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R Z5439 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2177,(R (R Z7358 u28 28) u92 92),Z2177,Z2177⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z4952 u78 78) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,Z5598,Z1217,Z1217⟩,⟨Z2409,(R (R Z7744 u28 28) u92 92),Z2409,Z2409⟩,Z3652⟩,⟨⟨Z525,(R Z5042 u78 78),Z525,Z525⟩,⟨Z1584,Z5741,Z1584,Z1584⟩,Z2637,(R Z3976 u78 78)⟩,⟨⟨(R u71 Z749 71),Z5314,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,Z6859,Z1827,Z1827⟩,Z2860,Z4445⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4842 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5494,Z1023,Z1023⟩,⟨(R u107 Z2233 107),(R (R Z7481 u40 40) u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3341⟩,⟨⟨(R u7 Z339 7),(R (R Z4974 u78 78) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),Z5640,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z7787 u40 40) u104 104),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3738⟩,⟨⟨Z564,Z5203,Z564,Z564⟩,⟨(R (R Z1653 u92 92) u94 94),Z5844,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2662,(R Z4064 u78 78)⟩,⟨⟨(R Z805 u78 78),Z5342,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1920 u117 117),Z6923,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z2928 u104 104) u128 128),(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4888,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R Z5525 u93 93) u100 100),Z1103,Z1103⟩,⟨Z2260,(R (R Z7595 u28 28) u92 92),Z2260,Z2260⟩,Z3424⟩,⟨⟨(R u65 Z422 65),(R (R Z4992 u78 78) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5669 u100 100),Z1358,Z1358⟩,(R u121 Z2535 121),Z3803⟩,⟨⟨(R Z596 u92 92),(R Z5230 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1712,Z5872,Z1712,Z1712⟩,Z2694,(R Z4120 u78 78)⟩,⟨⟨(R u65 Z856 65),Z5363,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1974 u104 104),(R (R Z6999 u28 28) u92 92),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3018,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4935 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5576 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7678 u40 40) u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3545⟩,⟨⟨Z476,(R Z5011 u78 78),Z476,Z476⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5694 u100 100) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2602,Z3858⟩,⟨⟨(R u30 Z664 30),(R Z5255 u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1761 u100 100),Z6795,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 Z2815 126),(R Z4316 u93 93)⟩,⟨⟨Z907,Z5405,Z907,Z907⟩,⟨(R u57 Z2102 57),(R (R Z7165 u40 40) u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4750 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4816 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1003 84),(R Z5444 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2186 u122 122),(R (R Z7434 u28 28) u92 92),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z326 71),(R Z4959 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z5611,Z1222,Z1222⟩,⟨(R u107 Z2433 107),(R (R Z7753 u28 28) u92 92),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3672⟩,⟨⟨(R u107 Z538 107),(R (R Z5047 u78 78) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1589,Z5772,Z1589,Z1589⟩,Z2644,Z4020⟩,⟨⟨Z770,(R (R Z5328 u93 93) u100 100),Z770,Z770⟩,⟨Z1834,Z6867,Z1834,Z1834⟩,(R Z2873 u117 117),Z4468⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),Z5508,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u107 Z2238 107),Z7508,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3355⟩,⟨⟨(R u71 Z362 71),(R (R Z4978 u78 78) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R Z5653 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2484,Z7801,Z2484,Z2484⟩,Z3760⟩,⟨⟨Z574,(R Z5208 u93 93),Z574,Z574⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5852,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2666,(R Z4072 u78 78)⟩,⟨⟨(R Z810 u78 78),Z5349,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1924,(R (R Z6949 u28 28) u92 92),Z1924,Z1924⟩,(R u57 Z2940 57),(R Z4512 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4922 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1124 u94 94),(R (R Z5529 u93 93) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2271 107),(R (R Z7618 u40 40) u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3439⟩,⟨⟨(R u65 Z431 65),(R (R Z4997 u78 78) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5681 u100 100),Z1378,Z1378⟩,(R u121 Z2548 121),Z3826⟩,⟨⟨Z603,(R Z5234 u93 93),Z603,Z603⟩,⟨Z1726,(R (R Z6721 u28 28) u92 92),Z1726,Z1726⟩,(R u84 Z2701 84),Z4232⟩,⟨⟨(R Z888 u20 20),Z5370,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1993 7),(R (R Z7043 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3029 57),(R Z4735 u78 78)⟩⟩,⟨⟨⟨Z267,(R Z4939 u78 78),Z267,Z267⟩,⟨(R u71 Z1169 71),(R Z5584 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2345 u125 125),(R (R Z7693 u28 28) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3568⟩,⟨⟨Z486,(R Z5018 u78 78),Z486,Z486⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5698 u100 100) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R Z2611 u122 122),Z3862⟩,⟨⟨(R u7 Z714 7),Z5275,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1787 u43 43),(R (R Z6824 u40 40) u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2825,(R Z4372 u93 93)⟩,⟨⟨Z915,Z5415,Z915,Z915⟩,⟨(R u121 Z2119 121),(R (R Z7249 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22166 ok22166)
