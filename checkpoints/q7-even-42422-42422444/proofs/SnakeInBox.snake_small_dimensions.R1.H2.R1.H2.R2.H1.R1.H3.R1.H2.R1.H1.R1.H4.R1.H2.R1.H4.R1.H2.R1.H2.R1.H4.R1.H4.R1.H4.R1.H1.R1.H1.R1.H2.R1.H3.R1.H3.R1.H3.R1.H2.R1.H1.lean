import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s38422 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 828753600967917590) (lf 90117)) (node (lf 125355399856260) (lf 15704342572) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478226456714) (lf 126450682888250) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315742765) (lf 101166210785318) (lf 7315742765) (lf 7315742765))) (node (node (lf 1400971) (lf 3359103) (lf 7453376406470775062560) (lf 1400971)) (node (lf 11745452199) (lf 14227783764) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 1080983764853276736) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007715) (lf 101165807435784) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 9060401196) (lf 7231979454286396899370) (lf 12013723795)) (node (lf 135802505322663) (lf 139646432919596) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244874) (lf 1144042956669141064) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371))) (node (node (lf 119857371897994) (lf 1144050654123114616) (lf 119857371897994) (lf 119857371897994)) (node (lf 55531042021443) (lf 954863182198292534) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 1053965465221333078) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 7674566191972782178324) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335429) (lf 3391845) (lf 7231979443291280621590) (lf 1335429)) (node (lf 1035927981531652230) (lf 136351656640566) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082885) (lf 119852807929914) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076833871) (lf 738667307118723080) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 83571943997464) (lf 891813892295540772) (lf 647215)) (node (lf 62126769446929) (lf 17046683734) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 1144050653250650176) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 792724797103849480) (lf 2023543) (lf 2023543))) (node (node (lf 14295441557) (lf 4832362507) (lf 8191237171017337569328) (lf 14295441557)) (node (lf 11585104751532957909018) (lf 123151745351724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 8412697194487219961932) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211529) (lf 7231799293808627335180) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 83566776385560) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276964839618) (lf 1116992771199598646) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 65427854647335) (lf 8634085152666482901082) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522875) (lf 7453232284685629177876) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3260783) (lf 936849887898239002) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 13690830912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1144050653250650170) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485287) (lf 747678904554258440) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7600842271574581133446) (lf 12214255627) (lf 828759099599880230) (lf 7600842271574581133446)) (node (lf 1515699) (lf 136354743648356) (lf 1515699) (lf 1515699)) (node (lf 117112082825364) (lf 1053958868151468104) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577781943) (lf 882802288551657480) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985504407) (lf 139647305891912) (lf 1071965575314260038) (lf 100615985504407)) (node (lf 140200551833759) (lf 1144026463994478636) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161129118) (lf 9150666036628746534988) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178773) (lf 7453250294686092181516) (lf 3178773) (lf 3178773))) (node (node (lf 123705863954585) (lf 918817891968090136) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217821735768159698950) (lf 1080963973643943990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 9150639026026098540640) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 909828289731313684) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 3375481) (lf 828755800662294560) (lf 581639)) (node (lf 11068532859376786243596) (lf 15301640264) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62127843434569) (lf 1117004865827602496) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662171696) (lf 101165136265224) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14027071633) (lf 15033524320) (lf 8781532975879558823974) (lf 14027071633)) (node (lf 11437260579116744491030) (lf 954863182198259756) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15034122392) (lf 1080983764853276744) (lf 15034122392) (lf 15034122392)) (node (lf 893021) (lf 936853181466918920) (lf 893021) (lf 893021))) (node (node (lf 101715631349911) (lf 139647037456470) (lf 7453376426261984362564) (lf 101715631349911)) (node (lf 5570617411) (lf 1117012562409111596) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 9371972926716181774420) (lf 6913040483) (lf 6913040483)) (node (lf 3293467) (lf 8191264172823892541452) (lf 3293467) (lf 3293467))) (node (node (lf 11208532131) (lf 9371972893730832941080) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 9372062982216054931510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 81371712356360) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178833) (lf 7010456384819777716246) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155655) (lf 3162463) (lf 8191102048734865047574) (lf 155655)) (node (lf 3691372583) (lf 12214288438) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921925) (lf 981896874993221690) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 855780694075883568) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797105876965343236) (lf 3473791) (lf 7305658340891777351716) (lf 9887797105876965343236)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 1080987063388209216) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 679987) (lf 909815090625380360) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 136348770959404) (lf 8191291210914331230250) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 5771886636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 8265096220299510841420) (lf 6510321755) (lf 6510321755)) (node (lf 3227907) (lf 828743704692031500) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 10201071640) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1026920777309962294) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 1080989262411497558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391789) (lf 6493992585651732906004) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597575) (lf 3539301) (lf 7674728322658879438870) (lf 1597575)) (node (lf 3288653833) (lf 13690830906) (lf 3288653833) (lf 3288653833)) (node (lf 114362968260804) (lf 1053962166686400570) (lf 114362968260804) (lf 114362968260804)) (node (lf 110620845065368920025317422) (lf 101164465094664) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 981868290710913048) (lf 7231979450987862016036) (lf 1302673)) (node (lf 131953275027600) (lf 128657491050586) (lf 131953275027600) (lf 131953275027600)) (node (lf 1744981) (lf 1008918473160097864) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 891803990382395400) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238247673875) (lf 136348502523968) (lf 8781541988576371720240) (lf 30238247673875)) (node (lf 35738356244535) (lf 131948912115756) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424395685918) (lf 9150566957436944203852) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178765) (lf 828752500785184780) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 1116976278525018136) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 100061330079798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911075) (lf 8855464095949909688410) (lf 16040911075) (lf 16040911075)) (node (lf 3350935) (lf 6494019607249497178132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 8191291202118238208026) (lf 2483200005)) (node (lf 128654538793098) (lf 15033172032) (lf 128654538793098) (lf 128654538793098)) (node (lf 14027448523) (lf 119852807815232) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485231) (lf 882786895388639240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473613) (lf 524299) (lf 855785095410728998) (lf 3288473613)) (node (lf 12013838485) (lf 136354877866086) (lf 12013838485) (lf 12013838485)) (node (lf 52232641372183) (lf 119852807929928) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161204) (lf 999895880608120840) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 819738705199775878) (lf 1053954472319729740) (lf 999913478834339920) (lf 819738705199775878)) (node (lf 139650795946142) (lf 1053958868151468076) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332689952801) (lf 1144030862041071700) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 7231916387398939181068) (lf 3162391) (lf 3162391))) (node (node (lf 123156108132504) (lf 1143997876692058136) (lf 123156108132504) (lf 123156108132504)) (node (lf 126457663250566) (lf 8855419040162426601526) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175128805) (lf 9372063005305799114848) (lf 16175128805) (lf 16175128805)) (node (lf 3408201) (lf 7305793440084505690132) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1677795333) (lf 3473785) (lf 7305703374689027883040) (lf 1677795333)) (node (lf 4228259887) (lf 16643981384) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418129) (lf 1008922871206674496) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194321) (lf 909809593067159560) (lf 16175194321) (lf 16175194321))) (node (node (lf 1543675923) (lf 15704580202) (lf 8781541983078813581350) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 1116992771199516716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 1035951066443415624) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 936856480001851400) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393365) (lf 1035951068658057312) (lf 7674755370644922777670) (lf 12416393365)) (node (lf 14161584323) (lf 1053967664244621356) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 9371999948313946046548) (lf 6913024035) (lf 6913024035)) (node (lf 3244321) (lf 828744804740546580) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 9372062965723380514840) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 5771886650) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962059) (lf 90168208162824) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342673) (lf 6125039690877872898070) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 7305703369191469744150) (lf 548875)) (node (lf 56628540137507) (lf 116560447045686) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 1144026463994478650) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 114361558278224) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112159850864778) (lf 100064618266635) (lf 7453250307880231714852) (lf 112159850864778)) (node (lf 35737416622125) (lf 139652204838996) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 1117018059967332416) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 747687700647411720) (lf 2023603) (lf 2023603))) (node (node (lf 10182981044251920580612) (lf 1008906381149601846) (lf 909828291610361904) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 126450682822700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 9150539935839179931724) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 7453151215494289850380) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 119856968712216) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 918834384642506806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 1080992560946430038) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408183) (lf 7674584206371291693076) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3506535) (lf 7010483408616565243930) (lf 1335443)) (node (lf 162730942447624) (lf 15033172026) (lf 162730942447624) (lf 162730942447624)) (node (lf 114362968211596) (lf 1080989262411497530) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507192090855) (lf 909804095508938760) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433739) (lf 1053925884748972056) (lf 7453376408669798318116) (lf 1433739)) (node (lf 3959873587) (lf 125359358771296) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262509879316) (lf 1080976068271767624) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986798679) (lf 1071947978161569800) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 116553870278667) (lf 936853188446388286) (lf 47832447000599)) (node (lf 69823350956087) (lf 112155958018092) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195679) (lf 9371954907919625748556) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293453) (lf 828753600296828940) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 8264961083723387158552) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 1116992771199664182) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 8855491117547673960538) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 7010555462912068419604) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 7305649331493499338784) (lf 13221601413)) (node (lf 26941055131661) (lf 16107044928) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 128649974579264) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017710) (lf 999880487445102600) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5435957257) (lf 1138760) (lf 936849888703545382) (lf 5435957257)) (node (lf 1351829) (lf 139653681234026) (lf 1351829) (lf 1351829)) (node (lf 12618104422856248672278) (lf 128649974693960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039993) (lf 108863999754248) (lf 2039993) (lf 2039993))) (node (node (lf 18143619768341) (lf 1008922871206674443) (lf 7674728344649111994430) (lf 18143619768341)) (node (lf 175926223028272) (lf 119852807929900) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457250336) (lf 8412724220483030745172) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293463) (lf 891813890684928012) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 1143997876692123672) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 9150611981338590085174) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355549855972) (lf 9150666049822886068324) (lf 136355549855972) (lf 136355549855972)) (node (lf 3195211) (lf 7674737328758622568468) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4899151881) (lf 3219847) (lf 891813892027105312) (lf 4899151881)) (node (lf 7449468971) (lf 119860458373196) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 1117009263874179136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124760752) (lf 720660604922314760) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812127763) (lf 16644137080) (lf 7010555475006696325162) (lf 1812127763)) (node (lf 135802505339063) (lf 112155286781996) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033349713947) (lf 1080989262411497544) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388927) (lf 999907975236206600) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738740763) (lf 1144037459715145824) (lf 8781650087062056714310) (lf 50031738740763)) (node (lf 15235342531) (lf 1080990361923141676) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 1026940568519524438) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 7674521155976508391444) (lf 3260711) (lf 3260711))) (node (node (lf 15235113123) (lf 589868) (lf 15235113123) (lf 15235113123)) (node (lf 129206375243971) (lf 131948912050234) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139978) (lf 666609718919331852) (lf 130857656139978) (lf 130857656139978)) (node (lf 3473749) (lf 7305631311597431685142) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 882806692101259286) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 125356540198966) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162573) (lf 1035944469373550650) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574823) (lf 999906877670932548) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385041) (lf 123154362793995) (lf 7453277329477995986980) (lf 385041)) (node (lf 7583703085) (lf 15435874390) (lf 7583703085) (lf 7583703085)) (node (lf 5839151171) (lf 1144040757645852736) (lf 5839151171) (lf 5839151171)) (node (lf 135255098540210) (lf 882795691481792520) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117108257235091) (lf 112155286781963) (lf 7231979457584931782704) (lf 117108257235091)) (node (lf 136351858475160) (lf 139646432968748) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034775) (lf 1053954470104973388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 6051207673089068548108) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 128653061865496) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 1008906378532094006) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365639) (lf 1144046255204073558) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359035) (lf 828753600833699860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3441003) (lf 8191120065332397817882) (lf 1089541)) (node (lf 58827831894059) (lf 16107044922) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 1144040757645852730) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735783) (lf 675621309442588680) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695879) (lf 1105964) (lf 8191291207615796346916) (lf 1695879)) (node (lf 1466531) (lf 136354475212896) (lf 1466531) (lf 1466531)) (node (lf 14295916741) (lf 981901273039798344) (lf 14295916741) (lf 14295916741)) (node (lf 16712130791) (lf 882798990016725000) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 126452897726536) (lf 1071964475802632260) (lf 84023517438318590189256710)) (node (lf 96111964126363120197550110) (lf 1035940071326973996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699612319) (lf 9371972922318135263308) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244303) (lf 8191102043237306908684) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293657) (lf 83567716024344) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687948871) (lf 9150539923744552026166) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 9372026973210245202010) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 7674638249566820237332) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3391859) (lf 7231871362397781671968) (lf 1105927)) (node (lf 26941055082509) (lf 14227767368) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 112155958018112) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 738672804676943880) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805715085) (lf 14228217940) (lf 8191210143922015158310) (lf 10805715085)) (node (lf 30239992635415) (lf 100059450884140) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239449) (lf 1008926169741606984) (lf 15101239449) (lf 15101239449)) (node (lf 1007675) (lf 130854232637448) (lf 1007675) (lf 1007675))) (node (node (lf 1261021641035644936) (lf 126452897726550) (lf 8191246185913173721150) (lf 1261021641035644936)) (node (lf 1597507) (lf 1026940568519524396) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 9150593983432754987092) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162395) (lf 7231979437793722482700) (lf 3162395) (lf 3162395))) (node (node (lf 6644080675) (lf 9150566928849641881624) (lf 6644080675) (lf 6644080675)) (node (lf 1477224663142154248) (lf 9371981917422762115126) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16644964582) (lf 9372063008604333998182) (lf 16644964582) (lf 16644964582)) (node (lf 3342667) (lf 8191264177221939052564) (lf 3342667) (lf 3342667)))) (node (node (node (lf 352267) (lf 3441021) (lf 7305766425083811184672) (lf 352267)) (node (lf 11879702699) (lf 128656551526476) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 131948912230464) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007735) (lf 936833390257324040) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 3892674571) (lf 891813892698193962) (lf 10403094675)) (node (lf 105015642841255) (lf 126450682773548) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584816600607743361050) (lf 1117019159478976584) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204243271870) (lf 999913472794427400) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10404369013426501148682) (lf 1080990363466727526) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1613893) (lf 1117024657037197356) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 1117012562409111638) (lf 15504007331) (lf 15504007331)) (node (lf 3457321) (lf 6493974571253223391252) (lf 3457321) (lf 3457321))) (node (node (lf 3020201989) (lf 14630469676) (lf 3020201989) (lf 3020201989)) (node (lf 129207314800843) (lf 5771952186) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071985919098699946) (lf 936830094608564244) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3424599) (lf 6493992586751244533782) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 7231871356900223533078) (lf 155653)) (node (lf 1368103) (lf 16107044908) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 131948912115770) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584194661) (lf 101166210834470) (lf 7584194661) (lf 7584194661))) (node (node (lf 1663115) (lf 3383707) (lf 8191246169420499304480) (lf 1663115)) (node (lf 12819226795) (lf 119860995244116) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 1117012562409111616) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007699) (lf 855771894291628040) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 125353654517804) (lf 8191210146121038413866) (lf 14161207443)) (node (lf 135802505322647) (lf 4832362540) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244826) (lf 1117024657037197384) (lf 122060489244826) (lf 122060489244826)) (node (lf 3187075) (lf 6124985642184786214924) (lf 3187075) (lf 3187075))) (node (node (lf 119857170497674) (lf 10200907800) (lf 119857170497674) (lf 119857170497674)) (node (lf 46734412161093) (lf 100061329965110) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382426180) (lf 1080987063388209238) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260715) (lf 8191075026037589147668) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597573) (lf 3424613) (lf 7305766419586253045782) (lf 1597573)) (node (lf 8486322024707295297670) (lf 139650191573046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 136347495612474) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833839) (lf 747674506507681800) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 83567715745803) (lf 909828290805055524) (lf 81605370723245044590002182)) (node (lf 11879694480) (lf 123159932829786) (lf 11879694480) (lf 11879694480)) (node (lf 14698569923) (lf 954875276826345544) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 101166210138120) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 9328721984) (lf 7453376415266868084784) (lf 14295408773)) (node (lf 11585104751532957843482) (lf 125351037042732) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451415) (lf 8486484170782192386124) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 828747003226963980) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 83567179038744) (lf 14966595743) (lf 14966595743)) (node (lf 954875284410613892) (lf 1144014369366474806) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012121219142) (lf 8855446081551400173658) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162431) (lf 7674593213570546450452) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 999900282681540634) (lf 1409392645)) (node (lf 129204361715875) (lf 14227767360) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989319) (lf 112155286896704) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994831) (lf 792714901499052040) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187857) (lf 12214951990) (lf 7231916401692590342182) (lf 1187857)) (node (lf 12416606373) (lf 139653278580836) (lf 12416606373) (lf 12416606373)) (node (lf 52232641470535) (lf 1080980466318344264) (lf 52232641470535) (lf 52232641470535)) (node (lf 1144050661371723958) (lf 891809487940616200) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 100615985488019) (lf 112159246434380) (lf 936859785516154954) (lf 100615985488019)) (node (lf 105015575691422) (lf 1008922871206674476) (lf 105015575691422) (lf 105015575691422)) (node (lf 1144037465621381278) (lf 9372062994310682837068) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195157) (lf 8191120057635816423436) (lf 3195157) (lf 3195157))) (node (node (lf 123705863905425) (lf 981868287690801176) (lf 123705863905425) (lf 123705863905425)) (node (lf 113263053914246) (lf 1116992771199778870) (lf 113263053914246) (lf 113263053914246)) (node (lf 135805726941351) (lf 9371999954911015813216) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 936849887495585812) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3408249) (lf 7305676353091263610912) (lf 1237127)) (node (lf 1433647) (lf 15435874376) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1144026463994478656) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 855766396733407240) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 15301927012) (lf 7453376409769309945894) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 981884780365135916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644735128) (lf 1117012562409111624) (lf 16644735128) (lf 16644735128)) (node (lf 1711434936395595868) (lf 999903577189629960) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10805780631) (lf 139646433148939) (lf 8191246189211708604484) (lf 10805780631)) (node (lf 6644359235) (lf 1053965465221333036) (lf 6644359235) (lf 6644359235)) (node (lf 7181475939) (lf 8855473099850629562452) (lf 7181475939) (lf 7181475939)) (node (lf 3326235) (lf 8191291194421656813580) (lf 3326235) (lf 3326235))) (node (node (lf 11476967587) (lf 9150620972045170425880) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 4832362554) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 81372115009544) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3211601) (lf 7305604289999667413014) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548871) (lf 3211615) (lf 6494019608349008805910) (lf 548871)) (node (lf 6912598055) (lf 12214337590) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921869) (lf 1053954470104891450) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 936845487368699952) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 7674593222366639472676) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 128657088397396) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898670224) (lf 1117015860944044096) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111830139851395718072385586) (lf 936836688792256520) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 139646432804875) (lf 855785096081817648) (lf 1220629)) (node (lf 9076653869361651925142) (lf 119852807749676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 8412670172889455689804) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 10201137176) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150469) (lf 1035927976698921014) (lf 55530505150469) (lf 55530505150469)) (node (lf 13134604257418382180388) (lf 1144039658134208598) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457325) (lf 828752501322055700) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3408231) (lf 8191237156723686408214) (lf 1204363)) (node (lf 3288637449) (lf 14227767354) (lf 3288637449) (lf 3288637449)) (node (lf 936861435992506508) (lf 1080983764853276730) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110621361578709332567638062) (lf 855760899175186440) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433745) (lf 1008889888475185176) (lf 8191210142822503530532) (lf 1433745)) (node (lf 131953275027600) (lf 131956025983066) (lf 131953275027600) (lf 131953275027600)) (node (lf 51132995625029) (lf 1026932871938015304) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800679) (lf 909818389160312840) (lf 8523800679) (lf 8523800679))) (node (node (lf 47830433718291) (lf 136348770959424) (lf 7674755358550294872112) (lf 47830433718291)) (node (lf 35738356244527) (lf 136347495497772) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658223678075989245982) (lf 9371927886321861476428) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195149) (lf 7010501415318493364236) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 819738698957897752) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839556) (lf 1008906378532159542) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007367) (lf 9371972930014716657754) (lf 15504007367) (lf 15504007367)) (node (lf 3375425) (lf 828755799856988180) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 6125057710773940551712) (lf 4630683653)) (node (lf 128654337392778) (lf 15301640256) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027448519) (lf 123151745351744) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452495) (lf 891794094777597960) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957261) (lf 589831) (lf 882806693175001126) (lf 5435957261)) (node (lf 1515685) (lf 139653412798566) (lf 1515685) (lf 1515685)) (node (lf 65427317907479) (lf 123151745466440) (lf 65427317907479) (lf 65427317907479)) (node (lf 206716307161204) (lf 1071953475719790600) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 819742003801809030) (lf 1144026464867303500) (lf 1071971072872398928) (lf 819742003801809030)) (node (lf 1144019320927797406) (lf 1080980466318344236) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332555735073) (lf 8855419056655101018196) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211543) (lf 7305703363693911605260) (lf 3211543) (lf 3211543))) (node (node (lf 123156108132496) (lf 1026904284635660312) (lf 123156108132496) (lf 123156108132496)) (node (lf 1035941177349128326) (lf 9150566945342316298294) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711999717) (lf 8855491123045232099428) (lf 16711999717) (lf 16711999717)) (node (lf 3457353) (lf 7674728321559367811092) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1677860873) (lf 3506553) (lf 8191147090228696973344) (lf 1677860873)) (node (lf 7449485359) (lf 17046683720) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 1035944469373550656) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194289) (lf 936831191234035720) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812111379) (lf 16107044875) (lf 8781559997477323096102) (lf 1812111379)) (node (lf 101717107957927) (lf 1144014369366392876) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 1117015860944044104) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902529086) (lf 999906875724562440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 1053965467167572064) (lf 8191264204709729747014) (lf 12416458905)) (node (lf 15235326147) (lf 1080989262411497516) (lf 15235326147) (lf 15235326147)) (node (lf 7181459523) (lf 9150666041026793046100) (lf 7181459523) (lf 7181459523)) (node (lf 3277089) (lf 7010438369321756573716) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 12214255660) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 119852807749690) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 108859503460360) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375445) (lf 6493974572352735019030) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 7674638250666331865110) (lf 286739)) (node (lf 88859811120685952352403462) (lf 12214517814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458688525) (lf 116554004594746) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826572574827) (lf 114361558327376) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112159649513604) (lf 9060286475) (lf 828759099465662500) (lf 112159649513604)) (node (lf 4362477615) (lf 14630469718) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 1144039658134208576) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 765702099425329160) (lf 1859795) (lf 1859795))) (node (node (lf 1243039678052057092) (lf 1080963975187660854) (lf 936849889374634032) (lf 1243039678052057092)) (node (lf 12416639129) (lf 128649974513708) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 981896874993303628) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 7674512144379207122956) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 123155503644696) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 954863182198341686) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 1117021358502264918) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 8191093040436098662420) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3539303) (lf 7305631313796454940698) (lf 1597587)) (node (lf 162730942431240) (lf 15301640250) (lf 162730942431240) (lf 162730942431240)) (node (lf 1695823) (lf 1117018059967332410) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 936825693675814920) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695883) (lf 1080947482513244184) (lf 7674737337554715590692) (lf 1695883)) (node (lf 3691405347) (lf 126458870415456) (lf 3691405347) (lf 3691405347)) (node (lf 12544308434414017740820) (lf 1117004865827602504) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 792726996127137800) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832446984211) (lf 9060401224) (lf 891820490707484740) (lf 47832446984211)) (node (lf 69823350956079) (lf 981896874993221676) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862863) (lf 8634103159368411021388) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326221) (lf 7231871351402665394188) (lf 3326221) (lf 3326221))) (node (node (lf 35736342749209) (lf 9150404799263056248856) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630151028807) (lf 1144014369366540342) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911015) (lf 9150639022727563657306) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 7231916391796985692180) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 7674584212968361459744) (lf 11074183301)) (node (lf 24741897609229) (lf 16643981376) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 131948912115776) (lf 14966972619) (lf 14966972619)) (node (lf 8855513644349823500462) (lf 1071938082556772360) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288604689) (lf 13691314252) (lf 999900283486847014) (lf 3288604689)) (node (lf 101167016476820) (lf 136355548954736) (lf 101167016476820) (lf 101167016476820)) (node (lf 12618104419007622332438) (lf 131948912230472) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040507) (lf 111063023042568) (lf 1040507) (lf 1040507))) (node (node (lf 13745439023113) (lf 1035944471588290644) (lf 8191237178713918963774) (lf 13745439023113)) (node (lf 175926223028256) (lf 125351037157420) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401323032608) (lf 8486511196778003169364) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326231) (lf 936849886958714892) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 9150503878454858579992) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 9371972910223507357750) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355549855972) (lf 9372063007504822370404) (lf 136355549855972) (lf 136355549855972)) (node (lf 3244363) (lf 8191246162823429537812) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 936849888300892192) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 123158993305676) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 1144030862041055296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 101165404733448) (lf 974965) (lf 974965))) (node (node (lf 3422740499) (lf 17046683659) (lf 7305703380186586021930) (lf 3422740499)) (node (lf 101717107859607) (lf 116553870164012) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 1117018059967332424) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310257855) (lf 1071965570347876360) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50031738707987) (lf 1035953267681312868) (lf 8191291228506517274698) (lf 50031738707987)) (node (lf 14161633475) (lf 1080992560946429996) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1035947767908483158) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 8191029990041315360788) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 13690830892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314784459) (lf 136347495432250) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139946) (lf 747674511809495052) (lf 130857656139946) (lf 130857656139946)) (node (lf 3490133) (lf 8191075027137100775446) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 891813891356016662) (lf 1106053)) (node (lf 819750800901554310) (lf 126456051843126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458639373) (lf 1053958868151468090) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856897071) (lf 666609712007053320) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647185) (lf 10201653272) (lf 7674638258362913259556) (lf 647185)) (node (lf 62126769446957) (lf 15704342614) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151123) (lf 1117021358502264896) (lf 5839151123) (lf 5839151123)) (node (lf 991349) (lf 891802890870751240) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 125351036928011) (lf 8781505959779352690736) (lf 14295408787)) (node (lf 34638576050203) (lf 112155286896684) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 1080976068271849548) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 6124994649384040972300) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 131951596797976) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 1026920777310011446) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365607) (lf 1144050653250650198) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391803) (lf 7010510426915794632724) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3457387) (lf 828759098794573850) (lf 872488965)) (node (lf 58827831861283) (lf 16643981370) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 1117021358502264890) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 693635708220506120) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433759) (lf 360459) (lf 828755801064947750) (lf 1433759)) (node (lf 1466515) (lf 139653010145376) (lf 1466515) (lf 1466515)) (node (lf 14295916693) (lf 1008922871206674504) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 891806189405683720) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279848181766) (lf 128652189450312) (lf 909835988728627270) (lf 84023517546408279848181766)) (node (lf 96114251527134608588390430) (lf 1053954470104891436) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144037465621479630) (lf 8855491109851092566092) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260687) (lf 8781397853597086302220) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808763408) (lf 1035911484024504344) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98530627489893313900199942) (lf 9371900852629469298742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 9372063002007264231514) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227973) (lf 8781442893991406600212) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3424627) (lf 7305658338692754096160) (lf 73735)) (node (lf 11068262641749675245580) (lf 704584) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1035940071326974016) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 747680004065902600) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 1106006) (lf 7305793449980110340134) (lf 11879456909)) (node (lf 34638307581975) (lf 100059853537324) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711852185) (lf 1026940568519524424) (lf 16711852185) (lf 16711852185)) (node (lf 1007725) (lf 882809985133166600) (lf 1007725) (lf 1007725))) (node (node (lf 1261025489527668744) (lf 131950455947350) (lf 8781541996272953114686) (lf 1261025489527668744)) (node (lf 4765294659) (lf 1035947767908483116) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 9371954912317672259668) (lf 15101206689) (lf 15101206689)) (node (lf 3195163) (lf 7674728317161321299980) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 8486511163792654336024) (lf 2886000675) (lf 2886000675)) (node (lf 1477224663142137864) (lf 9150639002936354357302) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16644964580) (lf 9150666053121420951658) (lf 16644964580) (lf 16644964580)) (node (lf 3440973) (lf 8191291198819703324692) (lf 3440973) (lf 3440973)))) (node (node (node (lf 614411) (lf 3473789) (lf 7305793446681575456800) (lf 614411)) (node (lf 11879702695) (lf 131955086458956) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 136347495612480) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 738678302235164680) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 9328656428) (lf 909828291207708714) (lf 12013707411)) (node (lf 105015642841239) (lf 128649974464556) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 1144040757645852744) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204243140798) (lf 5534689831825006821388) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85232590957989897410068490) (lf 1117019160485757030) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530236715075) (lf 1144046255204073516) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772442819) (lf 1144034160575987798) (lf 15772442819) (lf 15772442819)) (node (lf 3522857) (lf 828750302298767380) (lf 3522857) (lf 3522857))) (node (node (lf 6778363941) (lf 15033172012) (lf 6778363941) (lf 6778363941)) (node (lf 129207314768067) (lf 119852807815226) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194667) (lf 101165808132128) (lf 7584194667) (lf 7584194667)) (node (lf 3490135) (lf 828752501456273430) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 7305658333195195957270) (lf 286725)) (node (lf 3691307043) (lf 16643981356) (lf 3691307043) (lf 3691307043)) (node (lf 8634058124478159274122) (lf 136347495497786) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194637) (lf 101166881873968) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 3408255) (lf 8781541979780278698016) (lf 1155085)) (node (lf 16040452267) (lf 123159530176596) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670284) (lf 1144034160575987776) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811091) (lf 882793492458504200) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 128651921014828) (lf 7453376411968333201450) (lf 12013756563)) (node (lf 135801968320663) (lf 112155286831148) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489179290) (lf 1144046255204073544) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195139) (lf 6272559594774731063308) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 100065759117336) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505183301) (lf 981884780365168694) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426148) (lf 1117015860944044118) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309867) (lf 6125057704176870785044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3457381) (lf 8191210135125922136086) (lf 1204359)) (node (lf 3288653861) (lf 524346) (lf 3288653861) (lf 3288653861)) (node (lf 112713566560397) (lf 139646433148986) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 765688905285599240) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 918817895927611416) (lf 936849888569327652) (lf 1187979)) (node (lf 16107577518) (lf 125358956118106) (lf 16107577518) (lf 16107577518)) (node (lf 14698569875) (lf 112155958018120) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 855775192826560520) (lf 8121147495) (lf 8121147495))) (node (node (lf 954846693886673028) (lf 9060401216) (lf 7674737344151785357360) (lf 954846693886673028)) (node (lf 11585104749883086422042) (lf 126450682888236) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105784551419033653416149022) (lf 8634058123372137234508) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 6125057699778824273932) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 918817891967926296) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878448541828) (lf 918834384642572342) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219110) (lf 9150593986731289870426) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277119) (lf 8191102047635353419796) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 8191210137324945391642) (lf 2483134469)) (node (lf 95668988559498) (lf 704576) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 116553870278720) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 101165002031112) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1140957193) (lf 475143) (lf 7305703377987562766374) (lf 1140957193)) (node (lf 1466533) (lf 128658296356966) (lf 1466533) (lf 1466533)) (node (lf 52232641470487) (lf 1117009263874179144) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 909823886718533640) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 1008918475777507404) (lf 999910180299456586) (lf 6715326495144419672198)) (node (lf 139650796011694) (lf 1026937269984591916) (lf 139650796011694) (lf 139650796011694)) (node (lf 1144036915530023070) (lf 1080980466318360660) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227925) (lf 828759097855049740) (lf 3227925) (lf 3227925))) (node (node (lf 88521290481808) (lf 1008889885857677336) (lf 88521290481808) (lf 88521290481808)) (node (lf 1035941177349128326) (lf 1144014369366655030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 9150666047623862812768) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 1071957876316946452) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3424633) (lf 828759099197227040) (lf 1368199)) (node (lf 3288719403) (lf 15704342600) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 116554004594752) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792661942320) (lf 882787994900283400) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 936845490254913676) (lf 15301640203) (lf 7674737338654227218470) (lf 936845490254913676)) (node (lf 11437512784544503578646) (lf 1026920777309929516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644833432) (lf 1144034160575987784) (lf 16644833432) (lf 16644833432)) (node (lf 2089087) (lf 1071961172301299720) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 1008926172358901850) (lf 8781541999571487998020) (lf 12416393367)) (node (lf 13356277955) (lf 1080987063388209196) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 8855491114249139077204) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 6124994653782087483412) (lf 3178785) (lf 3178785))) (node (node (lf 12013838499) (lf 9150638986443679940632) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 112155286831162) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609002) (lf 87968782221320) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3244369) (lf 8191048005539336503318) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 828759098526138390) (lf 155659)) (node (lf 6912663591) (lf 12214403126) (lf 6912663591) (lf 6912663591)) (node (lf 51132458688581) (lf 1080976068271767610) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315497005) (lf 107764488511556) (lf 7315497005) (lf 7315497005))) (node (node (lf 79174300680324) (lf 3539327) (lf 828755800930730020) (lf 79174300680324)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653840) (lf 1053967664244621376) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023651) (lf 999887084514967560) (lf 2023651) (lf 2023651))) (node (node (lf 1243006692703223812) (lf 100064618414134) (lf 882806693846089776) (lf 1243006692703223812)) (node (lf 9076626847213796245654) (lf 123151745286188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 8634031101774372962380) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 7231790286609372577804) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 1116992771199549494) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789637) (lf 1117019159478976598) (lf 15369789637) (lf 15369789637)) (node (lf 3522861) (lf 7010501419716539875348) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3424615) (lf 7674737329858134196246) (lf 1335435)) (node (lf 162730942447652) (lf 704570) (lf 162730942447652) (lf 162730942447652)) (node (lf 114362968260748) (lf 1117012562409111610) (lf 114362968260748) (lf 114362968260748)) (node (lf 110621361578709332299202606) (lf 882782497342062600) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695889) (lf 1026904286984699928) (lf 7305793448880598712356) (lf 1695889)) (node (lf 16107577488) (lf 136354072559706) (lf 16107577488) (lf 16107577488)) (node (lf 51132995510293) (lf 1035940071326974024) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800663) (lf 936839987327189000) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650343447) (lf 116553870278663) (lf 882809992917844030) (lf 30238650343447)) (node (lf 35738356244511) (lf 139646433034284) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 8634085144969901506636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244301) (lf 7453223273088327909388) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 819738699360550936) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1026920777310076982) (lf 1630279) (lf 1630279)) (node (lf 15504007335) (lf 8634112174264247173210) (lf 15504007335) (lf 15504007335)) (node (lf 3408193) (lf 8191120062033862934548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 6493992592248802672672) (lf 10000375941)) (node (lf 1053937981793255562) (lf 15435874368) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966989007) (lf 125351037042752) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452463) (lf 909808493555515400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214731785) (lf 1105992) (lf 891813892429758502) (lf 2214731785)) (node (lf 1515669) (lf 131957099724906) (lf 1515669) (lf 1515669)) (node (lf 65426780905495) (lf 125351037157448) (lf 65426780905495) (lf 65426780905495)) (node (lf 25233924212) (lf 104465953177608) (lf 25233924212) (lf 25233924212))) (node (node (lf 819742003734659206) (lf 116557292945492) (lf 1071978769453793374) (lf 819742003734659206)) (node (lf 1144019320927797406) (lf 1117009263874179116) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401457348688) (lf 9150566961834990714964) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227927) (lf 855785093665898508) (lf 3227927) (lf 3227927))) (node (node (lf 1008894837821472912) (lf 1080947480969412632) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120453701) (lf 9371927874227233570870) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712081639) (lf 9150639028225121796196) (lf 16712081639) (lf 16712081639)) (node (lf 3490121) (lf 8191237155624174780436) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 855785095008075808) (lf 40133852274697)) (node (lf 3154468903) (lf 116561923440716) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 1053958868151468096) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 999881586956746760) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422724115) (lf 16644104312) (lf 8191291208715307974694) (lf 3422724115)) (node (lf 105015777091751) (lf 4295442476) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 1035953265466703944) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544902398014) (lf 909835981346619400) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 828750302635278484) (lf 1080987064931844192) (lf 8781560015069509140550) (lf 828750302635278484)) (node (lf 13624729795) (lf 1117018059967332396) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 9372062998708729348180) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 7231799298206673846292) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 475180) (lf 15235080355) (lf 15235080355)) (node (lf 129206509478091) (lf 125351036977210) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 108859906113544) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391829) (lf 828750302432985110) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 8191147084731138834454) (lf 548883)) (node (lf 100617059360931) (lf 119858981978166) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 981901273039798330) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 999903578733396030) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 139275) (lf 112159246352395) (lf 7010555471708161441828) (lf 139275)) (node (lf 7583703087) (lf 15033172054) (lf 7583703087) (lf 7583703087)) (node (lf 5704933443) (lf 1080990361923141696) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 792723697592205320) (lf 1859763) (lf 1859763))) (node (node (lf 1243039678253408260) (lf 9060286522) (lf 999900284157935664) (lf 1243039678253408260)) (node (lf 16711622839) (lf 131948912050220) (lf 16711622839) (lf 16711622839)) (node (lf 12839366271999406669900) (lf 1008918473160179788) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3449251) (lf 8191020978444014092300) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 125354526933016) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 100061330014262) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909249589412) (lf 1144042956669141078) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473719) (lf 6272640663966070390804) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3359083) (lf 828752501724708890) (lf 1597603)) (node (lf 1400875) (lf 15435874362) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1144039658134208570) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090831) (lf 999876089398525960) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302663) (lf 1116976279532273688) (lf 8191246171619522560036) (lf 1302663)) (node (lf 3691405331) (lf 128657893703776) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 1144026463994478664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 101166478606344) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 123154362794056) (lf 936856486981271620) (lf 47832447049751)) (node (lf 34638576148527) (lf 1008918473160097836) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862815) (lf 8855464088253328293964) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162383) (lf 7305658327697637818380) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293663) (lf 9371765728147973521432) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687899719) (lf 9150503894947532996662) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 9371999951612480929882) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 7305703368091958116372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 6494001599448057430048) (lf 13221666949)) (node (lf 59926403964965) (lf 17046683712) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714443) (lf 136347495497792) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762365821102) (lf 693636807732150280) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5436088337) (lf 13691347020) (lf 1071957877524906022) (lf 5436088337)) (node (lf 1499191) (lf 139654083887216) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248573974) (lf 136347495612488) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007723) (lf 114361557975048) (lf 1007723) (lf 1007723))) (node (node (lf 18143619768329) (lf 119855827861590) (lf 7453376422963449479230) (lf 18143619768329)) (node (lf 1441187619047604256) (lf 131948912230444) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321425) (lf 8634085149367948017748) (lf 15101321425) (lf 15101321425)) (node (lf 3490073) (lf 999900281742016524) (lf 3490073) (lf 3490073))) (node (node (lf 2885984291) (lf 9150539907251877609496) (lf 2885984291) (lf 2885984291)) (node (lf 1477224663142154308) (lf 8855473083357955145782) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16108011748) (lf 9150639029324633423974) (lf 16108011748) (lf 16108011748)) (node (lf 3260747) (lf 8781541973183208931348) (lf 3260747) (lf 3260747)))) (node (node (node (lf 106507) (lf 3391869) (lf 999900283084193824) (lf 106507)) (node (lf 7449468967) (lf 125358016593996) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 119852807929920) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958563) (lf 882790193923571720) (lf 958563) (lf 958563))) (node (node (lf 5570224147) (lf 17046790270) (lf 855785095679164458) (lf 5570224147)) (node (lf 135802102669479) (lf 5771837484) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 1053968763756265544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140203773386943) (lf 936859778536783880) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404224882845061103626) (lf 1117018060974129252) (lf 8781650092559614853200) (lf 10404224882845061103626)) (node (lf 15235375299) (lf 1117021358502264876) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 1053962166686400598) (lf 15772475619) (lf 15772475619)) (node (lf 3375401) (lf 7305604288900155785236) (lf 3375401) (lf 3375401))) (node (node (lf 1351717) (lf 14227767340) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 112155286896698) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857655943338) (lf 747674512212148236) (lf 130857655943338) (lf 130857655943338)) (node (lf 3359063) (lf 6125057705276382412822) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 936849887629803542) (lf 1138821)) (node (lf 1035923583015338118) (lf 128655075131446) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 1117009263874179130) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 675616911396012040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385055) (lf 10201686040) (lf 855785095276511268) (lf 385055)) (node (lf 4362477585) (lf 16107044950) (lf 4362477585) (lf 4362477585)) (node (lf 14698586323) (lf 1117024657037197376) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 936838887815544840) (lf 958565) (lf 958565))) (node (node (lf 10268876933) (lf 136348770959418) (lf 7305793455477668479024) (lf 10268876933)) (node (lf 32439015923739) (lf 116553870278700) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 1117004865827684428) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 6272568601973985820684) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 136349643374616) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 1035927976698970166) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 8412724223781565628506) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473723) (lf 7231871355800711905300) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 882806692369694746) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 17046683706) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1144042956669141050) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735759) (lf 720657306387382280) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695903) (lf 1138732) (lf 7010528451209908797478) (lf 1695903)) (node (lf 12282388643) (lf 128658162139236) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1026937269984591944) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 101166881308680) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546408279781031942) (lf 131950455947336) (lf 936857586492899398) (lf 84023517546408279781031942)) (node (lf 96114251522628260181950494) (lf 1080976068271767596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708908190) (lf 9150639015030982262860) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293455) (lf 828755799320117260) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884619280) (lf 1116976278525132824) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217785703672605851654) (lf 981884780365398070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 9371972933313251541088) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 882806691967041556) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3506547) (lf 7674593220167616217120) (lf 188423)) (node (lf 11068532859376786292772) (lf 14630469704) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 1053954470104891456) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 765694402843820040) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940557) (lf 14630871130) (lf 7674728331454972461094) (lf 14026940557)) (node (lf 65425170161703) (lf 100060390408236) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950489) (lf 1035947767908483144) (lf 16711950489) (lf 16711950489)) (node (lf 1007709) (lf 891817184522125320) (lf 1007709) (lf 1007709))) (node (node (lf 88520954929301) (lf 136348502523990) (lf 8191264200311683235902) (lf 88520954929301)) (node (lf 5033730115) (lf 1053962166686400556) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 8855464092651374805076) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244315) (lf 7453376395475658784780) (lf 3244315) (lf 3244315))) (node (node (lf 3422871587) (lf 8855446045267516456984) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 9372063010803357253738) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 8781587009179482718228) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155211) (lf 3506557) (lf 7674728328156437577760) (lf 1155211)) (node (lf 12819243183) (lf 136353133035596) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353741) (lf 139646433148992) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 747685501624123400) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 9328721964) (lf 936849888971980842) (lf 14161191059)) (node (lf 100617327796375) (lf 131948912001068) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 1080992560946430024) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203706269886) (lf 5682263784414951669772) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 86871821664394) (lf 1117019160754192486) (lf 86871821664394) (lf 86871821664394)) (node (lf 46734412128323) (lf 1144050653250650156) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442787) (lf 1026943867054456918) (lf 15772442787) (lf 15772442787)) (node (lf 3162411) (lf 7231844334202947633172) (lf 3162411) (lf 3162411))) (node (node (lf 15369281699) (lf 15301640236) (lf 15369281699) (lf 15369281699)) (node (lf 8043708269824413548682) (lf 123151745351738) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742821) (lf 101165808181280) (lf 7315742821) (lf 7315742821)) (node (lf 3359067) (lf 7674584207470803320854) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3178845) (lf 7674593214670058078230) (lf 548869)) (node (lf 6912532515) (lf 17046683692) (lf 6912532515) (lf 6912532515)) (node (lf 1679437) (lf 139646433034298) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 101166881923120) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 828753601907441700) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 1035951066443415616) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811059) (lf 891800691847462920) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 128652189450284) (lf 8781541985277836836906) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 116553870213164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410617757850) (lf 1144050653250650184) (lf 120410617757850) (lf 120410617757850)) (node (lf 3219847) (lf 6493920523659648335884) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 10201022488) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1008906378532044854) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604253569890156580) (lf 1144037459110920278) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3326251) (lf 6272631656766815633428) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335431) (lf 3506533) (lf 7305793441184017317910) (lf 1335431)) (node (lf 2617548809) (lf 589882) (lf 2617548809) (lf 2617548809)) (node (lf 114912724033677) (lf 1026940568519524410) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 792710503452475400) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187975) (lf 83571944112152) (lf 1071957877390688292) (lf 1187975)) (node (lf 131953275027600) (lf 126458467762266) (lf 131953275027600) (lf 131953275027600)) (node (lf 981901281160872082) (lf 981896874993221704) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147479) (lf 882796790993436680) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 126452897726528) (lf 8191246178216592326704) (lf 1237015)) (node (lf 1564735) (lf 128649974579244) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 8855419052257054507084) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326217) (lf 6493992581253686394892) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 1053925882802307096) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 954863182198407222) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400238163494748198) (lf 9371954915616207143002) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3309887) (lf 8781397857995132813332) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 8191264180520473935898) (lf 4630618117)) (node (lf 1053937981793255562) (lf 14630469696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449862223) (lf 5771952192) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485263) (lf 855765297221763080) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2214731789) (lf 475147) (lf 7674638259462424887334) (lf 2214731789)) (node (lf 1466517) (lf 131956831289446) (lf 1466517) (lf 1466517)) (node (lf 47834326425623) (lf 1144030862041055304) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161204) (lf 936845484885409800) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 711652314142883974) (lf 1026932874555457612) (lf 1071967774337515594) (lf 711652314142883974)) (node (lf 139650796011678) (lf 1035944469373550636) (lf 139650796011678) (lf 139650796011678)) (node (lf 1843297) (lf 1117009263874195540) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 7010555458514021908492) (lf 3277077) (lf 3277077))) (node (node (lf 1008894837821472912) (lf 1116976278525181976) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 126457193447558) (lf 8412697182392592056374) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870067985174806694) (lf 9372026976508780085344) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 7674701299961603538964) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3449251) (lf 7231916398394055458848) (lf 1630343)) (node (lf 3288719399) (lf 16107044936) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 981901273039798336) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792527724592) (lf 891795194289242120) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1204243) (lf 15435874315) (lf 8191246172719034187814) (lf 1204243)) (node (lf 11437512780695877238806) (lf 1080963973643681836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354475966616) (lf 1026943867054456904) (lf 136354475966616) (lf 136354475966616)) (node (lf 69826438225983) (lf 891820483057057800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805780629) (lf 1026943869403299936) (lf 8191291225207982391364) (lf 10805780629)) (node (lf 13624713411) (lf 1117015860944044076) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 9150639019429028773972) (lf 6913024067) (lf 6913024067)) (node (lf 3211553) (lf 6493929535256949604372) (lf 3211553) (lf 3211553))) (node (node (lf 15235063971) (lf 9150666008041444212760) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 116553870213178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 87969184874504) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3293521) (lf 6051252714582900473878) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 7231916392896497319958) (lf 286731)) (node (lf 30239724199971) (lf 112162400469046) (lf 30239724199971) (lf 30239724199971)) (node (lf 59928551710789) (lf 1117004865827602490) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 107764488560708) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 83571943604235) (lf 7010528450110397169700) (lf 918813498284261508)) (node (lf 3288719405) (lf 136353669906516) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 1080989262411497536) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1071944679626637320) (lf 2023635) (lf 2023635))) (node (node (lf 10182981044251920580612) (lf 100064618528822) (lf 891813893100847152) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 125351036977196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 8855392030659290234956) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 7305577262904345001996) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 10201251864) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 100060390490166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789605) (lf 1144040757645852758) (lf 15369789605) (lf 15369789605)) (node (lf 3359031) (lf 7305649324896429572116) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3457383) (lf 8191246163922941165590) (lf 1597579)) (node (lf 162730271342600) (lf 14630469690) (lf 162730271342600) (lf 162730271342600)) (node (lf 112713499443340) (lf 1144034160575987770) (lf 112713499443340) (lf 112713499443340)) (node (lf 110621361574202983892762670) (lf 891789696731021320) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302667) (lf 1035911486239457304) (lf 7674728330355460833316) (lf 1302667)) (node (lf 1466419) (lf 139652607492186) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 1053954470104891464) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523800631) (lf 999890383049900040) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830836387863) (lf 116557292929096) (lf 891817192172601406) (lf 47830836387863)) (node (lf 69823350956091) (lf 954875276826345516) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862875) (lf 9150593979034708475980) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260685) (lf 6494001588452941152268) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 819738699897421848) (lf 14966841503) (lf 14966841503)) (node (lf 47833655337027) (lf 1080963973643829302) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577847527) (lf 9371981937213971415130) (lf 16577847527) (lf 16577847527)) (node (lf 3440961) (lf 828759098391920660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 828752502127362080) (lf 11074117765)) (node (lf 26941055131685) (lf 15704342592) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 126450682888256) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017742) (lf 936830091722391560) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288473609) (lf 589835) (lf 909828290939273254) (lf 3288473609)) (node (lf 12416491669) (lf 136355146301546) (lf 12416491669) (lf 12416491669)) (node (lf 12618104422856248672326) (lf 126450683002952) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2040055) (lf 107764488110088) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 1008922871206674439) (lf 7305793463174249873470) (lf 1253401)) (node (lf 35738356162593) (lf 1144030862041055276) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457348640) (lf 9371927890719907987540) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277079) (lf 882806691430170636) (lf 3277079) (lf 3277079))) (node (node (lf 123156108083344) (lf 1116976278525247512) (lf 123156108083344) (lf 123156108083344)) (node (lf 40136939708425) (lf 8855464076158700388406) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081637) (lf 9371999957110039068772) (lf 16712081637) (lf 16712081637)) (node (lf 3162443) (lf 7453376399873705295892) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4899086345) (lf 3187075) (lf 882806692772347936) (lf 4899086345)) (node (lf 4228243499) (lf 13690912844) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192721) (lf 1080980466318344256) (lf 62128917192721) (lf 62128917192721)) (node (lf 16174948529) (lf 1071939182068416520) (lf 16174948529) (lf 16174948529))) (node (node (lf 5570207763) (lf 16643981323) (lf 828759099868315690) (lf 5570207763)) (node (lf 105015777091735) (lf 4832313388) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1053967664244621384) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 936857579513495560) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 8191291226307494019142) (lf 1269787)) (node (lf 14161600707) (lf 1144039658134208556) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 1008926169741606998) (lf 15772459235) (lf 15772459235)) (node (lf 3227943) (lf 7305586274501646270484) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 524332) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 126450682822714) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207851638955) (lf 666609718516678668) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424597) (lf 7010483406417541988374) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 855785094336987158) (lf 548899)) (node (lf 127005338427555) (lf 123157516910646) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132727140365) (lf 1008922871206674490) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129856929839) (lf 999906877268279364) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253969) (lf 9060401163) (lf 7305703376888051138596) (lf 253969)) (node (lf 4362477613) (lf 15301640278) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 1117019159478976576) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 101166075904008) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 9328721978) (lf 1071957878195994672) (lf 10268876947)) (node (lf 16711622809) (lf 136347495432236) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1026932871938097228) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8781316788803793485836) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 126454038577176) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 981884780365217846) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1117024657037197398) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 6494001592850987663380) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 828753601236353050) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 15704342586) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 1080990361923141690) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090799) (lf 1071933684510195720) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433735) (lf 1143997877296545816) (lf 8781541981979301953572) (lf 1433735)) (node (lf 1499315) (lf 131956428636256) (lf 1499315) (lf 1499315)) (node (lf 12544308438262509764628) (lf 116554004594760) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114800375) (lf 855777391849848840) (lf 17114800375) (lf 17114800375))) (node (node (lf 84022336846697872777953286) (lf 125353386082376) (lf 999906881764573252) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 1026932871938015276) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 9150611993433217990732) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211535) (lf 7453232280287582666764) (lf 3211535) (lf 3211535))) (node (node (lf 35736342700049) (lf 83567179153432) (lf 35736342700049) (lf 35736342700049)) (node (lf 56630687883331) (lf 8265096208204882935862) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577781927) (lf 9150666044325327929434) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 7453277320681902964756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3359091) (lf 828753601639006240) (lf 13221798021)) (node (lf 59926403964941) (lf 13690830920) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 139646433034304) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762097385646) (lf 720658405899026440) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5436219409) (lf 14228185172) (lf 7231979452087373643814) (lf 5436219409)) (node (lf 34638307680295) (lf 139654620758136) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950549) (lf 139646433149000) (lf 16711950549) (lf 16711950549)) (node (lf 1007707) (lf 122058139484168) (lf 1007707) (lf 1007707))) (node (node (lf 18143619751945) (lf 123154362794070) (lf 7674737351848366751806) (lf 18143619751945)) (node (lf 175926222913568) (lf 136347495612460) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321377) (lf 8855446078252865290324) (lf 15101321377) (lf 15101321377)) (node (lf 3522841) (lf 1071957875780075532) (lf 3522841) (lf 3522841))) (node (node (lf 3422855203) (lf 1116976278525362200) (lf 3422855203) (lf 3422855203)) (node (lf 1477220814650114056) (lf 9150620988537844842550) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16644882660) (lf 9150666050922397696102) (lf 16644882660) (lf 16644882660)) (node (lf 3293515) (lf 7674755343157132083220) (lf 3293515) (lf 3293515)))) (node (node (node (lf 221195) (lf 3416479) (lf 1071957877122252832) (lf 221195)) (node (lf 7449600047) (lf 126457528238156) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 123151745466432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958515) (lf 891797393312530440) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 3892674567) (lf 882806693443436586) (lf 10134659219)) (node (lf 135802102669463) (lf 119852807700524) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 1080990361923141704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243271902) (lf 1071967769371164680) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10404368998033136959498) (lf 1144039658134208523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8338874188302428700867) (lf 1144042956669141036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 1080983764853276758) (lf 15504007363) (lf 15504007363)) (node (lf 3424553) (lf 8191048004439824875540) (lf 3424553) (lf 3424553))) (node (node (lf 6778298403) (lf 704556) (lf 6778298403) (lf 6778298403)) (node (lf 129206509461699) (lf 116553870278714) (lf 129206509461699) (lf 129206509461699)) (node (lf 129207784521898) (lf 936830094205911060) (lf 129207784521898) (lf 129207784521898)) (node (lf 3408215) (lf 6272631657866327261206) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 999900282413105174) (lf 1204357)) (node (lf 1035927981061849222) (lf 131953610063926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 1144030862041055290) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438324327) (lf 720652908340805640) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 83571943768088) (lf 882806693040783396) (lf 647199)) (node (lf 7583834161) (lf 16643981398) (lf 7583834161) (lf 7583834161)) (node (lf 14295916739) (lf 1144046255204073536) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 765703198936973320) (lf 958549) (lf 958549))) (node (node (lf 117108257235077) (lf 9060286528) (lf 7674728336952530599984) (lf 117108257235077)) (node (lf 11585104751532957909034) (lf 5771952172) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001951) (lf 1144026463994560588) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 6493929530858903093260) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 139648178307096) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 1080963973643763766) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 8486511200076538052698) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 7305658332095684329492) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 891813891624452122) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 589888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 1117024657037197370) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735727) (lf 738671705165299720) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695919) (lf 12214255623) (lf 8781415882289246978086) (lf 1695919)) (node (lf 12282388627) (lf 131956697071716) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 1035944469373550664) (lf 14295802005) (lf 14295802005)) (node (lf 17114783927) (lf 855780690384781320) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615582834835) (lf 136348770959432) (lf 999907981276201030) (lf 100615582834835)) (node (lf 140200551833775) (lf 1117004865827602476) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621479582) (lf 9371999943915899535436) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326223) (lf 7010528436916257636364) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919787536) (lf 1143997876692008984) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217821735768226848774) (lf 1035927976699150390) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 9371981940512506298464) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 891813891221798932) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 3252619) (lf 8191102054232423186464) (lf 319495)) (node (lf 11068532859376786292748) (lf 15033172040) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750412361) (lf 1080976068271767616) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792662171728) (lf 792716001010696200) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11879587985) (lf 15033491552) (lf 8191237165519779430438) (lf 11879587985)) (node (lf 65424633159703) (lf 918834384642424876) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644833492) (lf 1053962166686400584) (lf 16644833492) (lf 16644833492)) (node (lf 958557) (lf 909831583300042760) (lf 958557) (lf 958557))) (node (node (lf 10268893333) (lf 136348770959446) (lf 8781650082664010203198) (lf 10268893333)) (node (lf 5033746499) (lf 1080983764853276716) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 9150611997831264501844) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 8191246158425383026700) (lf 3277083) (lf 3277083))) (node (node (lf 6644097059) (lf 9371954879332323426328) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 9372026953419035902006) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930565173291) (lf 9372063014101892137072) (lf 59930565173291) (lf 59930565173291)) (node (lf 3490125) (lf 5903651740395191353366) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1269899) (lf 3539325) (lf 8191237162221244547104) (lf 1269899)) (node (lf 16040468655) (lf 139651667968076) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1035947767908483136) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 792721498568917000) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 112159514787884) (lf 1071957877793341482) (lf 10403111059)) (node (lf 105015642742935) (lf 136347495383084) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 1117021358502264904) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148553160883421374) (lf 5903624713299868942348) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 981871590588432522) (lf 1117024658043895920) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505150531) (lf 100060390441014) (lf 55530505150531) (lf 55530505150531)) (node (lf 8634112179769926238370) (lf 1035951066443415638) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195179) (lf 7305631310497920057364) (lf 3195179) (lf 3195179))) (node (node (lf 15369281669) (lf 15435874348) (lf 15369281669) (lf 15369281669)) (node (lf 8634004080183119200394) (lf 125351037042746) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742797) (lf 855774097408770084) (lf 7315742797) (lf 7315742797)) (node (lf 3391835) (lf 6494001593950499291158) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p38422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115c2e340a381ae10e4051473b8e76028a972c0e308960302971c0e325c31134060524fa49e022a96fca090662289296ec10d0e8f210c3a352db87a24b6632e8472a5af0d3c0dd52d580f24982969c7bd0e3d4b4602d807b24964ae2967c0650b720f2239bc0a30fa21cda957c35f255d4b366da8da10a3a35d23e8c8710fa14b2e0408279018110060418400a593037c0e3523d814648f409c52c785fe0d32202c08308094b16032827b01814b0e1e98470a583064c03b80f105b6498295fc0ad05554ad695a8404a57b00ec04552b9886a016c1af92b8a577016c95cc3d107794ade3f08472a56b00a4060473f8e7e028a959c4bf02be139a958c05b02aa04e2957c5e107cd4a5e2a49296a55b1c8c3f2528182aa4a02955c7350145216643b88590d154aa6189830aa54f152423b52a58cb60aaa951c32f17091e9642187a4a54319bc15347718032028c3b887048f0b20443c2424d8102093294fc063035a051a3ddc85f0f754a7633591ac8f8f1ea43e3529b8cd60aaa927d24f01454a6639b80a2a353028c8d48470a52f028c23b91a9a3521cd294ac03d00b6033403992938e860432948d27906ad48de0f09236a51f016c062808700e64a36391872c847b0c6c11e522580ca4892945c07904794a269399287845a4a163bc8868a4e71a6c93951ff852e0d5a3bbd1ff0eed4a0e19783508f3721dc3cd528180b603340c581bb026e1d343b4527f90861e0a93ec7e90f521cca398c78510221cc293dc0db0545495603e80db24a949e643287ae8e271c4c3f4527784f6086a364c6c924eb1b8c431887710e91de642887788d971a6c249850b0d951c6638c87f2a44b09ec91252738d461b223ffc8770ffd49c614f835090cb219c432473d8e7a028a3f6c8770fd91e661a8871d8e3a1e62937c47d0ce11bb6356851d0dd949b60d3834ca4d7036491c48819106220490947438e8621c4390526996c2148c5ab5267889e0302913c0a9015e489a3bfc0a30ee21dfa3bec86f0ef949960ed859f04251dbe42f876ea4c71da4391c85f0e45498602e80a3247a04f292fc8830f314976070855b0399496e05e834c8e5721c439551998d161b8c8cc8856a4b31bb492bc6e32332220292ac04f0119494e438877ea4a306240518089249f1cd44378728a49b184c5b8524b8f8e1c4e05187130e7d1ce639c80a2a4930d6c923c0a3077a1ce43e0c85f0f8149161af84c90781490e078923aa483020c22480c0a47f48f4051523ba476028a3a6c85f0e9948f63a6885f0e7148ee39d91d1026d48e603e92268e9321bc3a4470380ba1c0a91bc28700ca0bb410d523590861d7a919c191026d1d6e438875a849b078c12647bd90de1ef23b8c8710e6d1c2e3b281bc830301fc0c0470781520a8a381c0f101461cd439b87390e061c1c38587650eb61d340de81770a3204e23a7c74f10861dc2918c74910de1c7a917c1bb021a48b63b3922990e21d0a8e2c08124511dce04191c48e1f1c3c3b9483790ee20da915c77301461c3c39e5229850609220c2c07f01fe0612913c04d011948960f0821aa447019414381e10439213e33087178e2e213a910c6a30dd6487e8c686c6a43b1174214518f80fe06121a3c6a3231d0d161a380bb0689486e05e8348a43318e437c479788d6479238dc71b0f2d485e0f581ed0d311b2e25887f30d961c6638c886aa42b1a9436352138d4648028fbd1f70f311c5643287150f5e0d42908c28d06a1483e35883b5099d48360d78349017e150a905c1e7006d1c7638e87aaa4130a7c5b552078d5e1bb2902c35305ca480e3d5878f91061e3a900c6d30dd947fe38a87aea3fb04c4172485b90b61a2a3f7c8670fdd47ee35b86f8a3f33b3475a831b1ce51d5638c87548f3f201440e879e8ffb220c3fe51f7910621828fac0df054547ce38a879305c947c626787eb0feb220c3fa457f8d3200c4019857ea3df0a0c12251ed854206dc1ab51eb8502091a8f4c3990851479e1f98428a3cb1b1c8f1c54d091b21944338818890b1214056848ca3c31abc19882e2a3bf1a7c24884aea3bb007c01983a2a3b7078c12251a586da46928ecc08308a20db420251d788ae06b429e47a390de1e8a8eac0ad017a071a8e9c7c323a3210c3a751cf8b5616d434c51cd816602e401b51cb8d3a162c8e4c6e31046219c43c41e783ca079c34c51c780ce11441e151c588a610128e1c6d102d6139a8e0c45b018146fe07e84a6a37b11348ddc1a30a7946e621a8474a36f0b2434c480990de20220e7c0a7016a072a0e4c1cf015207228dac5592367113424551b1855646be05d81caa35b037c15551ab88e21ef48d4c86f0fc14696041845107f914fe041836723490f160338365078914ee29f80bd0a75469e225848aa34b108422483fca347112c1e151a18dc60d4443a88770f59467e0ff81fd006d467628686d707be17fc8cdc4f30dc61ff48ccc88310e5465e1428248a32b07a412251938d361b242c2919190c6208643b88208f170974371878b10a221ea27cc6d70a1a0f7c27c518f8d921bac8c6c8612317220c44051898d361a9c365417f820e05fa366c69b0d99461e34d86a90d95461624f84a1006d460e303829b0ccd460636c82b106520c7a8bfc5090dae146424b84f2a2fb0a6c303825ca2f7083411646c78d361b1a8bcc46508d634ba8bbc3b507a9) (ReplayFast.packedGroup 6 0x4b4c03953b184fa4e229d7c025231d13f60d280ff02f905fe27e817ea75b04140be53ab832e0b6c09b53a98b260e929d3c0f9274b06740be53a38196011c20a808aa74305f40c081070a014cf606f933ca60f038c15551698afa4c1a2e0c5c10872110c8b445c1a2e610dc8b545bb8b76170434c539f8dca15129cec59707914e6e0a780df03894e6605d81c4a72f19b415553958d7e1bda9c9c0df038a02ec151437186e20dbc34c477f80f209bc18d877ea7234aec1d1538f88960f2a9c6c63d0ded4e2e24984f28e0f02ec383538981c64a829b9c4570795451e21d8437228e4dcc89d5387887220729c2c36523454e0e06d9238a703018c0d580c0a6ff00ec1e9841500e64a369468088a67b067c99e537da4060d429bdc6470ded4de600d808c8e171d243855327835609f499353778c6617d29bac27f25354bbe03192eea6e716c41e55371880e02229b7c27d23e94db61388738a6d702fc2435369835e0d0a9b3c31b032605d29b2c27d035e4b8a8e0c1af2381195632b86550aea17da9b1c35b07754d8631a80c0a6bf09f415152678356018c933535d828e4d6e01983c2a6b306f4044872b0ecd4d5e95d83a6a657116c995535586060bec34c51c1851647029a9c56f0bed4d463a2872ca69f48a4087534da4c606f29a5c45707854cae37a932aa693163c34c5331a66204329a3c65b0ba94d1620a8088a6871ff440a854ca68304e48e8870ca67f112c243533d82c2071299dc04f251d4ce61b283c2a66f00d41d2533583ce0802999c6d109c54cc63a48740a65f132409e532d903a1c2a95bc81d256d4cae1458656a6532044315532785de0d0a990d32106854c9637a8344863b0c748cc475f82ea1d7c12053238dea0d22990c28b0ded4c7e1ad83bca63b15640e5531b81ee051298cc7b30dc54c5e0218086a62b1f8423853138dea0a2c1a553118b260e9a987c7fb0d154bd63fe84f2a5cb021c96dc72d0e8a0432968c0dd084e023a961c59325830d941d352bd8dc61ecc1a952bb86d60da434c52b1832a2072957c1a103894aae43a881b0a994a9e0708486a52b0554919528f81ba0232932c6d10bb14966027808c860f0c1c348830e8147035c0514703832a1c0a927c075249d49463699258a48b031c928522181ae4b6a903c43d25a108f603c823ca3630344961488388724a9a43fc07b255d21f613992c090f701849324879887e491243bc0eb252921ce03a928e868f1b4c1a3487181be46c2437c18b25e9219e03392e490bf062c958485b886e4aea428c0752579211e3699220908b1b4c903407380b601ca2f3c6d50bcd179636a85e48bc71b542f144f78dae13da279c6d709e5161e34e85868b131a742c4417580ee05d2045c075011508fe03c823e82ef01dc0bb417b80ee05ea1dec0610779021e03a808687c701ec1f143bb80c20eea1e0c06107810efe03083be82f301dc0bc421380be084a09ec05d027904e602e81388277017409d413780ba04da1f0c07b07c10f9603d83e4811301d404444b38d3e12ca25bc69f096d12d634f84b489631a7c258424180f209021f3c07b07cd1ba636986e8863f1b6418f44f58dae13d2192c6d906490c8e36c832286431b6419044af8d3e12ba375c6d30dd5162e34e858a8b071a742c145858d3a1612421c86710b520b6433882c8ff3219c3fc479390ce1e4a411c867104520f643b88728f1321dc3c4470990be1c223a2c85f0e89207643792aa8e0321bc38047cf90de20f23dac86f0f9d1ece3da87b28f431ed43d0478d8f6a1e323bdc7b50ef51d5e3da87569037207440d4805903a20123fdc81d0ff51fce40e87f28fbf20743ef47cd903a1f3241dc851107520be428882e8fbb21443ee47cb90a21f2a412c85110491c464418710906b220c41a47a98f52211a409c7a910251fa63d487e890232044422480f9086203a3b5c8430ed51c1643887048f7321c43dc46e390fe1b8a43ac87d0dc521ce43a86e290bb21cc371485790f61b8a403c8790dc51a2e42e868a8e23215c3454515900e145200cc71100311c3638680188e131c2400c47058e0a0062380c70100314c3618d819304de0ce2919c0f100ba48ca984c18926114b3e22592cea4ef019493b46ed8da61bb28f5c08123d547be04091eea3b702048ed51a380ce468a8dac0e123690ff604183fc812701f4049421b80ca086a1ffc08307fd100e041840284470194111421f80ca087a10ec065043908860328220848b020412242478102091a124c08104914656040919484970204125414580c605120a5c06302950536031814c811f01f4047409180fa02420a4c0630291051e031814682ff01fc0bf417d80fe05f20c1c07f03050f1e03383c68793019c1e443c380ce0f0a8e3c36d238d499e1459266a6171b4418c530980ee03ac0ba53078af600da8dec19f0389023603e808c8e6b15648de40a3814610e42a4873510de1d943f081bf053611d2982c04f260701f406c808ca603156c24552ff8ab607221e5c06707954bf60d18544a5f7155c0e4527f8c661bf23afd27f0ebd1e9e40887a68fb31ea43ec475990de1d6297cd22b04254bde03a80c904b2011404352f581d2054409b52f380660ea2978c07f03524b8a977c19f01814bb609f8108a5d70784100477f8efe09028cbc081232d4ba6142865889e313c42759198a5cf)) (q (ReplayFast.packedGroup 6 0x3af2a87c0651d46543c86055178452089c8495515921a083449c49158172029c2458ed500ca2454868551180ca018c15b830caa17018c80e8ed502aa41ca187c6b709b60c5ca8580b9014e5444187848b1daa245605b80a704520aac889430faa221adc00d80270b9a173c100802900360e9c487830f1272254c4b983871d9e089c84f430f8052006c1d3820d061e2452487c0671da2089c850430f8b3e019c032806322720ed437a830f121d544e03393e79da208a4887491580ca018c499892f126a24e449b86b10d3e1244287820d0ac224341868915055e1b6442c93e6aa2302e4053806521a23a8c245866f0b9e4304a86950f8456421aa86c01b004e0802907c6b1261e483a40ad20f0a9a1fd440a550b8dee4524a58c0b9014e52c2a84c7250f860f441dd800700e548160c881932409480e9018352aa0f1eec3e95505a39a0f2aa81c459079554062dc9466a58f0a1c96354ff815a02ac37a8658a9fb1094a7dc36707f953e60758176a9ef1afc37c54f584d6032439c4761a42e086a1f2c3e30c5220443eb40058636094400281750006004c1f240058ec248d43c2872f047a001404354f389de05ea1f2c26507c953c60c880f1027953be02e81990e7953b61ba869882bb05740a354eb89fe4692a74c26d0425539e9e886cca9cb11542f4837507fd538e555850b15191e7e2ba867f0cfa4ee42f983dd046a13cc3cf831e9077215c41d85e2a9c31a9c54e54df828e0c42a6ec16f0641536e032821d005a0302a6cc8631042160aa6bc63929ab1af437b54cf8c12533aa69c38729a3158c2c154cf870a160aa66c1a1285150262b79353281217c2a65c3f3085d532620e87df104d531e30885650bc54bce00f92f2a98b182c0fd829704c1530e1988352a98301440495139a2723b641e79140a97f3a8c86583cf219952f685d90cf0bc24352a5dc55f232552e63fa84d0a4331af490c54b7864e1be279ec2591e7952d60fd858aa96702cc05294b18cd2122aa57c467255552b6a16854e9e473c8c1299034a9571a2c4a3c7f3095d241e30689469207020c04086090bfe240c9a98906a9531104a53c62d10221cf2a52c69b066e0d1aa51c253049e3d1aa50cf2b04a24252a4fc08300fa11f4216549d8d361b22a4dc5630b095266041807f0a5e14124a3c083010218043058946a92f0f7c2795495892612c2a49c08300fe524a8fec6b523f9524e24e8506a92316a434c548f90ae523638b865e8f3b20ec3ce484f909e215a92bc857104a160a4a4d2570dd5198e42b87170cc5251e4a49353128d522e041808126ed51b636c946ca91302bc015814ca90f1aa4a4351f3a3e6221a172d48505c9521e17286c7290b1c6c4365483891610b2a40c71710ad4f869f08806a8ff4ffc257547d8c6619c2a3dc69b0d8e218ca3cc821107a1a042c2547790da1b1aa3ac165028951ce14081e9043951c613d9466a8df19ec34284cea8db180411b885d24be0c7aa35c1ef03e21a62a34c07904ca1cf2a33c1e1043951962ab8542a8c7017c0e98700a8c311041af859f0781517e2cf83bea8bb03c491e545b80f610fc40e54598192034c70f54578bba091aa2ac6ab0dd5514e06f945183420302a27c66f0549513606f944b83460302a24c4590791511e13c91daa88b41c4887912f28870684a125441806650648c2812491032204430543fa3221b1aa1ec05726ad50ee20584091e1950e634d9275230d50de14d91a0a86b1984a19c71710d14b4e96983ba8e8704343a1807285d3038406c8f1285c30b8433f82e8a863099c1358fa6a51700ec20580888f0f13bc1f043e584a20f923bec7a90f0d1cc612893b487cb021c398928a801711042f082710196102c04487290efa1ed41f183e50016005c9e08171048150be1438342a85b206c43a542b8bc218aaa14c08105060302a13c0e901e23bf2a12c27d0685508e082918ea84306841a1541f8e0a1c82a0ec0ab068548f602e923ca837015c01b54198aee505e360869883ab09940ea824f047d50560d280ff0299504e22b83c8a80f1144a03523f831648fc09d5411834e0a0c1a142ad81b6023a152c2ad01560a928c6c337230e4634900540f8ac21612a06c4910961502e1bc84aea8130a148ed540786da0f2a1d5c82310710e861d080230755501642b87170ccd500e06e808ea8030144212836707454ffe3f98874a79717f49e553fd8fda20842c18685095d4fee24e84c0a7f30cbc19153f7893a0e6426053f590ae20ec2f353f3856e0b4a9f8c3990b294fbe07c817ca7db15bc2f853eb87e614029f4c7ed0a3a4f9e40b854ca7cb21ac36353e390024f863f784b0a7bf0a0c1a453dd90c61b1a9edc5730ae200da9ecc49d0a014f5e3478500a7ab069c0be53d38c7e03029e8d27906a54f3e282868f0df64f360d393a090071b8c33c86c68fbb1f7440153cb80f601e49e253c990ca20e29e3c80110ca1b1a9e2c5630bcd4f0e22a8652a4db0a0c93653c180f6110440e53bf80fa036406053bd80a2023a19ec31b06794eee200840506ce10c2812d3bb032240929ddd3bb1fc2066482253bb832e064c0cd8fe4a63b038498e5025832a064c81252e18346038497051d380ba132443c91d302794ee62ba85f0867309a41a7873d0f4e0ce29dbc0c90822011c04553b581921044023924ea76701041e783bd25a7) (q (ReplayFast.packedGroup 6 0x54662a382cd1f5654641688e96aa83158c2fe8584aa7f1b3445a5539816e029c15155198172029c7d59539091619bc03282cd2a323a8aa9ec6cd07b654ee3e6886aaa730844a9bc2cd1da954d62ed85d92a3715b42ca551389fe463aa0fc07724893f063e8876c9f6f15842c14fab9f560b347db4fbb8dea22da7dbc2110172029c0338fb71fa2122c0338fd10cde3ed403282291f3d3ede10883cf07ca3e467e58fb71f7654347c84fbb80ca089c7d14fb780ca3e8c2c98fa69f674c447d3c2271f210f9605c80a7090e122ca5883e500ca3e747d0c66f120b08a47d943e5880e19bc32d8421084e0f944824f9582d625ca482c0651f2e3c0c0328fa71f4202dc01382450bea3e5412885e112090f961f282291f750f961f282291f6d0f962cf8275088a02dc013835f07ca17742f0824704523ea27d5c211017202dc053806700ca009ca0f8fc31f7e3e642458487079e196c2038fbd084252c47e08fc5087a0d7c13a859f07ca17742f082471f55507e09984df097e02e405380670422543c24580650cde4d441e7941eaa1f44f4a2fc3cf2269517698882272149507e86593af84524432988c02900364c429cbd5172a1d4de6245935180ce0194866866f2a2523a605a93ee8423084403388b91da223a4a885313a1f2094488748e980ce3b4403290cd044e4284471c5932a19084645c806700c60844471902e842322e410882cd11d254c403280671f3e006c01382271f1e492e2c98200a0ef01d401d80890e5a1ca43a6881d041204da7afc0a726f123a6099846d08c622e41088fed09be12a40a78067007a03a447188a11ebe019403390e7016e08a493d912691c708440998463059a137c1e9845d017202d429e88d3093a1304053801b0732023421683f311da238c47486cd0ac617f4a6c506d8d1219fc2674e7782aa41ea315c2270b0d12661f985f088bf0b6c139923e842311ac23188b900ce3bc473b8deb00ca3aa46f680631cce117c2368133017202d402c80291fda053c0b4816b1c963a1c074818b20da137c29e854309d2127437284c120ee48ec39c92990e7e0b6416d87d10f523b7437a8ef30c5618b42ee85650422483c24c870907c2010c7768e2f084a0ffa83bc06500ce3aa413a82731de61bd476e506d80ce018c733818b01d2019475480b7016a48f413a82731de64c8c76e4e7780ce01ec03b8eed1cee405627f892e838f071c7434fed82661392703c4c1093a14f24bcc4bf09cd07360b581cc8e6f0d7c39b83e0927b0cbc90949398972137a45cc3cd07a204cc05c80b511723b3c77584df0a7a127449bc2cd098124d61af83e0917304cc45c84de92670644a2e492f816a4eba489c0b7016a0d2a45cc3cd08c604cc47688d30d9a0e6443188e3104252d445c490d85b648ea450c08926a2043a44ac07500f6225471484251da5224e44b923c8d1709d41338ed90cd63af2099c0b5014e0c3c36881330d16136c0e6889307a20f3476784bf2a5a40542e6951c9127136c368806700ca4334a9090150b9e5434487468b816e029c03380650052006c3458ed1219a54441d385cf0556544a345c0b7014e0194014801b07a20f347518ecf074e173c2c982ab2a35153ea888ed082673fb44bc890d114224cc35a84db125e124434f89350da2153c449830f00ce019403180590052006c48985cd0b9e24e449b83a7041a15848668ea32002380c86583b701a204cc34580410566247ea0f807292273fb44bc890d114224cc35a84db125e124434f89350da2247c2a786cf061e02dc05a80a700ce019403182ab127a0a7c860900d222a381c48982d905b61a2c2ea910b0abe4c4c2e34fed92f202d4053814f039a1b44187806700ca018c02c8893272e243483890571d023fb483a843705b60344096813120da4c4c83b82752496517a2a7c50f00c61fcc40d940d0a9e042c0d8816caa67010403983910f721c82a5ac60b296954c6033953107a20f4c7e4553180ce392672583cd1c9154b6031952caa2b0e1c767551187a20f4c8995015915611ac45949798d760c54a8849138b96173c80a88af08d6244c1068978a7670d6c9d950c780ce01947549089a11208ac862508b80ca3ab4845822b218d40562e59514a013402405b822927124052457c911041a25a2187c0b9016a0c3c2a188aeaa5b54a4a968e4500c654be0a88e60aa5b018ca948e80aa57009400d8124aa5354a40aa81571ed154a67bd81531fd9549e109874f027922be36888af029e018c4b98ed7203e055483a552582a605547c1514d80c639b474681511ca125ce05a80a7039922be368830f017202d4032854321a60c3c45780b50172150c3688067229252c489f859f229922be368830f017202d40538973115e17342458543229125ce368830f017202d426d85430172029c014801b2292122c2e685cf1272254c4b983a7070e44daa91c331108a547e1a8950b8f6622329cbc935114206e448f492782aa055c7b8430f8da20c3a492c32723f5245605b80a7272d0c3e18789150b9a173ca8594b10cde5434a8f80b5014e0734a909525124e255ca918924aa4b24e4a87859f2a2e3b62493d521076a249c4b49523837201c4740552180ce018c80d8ed102aa41c2a8fc8af1142229ca8783b5121d542e05a80a700ce44f40e6950b2a3b22bc45083b5114d546e74b9519844a) (ReplayFast.packedGroup 6 0x39140d8815502da229a315c0670c5612fc7228fbf07a23f0a315c0650c563e0c76a462b81e618ac28b83d11c8a3dcc74085490aba018c7d58e608c57019c315913c9ee7059c7b9462b80ce18ac7684fc781e241da7ddc2cd1f3d25660328e4100ce392c014801b08fa19a41d28e530b92167c4ac4fb38a923eae26489569f4b02dc05a83429f230a3411490c69d3f08d48c04881910249ca71dc3431db9254e032826704ca3a7a22fc0b7004e091422f8e21049e389222fc25104b23a4a079c95301e6117c71d8555059a3b5a71dc45f01e638ec7c88ef91dae0f340b48f731dd53e4e05b80a705553e46079895308be38ec7d580b7014e01942ab8f91079a3e4c0b484d91d463a047d2826705463af27d2c3cd1d9e00a400d83a3080e22540328ea326223a5c06a80631cc2062c21b80b7014e016440e87e108ea196c11282ab1d793e4e1668f731d9d3e46079845f2a6d3e3e77a84111c653dde28594949eab17b41234e3b88be019c71d8ed088bf254c079806700ca117c1bc83d3079e3d54a8790e5044e0b3c8594f5580ce1554166913e88bf254c079806700ca117c2aa8f7702d213647aa862b1f075174868462b80ce01941e8862a9eef254c079845f0aaa019c71d8f731eab544489a4e77a0e60f448384e19a0f60f4483e445f88be38641e88e771eaa3dce25f952a9eab05a40b390749cef459c2ad907e9c33019c8b1913f1c2f12fc7aa445f80ce009400d845f22c63dcc89f445f819a39dc032806300b20f447bb845f09b2135c25f88a7111e22d48158e171c3244dc86f83b507621a9c26386c710c207741a3827304ce3e068a993b12241117e22f91371eab05a4a95445f819a019403180590052006c1d184070842109ca95816911d2410c869901f228a3d54078819108bd3dde012801b22ce45247b9c4bf02d2049273bc0250036053c73b84bf024939de03380631ee60f448b190270aae39da7b9cf7322ce40a42ab815520f93dce2aa855b2056055483f4e3b859a03ca6f1c66f275d25ae1bc806700ca218c43488210f9654641ed85c70d3218e432082af12da25ac42c84650ac625141cc896692a73eac46f462ba19a4c4448740f380ce0194014801b01e63e7c72589531fa254c46f08fab01e6019c72589531fa23efc3688de312de0f4ca9880651f3e38ec1cc89570c56259a71dc0671c9654c403289611f3d378e07980671c96254c7e883d32a6201947cf8de31c7613644b0d31112c138ee0338e4b00c63dbc7e985571efe05547df86d100ca3e7c45a8e3b09c5394628588630fda12da71dc399114e22b4315c6a70d8e218c43088210fea51bc3154de380ce392ca9880651f3e00a400d8de1874a25d62c98961844e3e3a4a9c06701e63f4c2aa80f30b3b019c72580651f3e02e4053848b0cde077e1148fb481e703cc1e781df07ca1672493c2291f5d16761e783d11f21077e07983cf07a2019403181df0aaa3f0c7d18fcb0da2155c7c080cd124e167426c8fb28b3b37dc6fc80651f463f0c0318f7100b2229c44788b5076a131c26683b10d8e21840ee834704ea09cc7ee8fc7108e3eea0efc06500c601647ed8fa51ee63f342ad8f832a4a1684210859d1eee24bc28084b903bd168605c80a70052006c24483a3074a172426c951c8b3b03c40c580cd080e10842138fd91e2a117e21e907683bf4c441138f9281e7394422f8fed00ca39040318e391c8a02e402c85571c7a062c2aa8e4f2a6210dc1e680d50da203cc1da84c7099a077c1b1834700ea01ec03b8e1b1c9a38ec27f94fc86c7019472080b7014e09d41338e532536390a1a3c18b0e7a1c3c1a341df9c8a1b446f180651c8237840e981df03ba38fc40f88610b26161c3638974868f084c16a831883bb077c0ee871081e7378c0328e4100c638e46f08059112e25741b0834704e60b6c39c92610f82005407980f5078216842ce8654868f394c6f0834686c3167c13a87390f820f0400a836306c2498416f82d90cab1b1c388886088bf391422f816b1c79117e0328e411ca2018c71c806700b200a400d818b2862155426e84d91c9e54c421b83cd01aa0e9c988858d1c7e074c22f8e530b3e09d44a985c70d7a1b044898e4705b6224497c445f80c61554727953109b200a400d83a70b1a03541e6843709ba053c71c8e45017202dc012802708be0ed44a985c92a8e129c27d852f048a195222fc60f00ca39040318e391bc2016444b895d08be0d1e72383470dea25824a9c97b12a6256426384cd09661c6436355478b5e0b0434c543180c638e40c58de300ca39047288de11f5602e405a806700b204cc44c89570a8614f44b784df076a131c26683b1093a25a426086bd2862393c06a86c710c62084a8c86990b8e0abc37a88591c8e077c13982db25f154661bc855f0b1a15d44b3896b0bfa160aa18c6e500c638e40c580651c8202e405380590916121c32d86390842109c7298e4d1c3609d406394a89f5702e405a80a700ce019403180590a8e08447d581332a32393c7258e451c7239442458487080e13940b58e3d0316137c29e84e9093a130421084271c9a386c03d843d06be0f84063866f29621f6472194310e7d55160318e39031602e4053848b00ca39040338e4b00b219bca588e431ca650c406984450b3e550c1e08011002a48f2aa1c7c30f82474439c800d0271)))) (q (q (ReplayFast.packedGroup 6 0x1b408580b9016a3bc409982110a7a137c4b7849d0d4e13041bc80f38d8e54ec1eb40a380ce018c73380b5014e139409980a31dde071c0a885491155028e03384e50266145c27080631cce042c05c80a7090e3e54743815111561464454849d0a021084260406d80ce03cc05181df120a01b44b080630da23e541668e391c7a1324aa2814f09c901b605c81df014e241424580a300da03cc033806500c601647688ea31cc23b3c221819909920d6ca58866f22723af42cf83c10f8e25d46f04905814601b403389051da23b3c1e68ed4920b01b405189049c1b019c6fcce851d160f347434df7879a3ab222fce33079a38b21b0cec1079a3b1a0efc0a300da03cc03381df08be2584482855b06c239fc6f1c66f1f250d8603189050ab6395c2648e3d059e3d7c1b04905859a24124bac07504ce032439f445f83be028c03680671da23b3c74083cd0ab63b520efc1df0a8e028c03680f300ce063c22f8ed11d9e110c1e6835b1daa24044ba8de19ebe38a24bac7330172029c02c8075018e011c39f868b26e21222480c0671da2018c73084c9088602e405b87c710260f0429485970b3e1b944808ed888bf028c033845f12c30b34725495b9ebe38ba22fc06d0146117c079495980c63994487c3cd1cd52416a988e4e920319a432b445f80c6117c1668e3888bf0b2c26485170362157400d86d108be500c44bc47d2a69117e0d8855d016e0d849c482cd1c850d8622f890083bf028c0328ea3059a3902051c06700ca028c0ef8fbb2199077e051806706c2077c7df82d1121d077e05b8067059a4e240ef436186c20f4c0518067227a0b347e8462b84b2022a1b0c06700da028c89982cd1f91056e43486cc814701c405183d1079e03cc03680b9014e019c032815b0c56543c86583611bc6122a1b0c0652196383c70684c90332110c02c847d0ab6229c83784dd019a256c44b822912ba0d8436694330cc918ae03683cf00ca18ac0b48f9d2a722412315c0f300da0f3c0ad81cd8992229a0adc06320320b347b640a380da0f3c1e880a3059a0f441e7806d0172029c03380652a1e432c6f18488814702e405380651f963e747d0848880db00a400d81cd074612fc1d280a30c5603cc05c80a700c6164c03684d902d6121c0ad8e391c7a3ecc727415b80ca0f447d38fa280db18ac3688029003607341d184bf074a03cc05184430172029c032806300b2056c1e8894d09123dc47d18df91bee06642648943112e2574453895b0d9a01b4302886906c252324a6c5c900e254720adc62b0da2139400d8029039a0e8c25f80a301e6145c0318e39099225344ac815b0ab925364a180b9014e12244ad84651c9d07363158e1703990f96031818f0332395a1b1c0651d5a035473e41cd81e6028c31581cd07ca13241bc86d106c60f6c3e588690b3b1b344ae43638c5607342ce836290133c0c3abc2291e0d167636895390b3a11f42ed85930eae0194114822b1f091d5e0328f97044e3e222cec59d1f710f9605b80631ee20f949c48f6687cb018c71c806504523d921b1c1cd01460de4079806306c6132471c83e51ee10d8e0e680f301460de4032836307ca3e8ca9c82291f71167603282291f450d8e22180631c9e38e43ab8421084e06647268e1b0172029c24580651c820164a58866f1ca6390ca3087c129e9073607980a3088618ac1e881cd07320d8c2a38549238638f21b1c7570b2638fc1b180631c72066420380b7014e01642ce871301ae0a8c72147138e2611d23abc07500f6386c2128e4c8b3b196c0328e41044a3e4c72141cd81460f4431586d101e6018c71c84c9080e110c0e6896106c61b440318e39033202e402c815b1c7a035423a87e11012516c40e85251c9a01d427494fd1c35056e0d8816b114e25740ad875710da1b320e6c62b01460f4407980b5014e151c2a481cd1c79028e31580f3016a029c033859d129a3f4405185470a9207347bf40a380ce392c7b486d100c63dbc0cc843901a201947cf80590052006c0518e510e7e1fa44ba83a5080e11d44b0c65b0bb5028e0338e4b00ca3e7c014801b1ee63dfc6f080671c9601947cf8517080e028c78784250a0212744b040a380ce018c7b78e4b02aa3da40cc843901a2016403a803b0e7e493c3f480a308ea3ed432d8f929ee702d4053816b03893da603280671f3e099c13a8fb51faa19ac7c94e518172019c03a807b1e1e53f47e7494d9c2e18aa493c2372301167631580f30b3a385c033855b00c600a400d8e4b1ede3dfc0aa89270746136444d492780ce392c0318f6f033201947cf8517016a01642038421084e3f3c787843f124e4e847ba492782aa03347e3459d8b3a18aa474d53b07a9167670b859c8c5703cc05c80a700ce018c014801b0c56249c1d184070842109c4a68fbf203644ec7a88199087e4de40338ed1018a01948668063203601642ad952111d23f1c81f494d8c5600a400d892707461084079851700c625347228e611da613244748e730a0a13bc4aa494d9ed218ac49380f30a2e019403193111ca225342649001044e3fea728c0b9014e122c3379396929b00a400d83a308420de4a9588e909ba14144a6895d12aa39443664f69924e01947cc9311044e3e2a493c62b01e602e4053806700ca018c25f8e451f7e3da47cc84c91ee63dec2ad848b0cde249a7b9c0631ed2) (q (ReplayFast.packedGroup 6 0x77e9a7874a839f1a3c34b8310838f071c036810b2a5a053c26541c7814601b400d8027098a077c76a83cd1d9e071c024924b1d2d071e0e78891098a01b40318e6101d2077c76a80a3086e0f3476782df033213243798ebd061e1d2c0e380651d4602dc053805911724c4474b81d30e0a0d7c76984251c52032c91e868b055122e605a80a70396225626c88a6839f13140ef8ed501460f3476781c7016a029c014801b0746073c449c4d90389224626280a303be3b541e68ecf00ea225471484071c2d1bce0318e6100ca3a8c13380d711250b7e0e384c50146077c76a83cd1d9e0194751806700c63b5c2ab88b9026625bc16f8911060e0c9c44089710dea1bcc76c830d0b3e1a542e3896885bf04cc4b78ed700c639840328ea300ce0b6c16f8ecd11021b1c4b888630dea1bcc4108ed90b3e25a4a8c85c6861f071c26280a303be3b541e68ecf00da018c73080e900ca3a8c03393ab1d9a0dec76b8557117204cc4b7888112e21bd43798ed90b3e25a42e386952a320c34412891110d20b7c36341c7898a077c76a80a3086e01b40318e61021601640b68e81111e062c06a889b038e1d34437932d00ca082475141c780c639840c581c683bf018c2628e6100ca3a8c051806d0216077c767835b061e1d443a991d110221f1c448816d1d02223c0c58e390a8e15544808ed69c73018c730818b0146019475180b9014e019c02c848b29621a2c33791391d7a1114069873a9123028c767835b00c639840328ea3017202d405380670ab6122ca58865b0d1644e4222859f0c5a0f0437284c928ca3b5a187ce39098a028c03680631cc203a4085816d1d02062c09c84c911223fb20efc06d00c6131473080e9014637ac71480431c7a101c2108ed3087a0d7c71d874b061e06440ef8e729c77019475180b700b2009c3e8892907c6515c75a430f898a016403680651d46018c7308deb1c5238f420380a308423b4c21e835f0e123a0471d845d01d204e42648ed7061e1cd426f849d03be141a384c04300ea03a40c588af018e1cb4394874d0e12207410781369c7b02e405384871c77156c448c063098a3984051806d021605b445384c90aaa3b5a262c0a307a2019c032801b004e1314a8790d1044e492c85244c581460f3c05b80a700ca1314865822925424432262cde311c64e5a1bdc199099204e2051c0b5014e019c051837b098a2244a88913d0ab6072a71cc55b039d2246036806300ce131480d80e90146054c03290cd007a22443a082271bda4282448c4c5014601b403180672036054c074837b1c7244f40688e3b0aae44fc0cc843911220c9c0d88749026e0b54a22806700ca08a48664e3b839e0dea448c06300ce406c03290cd00b20c1c897827305b6224491d4e398172029c2ad93789c2f029c00d808e9bdb4c4425481109bd7006c9684de184b2021a4bfc199026d259e14d835692c308a486d48ed8ab63e521bdc06706f623b4a9c906891db0dec051806700ca08a482d489b8a8e25821bdc37b12ce157428b80a300da055c44d48db865e220244dc89b09b2137446b88db11da1244353897b899e1fec9f2496792ce131605182cb2a7213124b3c37b014601b40ab810b00ce018c89e816d12c222aa46fc96111bd0dee05a806700c600941bd818b031205f47f147678e9a03a443782050e110dee7af80b9014e0dec2438407014601b40ab803d00ce01940318767200a3cd40748965a5b622ba3b3c0b9014e0dec24580a326a208a41138067059654e484b44c59f22019c4b2437b814e006c1bd808d014601b4066803d0ece1cac03380b9014e1314044840709124d44a9c82cb1f222596863895b844e425a262c067016e019479a822927123d2a1bdc547014601b40ab80cd0379028e033806d016e029c00d8ed11ee63a1c05184c51dde0dec06380d31c5e3b0ca01847d05510dee2a3806700c6399c0a8837a898b151c03380631cce054426240a380ce018c733806d1da2028c7b98e87031603a40a881390e9a1da43a5895b1dde03540de89618a9208424adc0671d0e02e4053848712b6010c0258e2f084e3b9a4adc4070e56019c457895a925301e40ed8704920b010c457c0c7011122a6021810e8b371d143ae41df816a00940be40a380ce01b40318e670146053c0a884cb1d0d028e0ef80a3099702d405381c483bf019c768816b014701b403380a30a8e3a1c0ef8eef098b03541bdc06700c6399c0c580e900ca3aa405b80b500b206f43b4874d10de4eac16a8e3a8417099c38941df83be019c22e8ed1016e1b441ec87cb10d21b344bf938912520a7c76141df80da019c0318e670146156c743845d0a8e01947548ded1bd63b4433786691d863bcc0ef82d505b20b6c16f8edd0aaa1b441ec8ef10f921f2c262891310b221a4a6b859b0d8e25ea0efc06700c6399c02c81510316034c385886e838f1da40de40a380ce3b44051845d0da20f643e588690d9a23b2079c6930981028e0338ed10da2019c777806d1da2028c0318e6702d63a1c0e385490872131426580d50316053c07480651d5237b46f5810b09be25bc079837900961b1c43081dd03be25b4232894509821a3c349849d12ca148c4b885db0172019c032802923d210142ec86410b8d077e44c80590cb6077c4b385c912d222bc16a820b2475077e1c2837b08ea1fa400c41c780ce) (ReplayFast.packedGroup 6 0x17244b443b1808613a40748e8b0316043c3a087490eb20dec0bb8ef909fe39e216fd53905bd0d86396872b0e9a228409c80a1075e1c2216fc09b084a027c0eb81c702d6019416f80751c66387c7118e271136226426c9311044a388216fc09b084a101c04f81d7038e05ac0a780a300da0b7c7458e7f1c3e10dc06b83610332064474690151ce10d8602180651cfa099c07480591142493c91482591bda39ea16fc09b084a101c04f81d7029e01b407480a300ca01640c582df1c66388c71380d51136099c48081bc85bf062c0eb814f00da03a4051806500b2010c063890526b21cac44d88a11d5a099c763409f8842244204dc1d7038e05ac0a7806d01d2028c05c80a700ca0164a9c836108be235c04f87670316234c24384070846026c7538ec11c5a099c06989050e56228204dc0b9014e121c2118407031603a402c835b00960ec428b813305be028404d844511421cac45794b11c6d0b7e05c80a7090e108c0c580e900ca01644868e231c4e099c06982df2475243605c80a7090e101c0c5806500b2031c38488911d4209aca588eb08763012c1ad806500b2243426483b11c6a1c24757490d831603a403281390e961cac4578e231c4e38d413384431be5234e0a7816b08be1d9c07485470aaa1364486835b0096234c0c584070846257404d844326b238d24aec06500b2257475087091c4d25760c580e900ca034c9ac8e2312ba38d2486c18b00ca3a9c7608eeb04ce034c264844324791d9e04f80e900ca006c73e8e851cfe099c02587670aaa3a340cc8443099248f4a2c842328051d9e05c80b7016a029c24394b108463a3c2228971125e3e9427f834905e21bda04fc0e900b224341ad87670142027c04d8445088624046fb8e0725ae3a3c6fa8e8c9c0f3b2c6fa8ec89bef3b947718df58aaa52c2486c0e900ca01647538e851d823b6c133818b01a60d3c48081ba91af028c0eb836108be54e40e3816b029e01b4074806500b2235c6fa843d06be1d9c7538e851d823b6c133818b01a624323b3c0e900ca01643b38e7d1cfe3a0c133819705b648ec7af94588ecf03a4032805903161d9c75f8ea105b609cc91d80c71ebe389a3b3c18b009603a408580b9016a019402c80d30ece3a94368834f04d237cc48084c9037e3abc2a38e0709bd1d9e069818b00b2099c3b387389beb019402c8e891d563b1476f818b01a6099c1a782db120206fc91d8547088a52c477b48d791ae071a6f9c18b01a648f246bc3131f49234e46b838311a525c603280591cfa39fc738945904ce1b440c8889092bb066426480d304ce48f222fc07500f202dc0138f5f048a38921b0c1d701460d8403a845e86c3028c0eb82052a720d8413381c702d63834069818b029e01b407480591142257402c8ee906b6012c38281d305963a72450c74b11424a624aec0a303ae0814a9c836104ce071c0b58e0d01a6062c0a7806d01d20f3444d8971069e3b6c4ae81bc92e3099c069818b00b2009c0df876912021d3403c93ab1d7247bc76d445f9ebe117a4aec18b01d201643b489010e9a01e403b886f1d7239d416a9410912303a440e8741112124063b487650e9a2074450c3b1027108160328df71d4d075e0eb820501460f3c0e3816b00ca228482c88e32096378c1159054914354e40eb81c7114205ac1148900922302e405380290036121c26c83a29203089c471904c9143075c05183cf038e05ac104c22920cd075e10280a3079e01b40a781d7045222847af80b9014e122c11483cf120219bc1048f48920302e40538487080e08a401e80e912021d2c3959229115e089ca9c8ded1e4d240605c80a7090e101c2458059045203a4437885f27560b541d783b10e1219bc7d28f469143062c066803d029e00a400d85470aaa13647af84ed0746101c23e9359016e029c11382ab26223c9a276c18b01d21c2c1bd93ab1f01075e066820501460f3c036803d029e071c45084d909ba3d7c2aa8547031601b407480a300ca075c86f870b06f5075e2aa8547031601b407480a300ca0164014801b0746101c2108e1926224d646fa8df31e6e3ce4792843d06be13241bd895d0e961d4c36687d10e0a1f1c43183e103b2075c43c84ed0d4a2162450c18b019a00f47af89110172029c2438421080e122c0c580cd007a03a403286d1296219bc71c89711e5e2404450497180ca3864066803d1c2e25c271cc445087a43aa70cc07500f63cda70bc0b700ca00a400d802704d6099479d90bf114212a412393ed074d25c6066803d00ca016494c872b245222bc6f6822b1e49244605c80a7090e101c245806500b23ccca58866f00ea22bc87090c30e521114135881c91232404087420581460f441e7806d038e05ac0a780650d16224410290dd2a72238c84546f389d20f82102c3d10452081411386f2840b0f3c1e88205117354e4114911e840b0f4401e80e900b200a400d8ded0b261d04a9c83a50e921094114912b00f60812448c3cf07a2224445c88e31eb522e61e883cf00ca082447190dc841301d401e80e900b24cc4102c18b019a00f4074886f10be082410283af07621dc2448c3d1112222e2480c4a909bd22e6a9c908a91230f4411382290de754e484d468b879e0f4403380651c324174471822720a51316113909a861f0a34032822921164c4486e42df85aa3e92154c4a70d31))) (q (ReplayFast.packedGroup 6 0x3ffa104c06500c63fd41148ff883bf018c03290031bc608a4807409f8052071c051806d013e077c2aa855b00ca018c10482df031e402216fc063016a00947f9819502fa3f7a104c55b00c601941048fe91bc608a47f54209879e018c10482df1ebe3c8216fc06300ca37ac78d8de304523c7a104c157019a00f42a3806300ca4d64203953905960824114822b1fe908261e780630b42403a0efc06300523d7c22f8e1d00c600a404f80a3038e156c2aa8e6d07ca110c72b806d0086031c0ebc06300ca396c02c8de31cbe099c94c872b1bc20b2c72c41cd816e018c0138079048a397204fc029013e018c051809b039a238c72c41cd80c600a404f81cd2a72397a0e6c06300ca089472d4133844e3ff204fc0290146018c1e8809f2a72404a04fc02900c6028c1e880650452401a04dc06312b20f3c1e890288053028c01483cf07a2027c04d80651172437204dc1c711da026c036802902a6028c099806d0052054c05183cf013e01942a3855503ae03340e690df045213b20e6c06d0052054c051809b0399075e03290591bc60822014c09f013601b407481c70146042c0eb81510052077a108c2cb0b2908161e68ef880531b4427184c1093a00a47b98e0c805302e4014855b0aaa3a346f184c91cfe25544978e7109de3a241fe84231c3e51641a341df8da213920ebc09b0146075c099c13309c9075e04d81c703ae1b4445a41d78a8e026c447809f014601b4085806700ca1b14453951d09c6132426684c10d8e1a3c349886910c2171c38b918b0c1e1ba445b86390c8222cc45885fb0cbe198422e83cd08ca081477582df0aae3a1204fc09b038e01b41bc81d70da2027c0a888b52a7a071c368809b09ca027c03681c70da2026c0a888b503ae028c0ef8895099a1b1c431886910421c5c1bc8211115a52d444f42118732164c4a688a50b4222cc3028667051a08a484541df838e1b4404d84e2813f071c368809b09c6071c368809b00da028c0eb8211013e0de40ef83db0f9621a4a9f41df80da028c0e3809b03ae084404f8065007a1a2c6f181df112a1554264905f045241aa0efc06d0146071c04d81d70422027c36881de842308440e386d103ae026c051806d11da238c265803d02a60c3c26281df83be1234a9f44c582a601942ab8895099243b411390b8861f0de405b802900360e9c2e491ad061e131484544cb838e23b436881d706f2026c05183db0f9621a44b985571df213242ce42118422071c0eb809b014601b404f951c875f142c24984ae83bf03a445584e70aa212a40ef837a813f1b44074810b0172029c03281531cfa3a2c6f58de31c3e39fca2c834709ce121c1cc809e868f019473e826700ea01642a38555229a066422184c912ea498440982d505b614a474186e5122504ce0e68132822300f4088420ba43e1ba20ebc09b014601b4014801b03ae054410583a5114a547423285c911650b7e0a88267112108be02193588417071c368809b04160e64271420b80da075c0a8809b038e1b4445a869b080e226c455888f01aa062c051843707a20de407480590052006c1d388ad112a0ed41d784cd098e1b1c431886910c221b441087790f66082c1178049068e132ca3182df0eca09cc1a881be89970194469434782a202dc0138225114209144a9422f80ca01647488de92a72077474a8267068d082e447805903ea162c3018233041608ba1b1c2251cf908467b981c6841f1b442ed41d78136132c05181c7013600a41e8801b03ae0e942c98e7b01460f440328e7d2a72089473f41d787a2019473e9333073254e473f809faa1a089473d409b814601b40e381d70136027c107843708ba05ac032821106c639f4755889b00f61c2c469d5391d411c2e032816b1cfa062c0a780e911a61c2c09c48d380ca05ac73e814f016e02d42648eaf114209a41358ea526463ac2450c18b01d2019402c8901247606fc16a834f1f4a3a92108c09b0052006c10884d9074601b405181c703ae027c107845d1ebe10b2448c0d5031610dc074805912021d9c38943618e2a1b32108c0a300da071c0eb809b013e083c21b816b029e03a41b08e8900f62244108846d0332132491e82672a7239fa448c09b038e05ac0eb80a30da2137c25c8de51bce02e405a895712de0ed426484cd098e1b1c4b48e8d0a861af44b54767853e06fa1b0c06d0146071c0eb809b013e237c10742df81aa062c21b8901247606fc16d8350841f05ac0a780e900ca0164014801b05be01d402187671dea3ab4745843d06be062c0638361080e0e8c25484d909b6043c44887410e921c04107886e8ecf0b7c0b5814f1222101c6f18766913350b42a94767808603a4032876712ca39f23b3c08500b20d8473f945904ce1d9c0c881971ce23a0c01293d48ecf0164021807501d22284384c72b01110d86021807501d2062c0638361115d0b7e0b5814f01d202e405a806500b20b7c6f589111c62387c711840700f610f41af818b1bc6389c06982671be6228426487d11c6a0f841d8c55509d214f216fc16b1d160b7ca9c8ec685bf062c77a843d00f60194756814f01d20164069826724760b5416d8fa51dc1027e04d81d7038e05ac0a7806d014602e405380290036027c16f83a3074a0ff425484d90e120ec40478e328e13028c384894512861324108470988c611944ab896d076a) (q (ReplayFast.packedGroup 6 0x1baa458c52311613ffea1a92729ffb14741054e7d892e39f27fac6d30dae36d27adc6d71eb53fce30786609a77376c3038b749003200469d860d16e5100e1b38402900318143038b3a8ff3133c3fc880096d33fcc303860316d13fce6e5860b16e53be68b3916f079e3be27f6c5110a1234927f4cabd0c1628027f1c49709e539be28d8e6e9fbb2f2c64183311b753f5636085790d313f4e291851b1b093f4655c850915593f3e43292149f8f1a4c3478fc69f9b0cc49284fcb88c615327e4ca470a1229227e3c2190b8d35f62918d7c9f8b0de42604fbb86f23e2a7dcce511d713ece2fe860113f93ce62fe8f389f5729f42888ab89f4f2ac42888a749f4b29242888a40868f1b041a34fa39576144453f4fa1907220b42d24f9f893a015c02984c09f3b0cc48d04f97852e4682542ca830a122a1238ac7150d8d3e56307828d0ce13e468f192729f1717f4a1f94d09f0b182c41e4947928e53427c1c38712ae251e4a388269f03124c7bdc4911af13dd61c48387195d1f7e3ef84009ee718241c48f1a9ee3142c2878aa29e77112479d4f6990461eba7b2c057074d3d7e30f86ab0dd13d6e2498f1a9e970e249fe4f4983f6464a79dc47d08013ce63008b0e9e6f3c3c2648f149e6708947814f2f8a1e285a793c5610d4a464a70fc5650c3e387a792c327242138ce40d87fb0fe61ab4248851d1c653c86360830c9e371a7ca3f4ef788fa157277ac6b70ded3ba63ef83fe9d97013c0494ec986e653b2762c16f0a053afe2e68cec9d5f17f475747df817e02b43ef4eb98aca187c2f14eb188aa0302699cd330c16182459d4d3396d218346994eaf8c0217fc59b47df85463a8220fc8750fbe107a755c3a30b293a967528a6d0a222a12752c5130a1e29ca750c44908aa19c2748c44907fd38ee2ff8e3a9d1f1b542b185fd1d1b47242c24e8b851619c241dc6d50ac617f441d4e898cd21bda742c44909153a0e35c85c69cfb148c2794e798d5a148c9284e758262521a738c405089210c2737c51d1ae137de1948df69cdb1a9c3644e6b8c063932734d2910d8d39762fe93c49cb71abc19886ea9cb30dd420246558daa159435286549caf1af42b685c69cab1fcc413490d8d7a171a456c60f1159226e352889b121937d66fa8886830b06940c24e5381c2122a728c6a31135393641e8e4190c61b3271fc5610c06495a71ec84b0cbd38ee2b28de89c731aac30c86e89c6f3f1432e8fc29c6b184c30f8cf69c6712bc26783cd0a9935fe2918d7e9c47035c95b4355a6320d5270fc3b50b453876309820a9c33210c41c85e69c2f1fe42674e0d870e477a703c3c30b8d13b62768cfc9bef4f448c34df590ca49ca6f9c61928a937b60ce80c09bd7017491f4de98daa4fd2466c6a32325009e01388cc9bc71a746f14de78d6e1bea6f2c19d0395378e36a85fd0ac64fd2002c26900093786357918c92eb015c9d44973835a05323bfc1930efd25c60698de0845f031c117496f81a254224b6d4a3294125ae03a94f492d306648e9433d84de0cf24b2c43b2441257606892068c9f1a9c32748a981d622a2315c0450c55256e02f89749253017c4944959832a53ca4abc5fd29a52556065934492a709f4a29494d834651924a2c0cb26fd08f6137823c91070354441487f887a21fa43dc27110f521e6030887890ef055c43b4873807621ca450c1eb1141250e02b84c4860b10d418241c78352071a497c1a92a25244e13f929c82bb067c0ae491183564b1a486c5fb298d240e19888449203143ca0648ed83464c72437c05d10dd21460628850814716b405148e38506476a46fc60d120505fe0d4817e91af0a048ca48d388020ffc24e8367098122e622d8285018122de22b9338916b119c2a648b383c2086a458c6ad0dd122be3c4825e915b0c9ca7b48ab83f6182ca0748a784f60882452c27b24f52286175821e913f078410f489ba7921b1a44ac66728661b32448c6970619223e91880728e170374048468b88aa0a142f686528a83116c0d786f50a811a1e0ed94e88b43142c2d046518ca21a1c30286031a651a1e3288dcb0c1234ea328c5fb0bfe17f469a464f8922134a2d0c51314e1167635886a70d5a37622a8c6c1078d14a62768cfb0c223402276c6190c2633d2265c9f313fa0e244fa44c58b2612360f1820088bf127428143e583524fba1a3c69925760c3e2bc803684171a8c105430586ba10241f042df8b62540a104c1e923d5077e2c980570401075e844822912b507361a493950685071e22984ff0a8104ce2bd83f10be1018e0418063060a0bf490b869906ea00da05cc64f017e194205bc6190dd6221c3c9882d05c61a1c2d240a38d1a1a4c90b809f84f6087204dc051011901b61ad8437082a011c9d1924f0e5a04bc3e083ba80b318242c140298d4a1584a6c86c6804f027c01481c7014601b405c80a700c63e540138379079e012c4ac8487296239bc2228f5f00c6019472d8de31cbe099c72b80d3080e073402c8e1d085e49140eb8e5507ca24bc27f8e6c804f071c04f8f9500c600a4051806d017202dc053806500b2009c04d8e5b1cae073473288df1cd6121c6f58407084238747348043087a0d7c45787290f6a0f841f184e90bba24bc72a924504da091c72e409b80c601941e881df0136401c471813283bf077c03180651bc6238c10482270456) (ReplayFast.packedGroup 6 0x20c21750ed8a1e43b2ac6c43f09de24d2178c2f10d31562e09f830cab131a3c3488108800b03240024f5b8a163d6aac3cc4f0c3e314272fc15702a2397aac2c75b0e41170e2e1869893570cbc4d55583835e0d22ac0d48302d934b6696850f0a2632a2abfc5110aed52e67e994b91b4954aea958ca0aafb43241138eccaa9315ccaa4557b841a316aa30c59d28c155e6a4d8670aaef0adca0c55618c6e55843385575846e0972a97d5291d0254bc722557380e20f5aab8c3b51b3555be11a816f064555b61278350987b1b6436a8c3ca033142480c4c2f8dae1b646175539872e426624f84c0981718343008c0aa12318c42f94c5d8c1a180462e4f3f846a54e2796cf2d213209448484f3da1de3cf4846496d92da43c479f8259211d553e041954e95b30cc41978ad8aad70cbc1905569889a150aab3c0a501620a8aab2c2790491558e2a18504aaab02fcaaa556184f209fc2f9555f84f20912aaec20d18fd48460549210aab706940a35559a2163d3412c909caaaf53d49af5555815a0a8a4aac04712a905160d280ff0289554e2438670aaa3069c8c7542d9af250b46c9554f86ce00daaa6c3671d420ff2aa5c40b283d552601080351d55551e1068d52aa8b03a409c553f887e1702a9ec37307f954ee18683090356051a9d8c0a9276154e630785f2aa6f0c240b28310aa630a1c10e552d899224caa95cc4106522f82726c69b1c9954961978352aa430f4c119551d8ade4fb42fb81e329e544961fd93eca23f051c1834ec79d8e447c1e791249cef39dc7404f7b88fe3dec6a655198b3e4ecaa8bcea108010b9635182e524e5531e36094e90d312e365c694c6aa2753b434c550f865e2dfaa18c97302d92e1e5c3943084b70a5c12d550d98e20cbc60e5509861a53f60818698a9eb02ac0548348a9e717dc31b8244a9db0ae415d8036a9d30af4a7452d180a24b42a4dc0ab015a196232ac69b0ca92e1e5c3949aa9d30afc01b54d9889a121aa69c2890439531e5f98337174152e628e8d78970f08ac1128ea28dd31bac3748e5b065e2e1c28d8b84a9631a5c1844b83865e0cc45c154afa3023072a51cc2d23022f2aa50c32f063d26fe19489bea9374304a8b8ebca92b1b0c34c548d97ce0cdc5c94b8d86620cbc5c648878f26221a07dc0fb01fa1a629e4c6a32791520e0d08348a8ff0a7ca91546f83b61dfaa32c32f1be5518e2868e789c17382ca0254618d4a363aa2ec46b2026329aa2cc4a307fd515e13c82a687d310b49dd83e90ee540a630990278662211a732d0291cca0f4481354538ac6533a5efc6a30d522f7a851d08d214e1784851544586ca0f1aa19c5630bc550c674b90870452424aa16c3df1a39505e26c8318a7fb0cc41a853f58926124463a53af87124eba9f2c6af06624f929f4d29104c14f9630993d18536400a9e4c6ad0d5e2f0a9e2d50b0dd54ec60568544a75f0e1c65953a9870e52d29cbc389070e329a23fc493092e351a23cc47f08f203022bbc69b1cd913e636a850d09f10c3e2bb830ea72b3f5401b537f872613029bcc03504013d262b185fd1e914dc60ad85849beb37d43765359a972218284bc517212d4d4602b84c0a32317f48c8534f80ae4cd29a2c14f06314d0e3c487aca647182c2fe8b748e2b0a6c38a531d8f6a1ca20adc82502b54646363919129354c661c4838719614c461c4838719514be6414877b22f51f763ee841ca5eb4bd440f4925905220843d9884b06a2249433052b581064ad295fc38920d5210e35a88429133119c44c4b6996d217ec30085fd16d54a8628d851d1aed4a762b185e4a49b187c926529b8daa4724a6852918f1a20a290ed21d0ccd49ee14d9183243a0d42925c29b286e20f4193884b1fe647ea922c5650d661844921c20d0b4948fe8fd845b1bcd0fae29b83eb0a0948c6229853ca45b115476484049d5f00d42534d339d5e34ca914c37107953a3e34e8e8ea4430e241d78e559caa162a90fc0ad0a85487638b87b0a42302f42435207852e45ea8f5c60f0a2e3bd28f1c45b0a79474e08181488cc70a6c33151c38d7a1be2331c663234224963078924a32b0a7c581518d87ba48728b3d4330ccd198e14d8662a2a7114c200514d8532198289bc449080122562338299112944ae3098ffea2430a6c42750eda7d2477a875c7ef075d38e628e8e3890a7206c42950e188ce118c66150df8a2e0c9c6f350c785361982861c2972a4542fe36986d51bb942e622983fea1370e0c8ef50978c1e1bda845c1e320551ede38087b70721343628b94d69693343430685ff169134366868601165d42260108035074541fe33e8f1a9feb15b4a0b4d2d9946144465d4b638daa3fd259acb630bfe180459a4b639a5a18345b1507d8532097205bc6af016d41de14b8350a0eb01f404180a50166520a835c4911e35419e22984551de9385e2b286110bc9206670b8818a0bf02b429e50598ae607ca829c0bf257d200e43688029ce339c4217502b84f2091a80fd22d037913e642e87fd09f1406e28894ae9a7f0d9c1ff4b7796ee17fc3008b4096ef2ddc3068d3ea03314649a1917e900320042ff86010bf62cf280ac05d2485404e233846319c1403e8078db10c022d7a807c5fb0c0e2d7269dcd3b0c0217ec5bc5009a01217fc3008b3ea0132dd43068d3ca00f18042fd8ae6a00b118c8b95003aa3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d06305860916812e2e5ce8c3906522f625c4cbd319260ca461a4ad995b22e6c19b8bec95b30cc41978b8893932e741988b8a937f26fc56d8aed066e2c624dfcad915d60ca458049b5935626fc4e449ab935626d278ccb8d2a55093e78c8253049e3c7a78ccf1904a23fe2b49c6d70db230a27ebd6931fae10447895693882a1024788569188b256a42e2803507955a3e074923aace701e4b39568d8a664e32b45c4092ba217843f187d107c5574620495d0a85709c4a155689978a14645e649ad802a0eea4d5c9ab13594f8e24993e309e54f1635593c4ad0f09ec151550f8662543a63ecbbb183e0ca46394c25984a2f141948c7cad0b125c267568394be144452b56818c122c6ab3fc38914ad2e2e1978b8aacfb137429d567b804200d41d35679865e58fa27cc5ff09f125064a0832f122d59de34d91a0a3ef0c4c9f948e185620ca4a3648998a22226246ec2370536584246cd18723ee460246ac8d911ba143428488d491b3524c46c85130a1e235646a949f11c159d61cc958eaac702cc057808300fe558ab39c26f24753e2612982511f1120ee34e883aa86f181ca1b5313846e584274ad25f2301389e05980af2926135c29e4e25a6263d42710ce251d2a38841278e269d2b09441298e9492db01f4040896cace3020c04085f69d6712fc1d34e93816202bc1a14e259c4a3a4c12c8eb2acdf02c405783489fff184c7ff566da80e4e3c216566b873203cc9f856698d4e3e2ab33ca310a1e28aab32c03309463d9e2838f670a01598e547850f157159862878a86acbf28bc2858a2aacbb28bc2848a30acb7144451856598102020c9a953c5865e4f14a92484f8d36213ab2bd473014617cab2ac51727d520ce27f91ba8e371c6c41956538ac2495ab28c0d125a5593e2fe929aac9b1b04188564b8d5e1b4c19b8948ac9315d42f952438d66490ab23c5752c8b19042f95643835e14f2b20c3292c7f1b648d05291846e5504948917cac7b0d040a3563b86e613ec202563986120c340d59509028d58de28383e50a0152de1a8860f296d58d634c85c705f3485c17c533780424cda17cc28705f2086ab19c04d0125056e0fd815b2a8158c62328666ab2b116caca562f8c823bd2b16c3370d5256dca429272ac57116c22993b8868f53a41a3562987aa1f241d755b7841a56dab13c05b00ba01847335625886e10ec894562380b6033c132873aac43010c06380870c1a2412a83c35d07c6541c1c8561f809e500a97ac50b0926158c1c4805907be4bd2a1fd43f12ad47c68ef849123e1587619b961b85620c7aa4bc497292d42462ba909081fb03e407e8502a96311f421450458c624ee264cc189031e06348224bef8d1e52c25cecc9917de0cdc5ce5619831a035439f56178172194c22d86faac2b1acc10695aeac27112c1e45611a3020ca43cc493b8bc224eab07c03f00e55836110821d05ea485ab05c03b010d090e32282430be55826a358244ac0f114c27f94faac0b114ca7d56038b660872b00c36b074957fea3591eeabfb16b434c420f8b26083a7f0c18d1fc157ee1af843d077957e601d8072abef181c3018b22abeb1aa43538ba8abe702a405e8488abe3040c0a64d3f889234faaf7c17d2bd3007caf455ed85620c827b3c1a902f9397e0d6814a9c873d9c72f8e42abd7274c68e8131176957a601983a4abcf011404455e59566265c0dc8a4caab729ac52f851b14b907a60f482810435547e07f955a9be737cc14f951eabc714744c7ca450372263aaf0ca55157606e44cf55df814651c42ca55dd86ce42e2aedc4470c5d0b9e02e805f05cd57661f985069ac314bc28149e193c2358426c8dbcabaf03dc0a455d585120882ae9c1ab0295574621a8472a8f71a74a3d867b0cf23a32ae7c6a30da65272ae6c6930a06141c1ba90b89d43114c1fe480b8a4a05dc3ad880a8c6b3a8431a85f0911320bc44448e991d21b1aae5c3fb0a0157262779036a3e71abc8f98844a5b3035c96c55c7a42e087aae2c5b90789561601e80eb019a05dcac28072ab8722841e59229006a0bd410f55c1887a0d7c1dd55bf81d606240bb41f1849209140f885f0a65f06649974f6782ae05547b355bd8ade17ca792cf250ce156ee31985f28f931fb43e444d18e1e084a24dc0e909361342adcc5ed07fd22d628888b481eb03d407484b0ab6f0ac417155b58922133a931c0cd0376498c03955b3a19a132486953718c164dc2ad8cea30b3e3b42ad7c2b106520b8aad6c0f30b293ffe14c86071ffd4eee79d93baab5751ac12355a98b8a534a4b8c04312e10cf60c9833caa7f0544ad454338a2e54fa94ec5fd28653dc62fe929c950b3dc454254d18bfa5342315c0c90c554c5e0639316985f1b4c6174c3d8da630f20aec0f702b9510601a944080db017403644f18dae13c2a54c07b295148ee02e923aa40b06249024339831a0ce28a3c435228d1c0e03b8702aa870174aa155a983165512969c3d3008201ca4b7c15512de0f448e8885f002a000c969493380ee24ca7c2c69d1f0951e634e9478ab4f143440355a580aa477409255a38d6e1bdc1458de6ab43155477a559f8f5218baacec6bd0c9a1be28b3d1670d8d566e14f91a0a137144c84d559980aa0e8aacbc1a12641508637b86fb051650829e9c63d27a5565613f944cab2714bc2ae55918be6235c2e3558f80fa) (ReplayFast.packedGroup 6 0x244e17e8f1310fa050c7818187033e06740d08e1b1df63bf4a138f0b00ee09cc16d923b0452426478389131e2d21f60688e1a841f050c781887d1df606ac7858273030e069477e807705fa3c4c0cf8eff01aa06b478a805f1c360f4494b865b086e1ce43e0820f0b3e5b7c78b420f877a089c1ad8f011e12083c78656df85fa3c4c43e8efb033e3bfc06a81a51dfa01dc0c381431e06017c0d58f0b04e606b478a8e1b07a24a5c32d80bd0176165c32b8de70bb15b6e1e6936290fb0bf4789843702863c0c0c3887d1dfe0354b6d84c91e2a06bc0d48f0b1dfa509c13982db00ee48ec0aa8e1aadb70bf4789887d1dfe10dc06a96d792de386a43ec2fd1e2610dc0a18f03033a068c0d08e1b1dfa3c5478580d1099221f2b64c4432d923c3a17ec2fd1c355b26223843f2d733c5c788969f86da0b7ab4ac0bb27110bf60a18f03017608a417e4f559eaa3c42ae1c0cf1c3556a6b498f0aa73b16e410e41438286386cad48efb0176426478b8f09273a0bcc45955a981765b2416a8e1b028642640aa80711e2e3bfc9ce819d03460784a3394271e2a56a42cb8f0f265e132422195438ea61f1c1df42fda7123c1a0efc4451e2d050e0c380bb1c36050ca33947304423c049ce8f0505aa08acb4f8f1700f209c47838efb1e120bb49c481df1e263bfcb5c80d1033a509c91d41439c36016c0c380a90176165c2d985b90b6e3c5c78784452a863bec0d581a5035a067c7858efd1e2a3bfc13b86e700ee03349d992990e7a3c3492988110c5a196c0a1821b03d20744782823d0532570a0a1c0b5015e0864b4f82fd0286506c78055438b663c5c2dc8f0f088a386cb6495431e2a06bc0d19694ad93386c05480bb04360784780822b05463c1ab4ac1df1dfd550e78784c91e2e165c0c382d502761d4c3e396dd078201bc0088015247609dc13896951e154e76780822b2dae3c1a84cd099273a3bfa84cc14f0176055477d8f0921323c0c17996c8a13302f40a796df02aa3bec78486d1019a061c02d81ab1e1609dc0d28efd00ee1cec407873d102206b478a86e72a86576c2ee8f151dfa061c05e84e509c6151c22f852709de3c44202836721315b661b784c0aa87165c2cf83c91e1d4e76b6f805b0176067c0ce81a303423bec77e8f151e165b6c78196d9273a033c06895431e0d4e7613b86e700ee061c05e873f10fa1ea4264862d273a3c3ab6fc44508823c3c8e38f10adb7055477f805d00d65b6ab6ec4c9077d5b6e0d08f0b04ee068c78a86e7088e067477e8077030e02ec39d873f0f4a1ea4b6c862d0b2e0884a3982d5067a3c12b6cc0bd015202ec32d91ad1e0e19749808f12ab870aac78341df9c36033478581870176016c0ef82d5116607a41108f011e0a16e42d9822b1e1e3c5c78384452d561c8cb0783d12a874e2478941df9c36033478580bd03be3c041158f071e125b5c78b95431e1e16e4ae156d781524dd2aa1c18704ee1114aa184c91e2a06a477e942700ee48eaaa1d5431bd601e4b6ac0111e0a0f042cb947283bf386c06680bb03c25404a338f0f0b2e16cc78b84452766077c78656d385aa086ab68cf1301c608ac783563b8be658eab67c1ab02995a56b4a8f04ad9b09a413b8f071e2e038c22792c4ad97053c09b818b02d63bfab64c21b00620522b63c0df25dd5b1621a835d07c551a6010821ca56f165cb618f1305023c1413d8f0705123c5c02e8263017e02aca3496ab10221f04b52862d0c5e196c2f08f110b723c3c1e0835b256e1222b52c0bf01761b9437396a51e295b0e1408f0500f209ec78382891e2e017413180bf0176035c21d865d0e7e4a643d4875b0c5218b42f086e50dce3c4478a854509d213fc77e94272d830c6c0bd5527832e017416d800f0e7249843b780130425003e006800f2a4d53c6109874f29e1388e32e8e22ad7f0d3c39e87a705aa0bcc9868efb1dfa055491d80e702f95af60c5818d1df60bfc78556bb820253f2b5cc435086e5ade78894071e1d4a5e21c9296ad6b06bc37a85ed0a0e1512b59cf09246e3c02b58c3d10aaa3c4ab57c18d04d22072b56c17d1df95aae03c826f0e715aa60b28f08ad4f113c37a96a58aaa150ab51c2291e055a861b891a2ad3f089c78482f31e05506e95d941aad3b3c241798efaad3713a40c247cf8456386a20fd2c71e06078406b87cf0fc220fc3e08811088a01841e88477083e165ca3994671e0a0a1ca348f0b032e3bec10f877d85e63c2220fc3d1088a216c95c83bf083e3c4428f89111e2908fe138823f0efa18a2b4cc4532c755a5e0a0830aad2b07a4b49c2ed1e114f5616a8f0528223bf2963c2291c3534fe2108d3ea56f10847864f3381fe4f52488c437122220fc3e787c10fc20ef496c835906b6101c7998f0c922309ac32e80d7086e18a431685dd0dca4adc1de87c10fca11dc2a381c71dfa064c0c88f0b12223bea95bc18706b21dcc27f8efd0326064478592c71df53cceb0284ff1dfa25d40c981911e023c2c77d8f3305fe0514784441f86b63c34008835904d6197406b843700c21cfc39e92b70fd21ea43c2840708ee107c31485970b3e3c0c4ba8f0103aa54aea398f04a92308ac780441f8a220d7c1ad8def1be217fc20f4145830e051477f8161029505160c48efd02ca051278fd33d1dfd30e62d7949097b303049e9938d089a19c25cec6d52d25)) (q (ReplayFast.packedGroup 6 0x132478a923b029e017418d833925f63bfa19ec19105025b0c7828f132d4a0cf23bfc77d1e1e3c5c222806b1df6064403b805d0b86039c019803102860b542f58f072b86086c0f492990e7a02fc782875b10220c6c0bd84e90be6101478885e112b218bc9cf8f148efb01ac77d877d0efe3c0c16d8f0b1c360b540a18809068521060a18342901309f43ab477f8b721dfa3d2c2db264a3c2a3c1c06b1df60094015814326ca038c78592c505b63c0a3bfc033078d1df601983c726b6115c78a806b1df610cc0cc844b1e2621f407385c308a23c4403d923b029e017439e870f0b2e386c78485b90da23c0c2718687044e12847828f01128613023a7c74f0d0d17ae13d80312da508f616a821e80d708f40358f1704fe3c1c14485bba58e3c0a035c5bb047a03fc77e8077020604042e185eb1e0e09ec3be806b0efe473c787477f9e06017c222929910fa0586a278f1280d71df411e85eb1e0e09ec781805f01fe3bf413e8f0b04f23c1418d85bb00ee170cad492990efe3c3c2cf8f091c3603340358eff02c226ea3bfc23d017e00cc1e5477d81fe3bf411e85eb1e0e09f478582791e0a0c6c13d8f0303b616ec05f85c301ce00cc929875b048205ec2ee85e109d2101478845eba58e3c0c018810102063c24179821f0b6e57f22ddc23d017e03fc77e8025005606240c98eff1e16254c14388091c3508f611e8f0b0efa3c0c9638f09264e3c1a278d2a50c5108f63be8f0300be03fc77e80770b86039c01881930f061f542dd9235047a10cc22c845b08aa1cfc7878f151e221f64277895906be0c6c9b983e6847b1e0c0818101187200ac0128143018216ec91a87830faa03fc77e81930efa3c0c081810101ce00cc018884123b208f478895db048e1dcc78284e92d8108f6019878323b2540c78787d501fe3bf403b85c303261df4781805f0202040c015802502860304420873f0fb21cf43c285bb0f4a48d407380311bde0d7c2f582470cb23c1437286ef03b60c6c19e823d0d321dfc0bd82dd05ae157c30084f08bd7017c0a185dd07ce13a4b5b86990bd651bab5bc6ef0a8947663c187d501fe3bf403b85c303261df4781805f00660404081802b004a050c06088410e7e1f642dd923501ce00c478a96b71e2213bc4ac831b1e0a091c2ee83e706be4762b5bcefd2bb658ae2818404abb7017c2ee85ed28df51bc782484190823c5422191d9aa063c3a420c1432a063c3c21b8f13108210f47884841a3b2120424190b90c66150a2ddc7830faa03fc77e81930efa3c0c02f8077020604042e1873b108210dc21a8f0f1e2216eca03484180660404081878301fe3bf40c980770b861df4781805f0faa1cec01580250286210478a8f1325c6244a8ecc6530cae17a437786989083110c78785bb2a051f56012802b0286030c43e80c1089e3c4a3c1c0ff1dfa064c3be8f030b86039c012802b0062050c78b8783018621f40608f13089611342248f0f1e2a3c442cf86e709de476442087d52bb621fc9b9c5dd048e3c128ecc87d1e26113478a84491e2213bc91a81768f073c5c8ec80ff1dfa01dc2e181930efa3c0c02f95a90e7a204401993731e2a1e0c2cf83c71e1d1e0e37385c32bb617743c15373ab5200cc9b98f0f1e1258ac0b28e5eac571df4781859f00be03fc77e80770b86064c39e870f05aa1a1c1098f0503a64b1c78094471e0d56a622284412d6d476678b877d1e06017c07f803302865b9435e86c102961e0c8ec85dd0b2e3c5c77e819300ee170c39e873b102248d43b5862f0dce3c54b15814f0326039c012802b028603042a2854309d2151c0e1817b1dfe0cbc0df478381fe3bf40c9877d1e06017c03b85c301ce00cc01882471e0a076c18d8783048217847888e1b2b521cec91a822902f63c1c274955508095b9678b80ff1dfa064c193877d1e06017c03b81030202170c0738033003e00c434c85750ada091c78281db06361e0c11e82410bc23c44ad4873b246a05ec10084e91e021dcc0fd8f150dfe1b9c61a55a98066476621d84451e26468c787478380ee170c073878324a648d494c817b088a11042748f0f23b23c423bec77d2b515b86018821cab5300c410d45c3adc2098c018821b2dc2170c78b82772b515b8e1e88e1a8b875b8413180312c0516f62de85c2adc33c0c1398f0b04da3c1401891ee8de31bc42f58698828b066c0a282ef1e155a4601a83c6a52f063c94b4fc7857a3f1c7ea54f184ea13242cf94f0aa5710ec22284411e263c3c788808310cd497678382890b664926a339490802b065c02e887d02aa4974b6f871f0e461ef43a48137001a00549248f172d223c3c21b885b2d56165ca9556df90fa4b4c78692bb00e60f4478785b9078d49760cb805d10fa00040038003007e04dc78087530e9a51c43e3859710b63c3c2e28f17249310ec13b87389e3f3c2c0cb8efb031a3c7a84cc4450b3e0ef2489d2c71e0d223e0b1925c85fb0f34924420f8e1e1a1a0a1ce1b02860bf4789820f1e1e02f41e996de82870bf47898143086a3c4410791c71e1d050e70d89131dfe0bf4789887d02863c0c84c80770002003477e81a5034e3bec7858155111e4eaa932c7e908e142661078f0f21323c5c2d881431e0608a47838f090cd6499284cc2fd1e2621f41078f0f02863c0c02f8187017a426413a87390e464b4cb6fd3391e19) (q (ReplayFast.packedGroup 6 0x1a404a8017013e3bf43be8f0f00d63bec01283b11e0e4bc478981352dae3bfa09ac069001e3c5401283b11e0e00acaaa944c80d3005c19d8f030efa3c3c0358efb0b8604d40348f170b3e549c0e98f0a826b02fc00b833b1e06003c78a877d1e1e01ac77d80e7012e21f4ae18f131e0e1e0c13f8279027a3c5c78287510b3e083a034c01706763c0c0358efb0b86039c14582851e163c140cb82db25a9005e19d8f03001e3c543be8f0f0286005c43e95c3012a3c4c78380bf0aaa1e0c13f82790a7a3c5c782859f0d0e3f041a540178efa3c3c0358efb06763c0c0078f15013e3bf407380250056005c0c58197026a3bfc78585570672386c11e8f171e22167c1af806925c23c4c114885b1e0e1f0ca2691d123aa5b2c78440698aae02ac6f2401786763c0c0348f0b002e074e13e8912802f005c16a806910823c2a00bc77d1e1e01ac77d805d0b86039c00b40698efa3c3c0358efb06763c0c02e85c301ce0b6c00bc33d002e3c5c0e99299247607741db833b1e0601ac77d805d01ce081c38280691c3507760358efb0b86039c91d805d0e721dbc3e0833b1e061df40ee8f0e802f0cf419d8f03001e3c5404f8efd0efa3c3c0358efb00ba170c012859f0bd61ce43e0876f258e084c783801725e20ef4b718f128bd71df4787833b1e06167c307800f1e2a027c77e8033004a00ac0a1807900f6239c7828f1108a613fc20280c1276217bc486433d867a3c1c1d8c33b0b750cf619d8f030efa3c3c0358efb00ba170c13f82791e2e3c142cf807924561a1a19dc00f1e2a01ac77d805d0b86050c19e80bf05020a1c13d82891e0a3c2c7838f1700f2065cae1873f0fb20d2c19d8eff0aae14f219dc33d001e3c541408f0505123c5c03c85c304f63c1cae1806b1df601741438f0b032e1cfc3ec834b103a1d9439e87a70e721d3405f80e702860d3c19d885f1c350cee0cb853d0a8a151c37281bf02620cea1a5c09f1dfa1df478784e909fe21fc788433d813e3bf40838033003e00940158031043608742d694c68673116c37a894c847b114c4194095804a00ac0a180c310fa03042268f12801f00c40078f03012a0a1cb69800f1e060254143806b1df606643be8f0f0992027c77e8107020a170c0738031265e1d4c3e3823d24c201e403d80111e0a3c441e085970412088c2f783010d3108f6018823c812b003c78180311e16025419c95c31e0e09ec11ec23d0b2e087219ccf0b06721df478780e700d63bec04a932f0ea61f1c3a6800f1e060664264809f1dfa041402e85c300624984b5580111e0a0f04140859703a6088c78b830b0d7e1b9c4b143398efa3c3c073806b1df6025499787530f8e1d340078f030332132402e85c306724984b5596d48673027c77e81072b863c1c13d960d0b2e08f204ac00f1e0617ac78395c305aa01ac77d81990efa3c3c2648031043e4adc10d400f80d63bec00782db012a3c2a007d2c71e0e1df4787833d1e2e167c3a7806b1df6066426485c301ce08f40079260812b025477f92c71e0e1df4787833d1e2e167c3a78517013e3bf40358efb0b86039c0a182d51e1250441a58f051dea01e419c80cd1c350ce60cc84c9268a48f204ad2c71e0e1df4787833d1e2e167c3a7806b1df6066426485c302860ce404a800f2a4e0b543bf4339a58e3c1c3be8f0f067a3c5c2cf874f00d63bec0a183b1067208f23a7c77d1e1e01ac77d80e704f209f47828f0b05b61d3c99743b18efa3c3c9638f0700d63bec0cc84c90b86039c0a1939b24790cf69638f0700d63bec0cc877d1e1e13242e180e7028609fc3ea81d324c20ce616a896883a700c403c807b1eaa3c1204fc09f1e06244c0e98f17013e3c0c0358efb032201dc3be8f0f0b86039c012802b028609fc3ea83390182037c0718e1b1dfe3c4c0aa84372a5a48ec78a82d50f490ce60e98f1700d63bec0c880770efa3c3c02e85c30866115422d844f0e7e3c4478a8f130f8e0d7c26496e30775074e04f8f031226074c05f877d1e1e027c781806b1df60644073814304f209f47828f0b03b60c6c16d94f110f60ce478a876d10fa1d6c78983b102f5074e3be8f0f013e3c0c2cf806b1df6050c0e9833d047a25a616d877f86863c2a19ec06b1df6027c781833905b63c2c0e9884086731df4787844500d63bec0c885c300ee017439f87c70e7a1c3c04f8f030b3e039c91d81dd8426005c1de80711c35074e3be8f0f088a027c781859f00d605bc77d819100ee01742e180e71bde37c416a82bf0212123c11e873d0e7e48ec930870f0f8e13349638213002e074c0ee83bd0eea01c4119423d8efa3c3c0358efb01ce00940158143018621f40608f13089a112478a89691e21027e018833d047a570c04f8f06847b0cf43bf803113760a04143827b1e0a3c2c783823d067126ee19e96e092b31134404c5550a791dfe3be8f0f004a00ac0a18445088610dc78b8f151e260a24971925d1c350cf6018833d050e5a4c10d433d867a21f4ae18f131e0e09ec9c4433d8b2e3c2c2d685b30efe1df47878f17088a01ac0b795891df6064403b85c301ce00cc00f8025005600c491d814f067a3c1c93b82bf298e0c2c8c29332867b01ac77d85971e1616cc78b85ad0efe01743be8f0f088a06442e180770e7a1e9c19e80310672091478243398efa3c3c0358efb00ee064407385c324c2) (ReplayFast.packedGroup 6 0x10d4b5c4013802a386c78980e30ead003600a8e1b001a3c04b68800f1e1e10e421d8f151e2e1714a09400f886e11142218f131e2e009478a400d83c20054055821d2a0216cc0ef8f0e8007000c781800f000f00540558143038e3c22001c00f00723bec00a80c3015a386c02d8229044e3c1c78080e301be3c4c77f81550316003440e87390e3e1f0496980a31e1a001c001923b041a216c009400d80723bec00a80df1dfe062c70d815500f201dc9ea800c8147005406180ad1c364b4c0398f0d07a2004e99c8f0e801f00e477d8015018602b470d805b1e16065c0518f0701c6037c7898eff02aa003c78182db044e004c780400f81463c1c0078f0b014f386c9128f01007e00540ee80391df6037c77f815501c63c4c0cb80c300b649dc0f481eb1e0a16dcb5587232dbd028e0078e1b045608a40518f0103c23c0a051c0150156386c114821b1e05003e78580a31e06029c03b8efd001e050c0be40a785aa00e477d8197002a030c0558e1b00b61ce43e0874d02c204d40538f071e1a08ac780950128ce3c3c2cb806a82c300e477d80151c36003c0a182e91dfe4a54b5640a79c36005405380a5001e04d47838f0905d60bd4a48814583c2506a09ac0151c36037c19e40a385aa00e477d8f0b032e005406180ad1c36016c051822704523c0478380e31e26004e006881d0e7248ec38f876f0006004c969807304263c341e88597078a3c3a006c01501c63c4c01c8efb0186386c03c800d1e0a04dc4a191d11e1a1c9496940a380723bec00a8e1b02aa3bfc06f8756812b164c2ea4039801e050cb548146802f058c0a34015814616ec05195c31c36016c0078065002e02c4131828905020a1c78b8f051e1601e400a8f130876197404a8f0f07a208ac78081e1083e04d42cb85b70c5a18a437385e11e123c54788803912220bf478641358146005c1448015051a3c2436886710bb1025600a8f13002e0a0478282891e2e02fc05195c31c3657142dc8f0d280e0cec7884015802a4b3c78740159c3602540518015113e524200ace1b002e0a0478282871e16005477f8f090da2156c0b584e4812b005c1448f1705023c1403c82871e16098c05f80b100ca028c2db8217028a3c4409a8f0d06b6025209ac135212234fa0a2cf171e0a01e41af80958b2e1114ae18e1b00b6003c0a1822b1e023c2401c8f0d079e0ef43e080950e72065c77d40398586506a00bc0650146570c70d805b028600e478992411e2201ec0a28f0f087a0d7c11580171e023c2478b9467246e22cc17982eb05ea09ac2cb85ad1e163bec34c81970e721f041de8879079e3c5478696b10da224e20a2c0391e2601940a1844b018200bc2dc938e8073028c70d814300723c3c21b81450b2e16cc2db85ad1e2e09ac32e822b1e023c2420f923711660bcc31686291e160bac77d85dd0dce1a640cb8f1512ba3c4422984fb2569051605192491c35028e78380a3028a3c0c13d80398b7200e20a2c34b1e263c1c0518067028605140b0843b086a3c5c788827f010603020b0cf0702c24dd478b41619e0e05841d88f0504da0d2c789887d1c36016c1db80790e721dbc34382d5028a3c240518067001e050c1208f110106030413e8f0b05b651d477d42419e0e05841d88f0504da0d2c789887d1c36016c1db80790e721dbc343873d0f0a1cfc3d481db09e2178413e862f04820cdc78543b79e120edc783414587623c141368e1b1e120d2c789887d1e0e028c0b0805b017e10cc22b845108b23c547888f1709e205140cc8efa89e3178403c873f0f5213c21d8c2791e0d0d2ea278f06826b108424440a3a89e555478781611c36050c789887d07a210dc1a58f1125721f043f280a31e0a02049628f030762196c239943b1286089c78040a3846a0d2c7888f0f1c363c4c1e895550286170c78180a3026a4b142fc893b1e2d170e0b08e1b04da257478483b7a6be3c7a1d8c1431f264b2a1a5d5550286020c9628f031c363c2411382cb1e010cf60e98efe847b2044316416182c208f413cc279054508f643e93751e2e08f4781859f1e1e165ca038f111c363c1419d8f0d2aaa0f1219dc5e108ba110402083d31fae0d74a83968b0b024d1a11ec597028609ecaaa94da841f485c10e420784d61ce2035c437079a4c7a01cd6912739005678480391e0e09ec1378079040e5af406682d500ca050c17980151df63c4c0358deb2ce6509c03f92f110ce3cda035c0e304f6050c219952b258a01ac78b403984de01e410396bd019a0b54032805b001e050c1158f091e025afc0f08433041e00e4039823d1e1a015c19d403988660194007803900823c3419dd54f2b8a3c4421e8f0e841f0d3c107423d879e5b247878f150b72504a107c00f02861c7c3d1930d2d59081e0aa969c83bb229c06f8eff01c63c4c0e9cf09002b0b5417982ed05ea0bac77d80151e15071e1768342827b15bc2ca409582ca051a00bce1b012a005a09ac2890b66536a083c0e10cd2113c980409f86ca0b7a04ac27f271101a60c7945a804b386c0128069122a3c1a012c06b0286009413f92e280d7003c016801d005e020c788843d1e1e16c4a82406980ca5a8a012ce1b002f3c1c114925d1e05003e019877d1e1e027c77e8105020e003c2198445088610f421b8f171e2a3c4478984ff080a17a434c86ef0aaa071a007c00f1e2a)))) (q (q (ReplayFast.packedGroup 6 0x36c46bb96691b5123a623588e88f074f643c1917322ea344c695c5e1048e4422689cfed0f2e36c266cc697075a35ec6dd8da70d4e33646dc846b256d336634b90451b6a13041bc96690b9236aa5dec067078602cc08c91c708ae4f6405e80bf078e0b7c8d184db09b21a441d68bbd1ae21bfc6bc8cd90d2e4b1c6898d2b08c6369a689ccd9154614742318d12a58f0f1495bcfc511d14ad634a85f09af352e46dd4d7180ce0f0c059811905be471c34a85f100ce471c1e1845727b2136c26c8697023e0d342608379073e35c21a6c0bd017e02cca74834c9ae34b3495b92c71af635e46b886a31f15047e1e18457078e0b7ca6a41198232047c01b4bbda7b2136c26c86910d2e47a49dc92b509820e6c1bc94e9177a0d0c37f4bbda59a4adc9638d7b177a35e46b886af1f154b1e28e8dab2cd236ea95bcd9d0efe35bcb348da0868f04fc1a352b5897e10a2825c1892095431e30390c69e0b18247824f0381c23c0a953c1b91f3d277e0c489dea54b06bcb53529588865b72943c441285549e628593e2a4c30fbcb32525d8c0255d2924c50d292d48c603c9622a457031caf3522188764b62002c193000924d621e8934a4171024b62488f886e5b6a43ec2ff10f915e60cf888e802f067c00b42438af2090a8ecc0c52bf1472613e94829fab1b147ea5193805e5102736c69f1cd9451e34f94aa80db0f34036512b857e5422401c69b100522563068894928f17f44a350ff8866451a86fc60924413f563519460857b0af47ea509786ca5b6266cccc919ca147466c507da38e4e14216505581b24ef2454d4f90b3622a2175c4ff05d54136029920aa097031c0de501384f65132805c2512c153fde0288367084a0e927ebc1a728513f2e14285ed0499224634788909f83066c37394a68a9f153c89e4fa1850e08827cfd5251f2749e49394f57a0fe52727aac3291e211ede41e846b102e523c84b854c8ad315842b487b69e971accadb4f378c163c7e8e488aa9e3b182ca4e45378a6e4e32118c20d04613c5e96e873a9c67143c71945c58c0a171278ac21903e53c4e1da91f09e230ac48fe4f0f8d3e4f82786c6ad065e4a0ca8592009e1720842af85829e134d643634f07a86a1b1a782c5131e9504ae097812b0ee13c0e22780a09e0312747cf93349dff14bc77a4efd8c0e41f277dc5fb22553ace41087ed0b0a1b84a064ddb87420e9c028842c9baf43fc7ab8251222d37566ea8dd70c3e376a6eac6130c323752758cdd91bbe18446ee4e7b87de0e542174e1b8bfa182c5894e17818214dc6f8d3a10a0937be32093b89bd71afc184963d0619367e34e869f197936662fb85f1050a195a6bac55b254d25a602a8eb2849f25a41278f1c9ae70c2c1868287041d343e82b900102aa3a8a63ac4bf02790d56287869f0db20d5486f94ac98430c9c37f48598db20ac442c4b95886e11ca5acc1c70d265762376c32f0dd92d4698c8cc3070a343a553c5111f9525be21b896e93bf055cac249bb893a0fccb1b84c082c315bc0e3813d2996078c0278160936f16ccaea49b58d7a14cc32586f6935705f40c181a90a0125a6042824f1fee09648054963810a094479e495d807601140238e9892770dc41e14939804200c40924915850e4da2489c0ab2731244602a9356914f1af437d487fa6421bea43ec1ab285d21e6194833718ad219e22483fc8f0f10fc3c3485f834250740e54841814a02bc0e54213846e084a419c8070d02160a38dd5b70e36490a3cec5e50f3a0c7a3eec2b72aee4e52026c04d2805023e026808e8fab372426d89de8f9f17fc1c285632992533a3d3c4a50946467a3d2cb8317291e8e306860916b11e0ea2e90131a4d1dfea5c8dc88efb00d4122824b050a04ca3b7c6bd0d6e175a3b6c3f326ed1d5e2be81c68e9f3af488983d322190d8e3a783631cfe089c82a436384560d8a3a7d04d1cf608a482546378062007c100462fa7d216122f5c6d929391716233865e8b8718cc37c45bb8d8e0a7c94344f18c6e4d8202cc38900b10e6e1cd84c088b31a048c9441f856e0c4c08e82d2876f0f141db86a70d4a19fc35086f91ae60c9c6108c7508b235c42e494e1053e0d443d6879b063e08d4ade841f1ae91166353867b16a211460fd9370876f0edc1e2c6a30d4e35ea1dbc3b7078a18e4a708aa90d4e308430785fb0d4e19ec3668863106e179420fc23716a10fb60d894e6878b1a9455343b78d4a19045534065810601941448eb08763020c229944a869740747e181531da90cf628c8d98867735cc28e8d9e85fb368c9508db885d706a491842e98d1e1a5c18542e5a9a617ca161ceb90aca3e82140c0bb0439090628685ff07be1f74a4b4217a7da58042f8414580ca0512109c5fb1c2d081e30795bc83d70cdc158813105c9077e11b961c83bb0cc483b41d389220e2428984ae838f0fcc2fb4161811a02ac06e91e7048d050e2148135a51e10ba053c6950d1a0c22051c43903362072050c28b28a100e60698206804b26ac4da8331066e26da00ac0d5270d004e028954e801f02e432b84550bed00361f693b8800f10949de40038006001c781826704ea3c1c78b866b0549001e0068eff0006028400a80a51c36050c0038f0b04d25b347838f1303a6029a006c01501be3c1c00182691e16099c78187cf2d65000e001800f1e1e003478180130876) (q (ReplayFast.packedGroup 6 0x10c08687450e5a1d043ac80c905b60224128840721fa235c8ed91ef050a4344898914b00be064c4b58447088253e48a4914309d23a82024c01b0292053c7e1801b09fa4104075804905a604647a98043021a1d043ac814d0176061c0d591db02ea44c418d90fc8697511c87e9367284a44c2024cfc3003613f482080eb058a0ae48528049021a1d043ac8ed50456444caaf90fd26ce44c40d5942485b703ac972401b8036444c16d886f260a42941158ed480370b6c03e886f24aa429416993f326061a4434a801b00a21654a219131069626fc0fd841c86971be4aca86fa85b721bc7a982db214a0b4c9f982b90696444caaf90fd04a627ac4f689ef0652510c898434b9f863d4c16d82d30d221a5c80e834b1b450b6e7e18f53008621bc80e80e91b4a444ca2380df2d0e43f4868834b1b5244c416d93ab0e961d44494870f06b21a1c2cb9555054609fc1e5914b10f644f26d4c1a104fa47241a182b70d7e0c326d2cfc31ea6010c03a901d019236940f188d723b647bc14290d10176098c898914b032e0b6c6d49041069603a499892329b533f0c80e80e903020d2c91d8441088e36a26d2cf531b4a43f26d4d14909fe450a6d2c25101923f0c021901d01d2021c396874506960432437cfc3203a03a47088e1320e605440c58da51ea6010c063810d245e1d043a287490e5a1da44378087011258840de82d50a2236ac6d491312342238c12890fc9b57429416992f704a60ae4889955f21f9369676a8119214a369406d822b2225369608c82d30d2a1a5c8398ed5019a05b47e1901d02a20234048839b00a244d42ca8fc31daa00f44ca8da5070e263208cc04f023202326d4c18d01d204349178741069e1d2488993ab244a434208cc0d920e63f0c76a8157007a036c88980c30232407427e904101d60624917834f1b4f44c4114887d21a1046606c812702da41cc0c58fc301d23b540ab803d01b6444c061922f052e260a05ad3ad023202d493094ec9b4b3b547e1901d069603a43a14da381d20324021810d0e821d143a4872d010e094487e88d72bfe43449d591309b4301e413287389b2b038c2454d8b9baa3ac2317c60b052e07ec3174d87885a026c2144d859b0a34dc3068b6c9b0b182c3048b3e9b034c8c5b686011b9935de33595bc8f93477c3e483d49ae31174ac94d6f8c0a2172698c6bf0a5e1bea697c3f3277134ae49d85c69a3f125c28c920e9a370ca49be96149a331a74b274d1583520602689cb9b0c122e42333c4670ccd3396a878c06978b032c5e24cd984d6493a636c34904fa3a2a635c29f15a5312611a90908c8b19149dc4c2980ae4b0a5e5d2df12f725ec52a833714152f162058435249d2ef6b33965b073628a25c4c511156d2b66063808a93c30ca4af6497b865e0ca451148e98ff20cbcb3348198d2a35ca2bfd3ad0afe05f23fcca430a1e29223edcc6b0c3e31b23eac595027a57323e7d5e91ecd09ce139826f21751e5e4c58a3f0372297a3c1d4e50a0111b60d393ac883b2b645c443ad8d221a5cad5411f82025b3a08cc1050305019e15c91c705be1a542f8806682231aa43518bc480cf047c0888067078602cc08c84db09b2053c1e180b30d2e019c1d6839b29d90f169e486b517c10eb68e383c308ae4f6405983c723460eb403383c508da1f543c1850927b21a5c3cb8cd71a3e130423185ff07be0de48b9841d0f9e1f6c6c58865073e461ca7496888f2f1424351851b0ff232943cb8d1b0b92345c2fe95ce8ff3146c1ef917308c6311c440832f17f11f5628483ad0f0633446ca8d190a36118c7c847838d4e125c28c897a88db1e0c24b851908da34f467f8ddd154e1ab440c4783a85a366c66a8d1d29724012236c51908da350c683875b88c60f7c80c446d892e1ab41a684cf18c21fec4459201065e303a1e2d1c70786115c9ec83ad078a37046c2877f0faa34bc356834c878b0eb41e28dc31b02148c351849712f50f161e180b3078a34546c3850d0bfe573a1e2c3ad0d4e125c1e28d310a4625ea1e2c6a70d2e12a41d68067069a148c26083792cd253b41cf89e0869b125c3fc924882f7146423182408223047c5de83c3238e115c9ec84db022233946718881056e543c6244111977a019c1e180b30232471c22b93d9078e0b7c26d84d919b204446b78da527724f6434b8da102f6172470e8da282f736747e296688223136426d91c723460b7c1e383c30166115c9ec806702322ef466c8783208a23a410591c70786115c9ec806709b2136c8d182df016604645de83c719b2053c3c1904511d20f1421980bd015a02fc34b84a9075a2f2c260839b06f200dc1a682472846039c080902511021b1c13b88690f960f541eb846d022240e48238fe500f2178491d83371851044602d80770e724a643a2875b02f6044418d8fac97974f6482281190952053c1238bcb2846344c0488d2b1152064c4404bcb9fb63eb45e58fd89a573d847b18bcb1e85344e81c904720922f2e2f084631a4923a69ec80bf0d2e36cc4748bcb073634a42318d2b22e52f2e6d980bf016653a41a68247185a2f2c19b915d0bc2440a474c0b30d2e45d42318d29073653a41a68c2d17960cdc8af4783a38e0f0c22b93d905be468c95a87831b6636dc235861322e91e0e8e383c308ae4f6405f82df23461a5c1d683c50f0647a4260837911d2) (ReplayFast.packedGroup 6 0x18247ad4239856e1bc434c417194ae0be46cf8a6102e232e49cb8eaf19bd05c653081711b3e11a411c8cc304720f7c2868e8b1ade20ec3fe860f1dea145c7f18cb689ef438465d44698a1a298417c865119823dd411dc4931d163c6a11cc38907be4bd48f583aa82e30be43288171194e32cc65181739d16142c726417185f219446cf8e8b19ee32e45fb89311982330c4968cbd198a0f7c44d8cbf0d7a31141ef850d1ade4a6c6f1883b0ffa497c1bf838b047608e4307861508d205c427c84f70d12145c610832082e305c40b9877088d311a415094049137226c6614f1f87123abe289964e99ef0be453086510a26367c7458857100e2094432838929a2016467f867b0d8d0be617c86f119bb37bc2ea4b8980623aba378c68f2a7a2e249bd45d1835621fa1bacbfb0de2300217ccd9f1d1617441ee91a50bb6419c1fe837505f233746538cb1194632ac249850b0c062c6c6218ce1a24247ac71c42f98d6e1a643208e8305f247ea66ecfad20ce0ff41ba8ce119ba32e46618b1d0a1a367c74585f30c1e44846224cdd9f5a367c745851319ee336c66e93972ca533de7d68f1f07123f0c3788cf69f870e242898fad1fb53c7e7d68d9f1f85338683383fd006a17b48f791fa8de33edc41387f3075d174637885f90ba233846538cb119462c6c656850b1956181c6cf8f1e99c317e47458ce11f5a17e46cf850d1fb23f7c58e8cbf1e3f3a2c78f4fdf8a1a3eb41c48e8b27fe0eba7edce8b1b52472c0fd8b249fb33eb46cf8cbd1f872c8c6788c4d0a1a3a2c331883d109621d43f98493218e183c77a8517199a38e420491de8ba31bc42e885f98aea19042fc46f18de23f0c35b91fb28d63f16324824499c3336c65c8ce119ba4e5c2898da89f8737bc2e846f1850609140f881ef0de13eb6302860919e13e4666293af19e53e2601387cd2b9600da2f4c52f0d261a3428085e91e853d8e01391689ec3070cac94f438a5e1bda70bc3f91c2d3d062bd8ea0840f08d41034eb18c825352401c7b310053a2e36c8a269cdb0a6c71fc3510f621c5c863491f8082033448f4e398dae466a711c0f7028d3876b5d81469c270f3c86e4e118db2158434d9215293a218c410885909563eda6f6c35b071d37562488f0e9b8718246da412d825a066ca4340b7841a02da6e0c6e705c536f630890c69b770ca4ab691809b731a942fd86111e0d36d636b95a68b13180c37186810b1121ee2fd86610c22185c43d4097812e01ca6d8c18f037936ae2ba8641121915a624c869327d5159e2b385689b531a7471f4da79a6636962f885f7050a58221d6c2830759368e368909288c31854230865e9b330ca4adb9485242936562058850875753441d5929c9afb17848884cd780fe37b2633c78d24b9161e2c3912904e243ca2c3c26504d6441a09dc58702752f2e03b9014971313ec229953c869715241a54b7b95ae2ab42918a9e92f72dec14b8c9e928f1a7434f8d5e82231a9c0884929886a102c238927d0115240603c807500f63d0245cd185098121ee1ad8061088a491a437c6c110630adc9544815892e319a3fdc6990f9b1294251803686e70dccabb47c98df215123afca6d14fa29bc2d08e6c8ccf10ec32e84768b0f1114aa14553a60e02fc6ca44d38c0a199a1ecc56f0c8a36621ebc4bd237d058626e8a49148a136c52187f9092228fc0b08a4d0b9a294423583d723be43b43f68a55102e15342e58517149658bc4a38a4e87af0e1c2a94161948a136c5218a3f0d620ed40b08a510b9e292c3af83870ac21fc441287cb105e161c1eb82270b4d058626e8a49148a136c52187f9147e0ed424882d508d61f241bc83870706292c520886f14aa0f6441888150d62145c28c8ef5148e183c0b085a30aca293a1ecc6b109221f343f987fb1036240426980e907b121be719888b1c71154e2e58a4a87b31ac451f846b076a154c1ec928109a51d7e52184dd0ff228fc7068a448ea302f41fe4747890619c2397c2f50d311c3e36986d91881065e38781910316065c818470f8e1e06240c98fee8e1f3f847ef470d91ae47141844687971229ea2b5c4552b71125604088b886fb01dc958434b886a0354034931485e302a405e848a85bb2f2c4bd8a3c85b735f46de42d78a36146466b426f8a2629620baca8f0a2629f208cc43b1c4501267c48002803753a417840059f863844709801b09fa4104075804927e604647a98043000a04343a087450e8e1d64396876902ea0c9c47190fd04de444c13e936f054641cc0618189245e06f4b1089050a224682137c0430192094416d417581d601dc898819326ce53e487e84e9288e235c8ed82852226434405d80bf04c6452ca7b80c900be1cec2a28447229100160a7800520e6055c76a400589fa41040cf8913038a3b548ed80df21fa444c0028da68093006c27e90411f860124018803302020b4c08c8f530696053cae9814f09fa410402180eb00ee384c898819302ea1d7491a87450e5e044c34390fd000a0c6c1379113118a282491290d11daa076c16b82dd018a1d7c38680890ad612541be8513228d1a1e0a784fd208201dca2388d723b60a1488990d104c6452c064805f0e76111c72f914882eb13f4820913103264d9c0ba90fd12f6476c1428e5f0df90d2e02180eb021a1d043ac86872226511c1a590fd03564d9c898468781d6))) (q (ReplayFast.packedGroup 6 0xabc0fa82d3062a0d523b8ccf511562c9a2bfc0270d6e14dc29786fb2b46535c2bf8d611086128c252847d1dee1dc400b81a1277e1b44218889128d20e9a2bfc1a702fa12942bf48438a5e3584a2c85048f3f298411c817109a611bc3b685cd108621ec1f68d9f1d161e7a421cccb19524c4467486091f6e209c3f981d290771834591479f8f3e201c41187ef115620ea3cfc87b0a1e3a2c58d92bf163d134e52c81710472134c3b6879f108629a41f68a5b1d1619442bb484382e208e4269879f07da3a2c6798ccd0d4e1db45918cef0c0252723cfc52f29ae175a3b6c63307e61db424c81f10d1a198e14185c289a7134c52c45eba38e171a269ca271b3e17ac26986630f3e59fc42144d39b3e05c451382390bd61e7ca45889b09a5210e74588071e361fbc33e949d1085134e3198e8b10f6134c403489b804e02fc05680bd1c2d21ee305968089a71fbc26988439966074c66a44d38fde21948c3921509a61afc18f84f9107732b40e98cce902f18cc93f86f70d1e1a3435f8503282256ea2f5c79f19e632ac66686a7164618342f546638c1217f46574515a7ae3d0a269cba503a62ea2237c6330a5e3d0c2f4927f0d1e1afcadd94111ac108e611c8a5886ab3a2c5938b1f15ba158c24882b1108508e6533851507da134c0b88d9f1d1608e462686030dc6215c3c688251606180c0fd8efd1d1e161411a8c510abe071a11cc2390a2a0fb42698a2702e2367c74595f7107a21d43fb884b0fe6297c4f8829b0cc644841aa845d08de183c2a481b523f6296c467832723be0de48f38a6528da21ec83645158a2a299a2e2c3f30a09145611c81710d6e14bc37d83271dfe183c51f8e6d13e1134e53384d304df1e7c1378ca289a7298430181711b3e3a2c28a852f107a212c2698a6102e2145429785171b3e3a2c30188070fde20f440b8a5703a622d4665451594c2180c11c8a2702e2367c7458515107a212c2e284d3994631142698cba8b8b367c0b88a270472298428a8e8b0c063bd4307883d109620ec62185c5189520ee0b88a27047229846cf8de7064e3a2ca1b8b1b0c063a2c42e925f1bce0c9c1c48f1b091e1a2476283208a2b3bd430786031d16145441d8c448a2b379c19386031d16217492f889b1e360e2428a8ca49137123c34494dd1ac1145674588070fde074c52b44d3853e134a11cca6914ce08e45308a5907da145241dd1211639145630182f887db143c52f423982e2298441d8a271b3e226c622823907da1a9c65b43ed804e52642978547080e13a436388630f3614545d386bf1e861bec193828b068211e41f695928a2b0ac44f08329290e481407881770eb2145244dc171144e20ec530889b0d4e296a44dc52f0c061b1c4348717113628347088a630d7a5354453887f0c1e06846b8865e9137009ca4c852f0d7e3d0c37d832705160d0423c95930362539c51f483b94c2367c41d8cc319463314137823890772984745883b1a5a226c6588d0316a23eb47ab489b94d2367c696823890773a2c41d8cb11a0653847d68513293920ee5308d9f1076180c0b8852f1b3e3a2c6598f910a2636a44038cf910463ac4a688cfe907708e43cfc51314ad1dbe34882d2863f0adc49d41738362564a0b8ca5902e20c7c0b98d9f14c217345318a851d163cdc4f8417182e20c7c0b98a6114ba173451f850b092627c4531856108fa22ac3b7862e8ee31adc6f395971ded1dbe41380850fe6502c21846c98d221a5415c85c323de56ea18fca5902e60c7c5428d9f14c21b24378c60b13e11b265348a3f1d16201c43a886510364854364845d14be298c686854c8d933a2c37187b314c618e47929218863f05cc0b88d9f08d22984328831f14b9194630585fd164d11a623e8633026619c423485330786175c3b784f98aea5642234c6330aba49fc37b86bf28850c7e28584931d1629a44f88f851e36218c1bc92152962298c1ee94d70a2e38e20b9ca5902e605c46cf831f14b90dd61ba9540863f0c7c5338e8b0a16180c2498f5b13e228fc1bc8663231a338218fc50b1d1633c46268b232bee492a0b9ca5914ba29840b9831d8c06182c594417382e629a217cce8b1c9908e67458e6a82e30be40b8823917ea32ac621831d195e0c7c58d840f915607ec14b837598ce20a218fc5cd19590c7635b86330b863bd411dc40f050607c437895fe8473296417c81711b3e298411c823b1e3e337a11dc3890c12144c11d42398712182428986b70c660c742e18ef5064e06bc207823505060d0c1ba8239103e209c92f87f3063e1a24257423980b2157c11c85f0881f4ddc7a095ba85f30be452b431da43218e435e857509f2411217ccd9f1d160be466d8cb90c12144c40387ef03a6332217cc4691b3e143418e8609081e0be466083df0ac637a411b8b1c881f0c74304850d08d205c46cf8e8b081e331437187a10ca232fca6b90452432424428b83dd064e08d471c8689063d19467458fcf100d13e68d286f12c69103e17c831d8a1a11a40b88d9f1d1632f46798c4d0926103c67785ff07be13e48ce851729ae33b43528565063a38ea207ccf309261434319840f19da535c82292190a2e0f7419384f30f3e4f1a207c50d0d4a194431984930a1a4854431879b0fda1ffc1d7840f09e6145c37b868d0d7e56ec74f8bac8ca33a2c364446997fe2fec5fb82f98712) (q (ReplayFast.packedGroup 6 0x114c6684cd783e217d2669d3fb2bde117a668c49d2c6d33062868a82994b02a490f4ca3897a1a62629c4b90d31300e24e869897fb0fb45a84bfb82d6058c186489b8046226a52fc12314bd2fe62a181a90a0d2ebe5168523145d2eb66da8a8296ff070c0504a5f823600da52cc297250528362858aa4857f0afcac549cd8f9a1f724dcc6d3129121e607b830c901724b434c470391ae591a365d661156117ae72d8f9527f913de07c8124863b0c7452e41eb89ee328a096ca69025321e40998539025a28342f5812924e6220451388611172556a094ca0d026614e45138a61025228fa096ca0d026614e45358a27147e1b2c52c41298a8e0ac434d91871bc2409c7cf8703290e218c4328517025a111c0d881eb02521e6c77b956b194a370c40546cb85621aa48c38de1204e3e7ca43870310c6111c0c78151254e07ac094879b0d96202cab547038562461c6f090271f3e521c431886d088e1e6c3d9961d2ad64a0c132870290f321e453448cb82620ac419b88cb23f922e619b918b24be22e442248cb8f2247cc3cd88b98a2e57b4456c16f08bd1c0e069870290f304cc50686a90d8e21b43d98a6b14ce28fc378c29f27f917ae0998a6a8a7314e45c7853910f22f8a29ccce50652543c5d943558bd64ee217cd46b049505c634e9256826705c409982f90d6e0d54378849d0a723c0426d8315056e4fcc2e6811b028e35ca378c2f902660d543788a610b9a22b451f8a2713e229942078a62915b1adc319948b0b863bd41a0833f11710d5617c86b70de205c4456853914c2136c780835502962f8c5fe8b7f15de26e45fc81fb052e06e40988fe725923fe2456c17105f2136c3788a6102660d5434e8e8b17c62ff45bf8aef17f6182c0fd82970a121b8c8d0877b064e45ec90c8c008de30be426b81708a7314e46f381a708bd0d561aa8a3e8a6b14f443f44eb846e386217cc2f914d111a622b893a85f329840b8846909d6262c09081330de20be452f968314b614243538a5d093a1db429a44eb82e213644c58469829e13944568a69147e296c8c4886310c21e6c41b878f08d228347aa8a2688d31afc4f88a610266289c2348a65046e3dc472e860f29ee3d0c1938a5d09d60c8a456ca6905f21bc63788a6088d318cc23784690477170c11d86f69133157c11a81c68f2f585c37c457d903e20d47b8431d8a1a295a099ca3f02e20c740998cc109ae136c3cb8a6713e20a6c267c2a520c90c7618e8a3e865b04848fb431d82e20cb418e8a61144e1a747458a6914ce297c52d8e6b0c061a9c2848a5d093a133c35f812123ee0adc34c81f52975133eb418a0d024215f2196c4e5063b05c426c8a2714d2299c51f898b14b64624434886110da1c5c3c787b31eaa28344f8829b218e22b41a8413382660c54099831309ca04cc0b884d9147e2984513831d1132151c35f8a6914ce233c465898b14b61b34353886910c221b438b87f50f6647b44e68327065a0cac37d86f90a2e14bc3078a5d0cbe125c28684cf086e46a24e6c6cd139721b43d9927091333a2c7268a68826705c409984db09ae28fc5138355941a297c4c58cbb14b504ce099835502e23a2c272816914c20c745348e4d2bea289c5068a3f0afb1b34431879b13c205bc52f850914ba1274aec853589823eec532413386aa05c46608a3f09b227c44e68e5f0a5e14d45138a0d03020ac419488990c1e272c14d9611175a08d409985f50be60b0404186930afa0b34084839b006d2eb6b08823714c927362ae845d144e2834158832924f6272e6818cd31cea273244cccd71cda340a1aac17119a2135c26d89cb0d3a0d54b418e8b18a6145c5d68899175e0ca46018bf520362ff2629ce8b1dea379c3078327175e336c6294baf9d16468414f8a66913322645d74bad9d162eb266dcc431896119ca474cd199a20d54534968305f1335eafa86c710d21c5c51f90c714cd3346a0b8170999f1574af9887e999b1a6491684b90851332e14c8f06999302ac8d74cc182e233042ed4cc58b6616a4b1c41cd8dfa06840e64cc189b6135c0e44cbf833e052a65ec0ad017a07121aacfad06aa32aa626d4730bed224e44981ca97573e3c20484151c612e968068ffb045639824d7c5350df522664d78e8b175622645d24bff867e56725d6cc531886406c62549cb97fe31346738bad199a272c65dc3290372480c78848998372226265cc6930d2e34aa65bc0db012132c60fd88ab052e4be2656ca63115627c245cc53d015a55545d34027804e22e224ac027092932a60138cd68ff7009c3fd47cd804e1f32653c0272099319e01390128037009c00d4347804e0d1a623c0271e0531160138fd68f4f009c3d343b1804e0ec2187c027061d308601395128fbb009c3ee44f1804e13c25ecc0272481004e01380129753009ca0d40a1804e02825d3c02717b12d4601394c6963f009c9ed4b1d804e4f4a4a9c0272a9d24c601394ec88f3009c23c492d804e53a245ac0272999226e01391929123009ca26479f804e254a3b8c027277d15fe01391c089a7009c8cf40c1804e030201bc027006d0fb6013918486ab18243018cb08473259c8c181b11ae105c652c8a61144e08e40b884d31b3e1e7c2bf83ed0b9a0d546238cd1199e103c58f43558ca23a2c40388230ee2298c7458563100e12449f0810b10461ac445591991d1e) (ReplayFast.packedGroup 6 0x36e4b2d957f1c7627ea6dcca291c7627ca646c32924e12d1e30085ff13e52c8e0d9812104623dcc35486c710c61b5434d85fd0ac63e2ca1c837927f61304b2e848f10b1286e7698ed90bc23ad245fca950a2229ba118c6a90462286c47d86c710d220bc45f8b470daa290c52889ef1ffe0a6452a91670d7a1174554949d15bf142c5234a1b9f1e3d045254815a7ea205247dc4d90365230629794d484631b5435488c104621fe4a4e860113dd08c60d98121141223ec1184a099f924fdc7d248fb8c022b7c47d89a5873233cc7888b230981230635488c10ff21b544d248c18d5206cc09086d511822696646949c91833f249fd83791f16292a45fca51248a2932388c39512610ee635482318daa52720dbc6010bfe26920d9c1b3143a1aa4363886d0f6606cc0db81f983f20ca451b41f986a20a5c50041b7949e06ce118898504621c440d990070cc106ce38886cd10da1ecc434882f10c620dc3c482310daa265c6dc8601052e47fc83b8e4d036e06cc45f88c1141208dc92e832b0b92097c0fc8a1b1426146c2b283b90bce4a6420987089b7308c44f5499793d6056c50c47118462282a330c6cd10da1ecc4348717143e0a7c6dc8efb0cc20d4450d8f39144508c611887111312266c81485fb0d521b1c43687b310d21c5c14f899f130636e433090771e72265a388c2311f763f0415290290bf61aa4363886d0f6621a438b86c506320a7c330860f0bb23e5483b832723861c427caca0713ee53540988f949f833eec11882a50d8a0c644f78a3f053201c475e4fbb84621aa436388630f3628e27dbc29716a93eb614c8b089f2b397c8064f39864e183c8e14acd83620ca4ac9965e84632b347ca86a90d8e218c3cd8f390d521b1c431879b10d21de47d68297124e289c2e48071046228d27d6c6a90d8e21a44178e7593e2172473a4f95959a3e3e35486c710d220bc51f8f8f0b9229327c7c565041a169c1da8a449eef0b442604f75872e24c273ac9ff13ee159410683b50b4d2b3673a8acc9ee728cc71d89fc9ee31a3c37d4f578452442a265c1fb099539d636283190d523e2c1bc8f7102523d5c7a0918710c21e3c4318e75104204a4a298a289ee31b142724f5b83f62bc27a0c6a90d8e218c4108f412a813d5e23e94b1238e153c1e683cf1da93d060fd89ee998f08dc30f8f70968f18042fd8b1495bf180432ac5ff1609193e5a3892718310b6624886a905b105660998cc6825704ac0ac45a38c0217fc56f42d98aca19541da85a705b2193a1dcc5650c420ee42d14cf3a7e259d46794afb98162bea679ccf32cd529ce5398a709e73260c4938986952f265454b8a4b1eaa28ca632ca5103722ada333c69718c9035e06b86669b331a946cc43c58d4e0f1279bc0c52015116633c84589e5f114cb1d496f819a25ba649c69119253c960d381809e3f11f421843d786d20f5a4a3c27d23590bee34d8946823f0bec08f4f11893e4dfa095c05d025520ce34e88328e371acc38d42c38c3e0b0a36dc45b2d690466135811880db032c03644598db611624b1c28d12c53c0e06996ae802b063c00a4ab1949626540dc8ab09bef1a3c65c4cfda38e10a266dccd107fe02f49f78cda99271a5c67e8d6087534aec02a83a898e702f46694bbb8d324aec25e959892af107430589be8e230b741a844ab8d36158c7c584ab0e2111864108c9315a211844ab8bba88c31aa43cd8c73192650fc568442b955e142455d42e7891610aa150ca110a162852136c2b10d521b1c43687b310c21e3c434871710c61e6c46c8df70652278477f82e72b5e01e41a88189140209b4150846126593bfe43687b310d21c5c14d94b7218d319615c8a5f073624c240ac81518c92aa629794212b2529e6554850d14f139d671d832913ee3c444c14e6fa0522b0a6bfc6bd0ff531ce6b48c1f18e6249c5a74abd94322af4566c9fd149638ec5194a39943e2b345018a51124e28e26bdca890a1e2aca539c50914e5339e6738a8899832a2c2898a788ebf1b742d08cc10ebd2efe546850f156d2e2e7bb940d1af50b6e73782da939327245c54a879cea2a1a28dc6a5177d0cee19d851b1afd324e6498bd29d8b2a442898a7e9d5f290c2898a409d3f3cbc5084e758a2629d270dc4471f81323670d8f39191939ae7d98fe899df283c2888a16995f28442898a0e89d70ac42754bbf8d4e1aa45df47838d1a1e0a591c4a109a52c6e5918b1b0bfe2c9a591c6010c1a32ba094c6c5025119463288b230c0233ba53dca7b0a1a2aaa67ec52f08da1bea594ce6b19fa18045944e6b8bf6181c5934e5d8d0612ba6e7c50f1575324e6498dcf16de30d471dc23711b138c607b929e9c3316446294e178db21b5457d47838d2614bc3c18f429c230d04b4b4de981f604926f1c1030615378610c83088c7f0cfc31f94f69ae30e5c6b84dc38c0e181459c4db598be183458a4cf38ae233ca6d4c0bb054f02a41534d2d8d1a1a543498d7301ee051c05d81ab1a59367618982bf09a535c62b6839f17f935be298855c85cb51cc1724d2d8ae608740534d2b93e2183452b4d0d9566144453b4cf793fe183453b4cf583fe107a679c57314bd33c6240847b0181072e05680bd039533b60a3830a935f1afc1a089ae99d312447b94ce78a2629da672c60d1e353386305880699bf00d4011820085b70b6c6ce4cdb88be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48a25e6ce811e7241ba5c1d1012152094c7ac4b4598c22ed459f89271a79265e6b3899718391df67d88e4704523e6a1f8c77d07e12cbe05580ad0cad15ee2bd8efe8f4b30943d2833717062fa219dc33b1b7d21ee36986d7179920ee5a286090c162cba1fdc87b107632aa1bbc3fb06ed34466b586131ad9342e6888d371abd2d165a2860d1a15385600c8f191c2923ee47d8a8e9eff2b7c5214c7d98fa5234197833117013df63468efe99d3359c69e8ce91b2538566198bd11b9a0ac470a49078da623fe36c8a3c91bf241c46f88fe9edf182c7b6c60913e53bae2fb8db90be134de1c183871a6d34461c283871a213856619946d16d9119e8bc84668eff1dfc29d8e15153e2b5c73c8aac87eb3c447758f6707ea234a7b0d3c912913d06349967107d93ab62dc833c8bf73ab42ae91530bf53ab6b098eac9e730f3c8384e8d8d3a3a3266bc3cb2a06501c05f8cd69dff53cc2f84efb92a653cc10b4eeb8066363a770c5b30be53b6e243833c9dab3e047874ec18c8e1bf2756d13706ed36be1fd8cd0985b1b5c36c8c2c984f1b5c36c8c269b1f0fec7b343f187e217da3cec2b1046e187c3ce4d358d3a1a7c6ae4b3d8db230d259bcb3d0c0e18143018b36967b2cf45b5860d1a692cf6304860b16790cee19d8daf0a32363a6dfc33b1b7d35e6303860b1ba11dfea5c877f1af214646cd42e780fa020c05280b305cd286e50d94bc9d4f164c2eb4e9d879e42ca732c4bf2b4939260fd8b2a975b015c5d64df99bf239941e783d322ad37e68a88edb07a2453a2a7c54f1d3a37e40a88e489d3b054c74e8ea69c9f0f4c1e8911c9c9339247274ea79efa0f3c7bf4e9d82ae05547b683cf1edd34b601983a69a0715b469644679a0632cc2338cea9d3315142ae4e7583fa164c77d4e718c6213e2737c5730b29399676e83cd1dc138d60f489b72b79231671a8ea28a9f39942a788c493d349a45be490f93ae276429189e8918b243c73344ed918a13b2734c13d12a64d4a72ad0912b7a175a71dc48d0be938d686683d121a1384e00785f29b8f471c2d893ec840b3bac1028ef09b730a1412245f58be617d40418f629b0701546f44d1f8aca0ac468f4d7d80aa0e9a55ed613157a468a6a3c593175934168438f3104a642ea50dcd050452286a682d0ef1afa445a539d10f221a0f3c75e4a39947229ca5ffc6b51e252eb69bc83a696a300cc0118124964716d449d4acd86e2473449d4abd8b6a0dc255ace9b1d3a0f3474c4a739d5a3a9c1e68ea8947328e41e983d121b528e670990e4945f00f401d8002934b3b041e68ec2918b14a44d241bf819a06fa2a7c3d3079e40b219ec54f118a517c76a42fd867a0bf250ecd4702622ee2509d5d31cbe1bea506c1fb06e9269671a8d04932f08dc5a648fb8a162ab217ecd831b8e148c17e433da5420cf417e48c5aa220f347674833817e496a330c4570786498429e464f870e395470645fba8260dda2f5c69f10ae20941c385830d0a3c6a276c4ed1a01177ea5884050ee632f477b44cb899659aa2d1ca55147e291470f8a4c8a1f29cc288850d1545132e1cc95391ce2013c04680ad01ba10148f44231846229b2255c9f30a1a27e2230ca290a1a28ba1dbc6a7076e1434537417382e629021dcc9af0d7e14bc7a18df108aa0ffc421838d806605f215ac6bf1e850ace4d789b517fe11e47b080c0836750641878b508033006450e8019056a06cc50586e10cc106ce15a82b303660064657847d0542282c50989eb0d9a1a9c14b886d1cd21ecc0d890772b260b7216cca0f0a1a2852159c8fb03670b6415a82b3003206cc0fc8e9e87030a5c1ba42d98032265a15ac0190daa393430089ea8567006467780190daa168c726426d9516143c55a41f9acea04844d2401984da006435486c710da1ecc0fc426d8032293a11cc6c710c621944108832846317fc5d641738a1a291a094c6e10ebd006635482310d8e218c3cd81b3029e3d040948019157a28e48148239147a38ec0b942398a8e1aa436382391c763bfc35e8f3884731b8435486c710c21fd4434882f13e227dc4f682d904da1af44ff41738472280a00cc12900323d0459186a904621b1c43687b310c2462c434882f056611f42f58e751c7647fcb2f817314790ace23085131b7104a609483b90c0217ec5014239a052281a094c01916461aa411886c710c21e3c431879b0daa50e430085df15e61724b0a864e80333d042a386a904621b1c43687b310d21c5c43188370f36218436a812916d20ee42658407157a08e47c593cb095650fc1c0838d05620ad41598a39118a27b400c8967218e460c3f4861501aa11c211cc6a90d8e21b43d988690e2e2afc50689fd047239ba55ec231164611865158e3b13e904a67a08b230d5208c4363886d0f6621848c58863106e3e3c265847d0bd62af47c58379296204a41ee8461253a183c338828d1cd22b341a844cb96463e3c3548a871f16132c8c84f8f8daa3ecca1c4e6f9cde2afa7a0cb2304623d04b338e3b1ee727d428789fa9e831aa436388630daa527430089f50bbf18044f689f70922177a79cc6a90d8e21843fa8869105e28b451382d91469177e354869b0bbd35fe2b68d7e8bbf23642ef8858964706cc26c8b22968f17fc5784b23836604845918b4719e659d41cc81fd1df707fc0134b47968e08c436a9439117e) (ReplayFast.packedGroup 6 0x2fcc6458c5519361a7c68f471b940a0a5c51d8a2126262b3a2e1c211113a17641fb853380322ab455c8a7d153e29a43ad8ace82f700641bc8aad157229f454f8a6902f62b3a1fbc63307ee04f4ade93ed06ce38ec275c1f909bd08462ec889d182a08440fc847d059623ec275816b1dee145c29983e90b860de41ce808d01b619c4307871b18e22e8464b8c7b17fe315238dca3b15922884567856506521c6a2e1c5951cb252c2275c8fb08fa18cc2b79561027a19c42e191f506f21a8477b8517151e2a7c5648f1314d1084644e85d9182a084426c8a0511f6309a23fcc2d155a29f454f8a3b15922884567847f07be1ac42754c2794a6402414b8ec0982b006428d86332b7a08d426c82cb027a0de4604c6c710c61fb46048e850dae1b6434186dd095e3052604c6e12026477c1d78a92842318cc9f695bd0ade0a0c93f960504210166363949d10c61b5c34086d9184e208460a805918113b065478a3b14421a7cb204e3b85063b026e8c6371c75227644e8dd09d2b164c9fd489d814a02bca4481c5063254bc44e44eb8aca13aa692cb490c1a18041d78d249c9f27ec4fb917f13f1390e7218b3f0c0a2de21fbc63303fa15bcade8e4f07ee3fea73fd53919bd37466e884e29c9f3df4708cfff2b7655848ed4dd18bae0c6473a82d28567526415a82b30c820ee25b6c5750c824d54486836f094d2d365b68b4d1ba132463039120934b3b1c72789a4943b11ac2a688530cc9275650e89d4977355c468347738d7e384231ecd8105f6271cb318c1d177231c44cb8e94839b1dcc2028ef7017e18f40e64b4d969a32426eac2a90b29284608b811d0a5e52640b38b1f0aba165421093cf2c6d12d608588fb06f239fc5088c2d100e1b8c3f787a11f823e0425a4a1186f22b4c5028e7f021623ec6168a1118f637546384e7f8d3e2a3a508c8fb185a201c37191210fde1e8430795bd046a528c23f84b5295e28426e2cc7124f2320a65dcdc5162d198e4d986630b85279e65d885d1cfe1e3c4f34f91804202326c9d5a30ca5333eb1b83ff217202f49f785029867342c7c847d58faa165403f8b1e90cb1a3c34685952c6e42244a945c38c6621942e14bd18a5e3fb4281868f199d2d36619832917a123866488dcd18662f444708b6c924f2d3484d8d93124e2f0a201c49d08064fea493cb57124e308a66dc377006d334666d8ec919a1333e2978cce9ef3283c1948a289d2b3a5442e4ccf9876333a7aac69d15813a2672f887e969b2ee46b38b4d124e30726e2cae91fca2d9a61dc5572841279e5108a9f1eaa28ea4e3c6d90daa30ea4dece890ab926ce8cb91c50df11e5e1a1879691bb26f44f389a91366271c46e89e48f931f2465dd43714092f7661f89e7193a2f746cb8cbb1b891bfe12291ef017602fc32486fe8f933f7c7bc46ff8f921bfa7efcfdf1cfd3de637192bd0f66259c57f832915d11d4634c94e51ecd0a0e8f78283068600d43a84e7f937a0ca44d94e438c1a181c6a043f787ee191c2f84865a6d21bda2d0ce431ef239fc0a98fea84631a6ca4e86c7198216844328230a02b122419e5013942228ac46c8a429f0f01247c342a9a5760aa2760c3fd2c0a3b0258ec9af1639402e04680db1fb537c6a4f847d0d7e18fc4d7968d26ae10a40608ec90386564c2024d2188aa37c23d1d66f014d0dde3e6837687f720ec1fd8a751a421e8a53ac383070e29d269cc32f02e52d065a08d38a00f00bc1d3958e87e33d8c1f88036a00b059c2ae4f7d8c663df411d86710d1a557cadd4fff8c6611f423d8ffb2b761a342e196430ded3fee8ed91ef017614f493f4f7d8476219c7be4daf9b5e297a7fccf631f8a1a6401a91be9f8b3d8c01b8ec90be23f142fb4393837227ea0a1c3931d92050a0c0c6bf07da009c5d4813f25da0c2c1a081809faf524c7eb45a58ac216927f7cdcf15213eee7dd8a9096b334c44d7852f056a0cfc9e18df093c327845ac91808e2b1c540b94feda7de4e9caf995928e2b12ac53d84610e2a0b6211dc63304751c5619487149fd327d428589f89fcf3f9c303860b191d3f9e58a8603161d1e7600c8f19162e325c64d8ba119421e745f949bb86f226ea7b6c51727b1232e4658b569a27232c54f4bed8dc23db25f2cd132c3a2fb43048be49fcb2bfc4d48cbb16ad2d6611a816f16b13db63638863293a3e147b64fe194a63f7e0dc8ab89fb7526c3a34d399a7218345b74d219076182c30483af16651e8e41d83af0f4634827ecc6090c162c127ebcf631805338e7459683293932ce67f8cb307be338a734c56f03e639a27e7c5170c1e15a2674c17519d13f0e00c8c9b17422c5c0ef8bf29f83359c5a68c1d1772249c6384fbb8a162aba7d9c6e323421e841918bf2844702fc1114fb188b615127cdc46524f53e5612781531c413e3e2ba88d70b7a17ca6e8cdd1286e32427bac6930d1e32e42e38457197a112c2ae4a978aea0d5250cca97143135e68108e63079e408a66bc46111b205ca3e7cd7916f2180c5b6440388061f3a2bdd40719ae00d42bd4f4196a235f26eec01916fa00646ee8c411942249c5f04f39873e3dd2742d49d1efe0a8446c965e9b7f50c42ae4d378aea19148ed85f6995722e45f24c739e821302388c39d0e2130960e58e5291a73a1421744038806577463988d2981f094487a4b45968a303a5f4c371239a)) (q (ReplayFast.packedGroup 6 0x26bc1ea86bf0b7a1a4c70e87c9136a07d432482b7093a12e4b22893b0266176ca6b85571012153c4c38983133226541c0898887ab1f24324885f07aa01bc3e485c9136a1cdc35f82b70b26138c49d8e75014a2344165901490bf1904ade48579336260c14d89888f931cdc2de87c909c51796b2c85e48f9301bc35f82b70942175c2ec81fd0c7e08743e4473789ca1cdc03785bd27e6138c03784b92a6a486431c82ed1ee9209e5ce88d51c9a23c239bc5bd0e6e175a412d5cd1ece05f405e83fe902f1d6c29e82a301662e9a3e4c2cb2a7516f62de84e28eb702a482f45bd89ca1d6c03786bf056e13049a793f30f920bb490b94f70b7a534a3e4c75b00de1afc15b89af0bae30e42ed8a97136a470ca6a82b5064e2024338828d0f920d843eacac1140a1b7451d8375159d1f264f78a25149e283452543d587aa138a1a6c3b506991d6e03782b70d7e1a642c6858f2b5a138a324c64900de1afc4d946ff9d6213ec6f7464980de192437f869311ae01bc35f85d70c820d5237fc08100de1afc39b81e30f4e1bfa39bc6930b2a1c0e25c84e28c931afcaff96090c9253da36eca0503f62b02364c1d71d520894761467599d2373231ec67520ee18f233ac9f513e627dc84d89f087ef31ac64e8c6b07ed199e12e934320ed198e08b811d006d19863038cca8afb15f4aa04647839646ea31eca3f1486291484d8a408bd7318464d83df1905179632486470181146e41b883d0d3e19d46b389970bc9124e02782ac88cf18343038c0c880707ec74743f785322c5a127caad0a1a29f20bdc4931502125c541406f80de05ec35e824f0cc642442e4801907ee18f4b3182fb003223846c089c70bd604b21fbd4d70d7a198c84880190b9214bc5608acf1ef623ec09683f7140a07ec14b954106ea209c6118c1d0fe638321fbcf8318e1093e0bd824f0a360fda1cdcdc70bb5093e35e80190c821c0c54b801883cf1a4c3d3859480df1b2436e846702f6486474985c929ae06bc8e286390d7a24541a180ab017e098c13e81e70a7a217c274849d1e0213940908403025a4fec78884070cce0e6c330867105a60234210816512020d8cb138ac1140a093c71081fb031601bc0eb8f2d087a1cda0f3c4d908ce05ec35e94d7243206bc1a1827d017e245474985c90c720c6465c8b8719be18dc0f38ca726a200da377c1fb1d19119e37786c90dba05ec35e84670eb604849fd85db0f07524c2b68f3918051d6e152831903922f7465d88dd05323f8483244678dde1b2436e8d3b1fa2119c5608ad30266271c34e88570ef22094502829903f652d4a90940488cf34ec3ad82a5138e07e45298ad3053e3f4424284671c151d6e7e882a51a76271c18c8bdd19760a6470287c914a51bbe2ed817b0d7a26d42b686ef29aa470c48a85c7078624ec16395388ddf183c36e8a2115a628ec5298a05065239b236ec0190d9305ec35e851b0cc6424228dc17b0c821af42ed93ed238e13e2249c49309222a4a265c4cb17861ac45eb44cb8d661ad46c643d5a7ee132a0bdc17b07aa170a25ac3671dd10f5636485d88423596479c813c839b20ec36388630fda50340e68b531e0a2cc20e6c60b0c1a345a0bdc17b039a137a0bdc17b039a048427241cd8bae05ec0e6811d0242045c10882d114220f5425a847d293e401458f83e91baa4e0c3778670896b0f5400c817b039a08441688a11024234ec25a953487ab05ec10881cd05a2284408b8121023a042cb2c8ff9027a1a841bc8e350bb239a423e83d5046a40141ee85171812371447d8a8f096e49e43f5925f294508460bd81cd022e048408e821108fe1e0c16887d510ca2eea0e6c17b039a0b4467984e2839b07340bd82110a361b7429784e301fa048c1688e650fa91b7600c8a7d14a628143ef8acf052e1d6cab286dd046e28ea36ec6dd21f51d6e88886dd87be2ab228dcbd105070a9400c89c7201229f45298ad3053e3814556850d13cd08460bd856f0bb211bc1ea95bb050649fcb0282d102790736166817b8bae073426f85d904220b4c0ff81fd039a22740fc851b1d2a0064478817b004d146ea458593004d07362eb821105a622740fe81ff0bb2146c23e8817117e07343ad9592839b1b740e648bf88fa00cc1b38f1f260636fa40bc5932961146e28d94990a5e1e9c23785030a0250547748033274a05b228dc4d90a3611fe00c9009140a2a3c34f847e8eb74c142c984308dbb15bc708451b89b207f4319856f1efa56f401988e314a249fc05d9561029a15640b642118422175a275ccb70e1619c21eac63326ee17c4346866284232274108875b09d62274108875b0bb20f541fb86332b7a08d45298a051476288414b961087ab0064319856f2b7a4fb41fc8c15003218ccade82350a364fec40b83790a2e1b1c435886d10361ecc1ea845d0ce20a3436e8a4114922a9c51f46dd86a23de436e8ce308c628c4b088a168dbb34ac306846313f50f5636388690f962a5467183d5117e1b6436e91e5146122fea4e8d0d076a22fa54ac6c710d21f2c3708d2b19ee47948bb8a94982b29445ffc0ab090e5582528d1db2a92091244aca4114a2292444a89ee8eb71764237875b0bae11f43c1852f059616543348d3f0a291d6e0b595928b8700641fbc71b14a508462eb85d9113a08441fb8019173a170c0fc871b190631c45d08c9718f6) (q (ReplayFast.packedGroup 6 0xfe45ff824488d33eac1facf190e1e0d14159424385a60c6405c8181093a3d9c1fa93fb02d6050c26c84e9029e044400c86c71f1e0fe4430918b04860e9423483a919de3e8c45c8bbc88d34fec99b801912ae2d0459b92132122145c12280bb19a5090e363886d0f66218c3cd8019298212a42e4839f054a121401b8e6901ca090c11a80c1030e0b6c1d48cef1f463e94378868687535274ae788fe85b70a941a281e705ba1df419188a91e5638ac1158f468303050c1a282d3063230bc0c0824f1e320b6c6c283a888cf468442e829723162ba45be89e912050ede15283f71c1246846418ca118f6518c63043a9849e13643bf42db8b920ace15283f71c8638248d08a5283030b4c18c8143022200640c082b305b211840b98715212208d446c42b3822230bc26c949d12ae2d047b782db1101060600c857502860b4c18c95ad0302314a0f3c46715e2181457e418182221b1c43687b310c61ffc00c85c90b5e13649f683dd05ba225483b8e4e817302e40a186c3030208ec0f383a90566050c78c8345059a30cc89642b3828604441a286c3075258cc08582dd120e0b34896909d1e9a0acca4e8ce7195e3abc543841b1b323d6a159c6e10399079e0a186c3030202e411d82b32a9216f4011805503ce333a159c1430d8602e42b78bbb027908ee0918c031ec6334205cc5d7030208ec0a183450d860acc00c900902ea3c6405c95490b7a087c12580231dd23d9c24781e706f2006478c8c3d068a0edc0be870708d23c6c4cb4469a1e2423c11290bc876f141428b8a53140a2b5c8618a2081730a9405c83f71b16446a159c1430d8615bc09e869906f2123c16e8907056605d45478a0519ca29f2159c1110d8e218c43687ed0f6618f211dc1430d864fec601849d25763d9c41287510bde15bc72a85d28303175c0c081430d860acc0918b1f194616520c0c5d702861b0c0c0817b0b8506060c0823b2a7256b41cf803720b238d4299423b8bae050c361823b02861b0ca9c95ad073e00dc25c946a8303175c0a186c303020ace0bd847e847705ecaa4824a8303505c169417b8ade37520a1c181028601bc35f82b30c8e08ec0a1818129ae01bc31f82b706261dcc35f881704760604a6b81430b920acc66f806f0c7e476c84882b7062618dc0fa85170c721afc26c84a7266a047402780570a9e3c7c790812702f62ab45478ac121be29f20bdc17b0ddd0ace11d81810c72050c2e4806f0d7e0adc8fb841f0242045c1db8537056624ec7e389cd014a559c8039552876f08ec0a181810b9201bc15b86bf062611a48fb8121083e1dcc31f94d7102e37c46998b9d02160edc61988fb0cea3b5468c8d5e876f34cc5ce8231076e3932234c5751ce216e423443d582ce3bda0c0c5d700de050c11d863f0c92519c1ea818100de1afc15b8313061a057c26f8e1927f506061ea806f056e08ec32481fd03fe1afc0a183130c7e519c15f8be900de1afc11d82b702860c4c3b9863f102e4e34186815f09be0c4c15b81fd03fe1afc0fc81811c32029476d88d087ab01bc0a18313056e1afc11d968d0ee618fc3249467057e05f40ff81fd0a362fec1ea852f0b233bdc42143d5828601bc35f82b7062608ec31f864928ce0c345fd864b2d1a049c0fe81ff057e146c2c883d52ace49549c484d3163e4eec217855d0bf6145c24786ef02ea29a45648a9f151e29f41da86b1070647c2377c69b0dde2a4c54d919d14dd1bbe3538f0887ab1afc15b831317f65a341848773137a20241ea464b89b2050a324c06f028647dc09084df028601bc8fb8121047618fc325821d0c922844aa4464b80de050c18982b723ee1afc0af830c847701bc35f81430bb21bfc11d86478c8e0acc26f464782423c043c193fa84771bfc11d806f0bb2050c2d982d10a9f0c4c35f94f70dee21f40b685570c8d08ee11d82d10dfd08ee37f85d900de0adc39b823b005a00742a78ff5040108ee2ed85d900de0adc0a183131e421afc18482bf0e6e2db437f833f0ee6134c1b88e570c96137c37a860f16fe157422e847910021d7c4008b9d0dde08ec56946ef8d361bba39bc06f02860c4c15b86ff0d7e1cdc016801d014a02cc100859303f224ec80a88d08e6f01bc0a186ff1cfe1afc6ce85da8ddf1bbc11846ff80de0adc0a183130bb2107c8fb8121022e176c35f8ff50ada37542ca86ff27220acc38690751e2a35fa377d48f29c119268fb81210d7e192443e86f929a62e2490b464986260adc4188d73171254c20f6c1ed163e02c410e45bd963e1fea2c8c5910551146eb2c8fc48703182c377423b8a3638f20a1c38105a2138c03785bd07020adc08d8123047633cc1668deb09ca01bc15b86bf0286527c01b82190bad08ee1c08123023601bc2de863f0d7e0adc11d8cd10e6e535c90c863911360d04324821914be4734052853d054615543384737870201bc35f85bd0c7e192410e84bb242d192603782b70d7e0e0408d82cd2a7508ee091811b1fae08ea2dec5bd09c5177eb2c84d3027916f6272806f056e0e0425d85bd1fea176a2dec381023601bc4d7814709761afc15b82cd1ae5153e015802f094d11a631c94d708d224321eac6f50ce10e0627287c90e6e16f41ea838109c6337c3498649093a12e4b2285df0bb50e0639b83d50c6e337c3e485bd0c9201bc1c084a72c8e0ee21c0c73700de) (ReplayFast.packedGroup 6 0xcb41bc86c502863f5436388690f9629ac550899f159607361da9572830319a429f93ec82df1b140948059003204f41bc8cf3028605bc0c0927310da1ecc0e688630fda00642b783af05ba211c3078499172e2b8c52c8b84839b2e4c5708a5917010606362812900b233cc00c813d06f205bc0a180190ade0604939886d0f66218c3f6879b075e0b74423860f0be6126411a961d15ee41dc5f54181a4e621b43d988630f36006463e88470c1e17cc11a961d17ce0774579416f8d8a050c51186c502861aa4363886d0f660b74503907714a904a6b2c801881eb1aa4511409395f6302c5a34059812604a402c81431e320d1436e84a680b304a407a809300b20abc0a181811f5613640b7418182863c646c293c90e1e05bc26c8f550dc6494451d87a10a2e52e4456832082df3c641a28d85063242745608a3b03f6074c57488cb135104e6aaf8d768253024c094805902860d1478c817507ea0ae42e4821f05820522094c0590d2a3ce42ca40f582862b5c049c14300b21a5407a816f0d2e0abc3488093030204e400c834505760ae493995cf10c6218443682dd195e3abc543812910421e3c3d98d8f23c24ff483b8663044a27d42c584ad1f1904e6762834502220b7409c949c830300640c085d682df03d4049814300b21a5434886970032136409685d7030204440b786d30d8e52744308cef07f222e42874181966e02e46d3416f96823e8c363949d10c61a0436c8821186a533c60840f580b203d41db4149aafa427207ac211003102e68e38e7081270064049805901720ae434a8eff0d22471c73885d68173176c049c05900320844271405982860164018801f012602e407a81750e1e0d1478c82b302920bec6c292f3100e1b8c3f787a10bae0bec78c8345186604b4253816f21222e0c70a8fc11c1a2d5a0b7cc3303d2557c86b822505b105260a18059003e03d405c81750e1e0d1478c82b3006600c42e48eab0d26157c2b7900904963ba43ce900902863c641a2817501260e8c0a48d4316fa35b46838383170505262658f190292140428b920124a2221434f879b1f81052678c870f151e1a7c23340f5817201640a181110292045c00c82d302de4bcc0e685752a6a42443188235030203d423f41cd82de175a0c0c03300623bfc2f988672ac209120b7c059003202e48ee813c8293138c05cc059003e024c01980310286046c25082d309820c6426c8165074a04240b780b908d2172436186990abe15bc804871b0f3902e60a182d3063213640a7816b0952044400c86c70ade218c43686991c6a1e6c3d986c30b5e1724ade8243046a13a405c83a9141233bc3438c8d07f102e615281e705b60d8c0c6832280b3050c05c8059030207340a4811d061e07c411f42d9874230cc88c423f9e320d141d08c3302d244b20f8c1431e320d1438781750b9207c415283f71c86382437187a11bba46847e14149828605240928055047e0d1418c8f19158244b480b95eb0712275211fc1430b920b620e6c18100b2042c05c859702860444271811d00320c3c2ee81f106aa073437082dd195e3abc3af86c7108e2204431886d0a2e111c3cd87b31f120d4483b81d1053e27b411f961a839b138c00c8143021604740f88111039a0fea1aacec51682044411d41f1827a38d48448bbb1cd2254c2d7864503e108ee34d86c710c61fb441e86d90d0612c460f418180b2050c090818104762b5c51d899d1a26288216cc34506320a941aa423b896a02e402c818104760b6424e8121063200646d78f8f239e04b499b833d09d719bc5c344b5817201640c0823b05b2176a1fcd65b14510d561fb8f1922150b6609085c90b6e0c64141c2a5170d074e5608aad14422a7c53e869d066e518a0c0c0b900b206040908143068a0c640e98f19140a2b040fd909c83a700642ed9091046a044461786c710c21e3c0e9949d19ae0b620e9c11117da28620c0c0b90b920164090831918ea0a0a02cc0b902860b4c0c0805907f2074c1aa44a7874230cc854435585f605d43878d8510ba497c40387ef107a1eb42538f19068a0e840968c33215212d49e492511ec2145c307844709d63d641aa8fc3124e2d121aac60f0cb6165c2ee8575212208d40f4835521ae1a3c13a85030c5205bc0be87a91f66061c4ad44b597c231046508dbb16f9129e78c870f05f60d141528b4d07ee42548d081fb162d074e088801901ea074c848823508ff0fec16e8caf1d5e1b1c431886d0f361ecc8c0907713d90fee08883a883a70e84a9a41398db237fc61a81fb160103d600c8575068a255c5a08b370c6242440f483a106aa1a3c00c8b37212208d4822865b10761b842ee8319029e165c09691c70d9a2204423816510c621b428b84472c4e35e43cd87ed0f66140c0cc80f517ca05bc1a98351064609ac0698629107e1ea43a6873f0272246c0e9891887f3050c1a2856d0b921654152837905ba241c1db817507ee390c70491a118e241ac63d43b782860444363886d0f66218c3f682dd0c7901660c08143017230bc09483b705f6016478c8d8508ce294a02cc0b903020edc09481430222016436388630fda0fea1dbc129028630bc1a2856d0b9237542ca90890b5e0b74121801920120eda121d5bd27da091405f94fa83030b4c18c80b90286060426c93fb093a3d9c12184690b9212d484893370aea)))) (q (q (ReplayFast.packedGroup 6 0x11867e486c500de11846428b1901ea1b5c78e44619f9249ccae788630c161e6c4f5961d15d910362ba863108fa558433891f505464ec42ae43fb8b021b142eb43f5803201641f985810d8a0f9682285d683ef278424c87a10c1e07da1edc57505650f6672d8fcf12050dfe1bf8a1687172aac2848ab6870b27e428489fa86ff142450a42b3a4e6218c3cd94a51e7e58720acc49d2ca9016602c80291d961b140a181f5059604441a2860928f61b1c43182dd10423d3420d858a8053056403180290d8a050c561927310da28cc3d98a5913f908e6ab3896c83ef223472d41f18da62cf20acc0630052292a095c287290500a6014805994521b140a18a7f24e621b43d98a4114b227ca014c05902b20cb401482390a1a1b140a182b70c1207c49398863104204ac53c9453063904ae939886d0f6621ac3aa8863106e208430483db05660de41c5838506fe10345328a3f14b6233c4c5928327f64a74aa081f704d60a74115810b0c4a04aa014c1590472143402c86c502860adc304802903e32abc1f28a071e4e11441ec8aca80530164939886d0f66218c41082b70c1207c41fa80290b16160c2af8c030d8207ec4ff43f586f20e14a49849d27f636bc15e8cac84731b140a1860904710f960fd8a068473573c51e8aa10db215da0acc6c5028605642898ec51d5e28ac939886d0f6629641d441598c12573c0ac823887b700a41ed8f8b0d4e1a8c55043db95a22b1493986c110c63c2c60143d98abe1b0460142b3870a289a02cc3d90566283c35486c710da1ecc362806f07ca252c362805885670f645c882b318c649cc1ed88611d5e32ac0b943db9fb2573a1ecc6c502860f6436283db0d521b1c43687b307ca23d402c43e5866241dc36288bd00b10f6e36288c300b10f663628a0b0d520f6475781730d8e0f5443088b914490f6636281430c12573ca3d81fb16310f560378a54876f08d4a5042398d3608e433d867924ad0ea64fa851313e505662c08158871b1a4c797438989ba050a1b0cc0319990d5e3608cc486ab016c48f432390521622190c2771c350ba606a929685b706445e542d9817e0f6205ac07f01690b0e35582c285830e3474842b38d8a050a0acc389070a0562125ce97079e42820dbc513070606da124c0cb1251090e3038605160908fe3068d268477317432a8b12836f1a6c0db88630d8e19e483f41b78fda06da10ac0bf243508461da81d783ae1b2474d420b8d262062104c6c1041209248cb82f9017e32e20f4c2151c25079e31995bc83a71e9429c83b51391070e0e081c309e107366b18d45076a330a0dbce5d107905be25c949480c71b140a1816f056e018c360856d03ce0c4c8fb85951fea4aec0cb86632cde057c437419784323c547908bef02824f7a031c6c5028605bc0f381d30b2a17648fb8117083e06dc0f481cd00c61b141bc85d90216065c28b83d509bd065e939886d0f66218c3f68197096612444fb8a2d14b229120cbc20b24e621a441786a30fb6236c60d8c1317ee387c60c40638d8a050c0e6816f03ce47dc20f811703a616542ec81e9036e0adc1bc810b1faa08fc7ea9445072a0de4085814f0a8e402ca4f847d200a10b401b83e507d214b429883dd2d3231b436388630fda20dc10886e115a22b2c2b285e30bce183c03c82350ce207cc1468c67258a018c0619627032e1b1c43687b310c620dc3f682110dc229545688acb06c20d5c2b285e304ee18849964211847612dc6b48601169d07360b781e723ee107c08b86c50286074c2ca85d903d20734ab0821104861b140db84de84870c4c3628143200a145cac1815f04160c1c30794732b7908460b781e70d8a050c0e985d90b2a47dc20f811703d20734ab081b7042108fe36388630fda2a446e784b684231b140a18fd502160c4c0af84df200a145c1f29583060e0ba4a3995d926a63eec1ee93dd0fda1ffc5c58d491fc6353a0f4c37902de06dc15b86c5028642245dd8efb0d42219461e81e924e61c6410841e9987a07a2118d5550ce108461188d2516920ebc59985ff16b907a67628b772939079e36281b709c5074e2b98571062647dc20f81170cc607b43d141cd884219a49f641b7836e546c0db95ad0246046c09e8cf30d8a165458f88df2926209c2ec41b782de0adc0f381e903a649cc43687b3039a05bc1cb8379065a33cc3628143036e573c0f88ee927b2145c440927310d220bc35182110b46293a108d27310d21f2c1978210836f074c0e6816f065a0de46798093163649cc43687b310c2462c43487cb049624f47cf8a590a2e06c4af18b350aba11741ed8071036e269a0f4c6c50bb107360b781d3065a33cc939886d0f6621a43e5837903d2573c0f8823f147e29144c481cd149908fe9398861231621a43e588630f360de411f8211945a261c51a81cd144d07c60b981f120ee12aa0f4d27310d21f2c36285d906f2092c1088243065e211c30781e88497092c3068b091622268c0e68b028497316c62c8c43039a2702121d27310c2462c43487cb10c61e6c1bc8211047f0cbc49e88470a2e183c22f956f2b7908461088af515f226840e68aee8423183451441f19a7211820f4d3ed030219c4aaa94fa83a7074ca8d816f065a074cad6812302361b140a18595056e1a3458f81ed015e59bca6f41d382de0adc0e981e78d8215b462941d382de) (q (ReplayFast.packedGroup 6 0xfee1fd85cb1af50dd65428ea502863dcc0fd8375177e0a641098e9f0dc21fe4b338925252258442c2889904d90dd61ba86cb0b9235ec1fdc2131d3e1fe47b99667052e346a1bacea5150a1db4136821300b2598c2e68d7b0ff23dcc207966684273a9454283751af61fe47b99667117e0c5435d8513177e17541fd884b1092215441b918b0f66084ca32907704da3fbc19384690ade13ec6f345138ff23dccb3388bf06ea35ec7528a850b9e1b2c0fd840f0a2609b428d8fee87f73a945428dbd218e153413643758ff23dcc7528a85052e599c93088bf0b9a0c5415285cb0d9607ec84983751eca09b42ba83fa917f598c0a18fef117b3e4c52c4109997a244c65492ef021122e654e83b5158d195e632899a839f040c0e745e58cae17943294667865e199a37bc6d31f3917e635b86f70df206bca1785d50aea36ac2fc85e3127607bc8f748ad8842121426b83a091530334996489d8b260e8244ac69b0b92202458d9274851316cc1449466911313fc750488786ba10443c3931d011121f625c83a680073e540018f8690f701e49b6471b8e3644c243cd14b1db20f448a048758c460f8a433cf311ea238a4a8c8f4e908b181c8a642e38d5e0b8c443884490cb211c42fc32f15dd214e1a290c8907f0b2c031483b854a4302414c3371e95209e18b930a904b3e4c9fe480187a220022e1c5c3191e0a645874819852e2d7a40bc5ff1d71202636392731011202e6838c55065e3012404c6a519f5201e074897e900328bc03947ef99aa33ac6838c55180a147478647db94762a7c56b8f0d14a51e9e3d38c208f97173c0a147c999f2341c30f8cfe8f4b018403d843d0e711e8e72381551ed51e760a186d102861a842e682828d4326dc35047198d6e397c38c8de68f070c549f9477f8356388a3becb37212234ca3afc6a329390b669a982d923b5106e34e860d10421e2441e94b5083609823aac2351df91d4620a91ab00d51cde05580a906851c6e1e8912e8e3306ac74447158b625122064c0c91b4107a6a3981e905c91bfe21a840923611bc61e68b948ddf1ed418246ed8e921ef42648443135a0dea36ec04100e65944066905c834306840d18de6854f0a9c14f8299160d0a9e5a5829718dd09f6a12827d054d1b262ab93a50a05192e3258fad18f1199e14b86668bf317e48e38daa8d4347ec48a8ef48d0f3b2474846838d6e21fa340c7070cd650948fd4227a1563b8c11390d88cf3007c696467585e2256443f465fa3aa394a32cc0a927591956055936a8c970a7c7db46499f4257548fd46479ea238a41e78f4e8c8b3d4471483d11ea518f602d80611da118e62238445227d18967df8e45079e3ef2310ce371f5d1816a0994490ded092e125909e8bf7113c32b45efaab23cf418d8f22894f1a3c25345e388b64b9a2e9d0cd0886434a2e1c297241116762ce91f08a1f29a434f870f10ea1fcc54f909b14f908c6b0983c9289208c2286cad714760cbc5294135826a1212259c4db09ae12cc35d82b705a607f40ff8e19004d0a0615b86bb0a1e0a0415b850c84171a3410545bd9b263bd22dbd53129a647ea102cef9040a0f441e9916287eb1afc2c683f48b47378c34c4243848636d22c5ccfd1349162638395550a8915de2b795491d5616540198efa869b278c4ec89d3069a27922b8c3f31ecd15a63568f5f1112387a234c56f08d1153e719888b0dd9153630784998ade12620bdc6070c3205ea0e3c60702f752048a6413d8ade153435d953b0a1251cc172817b027a071c844454d8d7600c4172912a8a7f15d446b8ee0841f083c10e453799e210c2107cb89041d13ee5f784fb18990fd61cf84b9072e202a11cc91d02862604495966f065e08e4484435383c20d4a1eac6c107e902be26b9493005a0adc05980b1015e00ac35d83d52a7614f4b018ef48a6707ec32745318d7617340af82b28a5b04cc62b42b3856e0acc418451b8eda0fcc66e4513950a3a943708d7b0d56503c40f88e923165154900860f0c3e145c2b4826c8a1f0adc256850d85a618dc284d53b2446519c18580bb028d12d631b82d289670adc35d84e105030a0408d84bb242e54ea256c93905030a04a9888792a750a0618583090502388a024c8d30909000e001804904b23ea2255c6bb094f1a4c34b963887570e1c1d544958c0611ac2a688530cbd11fe8e3907d085d11a61f98da488cf42b485783d1156911869f58499038e576465281a9092910365dc8dd887f70fcc8f394cb1dd6008494743f59e4203dca9d40b9817241121eac2b7005602bcb378cec86a7534ca3886708567488c18640a7acde16b405340f5817602f432c406f817e0a2c70340598d8a01bc02c80f505660d4c35486c710da1ecc1fd8ad486a70164362806f14450ace36283d480b3016400c83f50aea1b14037835305660b745d7888086a749cc43687b301ea282c1a99271143d016600c83f50aea1b1403780590932183c16e884687f70b7493843f581ea160436285d286a71b1403782dc81eb0fd432d86c500de006402c83fb212208d42068461046a00642ba85970d8a01bc1a980f508561b1c431879b08ce4604580860b03f651e2233c87b1f0a2baa1a9c0190bba49cc431886110da462c3d9846727fa0acc19889031cb609ac1a98447031e18a406987a9052e23dc47c873e88cf1b4c1bf8f8513d5) (ReplayFast.packedGroup 6 0x5682b8075019243441d280a9002a1c7c3cc401180ea018406490d108720e94061826b01ae1f8440e80a306fa066486486cb206d000602e90cd00c2434c1d280c921a2036c06c90c120ae0004867807b00224354135865d05d10046867835f01b2415c06d90c11d46018406490d121a610e41d280c30c1e004486594c1080e11c41a587e304d21f44864958d279a40da008c0410dfe10243f287e3069608ac3dd87d104ca0e442be920a8003036482b818f01b6430403080c921a210e41d280c3000211c423b80d7080e196c86a80e1217609946d080110f820272070c56b0d1616bc764401181b6430403080c3015a00441ad92992196494c02880e0813b0e9406490d101b6430406b90d50872030c238840729ca11dc32d80d920ae063c75180ad01520eec42d84c90b2e40043458b2f21761b94918880f0a4e13a4a9e83fd0d3200cc35f814c8003036482b8ea300c203248688439074a030c3f0836d00010176869805d0df2433c04e8f3106db036c860826b04ca435485d8fcb170d0276869805d0df2433c1d2809d0e5a1ccc39187e90a9a430406f90571d4647643fc81571f310276869805d1d461be4867809d074a030c1b690c101be415c28d8f9902ae4d348ec436d86da09ac13290d5217615ac203828f10a1146e06490d108720e9406180ad0ff21c9c3f4851a8ff30e9405488ad23b11be606490d108720e9405487f90fca1f8c39187d10e561be486080db01be3cc482b8ea3081624148ec8f99115b053c424ce231a1d1be606490d104d209ac86490d50df20c1427484ef1e4a40da3fcc3a50192434406184710816102479890cb01b64304135884880bb032486890d3074a017479880db01b23a8c86087f901ae153486a90cf013e1bfc86547f99d46016c82b80c921a210e41d280c30fc20006000837d029e343ca8f90368003016c3f287e10e46005400080728a9b0e9406490d101ae5a7c86a405d819243448698439074a030c05680750a9a400402e8199103a1f8428dc471082a146a2a6c075019243448698439018602b405580a50a9a415cb638ea32182016c3fc837d014640dc79990c89093027c86a47f9874a032486880c30fc211c406b841521aa1be604f90ca84933a8c01d90c1019243441d280ab0492094437c8b868a9b01d406490d121a610e42a6801500b63a8a2a6c3a50192434406187e108e2102c289d1c7219d0e961d280ad0a26146e99c90ca8a27032486884c587a63a8a1d2c0c91189038e2f683ad2d3230e4a7f40e186ce15ac1ff83a5217617742c981d5210d032606180e301ba03848608f3120ae3a8c03a803b00b6146c86a854d019208ac0399087109219a426290cd297e144c2c989430e56176c85d88ad04ca433c21e9298898b146c148c71521a903262a6851b21aa3a8c070905701ba3cc407190c108ba030c05680ab0e3e1c8439187b50e561fe442482911f3222fc86980c9013e432c33485b105be501c3298359219e1774208843f07c50326751805b297e174c02a80c92176131497b9086917f3a8c01d85550e2a52fc02a8669090a101c315808b210e09442c9848d891a42ea44ccfcb217522362c081328ff3153428d90d51d46038482b80dd1e62038c860845d018621241488f990e2a1fe2148c7250ed61c84395871f00b638047018971262e2414b1081bd03763cdc8438511052242ec7e592ab00d2433a424c18f031a434c95290c88ff34334392876b0a9a146c86a8ea300b6038482b80dd1e62038c86080c301521fe42e992a525ae43223fcc71f00ea3c0c86492a521a61bb4800870d82be388a2a6cea301c2415c054870c8a373a8c06e8f310076038482b80c30a361fe48698849297e15340398855829e343c0ab8e311f31153642490cd088a1fe486980e3218209ac751805b01ba3cc403a80e120ae030c38f854d103a062481b48498ff2434c2aa851b2196038c860826b01ba3cc405680a928260f0c4ac91c7194a165c1ac84e9219e1b94220841107c21f5c3ec88110e6618b414c93b68ff3146c07190c104d63a8c02d80dd1e6201d40709057018602a4223818f12d64a6440e87230e561d943cc94bf0ff221247cc9317052e06ea424c0e120ae063c06e8f311d46111c07190c10a36016c4b5872301521e64a5f8b872346584c1b782c9239d1fe607080ad0152053c9ae8d0e8f333a8c82b876da3b21c360a78d0f0b0b055c2c246f9a3b642ea2a6c71f01c643041358ea300b60374798807501c2415c061854d1e062074864818b0d973ccc800454d815202ac05284450882433486794eb09fe11e43ad451ba70a433422280e3218209ac751805b01ba3cc403a80e120ae030c2a692990e56146a2c2ce231f31153607090570312062c81b84fd2001146e5c385138b26015c66f83a512d2101c4828f9889f7415c7518d0f02ae4c6c7cc44698d6e3bd49b486f887b30ca43cc89e086eb1aec15b83150e1a43ba136cf691155084e35983310c32400a0fbcf73042607dc36580592cc6144c5df8ea5150a13ec1ba8fef1d3e1fe423483d904da187c2e68d7a8a2713ec30783751fde3a9454286190c2635ec697826c89f71fe41ba8fef04263a7c72d8f7308d322343d983751fde084c0ee8e9e87f7134c03141f786ea3fbc1098e9f1d4a2a143fc83fb2cc600642b781f72ccd0dd60a183750d96))) (q (ReplayFast.packedGroup 6 0x102ca7d90ce8117000405680a901561dc406f8f312182038404e872d015202ac05687711e623a8c01d806d0192434406193a31b2a022c86590cf080e53ea04ec09d1f3202a405580ad0ee23cc47518001074a1c8c8ec815300ba400204ec0010592037c5c3406d8026000434b85030cb2000202ec101002d004e00083a501924344061806d20ae029400990cb1d46027436e80410e3e1c8439287590e561dac051903712aa498c0de8f310a8e036c3ad90c109d20d3c0bb90c901e20172051c01321960e94064806d013a3a8c36e871f0f6a000486880a9020a463c49780a281cb04c4505401380263a8a052c18d0316432402ec11f200100564ef9036802701b482b80a52002062c04e805b0002032486880c3116e433421b801501b6430402e87231b4242ec0f780e500f601dc8679037020a004a072c00100da415c45b90cd002a036c860805b014a40040c580c921a210dc061809d00ba1c8c6d090bb0d2e0394864803921aa0eb423686da80bb00041d280c300e62e1c01e805c81cb01b482b88b7219a005406d90c10192434421b80a52002062c04e805b074a0d3c7818765170e06fc2c9854702663292052c0010152040415b814c813b01b400086950d2202a40a78e1d1a1d01b600086950d2202a4751806d219602740a78e1d2002054c2ab8f99097e138204ec0a5015a02ac44890c101521dc47988ea3074a027443940e184b2094484390bb03ca0912036c0ad015602a43b88f311d460324868894501c240dc05480ab015a1dc479880c921a2105403a8ea300b6029444890c100021a5434883a5029e3874800815303223e6408c90d506724324134806d04b20b24843406d8192434420a83a500ea016c08c90d500021a440548695029e3874800803b00da2f14866969f219d038605480ab015a1dc479880c921a21054052889121823a8c04e88510e521ed42ab875b05d6028e27480a2813b0004348869701560272051c305219d02761289609217502560f7824480bb0b247cc4011911a0e42000c09d1e62004486680011d46005402e9057074a030c04a91d9029e4bea04ac03b2519017605280ad000202ac00890cd013a005482b88911e62032486884070816105404a90ce802b3cc4751803b0192434421b83a5018606c400a80e500ba1cb43ae87690fca0a348ec871f128a432c05184712096101c20580d7a06e581c86740a380ea0324868843700c2030c70085470a961d6c27480a30816106486784ff206e06240dd8179103a0cacb1f40a38186022204ec01100020e9406180db01b23a8c02e809d219601440518b8700e600f47cc84bf1a8d028e06490d10002004486680d900ba02748658437074a030c38f87270fd2035c2398477080e151c02880d920ae036c86080c921a210dc03083a50186028c86480e121aa06d486780e31fed06d613587bd00c20f74afd93c1042e165c0da95870a5a038e2c98b8681c31bd465240d78f7a000400880d900ba0274865905701b6430475180c921a2433421b8061074a196c32e90d501464324995859718724ae425c9401219d028e1a789211e05027606c905701b6430475180c921a2433421b8061074a030c05680ab00824ecc03985970e3e1c9c39187b50fd2027432d865d21aa4cac32990c90bba0634b55920b217617b4867409d8192434406c905701b6430421b8061074a030cae88477219e151c175903700ee062478180391b42432486a80e32175017682b88551d45004605680011646504a000c0ad000200448668715079237dc8e74011815202ac05680c921a2434c2a490570ee23cc406f8011219e01742038415012b432c1b38975170d017600890cf015202ac05680c921a2152482b87711e6201d4751805b01be430421c83a500ba0964128908721763f2c12690d50bba09ac32e811912ca148499487e680bb02a405580ad019243442a490570ee23cc4751803b00b6037c8608439074a030c428872d0e661f043f48b8708e6196c14a924f0a3e223c1df90cb0b2e0252008c0c921a2152482b80df218202a405580ad0ee23cc47518439074a0d7c20580111b2a1cb439487c10f6a570428c83e080230324868840b074a030c055825904a2421c85d824d0bba0f8c3da87e1053211ca000d0d300ba43340008f31013a415c06f80110492433a008cea301be430400880c921a210e41d280c3014611c43f18b870e56214412888988147037c8608ea300ea018406490d108720e9406180ad0152101c20a80a3219642ec1b3826507fe177406b878124a61e14391929929de47640ca9001029e40dc07f814681af0d9c0ea8975210d027603a80610192434421c80c3031e027439c80151d45027604e8ea28147101c20a856b06ce432a04ec18f0022183c06490d108720e9406180ad1c02380c00a87e5101a11c4203840b082e106420a90cf21960d9ca7d856b09d209cc29385250d5a252200ac1b1074a02a406b401180c203248688439074a030c86a80112182037c82b8ea3002a433c1af840b08e20d2c3f287e3013a1f4443a4015a1aa00448608ea301be415c03083a50192434405480150146220c3f280d78e461db2051c0112182037c82b818f1d4603248688439074a030c056861b0c3a1d44865809d0fca20342388527080e13a4a7d409d874a02a43e08723252a4764800814f0b09) (q (ReplayFast.packedGroup 6 0x1cac5c380c91e62014415585c9074d032601d8f99120a4dbc82b4095808243441b282df21aa0f0c05f80010cb61974097406d880e102c1d180511e610106865854721a2011c7518513007f594495686fe8077010404a803b219612fc1b2847f2b3100ee000803f1d460254798803b018a01d402d804100da43442ad85550896415c869818f0192433c21f835d0822221c81b807f01c21f6439980d70e7d038607c90cf07c213a40c140d795b2098c14780c12d2a4302047c7150aaa011c8d1961306de55dca6a808e8193471c020408f804a214a036c0411d46023c21a85128083000401f8ea30a8e011c866804121a2231421b80d1011e432c25f80c9080e11c43f2872300d9032604790cb01a200fc2a3804700024ef4acc8f3106ce4764867872708164992020d0cd007e15548698041219612fc064815f09ba40042648105113a00a454f40c9897e015401f855521a6011c73284f7024a108481b80fd219e13bc4c84041807e156c82b855521a6063c75180cd0ba643340308547008e0f3c02080730e3e1c9439186ed0ed640040df80f702be575c0a3877f114626bc864873906662742047c03f0a8e011c0474089818a011c8ec80890e4a434c3b58db0817742ec79b90c0816b435413590c0813b4764062928c812b000491c408981aa011c01d91d90e421c94395876b01124a2c825840701ad023eb2887270fd2023c8d84039800200e413490d50afe4322047c001080e0272036d1d924723cc201fc06d007e415c0b384e0807f038401f90cb011e02d426294bf01760254868408f807e432c0008407011e3cc420a811921a102d6023898b02be40040708a5b1d46033401f90cb019202d452b40c9808e1adc09985810b9654cc302835b219902d601f90cb016a0d6c06440b580da138408e80471d4600fc8658041019a01cc39087b90e3e1ed40fb810b071e124425887eb0fea03c486691c7219e053481b80b502ba556c21f86f282bb4334869941302fe473a0a6c7b50e9248cc3c386b52b6903c603684e1008e3a8c01f90cb00820334039871f0f6a038437690d32cfa13a449a9563219e0bac1f790370cc601dc07881d106a904be15590c0823300042038411242219545ec90ce81c301b426f40bb807e432c00084c5297e469c868403f80da000426f80bb023200fc2e791b2807f00fc08c839501761084036800109be038402a85cf0d9e163424582f1239a0ae415493ef0a09046603684df1afa1b3c16392ba817700fc203806d09c2059c82b815f2002062c75180cd09be02ec86690d1118a10dc4b784c921a604646be813306d20dac1b3967d219e13a42838461126a06a43da85430fc2116c23990d51d0614a208cd0cd21a210dc06684df008e173c53385930b961b3c843960f0e3e1c8439187bd0f6a1cac08c90cf280248ac798411986be1e94afd893507c6098c30d84e90bba43542a09616807f3a8c03684e102ce415c066815f2002137c05d90cd00c201541bc81f70216011c701959907420d641b390cf00f610f408c90d1118a25bc26484cd098e173c0f584b70fd61ff444e86cf210e4e4401f960f055e1c7c39091470f7a1ed40ec885b0e0a159407884f507cd04662e78484820b109c7988421219e10f41af81050782165c071c5d90bae19bc07141059d46031401d84070e121efa070c06d0cf2137c367858d01f502ee02a806d258202eca22856d01f61ae426f40bb817601549608365074600041fd92392cda172c2e483f7107502ee1b280b3078501b603690d101c2101c05d40e180da434425f90cb098a12a40238ea30082594439087b91bda0e3c064d0cd06ba144a05dc4bf2196000404ec415011e3cc2036c00100da12fc04e933f090e5364866844f21a64f64a5f8a5b2ab6132477a900102be139204ec06d00021124243406d880e12a425f81210392432c751800120ae01b4a5f844b0916139404ac5cd2c2501b60668041008e01cc39087b91bda0e3c86683592345011e0369057029e011c97f90d0808f01b482b814f000207140369057033e40040238ea302a649ac7cc4047808e432c04e80bd26720254800806d20ae02740d190d308ba433446284c914b50276036809d20ad028e13f845525dd02760a78001038902560369057029e00048de4047898a011c0a7806d2726415a023cea31e62430404a87bb1d4643047988047012b105439687d30fca2144315922104a2421c86a90bb03c63f2c1428247219e1774b624047a1823a8c20a804700ea01b482b87c1170e08ac04a8f9900a6027405190cd02ba016c80080bb02320a4205dc12f14b5028e7cc814f1bda12a4092409d9f32016c01980e701ee03e480090370322046486a82df219a0d6c21b83bd1bda223c1c886b10ace1694759882a812b01b482b815320020254866805d002e00cc08191cf078d02561ad83910b0218dc00b408b802e4002036cea302ae3e6403680bb00020b441518b8680db055c7cc814f03622122009c4bf1b0500060548001011602740368f311d46036c860801321a6022c82b80c921a20e9406180a3012a42ea051c05b031e152421c807904ca48c4174876b0ecd025600080ab012902760a782b709f501b600990d30116415c06490d10a9210e41d280c300da11c43f1872b011200ec751406d8192434420a90cb00da032486880ad080e) (ReplayFast.packedGroup 6 0x63c03d8047017648f2041c4c90105022607690372d36029475180ed206e033402d8007219e00e421f818f00f6011c9c290cd01120ed407088a925321cf42a3851d0fa2204449a8407090a196c334862d21a90226076903701c2001c867835f1d46033402d8039087e063c03d804711521e9494c873f0a8e1f043e88813078224d41f3852b080e187c044848481c3069403f800104c6030422790d504d60382076cea3019a00ec7cc805b000e433c01c843f031e01ec02384ef2b7e48d43ac873b0eca098c073c1bb052603869c490c0814b029481b807f01c206947518007219e00e421f818f00763e64023800100b600f406680730e3e1c943de87b500d21dac13181bd0182113c22590d5219a0d7cae095fb0a32188c1f340e1807200ec7cc804720023a8c01e80cd00e61c7c3768082814b00e400390cf00763e64277809593be3a8a041d3852199010696890d08073434c0208039118a00e48698041297e434c22685550002121c2458407000e433c02090cd06be10f401d8f99084e3cc448287290f6a0f8c003866f0cd22e1c4a194bc8073434c01d8f99008e00040418ea3007a033403987210e5600e42268555090e101c21380948073011c01d8f9921a63a8c01e80cd00e61c9c3f4871f0eb21d243918083000e433c02090cd087a018403d90d100123cc402880a5200203a40c58137103a00e40d481af206e432419a9308814b434c04180091e62014403e90d114b601048668007219e10f41af804700763e64751803d019a01cc38f87bd077a1ac439387e90e46018403d80011c02380c0d68039031202940c69037219203fca0a857f0606435495d8599006e074438080ed01de4c3c24d403980fa001c867843d06be1ef41de806100f6000440e826300720304860845b21aa186c07e84728107020c05dc0cd1d45020e00390cf0082433421e835f219602ec041872100763e640258047019301cc75140bba196001c86780470a8e1554868809d807e3a8a041c7b90fa200ec7cc804b000e433c000808521a21134243840701060f82042c7b90fa210241828083872213a42c081330a7501060d880010076020c45b845707860dbc04284c10081021622b83c306de504c000803b0106434445b90cb000e021404885cb098a04ca048cbf90a75021601d88b709be13949fd91d702d9020e22b855509160f0ca09909700d7173426f4007a38e020c798806b20ae00ec7cc8009000e432c02580470192101c75194bf0139020e070806b20ae024421190d100763e6400390cb008e021481b807701d6062407880bb01ce020c0008263018206bc864827704e643542f68f91048d03c621b806101aa012c78b4085810a02ee048842321a201ac82b80d5008e02ea073c09108464344035905701aa011c22980bba1a602ec0c78549037902ee023800721961da439180f880d703c4798806b0892108c6ba406ba1a20384023800721963a8cb2887270fd21c7c3de872301a2016c0788f31000201ac0739001002e058c05d819f0296007c81b8077020a06540c990d32192114c1d8833f1299041621b80072196020c000873904c6030422a90d50c3609ac37890c101fb101c15640e7886e022c023800721963a8cb28871f0e921c8c068805b00020dec869855705d60ec481b826300ee064439c408b80763e6407380e9011503e6b288ea281e3001c07891c7297d03c601d80071f323a8c865804b008e027420380f081c3471c86640a386f613243a987c726c5001e0038f310146002205dc0ff002d028e8e380f88123000404840898cd24352042c4ff1a29005601d8f99033e069400a905680cf379481b40098012430475180bb010a015c01d8f9901c203ac81b80e92002011c2c9806710e60944246406780ae01fc462836518520f1ca8f941509720d1a004c0bb00ce03f475180bb010a015c01d8f9901c203ac81b807f01d2400400480e700ce43440658043008e000404e91d9080e102c39190cf06ce254c44481e321a642ec21c808920ae028c4a390d52192066c43d408580ce2e1c0428ea30176019c023887301fb23141b29053078502160428001170e515c68240e1a1a2032c01d8f990086011c75180e1219e4b6c94540e19d464344065803b1f32010c0428047238e43349498800817743448658047128a3a8a033c65b21a2032c01d8f990086011c75189452196019c8ec809d0e3e1c9c203840b0eb21fa48678083238e433421b84770a8e038486982eb2c0a40dc27495bf0176415a070c0cb086e11dc02388830dda415c800801701fe0382033d0d1008e3a8c4a290cb0cb6032c46291c706ca433c87f928b08161ccc3f484750a8e51142da85ab0b9a0d9426f84e50972019c34c40078002001a07cc449084203246ba90568113152404440bb80763e64075871f0e421d6439580bb02ed03c675180472196251486884491ae902ee00081950326434c8648453116a1e7c05d40e1819600ec7cc903701d6010c02384630e863a8a06bc001267e5364ad940c99d46033406487250ed611240008487008e151c2aa81bd031e434a064c0cd00763e6401e8449008e000403994bf09120d9c4ba84ea812b2414798406d81a64b5a020d0d100820d948e390cf00da0f0c22b90d300f60b7c86a80bf288a165c75180d100b6151c0008c29012a0c848dc90c90fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac9f640859eae3b32041c32f0d46211c3638f9f110221b40d885170f66172477b808314b22cec30f8b38810717fc3068a0080e72bfc5be832f162d01ae23e85930b9210c4027900a80cf10b46c3806181b655e202ec20d00010106a22804514a62b5c4ce8a69140a28ec14b8071065e3b0caab8edc803751141cf9539006215cc2ec84b909ca1a6400d82f505ee07cc020866f008f075c022ca9f076a29a2020c0410d923d9c2ae856b0a2e19c414687da8083010465e92fd16f6143411340418aba4ec413c8363133a010428687a28083055c0a8850d1cc500fe0a18dde807742642cf84d10f89005ead88ed8802b2d0c634803f002a2edc60b832903ee1b6401d8d510d3a005c7cb403f802e00545db8c1706521b640fb8d590d363e5a01dc015176e305c19486d903ee0a5c01d85cf1aae50dcb0883510ce608d411b87af1aaa1e4cb2395472b5d00ee00a8bb7182e0ca46ad86af200658443078235046e56f46aa40178c16181c6a88d57002e173c6ac40178c0e355c3068d090c0235543058d51002a2edc3548297176e305c194961106a20f6411a87ab03ce56f48c58d5b0c1e1ba200acc17002a253c4a881f70db2005c6ab8607053600ec6ac869b293a200cae79677192250143528967065610ecacf96188077005c6ab829b0c0e1b640fb8315054a3814a1b883d064e0cbc4258d5b1fe653da00bc6d9002e07dc2e785cd1aa2354c01cc5610701005e6ac8143117a356a00ac1f70daa180400b8015182e173c2e68d51081e354a00acc17129e07dc6ab8039002a356201cc29b046e180436a869b109e2174371878b293a200ca0286150c2e497c41a878d0cf619fc4b385e704be0c94022954a802f35643af81431ab500566ab829b046e1774152837480230cbc30986ad2005002614b83312005001e2978f4305161bea000c00721a2004400b83c306de0f2400a800920ae00ec000855b091613040354007800e433c00a90cb06ba00ec7cc8ea3007a011c06883d32ca200fc20495330e3e1c842a385810f6a0214099830505ae434a00bc01521963a8c0088007219e011c225845721a2434c1e99651007e296c38f85190ddd0056008836507860b7ca22800920ae022c00a805d02c632fc25391ce802b004422b90d31d464e1486880d121aa10cc2cb805b000e433c03d80472002066400a90c10cba09ac19094a92476432437282d51065005686a801108ae434c75180d10b2e016c0049057000e433c03d936f21920c8432d90528023002482b80110076000400b81630056040c0808108802340048668007219e00ec7cc80471d4600f401c801100825702008c039002200ec7cc8ea3007a005480080e9000e433c866835f087a0184004905700f6011c462855b020e435403390d303320dec9a0874b0ea607443e887c707c60f042ee94bd0c4648f4067902b2181019e0049057008e000404191b5084e022479880c51266019a01cc0111d4600548008007219e433421e800920ae132486981a30aae00e446283b5236a1cd4ab4865b09d21b940838089126a435411e87d68073002482b8557034600ec7cc803d000e433c866835f087a011c01c90d101a201cc38f87270f7a1ed43f495fb126a0f8c0478472807343340049057000e433c0238735007213a421389351e621f4c39191d8802300ec7cc8ea3007a005480080e9000e433c866835f087a002482b8047219652fc05190d30346155c04a90d10e6a55a427489350fa61eec00840958012415c0d18007219e10f4023965101a21c7c39393b30f6a1fa490583052ba2023e30884e923c6435201cc00920ae0004041401580763e6480080e9000e433c866843d0012415c0238001080e00548688039219652fc051808321a501063e187c723a21c9c04b95448073400400a90d1080e433401c80411e61020e2ac94d880833a8c062803b1f3203a400390cf087a002482b807b008e00042ad848529b2035c8698199011248f201cc041002b101c00390cf0012415c20584091e6241548654009802a0024798803921960144000808c8073005401c90d10a92001c867804701390056041808f219a52fc00a408f811e001c04c4015802a00ec7cc80832196012c01c818f000e433c02380bb0f4a1c8c064408f811e001c867808321960d7401c803b1f3240dc27795bf0ec61f643c383830129023e01d8f990106432c0258039000e433c02380a5206e03ac277808f021d029605d80a5016a4002060c411045d02d600a803b1f32020c865804b000e433c01c843f031e145c03d80471d46016c39c8723030a01cc28094bf0946468a052c01500763e6400390cf007210fc0c7807b008e03a491e84c9219a02668d1803306de26aa047c59b2b7d00567518083000e0054a5f844b079216c42da90d5277224ec13b827121920eb485d40158106098c01d90cb007206c40008099219a112c8d1802f018200540b6808f090e3c442704099808e00ec7cc804b013201cc38f8263000e433c21f800127661bb42cb9001014a430400a80b5089e19b42fd85e5026502d686a861b0112299a00ac007219e0694ae48014814b0004134826504d6432485d90d50102499a044c66f0cd202d2041c039031e00ec7cc804701124004041953f0e9a1da405282630132039a052c03901124004041803b1f3203a400390cf087e) (ReplayFast.packedGroup 6 0x3fc407f9550816b053c114910f02d2059400c8fb520220b54b4740b18a8e01040238067009a053c031859300d2022404786690cde02c42e480b528e6227c2c3961f0626019205ac05b21c6416c86290e9031e09ac9e08765037e587c14b93b51e6902c602d916122c6447483d916501a6063c13593c10eca06fc1a7914f226648dc4b04089808e006c3ef4069808e006c3ef80411d0e019c778818f008e018c2c98ee70b92006c32d85471dda022403d80690cde19ac845849328e23bbc7798ebb1c5e2eac75480cb04e202d2034c06701123bb403185931dce3bc40208e870cb6151c76180d301623bbc3388409051211d475487e100be099c03440b1808e018c77680411d0e019c77885931dce01340a7854700c3063cb0f8e2f01820b44725404d8b9e138c022c5c900ce01042ae96130cde01140268061059a035c2c981d680c34f9c000404d8b92019c020855d2c260114337866900363cec02394730b0e018425f804d059a01967a8913b0c7a41c489f90f9221e44cc21f818f0e6101862e7804100ce172405884d9008e006c032806100c6164c44f80d1098101962e7804100ce17240588047003620fc030cac9040640245678ad7012e0b0a022c061008a019406bc2cb2b59019616680458b92019403084d9008a018c44f8f7701a31a3c34b84a10a1101162e785c9008a2b22058c55d0cd226f437e86bf1f4101960308067008213642ae866f0cd2006c79d85c90b9e019418c8b8701622b2406884bb01ae1bf44718001143608345ed40d78b92173c2c786c3236d03462e4804100ce173c26584d90632011c00d84c10d1e474c4de952f01a102c6032801b0031019603080670082157433780650b2a1a4c49b8b8680cb07fc03084d900ca0b4426082cb094d019603080670082157433785c90b9e01947378595163e046c013406180ce010426c855d0cde11742e485cf008e006c1bc859300c6019405880e306320fd403040d1939e243c1a689d681630e7c03380410aba17242e785930cde019425c83970b1a136405880d1097e164c3b740d18d3224b4ae340b1863222843974097959e2ab41ef8a7c80c32dec030408f80ce01042ae406ba10a0d3c8ad40678b9e050c00d85890b92155433880f51f610196058802d043a00bc05983c300c625f44af8211127d018653e8acf153e090455640478f96173c03580411dee1724a09847d00360194030808d00ce48e4011839d08a659ac2028d6f09c6018c20f8c6d09963c646fc87c9008e2ec2032c06b1e3e0e64020847d1dee006c1f484e30b9210b4229858d1ade0d9cb4c8517293e023c3388fdb25d201941ce8c210e221b0c82c866323ed023e14680630fb501ae00d806a8083023c2c980970081032611b8666818b08ecae78a548083156c2e781430b9e03142e486710082006c26c8c3d017619c4047859305961c5419e40bb817629a2062c08f0b2617242e7801b01be19acaef870726de155c37e9393112605ac0b18307003240240ba850f151d02ee1378894816b017c389408f8b9e02d42e480631592050c04781c10362006c2ad816b017631b476682310e3502ee3e48d0718aa4f1460240b580c6050c0478f190626059c9f940a59d6a43bc115908c81471aac3588d9a811f4e4c0474099a22e429c1158ed8811f023c2ad8670811f17240a1804180363f6c07a81c48037006c23e808f0ce2010404c83992cb2070c2e784e2813b000c50240998082006c2b78595012f4c1478f408f8082006c2b7847d2ac247d2020c0410ade006c047925501b616541ce808c811f010400d847d0ade5584151801b08fa10b41f98ef70f964ec2020c01b08fa0104047842d07e615bc2ca837927e2173ca3e8ef70b92145c0318ac911f6011454f859d151d023e00d856f008216541ca93f10b9e11f4a3e86710c1e3bdc2e494132cb210942fb8d8728e602a49d884e31b7200c40f785710d1e0fec9ef8ac92a6e2884265804703ae0ed42068b57001231ea023cb2b1a0e002462a4041803611f4a3e8ef70b26479c78f804f2762023200dc04103fe01042b785cf003617240318ac900420b9431a83c9008d01062e785c90082050c04786692b7a29a403181f51012218c43687890f6627c411a8097188632d452c8bf4812f183412e8095852e28fa047c01b0ce2183c2e785c90082050c534880910da1ecc0478a3f14d62964513408f96062194596408b80c629a2020c08b0aaa010400d85c90ade18d41e4808e8083010426c85768083006c045855528fa15bc2ca85cf0b92018c020408b8b9e006c2e4856f0c6a0f24b2c808b0c6619a42ae81c3011e018c2ca804180822b22047c59305960cf2045c5cf003617242b78635079256f49f686710e8e51cca01855b0116023c0c083fd0b2a00d401982cb05a2060c63984e3029e18f40008bcd2272191c5398085193201b431c80751e061d92047c56f003618d4ade93ed0e8e022c93f85c928e6173c1e49659224a023c2c981e319b61f3416587a70a061b0c07f8306811f15bc8928eab09b256f42ca85cf003617240318ac90c6a4fb43a3808b24fe0102045cc4511c61654aa6836708be0e8a044cef1087e3bb200dc01b004204e200dc66b2b7a173c0a185c92cae02242b79659288e018c2ca8ac906ce24c41d187072abe555c26c84bf02de00c400d911e8113)) (q (ReplayFast.packedGroup 6 0x1a1c735848f01f229d47078f1a81f3286c54540f5828603b4073866923f6173c07a815f2d9e047c25a40f581da050c07386691dea23b40b685cd0c9219bc078c2d1170d03b60a185cf0b9a031407640ef94e600041148ece81db050c2e6864901ce19a477a85550cde2e1c27081430cd23bd48fd81af0b9e1adc780895881cf039c074c1430b9a024c19e81430d6e1812073c1430b9e1adc00284bf058e2442071c1c91d0103860478da30e9e29cc8d196130b96337a06fc29700e206e4119877723fd03661ee85230175035e136907681a326c42e785cb13ba276c359820d138a0a7c11687750f1e56bc51840c98c020322067c4db01971734062c31505010026357800880db063403640c186d221f2021c56d03d900f601e80428177142c9c540b5835a57c2006c643001902c634b8196815300d41bb40a387361762050c69d0645025e02b8d468127173c099408f862a209a044c2a52215020e3cd83b680f719cc801406b8d66186419893d080d31b1c43188690f121c5c8be8207218d019e114800080c30fcc69b405b8ab6197a026d077115e1eb2025c6d11d7901066ef832f1939001e0a18007118214bc45389b50d7a526426b84dd0082311c649893b0096172c099804d1e820c5419e404d800e1af446089b50a5e135ca4c88a70082311c649804b0b9604cc49d83150f0650f419e404b800e14bc460949900821af44538c4715510106a4c8007136a2304326804b0a5e3ac4ac984790082210a025c0070a5e229ca6b89af04fa001c29788a71d62230430784d709ba069c28283dd00960b4416685b3170d012e2e5813303560684368952f132a26341d58998800f526429780072b26013402d81430d6e379cad180610cda120c5d381a7009501860a184d7000e14bcac98de7009a16f403085d509ba1adc43f86d1056e04f2030c1a70b8a57ca026c52f0892113c28a404b8a5e11bc2c84007809a324c2978007135e1afc03093ef08be0b3425640438086012c71640619a620ad429789af293234845bf40078286013435f800709ba01842f48c930d321294368953b28ce0b4a030c04d16b2526426e84d7056a1afc00d8b1d19260ee406c8f1f0da24d5c33c953b004216da02dc52f00b50136297804d0a0a14040ce868f10fd0136297804d00b73bd40a1404d8a5e1154026805b01521a0c0a1405ba93214bc65480a11ee23582026c52f2b46050a023c4070051011614f967880830b049d0401b8b9e050c023801b0b9201042e780451592028c53e8acf14d22b5c54f8e1f10561fb441b909b102e2a3c1ee8f6d0ad1011602385c900b6013436a801b0d8a010400c83b9017601147ea80630b921b540fa869b0d8e218c4348789105e0184762883c80c31b54a4e83a91d5e339c14b82611f72387c2098a6e808b0104023801b00320ee4022405b80c601041688e94809b0104026849d00c6164c7bb404d8082011c00d804d07720062026c0470036330461e8e4d008b006c0238b77008a08ea020c047003601340208a790f962d8c0628e4d16ee011604180928083173c0a1804d008a1724023804114da2a24541806715210106023804d0082172402d87f310d649cc90a8aca80b7016c030838314d62974531806787be394440b406194ae29dc1da8a6e80b7016c1d78a7080b717fc1d781b714b9013602285c90b9e011c00d8ac9009a2b3c53e8a69151e2ab404b8383102e43ac41c404d8b9e1f2c56b404180ce0104026805b0cde157202dc05b0b92584c338405b80ce0104334855c809b019c023801b009a10cc20080b50cd21704a19843522dd01362e785c900d22b24026814f008a019c02380410036016c33586690112018403d8cb300d626940478205067a28e4060816502d208a4133820d1cce5a3c725408f8b920a24aa494d280d7164c84494d303ad0186020805b0cd6011c00d9517009a053c2e480670a8e448c776908122d60304058405b80ce01042ae85cf0b9201a4564804d029e011403380470082006c22e8f3b0cde0224030805b00d6448c893912900f632cc060808f28e643141068275221e1ce40b2874d02d240444038fb4811f44a487985e1011d01ae030805b008219bc044801b1e761724033865b00d64204841908500f60304135822b04521cf4828905b1022488ca39907920c61b9c943406b80c2006c79d80690b92173c033804700d645ac1158229216a439c9119159069e17aa035c0610082006c79d80470b9e01a42e4804d029e151c060806b016302c411490e2816351cc88292310ed606fc115834f2162488c8aa406b80b6053c2a3807b045608a405890b721d2488c03585ea816309ac4544061808219bc00d8f3b08ba01a4026814f008a17242e78067008e151c7438ef11de63bb4659808f0bc23aeca3981d70b260184773408f9a7a36cc6b383832c5102260658e8701a63b0a034c067008201a4044808f0cd219bc05a80b10197033c0669068816b02d421f844722d902d68b5844122e102c602380630112023c065866f00d2016c026814f0b92019c0208547016a02c484190e7224e488c8ac818d069e3c0c3b281be816b011c0318089011e032c034804100ce0134334866f003602d40609083031a062c89f9159205e0bbc00c40cb80ea01ecb0f8f5c816b08a405a827522510306020818f032a066c0cc903320f2) (q (ReplayFast.packedGroup 6 0x5f40af88311ae60c3410582870b6e51cc2ca820f21121d5c1f5865329b616f41c680c3174a029404c8271015202cc887903b088a0b6a059c299053e2c4a054d0a30bc244441158ed2802b027c0d88143015e0c5c35b80a9002a02cc15d811702da0b4c05a93488167050c05980bf017a0d0c91f40b3815e050c18b86b7002a172c30280a9025e027c0a780930166164c14140b38b020a945c380b3067a0344886910f0096444c1ad80cd2a66101c20a8ecb1e8902ce24282f123660374173853d1cf6134a00ac0a90a2e050c0578317025e039435b84db03ee024c2ea813301c6042c08e811701d202cc078845d0aa62e1c16493351276123c6fb860f01de287400a40f1854a0cf45c382c9127502ce059830f0bc503a60718093028602bc18b85d5015204bc35b84db12220e846be86950592178c9308b871b5203d2071c093028602bc18b85d50152027c0d880f90f3900560fb801509621fc438b8665053203fc58640a9815e02a40a183171bce04bc049827d01e102a60a18de7013e06c405783170d6e17440b6409f828602bc18b8093013e04cc05485930506050c0578317013e04cc05485930b96296c74580930d6e136c0fb864928e603a43c1810120c2413c08589f10922095478740a9828602bc18b809f0266172c04986b7054a034483281a102ce072c4208cc901d2038c07a81ff015103be0fb85c3092a03bc00a40f982da18dc4b940a9828611a438a80930d6e172c2c787a701521e5a071c143062e024c169879d0d2a16542ea409f828602bc35b84db012603e404f80e30342058c0b38871108233240848119020a21fa08cc143015e0c5c35b84db01261bd4418812f0232025c3ce82d30e22175208cc89d170d04260a180af0d6e136c234810581d2172c073409f813e22dc77a40e381f2050c05783170d6e136c04981050baa039c1d080e324c219d473b4105862e164c8278e770aa641941158e8081f3050c057831701261adc07c8605179a309419e40f9828602bc18b809301f204146128cc9067a16c423441058286172c0a180af062e024c0828143015e0c5c6fd906f1bfa039435b84db03ee042207cc143015e0c5c2e580e50d6e136c0fb8093056e03e46fe906f1bf60414084c603070e1edc00a4105854a170c8324101854e133a07ccbfb184a3ab2072c093153a050c05780e50b96024c55f84db14ce07dc501860b03f6193c54640e5815e03940a183170126299c35b8605054a058445c910f052e280a074c31702c6059c159878281cb024c0a180af062e04bc07285cb01d22b9c02e8b7081d3024c0a180af062e1adc26d82a501ca172c30280e90d3e04bc53381f7020a2e7c07c8100820b0c5c02e83170b96325414b82a5186e0ca4b0896412216095c12a87371e8a49646d14101852e443a07ccbd5076a2f02074c1cd054e443a072c143015e024c53384db03ee34d407280e9020203e45a58d5d08063592080cd891b22100c5aa40f996d2124407c8297020214cc6e5410189223e0c5e79641186103e65b58f8316e503a604981430baa19042fc40e598de31e458a8fe70a66323a068ca6705324652057c0af26160342071cf650f39034607180af028604042e5813301a2024c4c381c901ca195c2358989130a0ca493d80ec81cb04bc0008e81045203e483240e3815e050c08085cb026603a406880711cc2038c0dc80e5131d03be1c380ee82030414080403b84ea00ea082c0af028619240498105058a0a0a082c143015e192404982a509c22e1c04981430d6e164c0fe81ff0b1e1a6424f84a107da47342ef8e270b7902be0498143062a02bc08785cb054a04649f940af89c2050c04985d5056e0c54057810902860adc18a86b7012617541ab91fb068202bc77a813319be18dc780934b1bd605144ac833c81a3024c0a180d1020a04c418a8c89138a04cc03882a5161a0a6475e413182861b440688993020a04cc0388b9901d239840988c76825f1a840a14105820a172c0a14105820a03440a186491732321c106811f8da20002082c0f9023e050a068c093054a04140a180d1023f0c5415b85cb021e0b4c08ccb8702861adc2db9217097624e2087c143062a172c15b86b703fa163c2db963881a307240a1810f0c921c6408280930da22e1c0fa80d101fe012c806815520c9043e0a185cb020904269f9889b07aa086452f41078286024c3508282820b050c4c9813300e2024c08282a50095041604980fe8203024c2ea40ff853e0a5c5b240fd8cae0a6407640f9854a024e0a186d1012503b6076898281eb1adc29a40ed872627ba074c7190285024e0a185cf0b9a1adc04980ed0c9203a2076c0cf01cd03a60a186b70b9e024c34080e909724d3c5c340e9812603b45c340938126117407440ed8286173c5d640e7856e2444a1e87828127050c2e785cd01261adc073866f0cd247ec77a81af2826155422680ed09b607dc07a82b70c7e03e4085891102be047408b853114e60c346b9928f28e6536c24786470bea12044b18d331c2e3c3c4fa40f98286039c3348ef501da03d426d85cd282619bc2e780930f062eb4539816101f20a5c4fa40f981ea050c07386691dea47ec0d780ed0d6e1734a0987830126136c2e78bad0cde15540fb863f11c6519c07c801d19e229d407740f98f062eb415b8201251e374499a802d0a6e) (ReplayFast.packedGroup 6 0x1df40148ac1049e05c2021c00f002600c42d48693062a176ca8f80050ce24cf427285070e0e3a62018c2b700261b04011800f05e64aec18a85db0d32171c33480310972376a018c3150bb6008c00782f300261b042e386310c760adc34c92bb080a127427140218596015c15b83571f8e0802009c0210baa00842ec85930b1a1aec00987828043003c01080310b9e006c9594021804200c606285d68043003c15b85930b9e163400d82d305ee014434c400f801e008418a80310bae176400d84e48063008416686c100420c5400782b7000a00c4aab964d0b5a1c0c34c403380de02ca018c03300621b040108315001e008c002804305da53d49578073133a16841fb8e7104120272039c00529ea4abcb3780630052176c039806f06c501ce77b857f24dd01be07680471561010e0198031056e1b040108315001e0014b2688d70b6616b429f8699008619c469f8003005211f4028c4b909cd000e4ce800300e62dd40388ee51dbe178475b40438062235c0198021062a003c2ed8063013a2672019c2b70d824aec0108315001e001403e8051013653d4b2682190b5a00ca018c2cb0043003c15b800500421b04790830b043259bc02181450062027a021d2bb05a6015452f8de9006e15b433c40319ae218da010c00f056e008418586bb0061008600782b7004200c62eb85d91d4e006c4bc82d28043082c15b86bb061a54c4911802105a612fc6f4400f801e1b0435d85d70bb23a9c00d832d09bd00be0b3855b23ee3324a33400f90620c4c15b830d050e0014b37802329ea0854a41816d0242015448881172576010c26980370d3202c4aab88d7013600bc26e85cf001e07a424588790c8a01e4500924d140d00be2ec802b8036137a011c2b7000a008c1b28551005e00c4015831310620c34b3782870cc65602015c031005e008c01583650aa20adc99c934b23462b3402b80550f0632f42ae84e480570d942a882b7000a00ac00f9339288a0854188830b0b7e0c54019cbfd09c500c6017802306ca154415b8031006653f4037403386ca154415b8032806300bc01183650aa20adc0188033827e2b3402b841e8063008c1b29339288a471c8d1806f015a15b46c395e8805f008c018802f006601be99c80bd028d00ce1b28551056e00141899339288a08546f0402fa6720d942a882b7000a08541888219078d008e0378023056e00bc019836f03660dc411880ee80df00140378215078501be1e180bd00de0c54189855109c603c470e8e2301e503c61e38551056e16e4188406f878e154415b8005239e16ac2dc8bef1e4206ac037834881df1aec2da85d881d3592456440e7800a0d12072c299053e2c2a071c017280e4fb206ec005155d01e679e896304a6424a03bcad3159e184c56b407584a23ad2026c04d1c82039c3cd80e30f12232403a8077298a23e203bc0050f36232403b807927f2039406e890a81c7232403b807901c5039e3c488c9009a01d403c806303ea0014072825b11f103963cd8789119201dc03a807927f2096c48540e3923600149fc897681c31b0407d8373006d037603b8079052e07ec4bb891b27f21c74941404d9192001447988bb052e01d403c80dd11d6181c026832f118d037646488bb11de01d42e785cd11ca239c2b0862e81ab31b41a98308819f001414080cf09ba03540fb8ebf1d1630046278b251b3e33ec305832f1f2d03565268a3515962a2454c854f156503360c4818f2085011e02c8047019a001430582b703f63c9c56586c128f610ac601855f08a1011e93988631042182c35186d3293a03342c0804701aa29047e48f49296a26ec52740d5a4e621b43d9886310421a8c0668a591e9252d4b2e83f9137628da066c1f70c1607eca3d404781aa011c0fa80cd08b2001406e8a4915760a5c939841b10c5037602381f50c121444a3d40d5808e07d40668459000a182450389fb0d461444a4e40cd93fa00140f8860d080e3e9c34d883d10c600149398ac281873ebc80681531d7902de2338ab507a63a7205ac1b30bad02ce7f0899c815f4f241e28d9a81530cdc05b409f8b2650f2049c6d302f500d61e383c9006a088a00ac5db0bae18c472a400b8036299a002c143000a0e2400583152615002e0028389000e050c35b84d700160adc00a878316a212b41ea91bf2bf9005600283890286002c15b84d701261adc08785d50266039c4da831f067a155477a8289095630e2005c00b020e014c002838902861adc26b809316a237a4092858f0cf21754099809f0b52568419e400b825e024c1418143000a1adc61d83891426135c04981f52a5e262c1528857012e0382002c0e5028602bc18b86b709b6024c00a82b7000a04cc07382a500160a7c0b0409f8b624d2c77a400b94e65a843a74005802a050c05783170d6e172c00280310b6e0afa002c0af002a33d40a1831701260a9435b85cb0c0a0adc04f84db01520acc04b81fd02be16dc18484fd000a1bd400580d1067a121422794b307e216f2005ca731f5e012c43b903a800b00540a180af062e172c35b82b302be0adc0fe85b70612238c27e858f0d32136c04b8cf501260a94302809f01ca053c77a838d026a0cf400284290c42034406a96251d9600f488b903b21de444400588668153050c05783170126005415286b70b96181415b877305aa039426d814f0f06)))) (q (q (ReplayFast.packedGroup 6 0x3e01d81e1051207d40018203002e001401b85d728e20874a39858f015617cc534808d101221a443687790f6608b44f8800f052e375c0098c56806f000c01d828903c200f452d8017056e001436085ad008e00dc2d192eb11c656f4024c1f504064bac00f85c90d4e299c06885bb2512315a023c6c1056e00ec7648003051207d452d8203002e001497585c927da0344116801f0ef61a9ca3b40438116175a016c03b11ae000c0218be323f200b4115908d213a0c6c81a4043800600ec46b8043052e27c2021c003005a289a01ec00500fe0204b378917124623f4ab38297005900ee15b80170076008479086c1061206ac0029557042a4f7c1a4828b170e37dc7fa85db002a49bc018403b8006296c00b800514d227c453580030d4e1b1c43687b310c21fd401d8c4b14b228c201dc6a700020adc7fe8df50a3a0c9c18483070d82049c007859f09a900760018a5b0d4e1b1c431882114c2175c2ed80472a821b0405c8b26802f1aec15b8005002e0a9438385cd003a4fccaab870d06150076152866f0e0e0adc00280d4802f000c01e801d14c21aec15b800500860854a7a804903f600ec06882970b9a033c62b8be31156207c41a8cc718a215ec00b922311ae0a1ca6d93f312c6489c7944017861a005c000403b800600f4530804903f6001402186bb056e0b548498ebd00760c348069223050e4bac14485970b720d24a41958300a6445c88781872a524454264813a807700f40018a61009207ec8498cdf0c6e001402194f5042a007435d82b705fe06ac9c0800127be0a2c877911703b6014449d911705aa443c7e3803b17520d6c88640518baa0f2c067859f221d012600189f0802f06ac11484f1002d010e35d8003056e0c2c18488d713e213f45138095005b40ec877831b22150076002807f005a020400e807d2cde245c47e9567040217ba01ec003000a173c15280d1007a59bc4918941221500f62e782a5000603447028a670b961aec74582b7000a12cc01e93f313e212b40af84dd170e082c0fb81e909da071a01ec5cb09661aec00182b7000a07fc0fe858f0ff61a6401e84dd0a76556c88a403d80060adc4c584ad0a12040c0614033800623342b18a648063000c530865103ea00c4a3d8a688063000c137831d1e021b042eb402f808e2c845968b03254e2bba011ce49003f31546838cff1656032460240138c3e2992007c003000a300467d8c4f14b22c92001c013059a004c16580030d1a1b0400f4003801e004c18a83130006007c3498030803f004c18a800f0b2a175a001c01f00260c54189802f0e1600a40078023056e0014a9a86690cde39c4104868700661a4c2e382f305da000a019c00f00260c5418980318982138a017c02f003e004c18a800f112d007e0098315062600bc0078023056e0014a9a801b0bae1b047388031086200cc33895572726229406d83110aba023400f929e806716a41b084e2806302dc01487d5051a19c42d98225147100be009831506261392009c01305a200bc0078023067a18f400980050c4a4cec323803d25fe2f3401884fd00a2010c07695e1006602ac05f82630caa122c20384e50b9a173ca0f80cf0c4e19a41d991408067191c19e91db271200cc7128a73079e01d2021c051067a18f42a38555019a01240ab8ecf1da23b5c221804304c6476c9c48eb504ca29ca021c04d01d6031c40e941f0e820e0c0894031867a4bfc002952f1306262414b8a732aae4e2413d8306805f004c1688031001e008c19e800500862f342bc8cc929060c1c437802e8087003c011862500260cf499d803d0c8e00c40a781b102da13f40a08043120a1cb43a2810d01d6014681f903d079e39ca021c0c7067a001420380430caa1d149c491db06921cb43b48a73010e01b46074031829e003c011833d0026151c2ad8555179a00c40b6862509fa033499d8647007a01261178043018e407a021c115021a0e0c075903c80670cf49c491db14e6094487b403185a2004a010c5d700361762009c00f00460cf40098021006200cc021847d0bb5010e01880210026003c15b93f30052267411c80711d9e30cc091811b097602d2019c1c900662f32018c0210026032c0108013001e008c125833d054a016c5398bcd0b8603f426b822b2a2a0a9a010c013001e4fcc68185948027003c9f9815f0042004ca9a85950b92082a010c00f00460adc19e841f251e191c4ae93f302ce2f34063815f0c7a001435d84dd10620c3490694f5042a4d7c46b82870092121c5398079069219a42038187227218e466c4013801e008c15b833d083e4a3c9f9815f065a092c00285d70bb619bc4378f2114e659bc10c85ad01c210bc11580291a163b3a007c00f00260084009803100ae08045d684db01820af42eb4031801e004c2c9802182be47da009c021002600c415b8ff5062a1c0a018c56d0d820adc7fa80310b260b4a018c4bd1b05008600986c1001e008c15b8005004200c49f9805501ee244425e8699014e06ca018c00f00260c542ed80310b52010c05e95550ce211ecaf481468087003c00983150bb60adc36092bb006216a42ba855f0d260de400280431a7e19c427e828d2c56145c73587d50d9a218c41085831466292c46d8ac28087008c0078013004200c42ba855f0d261b0418a85db06f200140218c3d09fa141c17c84e508fa) (q (ReplayFast.packedGroup 6 0x2c06c864a807b0044362802a8033001401c80150022290c36388690e2e218c3c4803b0046010c2e4801b1d5e38d452a8019000200f4abd404380c607d40118015048606dc582802d18bd00f693988630fda0e0c25786850d1249cc435881b10c21e3c434882f149a292410692431b822a9a00ccb9100322b6a01dc83f0023016400840398d461aa45d14011800a00445cd8bd324e621b43d98ae5083a41da01bc33d002900ce307861901d100c62328014805f0e1c00a40198c1a573a009c013155a00bc54180190006005406e8a47142a0cc4018907713f100c63d688210061006600c8aa480634ea44fc402f89b6135c00a8019154a27e45238aa3132207ec06f40198032004c0178031049e29ec0198172806300bc00180150032004c0028031006e2d847ee8c831f3634a2018c2a5000a03743698b5f1792320440c803106623e5c1a28e08806f291c019c0e501ba00bc00180150b9600ec9388df30f621c5c6e196311a4500be00c82a5002600bc01b8c811efe320c0728032806f004c00c802f054a000c00a8005006e2d846db83f71fba23ec93d839908ba162a01bc019005e00e4072803680730e2c26b94e2806f00bc001800501ba172c01b84d705423fa4b2f93e50012084cb0882071b5900de1c2837f00d60ceca3f402f80320a9400980dd005e2c2c6408c8301ca00cc521869f0126172c63f4033802a136c4e18071009500be00c82a50006004c00280dd0da600cc01b83f7005e353470281f9063100de152800301ba00f401b800501ba00e45e48d4b2186135c17e4039852e03743698039286d00f6001803b01b900ce06e8003006600ee19892a28067001406e86d300260064001869f005e00cc01bcb5f1be6172c5ad403381ba1b4c00c80030d3e3e5c83b9437201e1eb45e4879b0012183cade82352c3a30aa017cb611b6e3f74a1b40198026173c5564013800601640098011178d004e009865b005d004e0098019004500c611f8b5e8033000c00c80dd0d46000c0188bc7172e018c0fa806915c500c607280dd0d461b1c43687b327fa291a017c0030032172450a806303ea03740178a47052e27e2017d27310da1ecc94493fd2ab9006606e8c81103220945e4401185aa016452586a905aa0164363886d0f660044002841d06a1004616a80590022001414b8b6e802300bc19882d500321aa4363884711022184436878f0f660d44135844706621774a61818f01a6003c9388628801f1ea4408800f0022017c170402f8d8a165c2eb4029a25e005444e912d079e3b3200ac015005e00a401885cd14c500c60018005068a14e40688088805f023c00a40298052005401880330b9e299c01b829b005e0a9404980398da2381201bc0150066173c5338031000a2cb442f8df2806700a45308e8b007227c2018c03114c22c0c0148e8b007100c60028c57002a173c5338003171e02a45f14029805200be002800318ae2ecc59682971a36301a014c029005e000c56e402f805e00a4577402f802a00c42e7802e80631b7c5308a5b0ac20cdc15886ab041a20a417187910f2a216441784c30b4d00be0548a66805300bc533802900062e3ca878df2805f00a400a85cf14c200bc06b80032a1d00be0018b8e80530b5400a820d005229842e78a670c322114004884d105a49146288e35023d00a64558cb1103e1e3c4148be28047000c00c40158006008c00c8015005100b642282071df90056011800300c607d400a8b03171e1aa40168a670cc2461c30788632b7a1e243aa402d8046000c00a8b8f000a315c2e48c4f2c5a2f8a00ac02300c607d40028003005a299c2e4880910da1ecc4f8802f2a1e0052017d07713e100b60179273005a272a017c06303ea00140018b2d17661aa4034402d80c607d400186a3066201a456e4029800604b2011cb2b000a000c6838c5517620a5c00481dd0c1e1eb43cd8c05025a58440ef82352b7a33fa010c0bb1fc6351200fca4315be2054257401d800a07ec6e94017800a0b7200acacb1446481c94292148027000c02c4011809a53ba007c04d0e7d002e4bd8299053e2c62001c003001e0c4c4c5800500160044017883f14c100460018a5b00161a9c009800f062a0adc00280210d82004453385db01a22ca478380630ada183c0ff81fd0092171c49d8acd239e08540e740118026000c00d8a610ca227c4009800b000600140ad81fb00663402005c00f062a000c0098cff000a341c62a8a5b16560a5c0118c050fde2984008800a8027003c165800f062a000c0218003001e0c5400286c10172299c2ed80d10146018c27c8c551656202c3078e3e801f000c00b803b001e235c009808b0029004e01d8005002604ac00793f300264e9c00f802c8027007c0098003056e003c01e803b11ae4fcc52d8017000a00c408b812102be007426f8ba5014a0c04143821529ea560c010893b011a16cc2d682190366273404c80e107ae09c4032842f099200a465991448063004c001800f007a4fcc00b803109c5007600793f3002e04840af801c805b003c016401f8026000c007803d27e6005c00f8121006312ec08d84e50fba008200fc00f27e6005c271815f000a555c00b801d90de008426f4013801e4fcc00b841f0246138a007c03b002e000c00281f5001e015c02781ff0bae176c36085b91ce200c400f8f1f0039) (ReplayFast.packedGroup 6 0x2e001800b00e6182c00280af002a007402c86d7000e0034005869d107a024c3fb9684803b002c34e8007000a02c400a801d00de17f42b180790006033405783810042494200ec005001e005401585d6802b0014001807709b2003a006c0cd001a013c197804c801b0014025800d002701cc02786d3014e001c005869d1f2d00360038005001600b40068013002a01bc04d85630701005600980b3000a002c34e802300c2017c14d927b06a200543d9801d0141008e00786d300462914a1b809480471ab473c802924a1004e059800500161a74007804900c61ab473c92511372145c0118038801b01cc016800d00de001401d800b0ac6001c1c0400d800a00ec003800b007a01cc00688ab01810036005860b000a1a74822800d07ba004c02c8f851c72221433e84972402016a01ec823000a00ec003800b0d3a3384039400d88fa18c48228575001a558493780130e0e47d4054855c80771b4c36b809b01aa02f2016c00500f100ae006802d00260244011c01300450086034851d0091003e0078021000e00ac01d808b0d3e02ec002803f0da601048d0402b807a001c00780551486001402b829f00a600ac02292830c1e19dc17d87ad010656f202ac007001e1a7c027800500f500f6002806f00da018401e869f001e184c003808d2c96015203dc04b008a0132036c00f007a01bc36a869f000e01e4acd403d804201bc02b80b70057290c003800f00a6027414f807b0089008601e80cd001e00ac36980070d3e1b8c3d0883d0f22008402ac00300d900ae34f80730da6001c41e87ad14b20132010c2d5014602340328f4b03be58740608c4900dd003e007860d00e5003e061800f0016182c039400f801e0344037400f819e1b842b7802b0076025424884df001e01542ca800501a6148c010860f116222143ff84f307ba0292010c0cf005600ec04a84df001e001406985230ade1b842f883dd0042033c015803b012a137c007800501a6148c356880511164804067804080ab033c015803b012a137c00786e106f2477c3f587fd00aa0f7473e803e80ab1b84067802b012a0de401d91df0fd6462c26f800f27da183c458803e801f1b84007801301ae034c9f683790d5a183c8ef87eb23161bac020c04100a9035e00993ed0ade17dc14291db0b290356009904481330324897401d800a007403140938132024a069c0630c0e017a04cc05b1f9a291202cc09900b2146402d4023805a008a00ac3cd002903261e78014818b0f4400a40b587a60052038c071002902a6274854480270fcc009401986d20062052d51d05b101e600180a4800f001c03c84d9000a000c03bc0a5068a0054062930b00e23b32003c079016a002c00d80a900ee001c0398003009e002402140b5816a01bc06481fb00e502d62c085db015202d41f983e48193001c02680730192013a003c079016a001c025407780f202d4003860f093201da068c60100e501e6002804b008f000c03c8073009e0a5c02195230a3a011a067c60700e50336002804a81970cc493d40c7868a442a005c00b158100ce0058032803b002c00e4077801601da062c00b133902be00580ae8187002c53e40418016010201fc00b007d03060058ac8817b002c20640bb801631aa05cc00b1c8502de0058d10816b002c47d40b380161f3a058c00b0e1d02b600583f68153002c0ba40a780163612052c00b1e31028e0058b8c813b002ca86409b801642fa04cc00b1fa502560058d968127002c5e1408d80162fca045c00b193902260058bb4810f002c59f40818016347203fc00b18c101f60058d4080f3002c55c407580162b4a039c00b140901be0058ace80db002c5d0406b80162de2034c00b16cd01960058b1680c7002c5be40618016328202fc00b1bbd016e0058d9a80b3002c6e44057801635b202ac00b187d014e0058c1c80a3002c574404f8016294a026c00b1475012e0058ad68093002c5ab404780162a7a021c00b144100f60058a8e8077002c6b5403980162de45ba861316f900b624e8012805305640094027852e2e7a011c5010025007e22f8012803312f46be4011853e4874938400f800e004a005c0030022018c0fe802302521b1400a80191c6a164c00585c9003615ec00786690cde56f400f8319039200045398bcd2bca08a4071401f83f21954122400f83fe07f40138015059e0cf2005c0110032008c36280150bb2002c007801f15b6001458c83db15d9007e00280390d8e21a438b88630f12018c0fa802c801f0054008802300321b142ec800b1b8e0a9403186c5053e00a2005c0631b8e165c15286c5000a17745ef86c710c221b48c5878f0f66007c014800b05260a5c14e8ae70662240c72d94c3088e18a40c7800e8053164c53989a5063207e426c8484803f001464f8b9f07b62fc200cc03d0d8a17640088023003e010c01e82a5003200ec0318005002a164c6e3804714e6156c1a28bcd069e00a2023c0110046018c6e38593007600da021c011007a007c01d806300461b1400a84850b2617646e3833c803f00f4008803b0032001408886c710c61fb43ff801f0d8e21b43d98c7d054e0d4200fc6c50046018c1528005002a1764030801300860eba00cc03b0022018c01180050d8a00e436388630fda1ffc00c803d054a290c00280150bb2018400f801300870de46e38a732812))) (q (ReplayFast.packedGroup 4 0x36a229613001a44b2005d389010900160738007017e02ac00480051d9a0044000827b0016227c2e685b9091644bc062913080230024101808502920a9400380091d9a02fc2e785cd0cde337c89883cb001f0314897400d816a44c2002c0070022000c0078005001a009403884d718fa004c20e802f012e3b3a009c0070022000c002800d004a01c400785cf0b960a944df889f13923af402e8299004d00460018005068a001c00784d7058a001c3678ecd013e44b406480b5225e2af4898400f800e0014001800d001e172c0088025083a01c474b81fb137d00460038003000a0d1400785cb09ae001c2e68149001616e413d9277260e59ec01b400f800e135c003800d000600140078c7d03a600940388ed1288a00d41e48ecf170e00bc82985cf0839003e0018005068a003c16986970d22571c0a4400f801a000c00283451272087c0a4400d89ba001a005cecd213a08ac88540098006005a003c0050096002c003801b008d001e002800f0016000c05682a5000e07e418c8079018d001e00180b9019a001c032808700d6014419880310021001e06680b9054a02b40028007001e000c006807f0102022403e90c327ca0cc400486f70a2e148c0378e09003e49b4019400d819a000c03a80430062032c027400b8016001403c80130199) (q (ReplayFast.packedGroup 2 0x240738ecd00161ae400088b304361d842e582b905a6006489685b901310006003800b0b9a039c0048ecd000a0004006912d010a4c1c82991312672003a006c00b01ce00247668005019202d48979131271216e4033910a801700240738ecd00160034897400b800a088400080e700123b34062800b2261) (ReplayFast.packedGroup 0 0xe023c0018007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38422 : (runProg 6 (evenMask 217) (s38422,get4 s38422 0) p38422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h52 h64 h68 h84 h90 h94 h100 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s38422 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7217 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4933 u14 14) u78 78) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1921,(R (R Z5527 u93 93) u100 100),Z1921,Z1921⟩,⟨(R u62 Z2781 62),(R Z6409 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,Z7468,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5012 u14 14) u78 78) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,(R Z5629 u96 96),Z2072,Z2072⟩,⟨(R u57 Z2942 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4218 u86 86) u107 107),Z7652,(R u65 Z427 65)⟩,⟨Z1385,(R (R Z5234 u86 86) u93 93),Z1385,Z1385⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5704 u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3317,Z6887,Z3317,Z3317⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4732,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1720,(R Z5421 u93 93),Z1720,Z1720⟩,⟨Z2560,(R Z5798 u107 107),Z2560,Z2560⟩,⟨Z3521,Z7077,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3776,Z7257,(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R (R Z4964 u14 14) u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1951,(R (R Z5551 u93 93) u107 107),Z1951,Z1951⟩,⟨Z2837,(R Z6717 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),(R Z4002 u100 100),(R Z7524 u28 28),(R u7 Z316 7)⟩,⟨Z1202,(R (R (R Z5028 u14 14) u78 78) u107 107),Z1202,Z1202⟩,⟨(R u121 Z2119 121),(R Z5652 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z6807 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4423 u96 96) u100 100),Z7709,(R u90 Z482 90)⟩,⟨(R Z1470 u30 30),(R (R Z5251 u86 86) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2411,Z5726,Z2411,Z2411⟩,⟨Z3352,Z6909,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4770 u86 86) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1759 u100 100),(R Z5441 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2633,Z5819,Z2633,Z2633⟩,⟨Z3596,Z7101,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3822,(R Z7357 u28 28),(R u1 Z39 1)⟩,⟨Z1049,(R (R (R Z4980 u14 14) u78 78) u96 96),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z5586 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2862,(R Z6735 u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4063 u14 14) u78 78),(R Z7578 u28 28),(R u71 Z333 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5045 u14 14) u78 78),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5668 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3059 121),(R Z6831 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z525,(R Z4512 u100 100),(R Z7753 u28 28),Z525⟩,⟨Z1598,(R Z5267 u86 86),Z1598,Z1598⟩,⟨Z2451,Z5750,Z2451,Z2451⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩,⟨⟨Z791,(R Z4827 u96 96),Z791,Z791⟩,⟨Z1791,(R Z5478 u107 107),Z1791,Z1791⟩,⟨Z2656,Z5848,Z2656,Z2656⟩,⟨Z3645,(R Z7131 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R Z7424 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z4996 u14 14) u78 78) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2036,(R Z5606 u96 96),Z2036,Z2036⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z6754 u28 28) u68 68),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4096 u14 14) u78 78),Z7611,(R u71 Z369 71)⟩,⟨(R Z1362 u28 28),(R Z5212 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),(R Z5684 u100 100),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨(R u62 Z3191 62),(R Z6851 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z578,(R Z4618 u107 107),Z7797,Z578⟩,⟨(R u1 Z1674 1),(R Z5290 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),Z5778,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3447,Z7024,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z840 65),Z4893,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5508,Z1893,Z1893⟩,⟨Z2735,(R Z5957 u68 68),Z2735,Z2735⟩,⟨Z3689,Z7179,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3750,Z7224,(R u1 Z9 1)⟩,⟨(R u20 Z922 20),(R (R (R Z4952 u14 14) u78 78) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1925,(R Z5534 u93 93),Z1925,Z1925⟩,⟨(R u62 Z2789 62),Z6497,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z269 u14 14),Z3884,Z7494,(R Z269 u14 14)⟩,⟨(R u71 Z1174 71),(R (R Z5016 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u100 100),(R Z5635 u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2947 57),(R Z6787 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R Z4248 u86 86),Z7679,Z436⟩,⟨Z1389,(R (R (R Z5238 u86 86) u96 96) u107 107),Z1389,Z1389⟩,⟨(R u62 Z2351 62),Z5710,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3321,(R Z6891 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5425 u93 93),Z1729,Z1729⟩,⟨Z2585,(R Z5804 u107 107),Z2585,Z2585⟩,⟨Z3528,Z7084,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z7267,(R u65 Z27 65)⟩,⟨(R u20 Z976 20),(R (R (R Z4968 u14 14) u78 78) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5562 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2848,(R (R Z6721 u28 28) u68 68),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),Z4018,Z7531,(R u71 Z320 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5032 u14 14) u78 78),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2136,(R Z5656 u100 100),Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R Z6811 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z496,(R Z4462 u96 96),Z7717,Z496⟩,⟨Z1554,(R (R Z5255 u86 86) u100 100),Z1554,Z1554⟩,⟨Z2426,Z5730,Z2426,Z2426⟩,⟨Z3372,(R Z6949 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),(R Z4782 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R (R Z5445 u100 100) u107 107),Z1763,Z1763⟩,⟨(R u116 Z2640 116),Z5825,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3613,Z7107,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,Z7389,(R u1 Z43 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z4984 u14 14) u78 78) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2007 71),(R (R Z5590 u96 96) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2866,(R Z6740 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4071 u14 14) u78 78) u96 96),(R Z7588 u28 28),(R u7 Z337 7)⟩,⟨(R u90 Z1322 90),(R (R Z5049 u14 14) u78 78),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2207,(R (R Z5672 u100 100) u107 107),Z2207,Z2207⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6836 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z543 u107 107),Z4540,(R Z7760 u28 28),(R Z543 u107 107)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5273 u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2463,(R Z5760 u107 107),Z2463,Z2463⟩,⟨Z3422,Z6984,Z3422,Z3422⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4837 u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5485,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u116 Z2693 116),Z5852,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3653,Z7145,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3862,Z7437,(R u20 Z155 20)⟩,⟨(R u7 Z1137 7),(R (R (R Z5000 u14 14) u78 78) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2046,(R Z5610 u96 96),Z2046,Z2046⟩,⟨(R u116 Z2910 116),(R Z6758 u68 68),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4106 u14 14) u78 78),Z7617,(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),(R Z5220 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,(R Z5688 u100 100),Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R Z6858 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4654,Z7818,(R u108 Z588 108)⟩,⟨(R u65 Z1694 65),(R Z5299 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),Z5785,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3471,(R Z7043 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),Z4903,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,(R (R (R Z5512 u93 93) u96 96) u107 107),Z1898,Z1898⟩,⟨Z2757,(R Z5975 u68 68),Z2757,Z2757⟩,⟨Z3696,Z7189,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,Z7241,(R u1 Z14 1)⟩,⟨Z932,(R (R Z4956 u14 14) u78 78),Z932,Z932⟩,⟨Z1931,(R Z5541 u93 93),Z1931,Z1931⟩,⟨Z2826,(R Z6549 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3915,Z7506,(R (R Z297 u78 78) u86 86)⟩,⟨Z1184,(R (R Z5020 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u57 Z2086 57),(R Z5641 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),(R Z6793 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4342,(R Z7691 u28 28),(R Z464 u26 26)⟩,⟨Z1393,(R (R Z5242 u86 86) u96 96),Z1393,Z1393⟩,⟨(R u62 Z2362 62),Z5715,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3327,Z6895,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4743 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,(R Z5432 u96 96),Z1735,Z1735⟩,⟨Z2596,(R Z5811 u107 107),Z2596,Z2596⟩,⟨Z3574,Z7090,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3791,Z7298,(R u65 Z31 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R Z4972 u14 14) u78 78) u93 93),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5574 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2852,(R Z6725 u68 68),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z325 71),Z4034,Z7546,(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5036 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u44 44),(R Z5660 u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z3032 57),(R Z6817 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,(R Z4475 u100 100),(R Z7736 u28 28),Z503⟩,⟨Z1560,(R (R Z5259 u86 86) u107 107),Z1560,Z1560⟩,⟨Z2431,Z5737,Z2431,Z2431⟩,⟨Z3378,(R Z6961 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z758,Z4806,Z758,Z758⟩,⟨Z1770,(R Z5452 u100 100),Z1770,Z1770⟩,⟨(R u116 Z2645 116),Z5832,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3617,Z7119,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7404,(R u65 Z68 65)⟩,⟨Z1079,(R (R (R Z4988 u14 14) u78 78) u96 96),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R (R Z5594 u96 96) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2873,(R Z6745 u68 68),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4076 u14 14) u78 78) u100 100),(R Z7592 u28 28),(R u7 Z341 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5053 u14 14) u78 78),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R Z2212 u44 44),(R (R Z5676 u100 100) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R (R Z6841 u28 28) u68 68),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z547,Z4563,Z7771,Z547⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5277 u86 86) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5768,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3428,(R Z6994 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z811,(R Z4848 u100 100),Z811,Z811⟩,⟨Z1825,Z5497,Z1825,Z1825⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5860,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3663,Z7153,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3868,(R Z7446 u28 28),(R u20 Z161 20)⟩,⟨(R u7 Z1145 7),(R (R Z5004 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,(R Z5615 u96 96),Z2052,Z2052⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6764 u68 68),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4116 u14 14) u78 78),Z7634,(R u1 Z398 1)⟩,⟨Z1374,(R (R Z5224 u86 86) u93 93),Z1374,Z1374⟩,⟨Z2313,(R Z5695 u100 100),Z2313,Z2313⟩,⟨Z3255,(R Z6866 u68 68),Z3255,Z3255⟩⟩,⟨⟨Z615,Z4670,Z7831,Z615⟩,⟨(R u65 Z1701 65),(R Z5304 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R Z5790 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,Z7048,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z4925 u14 14) u78 78) u86 86) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1903,(R (R Z5518 u93 93) u96 96),Z1903,Z1903⟩,⟨(R (R Z2766 u118 118) u125 125),Z6031,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3712,Z7195,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7249 u28 28),(R u1 Z18 1)⟩,⟨Z958,(R (R Z4960 u14 14) u78 78),Z958,Z958⟩,⟨Z1940,(R Z5546 u93 93),Z1940,Z1940⟩,⟨Z2830,Z6619,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z305 7),Z3947,Z7516,(R u7 Z305 7)⟩,⟨(R u20 Z1195 20),(R (R (R Z5024 u14 14) u78 78) u107 107),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2097 57),(R Z5646 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6798 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z470,(R Z4379 u93 93),Z7697,Z470⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5246 u86 86) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2402,(R Z5721 u107 107),Z2402,Z2402⟩,⟨Z3337,Z6903,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4747 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R Z5436 u96 96),Z1755,Z1755⟩,⟨Z2625,(R Z5815 u107 107),Z2625,Z2625⟩,⟨Z3589,(R Z7097 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3805,Z7340,Z35⟩,⟨Z1038,(R (R (R Z4976 u14 14) u78 78) u93 93),Z1038,Z1038⟩,⟨(R u7 Z1986 7),(R Z5580 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2856,(R Z6731 u68 68),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4054 u14 14) u78 78) u86 86),Z7558,(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5040 u14 14) u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2164 108),(R Z5664 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3046 121),(R Z6821 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,(R Z4494 u100 100),(R Z7747 u28 28),Z515⟩,⟨Z1574,(R Z5263 u86 86),Z1574,Z1574⟩,⟨Z2443,Z5742,Z2443,Z2443⟩,⟨Z3385,Z6968,Z3385,Z3385⟩⟩,⟨⟨Z777,(R (R Z4814 u93 93) u100 100),Z777,Z777⟩,⟨Z1782,Z5471,Z1782,Z1782⟩,⟨(R u116 Z2649 116),Z5836,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3633,Z7123,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3835,Z7415,Z88⟩,⟨Z1088,(R (R (R Z4992 u14 14) u78 78) u100 100),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R (R Z5599 u96 96) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2877,(R Z6750 u68 68),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4084 u14 14) u78 78),Z7602,(R u71 Z362 71)⟩,⟨Z1355,(R (R Z5208 u86 86) u93 93),Z1355,Z1355⟩,⟨(R u108 Z2281 108),(R Z5680 u100 100),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6847 u28 28) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4602 u107 107),Z7779,(R (R Z570 u28 28) u44 44)⟩,⟨Z1659,(R Z5286 u86 86),Z1659,Z1659⟩,⟨Z2489,Z5772,Z2489,Z2489⟩,⟨Z3441,Z7001,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z821 1),Z4881,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5502,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z5868,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3670,Z7160,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3876,Z7454,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5008 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R (R Z5622 u96 96) u107 107),Z2058,Z2058⟩,⟨(R u57 Z2938 57),(R Z6774 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4199 u86 86) u93 93),(R Z7645 u28 28),(R u65 Z418 65)⟩,⟨Z1378,(R (R Z5230 u86 86) u93 93),Z1378,Z1378⟩,⟨Z2320,(R Z5700 u100 100),Z2320,Z2320⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6875 u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z623 u14 14),Z4698,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1712,(R Z5310 u86 86),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z5794 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3512,Z7071,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z876 20),(R (R (R Z4929 u14 14) u78 78) u86 86),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1911,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1911,Z1911⟩,⟨(R Z2771 u125 125),Z6151,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3719,Z7204,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7219,(R u1 Z5 1)⟩,⟨Z917,(R (R (R Z4934 u14 14) u78 78) u86 86),Z917,Z917⟩,⟨Z1922,(R (R Z5529 u93 93) u100 100),Z1922,Z1922⟩,⟨(R u62 Z2783 62),(R Z6411 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,Z7471,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5013 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,(R Z5630 u96 96),Z2076,Z2076⟩,⟨(R u57 Z2943 57),(R Z6784 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4232 u86 86),Z7657,(R u65 Z428 65)⟩,⟨Z1386,(R (R (R Z5235 u86 86) u96 96) u100 100),Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5705 u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3318,Z6888,Z3318,Z3318⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4734 u14 14) u78 78) u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1723,(R (R Z5422 u93 93) u107 107),Z1723,Z1723⟩,⟨(R Z2581 u52 52),(R Z5799 u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3522,Z7079,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3778,Z7258,(R u65 Z23 65)⟩,⟨Z969,(R (R Z4965 u14 14) u78 78),Z969,Z969⟩,⟨Z1954,(R (R Z5557 u93 93) u107 107),Z1954,Z1954⟩,⟨Z2838,(R Z6718 u68 68),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),(R Z4003 u100 100),(R Z7525 u28 28),(R u7 Z317 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5029 u14 14) u78 78),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u121 Z2126 121),(R Z5653 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),(R (R Z6808 u28 28) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4424 u96 96) u100 100),Z7712,(R u90 Z486 90)⟩,⟨(R Z1471 u30 30),(R (R Z5252 u86 86) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2413,Z5727,Z2413,Z2413⟩,⟨Z3353,(R Z6922 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4771 u86 86) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1760 u100 100),(R Z5442 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2634 u52 52),Z5820,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3606,Z7102,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7359 u28 28),(R u1 Z40 1)⟩,⟨Z1062,(R (R (R Z4981 u14 14) u78 78) u96 96),Z1062,Z1062⟩,⟨(R u7 Z1995 7),(R (R Z5587 u96 96) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2863,(R Z6737 u68 68),Z2863,Z2863⟩⟩,⟨⟨Z334,(R (R Z4064 u14 14) u78 78),Z7580,Z334⟩,⟨(R u90 Z1316 90),(R (R Z5046 u14 14) u78 78),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2200,(R Z5669 u100 100),Z2200,Z2200⟩,⟨(R Z3069 u107 107),(R Z6832 u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z531,(R Z4518 u107 107),(R Z7754 u28 28),Z531⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5270 u86 86),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2452 u107 107),Z5752,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3413,Z6979,Z3413,Z3413⟩⟩,⟨⟨Z802,(R Z4830 u96 96),Z802,Z802⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5479 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2657,Z5849,Z2657,Z2657⟩,⟨Z3647,(R Z7132 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,Z7427,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R (R (R Z4997 u14 14) u78 78) u100 100),Z1129,Z1129⟩,⟨Z2041,(R Z5607 u96 96),Z2041,Z2041⟩,⟨(R Z2902 u64 64),(R Z6755 u68 68),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4098 u14 14) u78 78),Z7612,(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R Z5214 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),(R Z5685 u100 100),(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6853 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4619 u107 107),Z7800,(R u108 Z579 108)⟩,⟨(R u1 Z1675 1),(R Z5294 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2512 57),Z5780,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3449,Z7028,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z843 65),Z4896,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1894,Z1894⟩,⟨Z2740,(R Z5959 u68 68),Z2740,Z2740⟩,⟨Z3690,Z7181,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3752,Z7227,(R u1 Z11 1)⟩,⟨(R u20 Z924 20),(R (R (R Z4953 u14 14) u78 78) u96 96),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1928,(R Z5538 u93 93),Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z6513,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,Z3885,Z7496,Z270⟩,⟨(R u71 Z1175 71),(R (R Z5017 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u100 100),(R Z5636 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2948 57),(R Z6788 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,(R Z4251 u86 86),(R Z7688 u28 28),Z440⟩,⟨Z1390,(R (R Z5239 u86 86) u96 96),Z1390,Z1390⟩,⟨(R u62 Z2354 62),Z5711,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3322,Z6892,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4739 u14 14) u78 78) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1731,(R Z5426 u93 93),Z1731,Z1731⟩,⟨(R Z2586 u52 52),(R Z5806 u107 107),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3531,(R Z7085 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,Z7269,(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R (R (R Z4969 u14 14) u78 78) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1973 u118 118),(R Z5563 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2849,(R Z6722 u68 68),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z321 71),Z4022,Z7536,(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5033 u14 14) u78 78),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2141,(R Z5657 u100 100),Z2141,Z2141⟩,⟨(R u57 Z3029 57),(R Z6812 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z497,(R Z4464 u96 96),Z7718,Z497⟩,⟨Z1555,(R (R Z5256 u86 86) u100 100),Z1555,Z1555⟩,⟨Z2427,Z5731,Z2427,Z2427⟩,⟨Z3373,Z6950,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),(R Z4799 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1764 u100 100),(R Z5447 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2642 116),Z5827,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3614,(R Z7108 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,Z7398,(R u1 Z44 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z4985 u14 14) u78 78) u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u71 Z2010 71),(R (R Z5591 u96 96) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2868,(R Z6741 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4073 u14 14) u78 78) u100 100),(R Z7589 u28 28),(R u7 Z338 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5050 u14 14) u78 78),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2208,(R (R Z5673 u100 100) u107 107),Z2208,Z2208⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6838 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z544 u107 107),Z4552,(R Z7762 u28 28),(R Z544 u107 107)⟩,⟨(R Z1604 u96 96),(R Z5274 u86 86),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2469,Z5765,Z2469,Z2469⟩,⟨Z3424,Z6985,Z3424,Z3424⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4843 u100 100),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1817 u107 107),Z5486,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2694 116),Z5857,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3656,Z7147,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3863,Z7441,(R u20 Z158 20)⟩,⟨(R u7 Z1139 7),(R (R (R Z5001 u14 14) u78 78) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,(R Z5612 u96 96),Z2047,Z2047⟩,⟨(R u116 Z2911 116),(R Z6759 u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4111 u14 14) u78 78),Z7622,(R u1 Z392 1)⟩,⟨Z1369,(R Z5221 u86 86),Z1369,Z1369⟩,⟨Z2304,(R Z5691 u100 100),Z2304,Z2304⟩,⟨(R Z3233 u64 64),(R Z6860 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 Z591 108),Z4658,Z7820,(R u108 Z591 108)⟩,⟨(R u65 Z1695 65),(R Z5300 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2524 57),Z5786,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3472,Z7044,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4922 u14 14) u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,(R (R Z5513 u93 93) u96 96),Z1899,Z1899⟩,⟨Z2758,(R Z6001 u68 68),Z2758,Z2758⟩,⟨Z3707,Z7191,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,Z7243,(R u1 Z15 1)⟩,⟨Z943,(R (R (R Z4957 u14 14) u78 78) u107 107),Z943,Z943⟩,⟨Z1933,(R (R Z5542 u93 93) u107 107),Z1933,Z1933⟩,⟨Z2827,(R Z6551 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z3927 u100 100),(R Z7512 u28 28),(R (R Z298 u78 78) u86 86)⟩,⟨(R u20 Z1187 20),(R (R (R Z5021 u14 14) u78 78) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2089 57),(R Z5642 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),(R Z6794 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4358,(R Z7692 u28 28),(R (R Z465 u14 14) u26 26)⟩,⟨(R u90 Z1423 90),(R (R Z5243 u86 86) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u62 Z2365 62),(R Z5717 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3328,Z6896,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4744 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z5433 u96 96),Z1743,Z1743⟩,⟨(R u116 Z2602 116),(R Z5812 u107 107),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3575,Z7092,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,Z7300,(R u65 Z32 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R Z4973 u14 14) u78 78) u93 93),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1977,(R Z5575 u93 93),Z1977,Z1977⟩,⟨Z2853,(R Z6726 u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z326 71),Z4038,Z7547,(R u71 Z326 71)⟩,⟨(R u57 Z1250 57),(R (R Z5037 u14 14) u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2160 u44 44),(R Z5661 u100 100),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z3033 57),(R Z6818 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z509,(R (R Z4478 u100 100) u107 107),(R Z7741 u28 28),Z509⟩,⟨Z1562,(R Z5260 u86 86),Z1562,Z1562⟩,⟨Z2435,Z5739,Z2435,Z2435⟩,⟨Z3380,Z6963,Z3380,Z3380⟩⟩,⟨⟨Z764,Z4811,Z764,Z764⟩,⟨Z1771,(R Z5453 u100 100),Z1771,Z1771⟩,⟨(R u116 Z2646 116),Z5833,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3619,Z7120,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,Z7406,(R u65 Z69 65)⟩,⟨Z1082,(R (R (R Z4989 u14 14) u78 78) u96 96),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R (R Z5595 u96 96) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2874,(R Z6747 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4078 u14 14) u78 78),(R Z7594 u28 28),(R u7 Z342 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5054 u14 14) u78 78),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2213 u44 44),(R (R Z5677 u100 100) u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6842 u28 28) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z548,Z4570,Z7773,Z548⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5279 u86 86) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5769,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3430,(R Z6996 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),Z4857,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z5498,Z1831,Z1831⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5862,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3665,Z7155,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z163,Z3873,(R Z7448 u28 28),Z163⟩,⟨(R u7 Z1146 7),(R (R Z5005 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,(R Z5616 u96 96),Z2053,Z2053⟩,⟨(R u57 Z2933 57),(R (R Z6769 u28 28) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4119 u14 14) u78 78),Z7636,(R u1 Z401 1)⟩,⟨Z1375,(R (R Z5225 u86 86) u93 93),Z1375,Z1375⟩,⟨Z2316,(R Z5696 u100 100),Z2316,Z2316⟩,⟨Z3256,(R Z6868 u68 68),Z3256,Z3256⟩⟩,⟨⟨Z618,Z4674,Z7834,Z618⟩,⟨(R u65 Z1703 65),(R Z5307 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z5791 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,Z7050,Z3505,Z3505⟩⟩,⟨⟨Z859,(R (R (R Z4926 u14 14) u78 78) u86 86),Z859,Z859⟩,⟨Z1905,(R (R Z5519 u93 93) u96 96),Z1905,Z1905⟩,⟨(R (R Z2767 u118 118) u125 125),Z6049,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3713,Z7199,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7250 u28 28),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z4961 u14 14) u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1942,(R Z5547 u93 93),Z1942,Z1942⟩,⟨Z2832,(R Z6713 u68 68),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3974 u14 14) u78 78),Z7517,(R u7 Z306 7)⟩,⟨Z1197,(R (R (R Z5025 u14 14) u78 78) u107 107),Z1197,Z1197⟩,⟨(R u57 Z2099 57),(R Z5648 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6799 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4399 u93 93),Z7704,(R u90 Z476 90)⟩,⟨Z1461,(R (R Z5247 u86 86) u100 100),Z1461,Z1461⟩,⟨Z2404,(R Z5722 u107 107),Z2404,Z2404⟩,⟨Z3339,Z6904,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4748 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z5437 u96 96),Z1756,Z1756⟩,⟨Z2626,(R Z5816 u107 107),Z2626,Z2626⟩,⟨Z3591,Z7098,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R Z7343 u28 28),(R u1 Z36 1)⟩,⟨Z1041,(R (R (R Z4977 u14 14) u78 78) u93 93),Z1041,Z1041⟩,⟨(R u7 Z1987 7),(R Z5582 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,(R Z6732 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4055 u14 14) u78 78) u86 86),(R Z7568 u28 28),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5041 u14 14) u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2166 108),(R Z5665 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3048 121),(R Z6822 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z518,(R Z4500 u100 100),(R Z7748 u28 28),Z518⟩,⟨Z1578,(R Z5264 u86 86),Z1578,Z1578⟩,⟨(R Z2448 u107 107),Z5747,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3386,Z6970,Z3386,Z3386⟩⟩,⟨⟨(R Z779 u14 14),(R Z4821 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1787,Z5472,Z1787,Z1787⟩,⟨Z2651,Z5837,Z2651,Z2651⟩,⟨Z3635,Z7127,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,Z7416,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5603 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,(R Z6751 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4086 u14 14) u78 78) u107 107),Z7605,(R u71 Z363 71)⟩,⟨Z1358,(R (R Z5209 u86 86) u96 96),Z1358,Z1358⟩,⟨(R u108 Z2284 108),(R Z5681 u100 100),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u62 Z3181 62),(R Z6848 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4610 u107 107),Z7781,(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1663 1),(R Z5287 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2498 108),Z5773,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3443,Z7011,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),Z4884,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5504,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z5869,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3674,Z7164,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3877,Z7461,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5009 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,(R (R Z5623 u96 96) u107 107),Z2059,Z2059⟩,⟨(R u57 Z2939 57),(R Z6779 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4204 u86 86) u96 96),(R Z7646 u28 28),(R u65 Z421 65)⟩,⟨Z1379,(R (R Z5231 u86 86) u93 93),Z1379,Z1379⟩,⟨Z2332,(R Z5701 u100 100),Z2332,Z2332⟩,⟨(R (R Z3260 u125 125) u128 128),Z6884,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z625,Z4702,Z625,Z625⟩,⟨Z1715,(R Z5311 u86 86),Z1715,Z1715⟩,⟨(R u121 Z2550 121),(R Z5795 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3515,(R Z7072 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4930 u14 14) u78 78) u86 86),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1914,(R (R Z5524 u93 93) u100 100),Z1914,Z1914⟩,⟨(R u62 Z2774 62),(R Z6309 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3722,(R Z7205 u28 28),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7220,(R u1 Z6 1)⟩,⟨(R u20 Z919 20),(R (R (R Z4935 u14 14) u78 78) u86 86),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1923,(R (R Z5530 u93 93) u100 100),Z1923,Z1923⟩,⟨(R u62 Z2786 62),(R Z6493 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z247,Z3882,Z7473,Z247⟩,⟨(R u71 Z1171 71),(R (R Z5014 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u100 100),(R Z5631 u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2945 57),(R Z6785 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4238 u86 86),Z7667,(R u65 Z430 65)⟩,⟨Z1387,(R (R Z5236 u86 86) u96 96),Z1387,Z1387⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5706 u100 100),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4736 u14 14) u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1724,(R Z5423 u93 93),Z1724,Z1724⟩,⟨(R Z2582 u52 52),(R Z5800 u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3524,Z7082,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,Z7262,(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R (R (R (R Z4966 u14 14) u78 78) u93 93) u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1957,(R (R Z5558 u93 93) u107 107),Z1957,Z1957⟩,⟨Z2839,(R Z6719 u68 68),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),Z4006,(R Z7526 u28 28),(R u71 Z318 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z5030 u14 14) u78 78),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u121 Z2128 121),(R (R Z5654 u100 100) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z6809 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4434 u96 96) u107 107),Z7713,(R Z488 u78 78)⟩,⟨(R Z1472 u30 30),(R (R Z5253 u86 86) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2423,Z5728,Z2423,Z2423⟩,⟨Z3355,Z6946,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R Z4773 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1761 u100 100),(R Z5443 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2635 u52 52),Z5821,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3610,Z7104,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,Z7367,(R u1 Z41 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R (R Z4982 u14 14) u78 78) u96 96) u107 107),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u7 Z1996 7),(R (R Z5588 u96 96) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2864,(R (R Z6738 u28 28) u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4065 u14 14) u78 78) u93 93),Z7581,(R u7 Z335 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5047 u14 14) u78 78),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2202,(R Z5670 u100 100),Z2202,Z2202⟩,⟨Z3071,(R Z6833 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z540,Z4526,(R Z7756 u28 28),Z540⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5271 u86 86),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R Z2453 u107 107),(R Z5758 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3415,(R Z6982 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4831 u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1814 u100 100),(R Z5480 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,Z5850,Z2658,Z2658⟩,⟨Z3649,(R Z7136 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R Z7434 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z4998 u14 14) u78 78) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,(R (R Z5608 u96 96) u107 107),Z2042,Z2042⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6756 u68 68),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4099 u14 14) u78 78),Z7613,(R Z386 u68 68)⟩,⟨(R Z1364 u28 28),(R Z5216 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),(R Z5686 u100 100),(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,⟨Z3211,(R Z6855 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z582 108),Z4622,Z7802,(R u108 Z582 108)⟩,⟨(R u65 Z1689 65),(R Z5295 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z5783,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,Z7040,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z845 65),Z4899,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,(R (R Z5510 u93 93) u96 96),Z1895,Z1895⟩,⟨Z2741,(R Z5969 u68 68),Z2741,Z2741⟩,⟨Z3691,Z7185,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R Z7238 u28 28),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1929,(R Z5539 u93 93),Z1929,Z1929⟩,⟨(R u62 Z2792 62),(R Z6537 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3886,(R Z7502 u28 28),(R (R Z294 u78 78) u86 86)⟩,⟨Z1182,(R (R Z5018 u14 14) u78 78),Z1182,Z1182⟩,⟨(R Z2082 u100 100),(R Z5639 u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2955 121),(R Z6790 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4322 u100 100),(R Z7689 u28 28),(R (R Z461 u14 14) u26 26)⟩,⟨Z1391,(R (R Z5240 u86 86) u96 96),Z1391,Z1391⟩,⟨(R u62 Z2356 62),Z5713,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3323,Z6893,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4741 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z5429 u93 93),Z1732,Z1732⟩,⟨(R u116 Z2589 116),(R Z5809 u107 107),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3534,Z7086,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,Z7273,(R u65 Z29 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R (R Z4970 u14 14) u78 78) u93 93) u107 107),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5564 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2850,(R Z6723 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z322 71),Z4026,Z7539,(R u71 Z322 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5034 u14 14) u78 78),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2154,(R Z5658 u100 100),Z2154,Z2154⟩,⟨(R u57 Z3030 57),(R Z6813 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z499,(R Z4473 u100 100),(R Z7733 u28 28),Z499⟩,⟨Z1556,(R (R Z5257 u86 86) u100 100),Z1556,Z1556⟩,⟨Z2429,Z5734,Z2429,Z2429⟩,⟨Z3375,Z6953,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),(R Z4800 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5448 u100 100),Z1765,Z1765⟩,⟨(R u116 Z2643 116),Z5828,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3615,Z7115,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,Z7400,(R u65 Z66 65)⟩,⟨(R Z1075 u93 93),(R (R (R Z4986 u14 14) u78 78) u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2012 71),(R (R Z5592 u96 96) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2869,(R Z6742 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4074 u14 14) u78 78) u100 100),(R Z7590 u28 28),(R u7 Z339 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5051 u14 14) u78 78),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2209,(R (R Z5674 u100 100) u107 107),Z2209,Z2209⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6839 u28 28) u68 68),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4554 u107 107),(R Z7767 u28 28),(R Z545 u107 107)⟩,⟨(R Z1605 u93 93),(R Z5275 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5766,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3425,(R Z6992 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z809 u96 96),(R Z4846 u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1819,Z5487,Z1819,Z1819⟩,⟨(R u116 Z2697 116),Z5858,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3658,Z7149,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z159,Z3864,(R Z7444 u28 28),Z159⟩,⟨(R u7 Z1141 7),(R (R Z5002 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,(R Z5613 u96 96),Z2048,Z2048⟩,⟨Z2914,(R Z6761 u68 68),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4114 u14 14) u78 78),Z7624,(R u1 Z395 1)⟩,⟨Z1372,(R (R (R Z5222 u86 86) u93 93) u96 96),Z1372,Z1372⟩,⟨Z2306,(R Z5693 u100 100),Z2306,Z2306⟩,⟨(R Z3234 u64 64),(R Z6863 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z593 u68 68),Z4662,Z7822,(R Z593 u68 68)⟩,⟨(R u65 Z1698 65),(R Z5301 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z5788,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,Z7045,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4923 u14 14) u78 78) u86 86) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1900,(R (R Z5515 u93 93) u96 96),Z1900,Z1900⟩,⟨Z2761,(R Z6003 u68 68),Z2761,Z2761⟩,⟨Z3708,(R Z7192 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z7245,(R u1 Z16 1)⟩,⟨Z954,(R (R Z4958 u14 14) u78 78),Z954,Z954⟩,⟨Z1937,(R Z5543 u93 93),Z1937,Z1937⟩,⟨Z2828,Z6589,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z302 7),Z3931,Z7513,(R u7 Z302 7)⟩,⟨(R u20 Z1189 20),(R (R (R Z5022 u14 14) u78 78) u107 107),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u57 Z2091 57),(R Z5644 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),(R Z6795 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z4374 u93 93) u100 100),(R Z7694 u28 28),(R (R Z466 u14 14) u26 26)⟩,⟨(R u90 Z1424 90),(R (R Z5244 u86 86) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2370 u14 14),(R Z5718 u107 107),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3333,Z6898,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4745 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5434 u96 96) u107 107),Z1744,Z1744⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5813 u107 107),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3577,Z7095,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R Z7310 u28 28),(R u65 Z33 65)⟩,⟨Z1023,(R (R (R Z4974 u14 14) u78 78) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z5576 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2854,(R Z6728 u68 68),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z327 71),Z4042,Z7549,(R u71 Z327 71)⟩,⟨(R u57 Z1251 57),(R (R Z5038 u14 14) u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2161,(R Z5662 u100 100),Z2161,Z2161⟩,⟨(R u57 Z3034 57),(R (R Z6819 u28 28) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z512,(R Z4486 u100 100),(R Z7743 u28 28),Z512⟩,⟨Z1564,(R Z5261 u86 86),Z1564,Z1564⟩,⟨Z2437,Z5740,Z2437,Z2437⟩,⟨Z3382,Z6964,Z3382,Z3382⟩⟩,⟨⟨Z768,Z4812,Z768,Z768⟩,⟨Z1773,Z5462,Z1773,Z1773⟩,⟨(R u116 Z2647 116),Z5834,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3620,Z7121,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,Z7412,(R u65 Z70 65)⟩,⟨Z1083,(R (R (R Z4990 u14 14) u78 78) u96 96),Z1083,Z1083⟩,⟨(R u71 Z2019 71),(R (R Z5596 u96 96) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2875,(R Z6748 u68 68),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4080 u14 14) u78 78),(R Z7596 u28 28),(R u7 Z343 7)⟩,⟨Z1341,(R (R Z5055 u14 14) u78 78),Z1341,Z1341⟩,⟨(R Z2214 u44 44),(R (R Z5678 u100 100) u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6843 u28 28) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z551,(R Z4590 u107 107),Z7776,Z551⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5282 u86 86) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u108 Z2485 108),Z5770,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3437,(R Z6998 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z817 1),Z4866,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5500,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z5864,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3666,Z7157,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3874,(R Z7450 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5006 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,(R (R Z5617 u96 96) u107 107),Z2054,Z2054⟩,⟨(R u57 Z2935 57),(R Z6771 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4120 u14 14) u78 78),(R Z7643 u28 28),(R u1 Z402 1)⟩,⟨Z1376,(R (R (R Z5226 u86 86) u93 93) u107 107),Z1376,Z1376⟩,⟨Z2318,(R Z5698 u100 100),Z2318,Z2318⟩,⟨Z3257,(R Z6869 u68 68),Z3257,Z3257⟩⟩,⟨⟨(R Z620 u14 14),Z4686,Z7847,(R Z620 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5308 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R Z5792 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3508,Z7061,Z3508,Z3508⟩⟩,⟨⟨Z864,(R (R (R Z4927 u14 14) u78 78) u86 86),Z864,Z864⟩,⟨Z1908,(R (R Z5521 u93 93) u100 100),Z1908,Z1908⟩,⟨(R (R Z2769 u118 118) u125 125),Z6051,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3716,Z7202,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7252 u28 28),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R Z4962 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1945,(R Z5549 u93 93),Z1945,Z1945⟩,⟨Z2834,(R Z6714 u68 68),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3976 u14 14) u78 78),(R Z7522 u28 28),(R u7 Z314 7)⟩,⟨(R u20 Z1199 20),(R (R (R Z5026 u14 14) u78 78) u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2115 121),(R Z5650 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6801 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4416 u93 93),Z7705,(R u90 Z480 90)⟩,⟨Z1464,(R (R Z5248 u86 86) u100 100),Z1464,Z1464⟩,⟨Z2407,(R Z5723 u107 107),Z2407,Z2407⟩,⟨Z3341,Z6905,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4749 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,(R Z5438 u96 96),Z1757,Z1757⟩,⟨Z2629,Z5817,Z2629,Z2629⟩,⟨Z3594,Z7099,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R Z7354 u28 28),(R u1 Z37 1)⟩,⟨Z1044,(R (R (R Z4978 u14 14) u78 78) u93 93),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z5583 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2859,(R Z6733 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4056 u14 14) u78 78) u86 86),Z7569,(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R (R Z5043 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z5666 u100 100),Z2171,Z2171⟩,⟨(R u121 Z3055 121),(R (R Z6829 u28 28) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z519,(R Z4502 u100 100),(R Z7749 u28 28),Z519⟩,⟨Z1579,(R Z5265 u86 86),Z1579,Z1579⟩,⟨(R Z2449 u107 107),Z5748,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3388,(R Z6972 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z780 u14 14),(R Z4824 u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1788,(R Z5473 u107 107),Z1788,Z1788⟩,⟨Z2652,Z5842,Z2652,Z2652⟩,⟨Z3642,(R Z7129 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,Z7418,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z4994 u14 14) u78 78) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R Z5604 u96 96),Z2030,Z2030⟩,⟨Z2888,(R Z6752 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4092 u14 14) u78 78),Z7607,(R u71 Z364 71)⟩,⟨Z1359,(R (R Z5210 u86 86) u100 100),Z1359,Z1359⟩,⟨(R u108 Z2287 108),(R Z5682 u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u62 Z3182 62),(R Z6849 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z573,(R Z4614 u107 107),Z7784,Z573⟩,⟨(R u1 Z1666 1),(R Z5288 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5776,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3445,Z7016,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z825 1),Z4886,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z5506,Z1871,Z1871⟩,⟨Z2719,Z5871,Z2719,Z2719⟩,⟨Z3675,Z7166,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3878,Z7463,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5010 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2070,(R (R Z5624 u96 96) u107 107),Z2070,Z2070⟩,⟨(R u57 Z2940 57),(R Z6780 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4208 u86 86) u100 100),(R Z7647 u28 28),(R u65 Z422 65)⟩,⟨Z1381,(R (R Z5232 u86 86) u93 93),Z1381,Z1381⟩,⟨Z2334,(R Z5702 u100 100),Z2334,Z2334⟩,⟨(R (R Z3261 u125 125) u128 128),Z6885,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4704,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1717,(R Z5312 u86 86),Z1717,Z1717⟩,⟨(R u121 Z2551 121),(R Z5796 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3517,Z7074,Z3517,Z3517⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z4931 u14 14) u78 78) u86 86),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1919,(R (R Z5525 u93 93) u100 100),Z1919,Z1919⟩,⟨(R u62 Z2777 62),(R Z6311 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3733,Z7210,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3742,Z7222,(R u1 Z7 1)⟩,⟨(R u20 Z921 20),(R (R (R Z4936 u14 14) u78 78) u86 86),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1924,(R (R Z5531 u93 93) u100 100),Z1924,Z1924⟩,⟨(R u62 Z2787 62),(R Z6495 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z268 u14 14),Z3883,(R Z7491 u28 28),(R Z268 u14 14)⟩,⟨(R u71 Z1172 71),(R (R Z5015 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u100 100),(R Z5633 u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2946 57),(R Z6786 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4240 u86 86),Z7672,(R u65 Z431 65)⟩,⟨Z1388,(R (R Z5237 u86 86) u96 96),Z1388,Z1388⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5707 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3320,Z6890,Z3320,Z3320⟩⟩,⟨⟨Z705,(R (R (R Z4737 u14 14) u78 78) u93 93),Z705,Z705⟩,⟨Z1726,(R Z5424 u93 93),Z1726,Z1726⟩,⟨(R Z2584 u52 52),(R Z5801 u107 107),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3525,Z7083,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,Z7265,(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1963,(R Z5560 u93 93),Z1963,Z1963⟩,⟨Z2842,(R Z6720 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z319 71),(R Z4014 u107 107),(R Z7530 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5031 u14 14) u78 78),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2131 u107 107),(R Z5655 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3021 57),(R Z6810 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R Z4450 u96 96),Z7715,Z493⟩,⟨Z1553,(R (R Z5254 u86 86) u100 100),Z1553,Z1553⟩,⟨Z2425,Z5729,Z2425,Z2425⟩,⟨Z3359,Z6948,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),(R Z4780 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1762 u100 100),(R Z5444 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2637 u52 52),Z5822,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3611,Z7106,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,Z7385,(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z4983 u14 14) u78 78) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1997 7),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2865,(R Z6739 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4067 u14 14) u78 78) u93 93),Z7583,(R u7 Z336 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5048 u14 14) u78 78),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2204,(R Z5671 u100 100),Z2204,Z2204⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6834 u68 68),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z541 u107 107),Z4532,(R Z7758 u28 28),(R Z541 u107 107)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5272 u86 86),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2454,(R Z5759 u107 107),Z2454,Z2454⟩,⟨Z3417,Z6983,Z3417,Z3417⟩⟩,⟨⟨(R Z806 u78 78),(R Z4836 u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5482,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2665,Z5851,Z2665,Z2665⟩,⟨Z3651,Z7140,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,Z7436,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4999 u14 14) u78 78) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R Z5609 u96 96),Z2044,Z2044⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6757 u68 68),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4103 u14 14) u78 78),Z7615,Z387⟩,⟨(R Z1365 u28 28),(R Z5219 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5687 u100 100),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3231,(R Z6856 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z585 108),Z4650,Z7809,(R u108 Z585 108)⟩,⟨(R u65 Z1692 65),(R Z5296 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),Z5784,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3470,Z7042,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z847 65),Z4901,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R (R Z5511 u93 93) u96 96),Z1897,Z1897⟩,⟨Z2744,(R Z5971 u68 68),Z2744,Z2744⟩,⟨Z3694,Z7188,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,Z7240,(R u1 Z13 1)⟩,⟨Z928,(R (R Z4955 u14 14) u78 78),Z928,Z928⟩,⟨Z1930,(R Z5540 u93 93),Z1930,Z1930⟩,⟨Z2825,(R Z6539 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z295 u78 78),Z3895,Z7503,(R Z295 u78 78)⟩,⟨(R u20 Z1183 20),(R (R Z5019 u14 14) u78 78),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2083,(R Z5640 u96 96),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z6792 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4334 u107 107),(R Z7690 u28 28),(R Z462 u14 14)⟩,⟨Z1392,(R (R Z5241 u86 86) u96 96),Z1392,Z1392⟩,⟨(R u62 Z2360 62),Z5714,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3326,Z6894,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4742 u14 14) u78 78) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,(R (R Z5431 u96 96) u100 100),Z1734,Z1734⟩,⟨(R u116 Z2590 116),(R Z5810 u107 107),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3572,Z7088,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z7275,(R u65 Z30 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R Z4971 u14 14) u78 78) u93 93),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5565 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2851,(R Z6724 u68 68),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z324 71),Z4030,Z7541,(R u71 Z324 71)⟩,⟨Z1235,(R (R Z5035 u14 14) u78 78),Z1235,Z1235⟩,⟨(R Z2157 u44 44),(R Z5659 u100 100),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z3031 57),(R Z6815 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z500,(R Z4474 u100 100),(R Z7734 u28 28),Z500⟩,⟨Z1557,(R Z5258 u86 86),Z1557,Z1557⟩,⟨Z2430,Z5736,Z2430,Z2430⟩,⟨Z3376,Z6960,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),(R Z4801 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1767,(R Z5451 u100 100),Z1767,Z1767⟩,⟨(R u116 Z2644 116),Z5831,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3616,(R Z7118 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R Z7401 u28 28),(R u65 Z67 65)⟩,⟨Z1077,(R (R (R Z4987 u14 14) u78 78) u96 96),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R (R Z5593 u96 96) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2872,(R Z6743 u68 68),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4075 u14 14) u78 78) u100 100),(R Z7591 u28 28),(R u7 Z340 7)⟩,⟨(R u90 Z1328 90),(R (R Z5052 u14 14) u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2210 u44 44),(R (R Z5675 u100 100) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z6840 u28 28) u68 68),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z546,Z4561,Z7769,Z546⟩,⟨Z1614,(R Z5276 u86 86),Z1614,Z1614⟩,⟨(R (R Z2477 u44 44) u64 64),Z5767,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3427,(R Z6993 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4847 u100 100),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1822,Z5496,Z1822,Z1822⟩,⟨(R u116 Z2703 116),Z5859,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3661,Z7152,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3866,(R Z7445 u28 28),(R u20 Z160 20)⟩,⟨(R u7 Z1143 7),(R (R (R Z5003 u14 14) u78 78) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2050,(R Z5614 u96 96),Z2050,Z2050⟩,⟨(R u116 Z2923 116),(R Z6763 u68 68),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4115 u14 14) u78 78),(R Z7633 u28 28),(R u1 Z396 1)⟩,⟨Z1373,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1373,Z1373⟩,⟨Z2310,(R Z5694 u100 100),Z2310,Z2310⟩,⟨Z3254,(R Z6864 u68 68),Z3254,Z3254⟩⟩,⟨⟨Z599,Z4666,Z7824,Z599⟩,⟨(R u65 Z1700 65),(R Z5302 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),(R Z5789 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3501,Z7046,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4924 u14 14) u78 78) u86 86) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R (R Z5516 u93 93) u96 96),Z1902,Z1902⟩,⟨Z2764,Z6029,Z2764,Z2764⟩,⟨Z3710,Z7193,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R Z7248 u28 28),(R u1 Z17 1)⟩,⟨Z956,(R (R Z4959 u14 14) u78 78),Z956,Z956⟩,⟨Z1939,(R Z5544 u93 93),Z1939,Z1939⟩,⟨Z2829,Z6617,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z304 7),(R Z3939 u107 107),Z7515,(R u7 Z304 7)⟩,⟨(R u20 Z1193 20),(R (R (R Z5023 u14 14) u78 78) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2095 57),(R Z5645 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4376 u93 93) u100 100),(R Z7696 u28 28),(R u90 Z469 90)⟩,⟨(R u90 Z1436 90),(R (R Z5245 u86 86) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2401,(R Z5719 u107 107),Z2401,Z2401⟩,⟨Z3335,Z6900,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4746 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z5435 u96 96),Z1746,Z1746⟩,⟨Z2613,(R Z5814 u107 107),Z2613,Z2613⟩,⟨Z3579,Z7096,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7322 u28 28),(R u65 Z34 65)⟩,⟨Z1032,(R (R (R Z4975 u14 14) u78 78) u93 93),Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R Z5578 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2855,(R Z6730 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z328 71),Z4046,Z7551,(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5039 u14 14) u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2162 u44 44),(R (R Z5663 u100 100) u107 107),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z3045 121),(R Z6820 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z514,(R Z4490 u100 100),(R Z7745 u28 28),Z514⟩,⟨Z1566,(R Z5262 u86 86),Z1566,Z1566⟩,⟨Z2441,Z5741,Z2441,Z2441⟩,⟨Z3384,Z6965,Z3384,Z3384⟩⟩,⟨⟨Z775,(R (R Z4813 u93 93) u96 96),Z775,Z775⟩,⟨Z1779,Z5466,Z1779,Z1779⟩,⟨(R u116 Z2648 116),Z5835,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3632,Z7122,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R Z7413 u28 28),(R u65 Z71 65)⟩,⟨Z1086,(R (R (R Z4991 u14 14) u78 78) u100 100),Z1086,Z1086⟩,⟨(R u71 Z2021 71),(R (R Z5597 u96 96) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2876,(R Z6749 u68 68),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4082 u14 14) u78 78),Z7597,(R u7 Z344 7)⟩,⟨Z1352,(R (R Z5056 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u108 Z2280 108),(R (R Z5679 u100 100) u107 107),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6845 u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z557,(R Z4594 u107 107),Z7777,Z557⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5283 u86 86) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2487 108),Z5771,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3439,(R Z7000 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z819 1),(R Z4874 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5501,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z5866,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3668,Z7158,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R Z7452 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5007 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,(R (R Z5618 u96 96) u107 107),Z2055,Z2055⟩,⟨(R u57 Z2937 57),(R Z6772 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4197 u86 86) u93 93),(R Z7644 u28 28),(R u65 Z415 65)⟩,⟨Z1377,(R (R Z5227 u86 86) u93 93),Z1377,Z1377⟩,⟨Z2319,(R Z5699 u100 100),Z2319,Z2319⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6873 u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z621 u14 14),Z4691,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1706,(R Z5309 u86 86),Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R Z5793 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3510,Z7065,Z3510,Z3510⟩⟩,⟨⟨(R u20 Z868 20),(R (R (R (R Z4928 u14 14) u78 78) u86 86) u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1909,(R (R Z5522 u93 93) u100 100),Z1909,Z1909⟩,⟨(R (R Z2770 u118 118) u125 125),Z6149,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3718,Z7203,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R Z7254 u28 28),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R (R Z4963 u14 14) u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1949,(R Z5550 u93 93),Z1949,Z1949⟩,⟨Z2836,(R Z6716 u68 68),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R Z3982 u86 86),(R Z7523 u28 28),(R u7 Z315 7)⟩,⟨(R u20 Z1200 20),(R (R (R Z5027 u14 14) u78 78) u107 107),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2117 121),(R Z5651 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6806 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z481,(R (R Z4422 u96 96) u100 100),Z7707,Z481⟩,⟨(R Z1469 u30 30),(R (R (R Z5249 u86 86) u100 100) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2408,(R Z5724 u107 107),Z2408,Z2408⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4750 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,(R Z5440 u96 96),Z1758,Z1758⟩,⟨Z2632,Z5818,Z2632,Z2632⟩,⟨Z3595,Z7100,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R Z7355 u28 28),(R u1 Z38 1)⟩,⟨Z1046,(R (R (R (R Z4979 u14 14) u78 78) u96 96) u100 100),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z5584 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2860,(R Z6734 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4061 u14 14) u78 78),Z7577,(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5044 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),(R Z5667 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3057 121),(R Z6830 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z522,(R Z4508 u100 100),(R Z7751 u28 28),Z522⟩,⟨Z1597,(R Z5266 u86 86),Z1597,Z1597⟩,⟨(R Z2450 u107 107),Z5749,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3390,Z6973,Z3390,Z3390⟩⟩,⟨⟨Z783,(R Z4825 u93 93),Z783,Z783⟩,⟨Z1790,(R Z5476 u107 107),Z1790,Z1790⟩,⟨Z2655,Z5846,Z2655,Z2655⟩,⟨Z3644,(R Z7130 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,Z7420,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1100 u30 30),(R (R (R Z4995 u14 14) u78 78) u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2035,(R Z5605 u96 96),Z2035,Z2035⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6753 u68 68),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4094 u14 14) u78 78),Z7609,(R u71 Z368 71)⟩,⟨Z1361,(R Z5211 u86 86),Z1361,Z1361⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z5683 u100 100),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨(R u62 Z3189 62),(R Z6850 u68 68),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4616 u107 107),Z7795,(R u108 Z576 108)⟩,⟨(R u1 Z1672 1),(R Z5289 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z5777,Z2507,Z2507⟩,⟨Z3446,Z7019,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z827 1),Z4888,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,Z5507,Z1879,Z1879⟩,⟨Z2726,Z5872,Z2726,Z2726⟩,⟨Z3677,Z7173,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3879,Z7465,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5011 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,(R Z5627 u96 96),Z2071,Z2071⟩,⟨(R u57 Z2941 57),(R Z6782 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4212 u86 86),(R Z7651 u28 28),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z5233 u86 86) u93 93),Z1384,Z1384⟩,⟨Z2336,(R Z5703 u100 100),Z2336,Z2336⟩,⟨(R Z3263 u125 125),Z6886,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z647 u78 78),Z4722,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1718,(R (R Z5419 u93 93) u100 100),Z1718,Z1718⟩,⟨Z2556,(R Z5797 u107 107),Z2556,Z2556⟩,⟨Z3519,Z7075,Z3519,Z3519⟩⟩,⟨⟨(R u90 Z910 90),(R (R (R Z4932 u14 14) u78 78) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1920,(R (R Z5526 u93 93) u100 100),Z1920,Z1920⟩,⟨(R u62 Z2780 62),Z6367,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3735,Z7216,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38422 ok38422)
