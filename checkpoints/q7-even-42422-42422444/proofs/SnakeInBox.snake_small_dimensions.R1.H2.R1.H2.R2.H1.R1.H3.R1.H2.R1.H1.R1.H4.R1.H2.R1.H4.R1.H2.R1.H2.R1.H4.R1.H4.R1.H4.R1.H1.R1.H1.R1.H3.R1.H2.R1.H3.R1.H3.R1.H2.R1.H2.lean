import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s27551 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126450951569419) (lf 155653) (lf 155653)) (node (lf 10994736881380318601226) (lf 8486403099391829803072) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1712209) (lf 1130512368859136032) (lf 1712209) (lf 1712209)) (lf 1720444884563509310)) (node (node (lf 3288473613) (lf 9371927857734559154200) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 8412724213885960978504) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 134702925938750) (lf 14832853197) (lf 14832853197)) (lf 3309861)) (node (node (lf 18143619751945) (lf 9371927873127721943092) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551866551) (lf 9150566962934502342742) (lf 140200551866551) (lf 140200551866551)) (node (lf 134155788370084) (lf 12349259798) (lf 134155788370084) (lf 134155788370084)) (lf 3440987)) (node (node (lf 15100813465) (lf 8486529194683838267446) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 1130507969201946632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1666396739890462770) (lf 122059079008326) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026922976333217803))) (node (node (node (lf 1089541) (lf 819738702179123224) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 954868681233039424) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 1130496976098770982) (lf 14430150867) (lf 14430150867)) (lf 3187075)) (node (node (lf 12013723795) (lf 7084387492795500675124) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 954875278302806092) (lf 12953526455) (lf 12953526455)) (node (lf 69825364418639) (lf 16845979722) (lf 69825364418639) (lf 69825364418639)) (lf 3424565)) (node (node (lf 1270046982567772170) (lf 8043618185729653817398) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 5033730115) (lf 8412724223781565628506) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 91270202834976) (lf 127008828350631) (lf 127008828350631)) (lf 3391851)) (node (node (lf 15235113123) (lf 7822320309438543102010) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 1130514566540247052) (lf 57729259970569) (lf 57729259970569)) (lf 9224480056518695862450) (lf 1026930672914726919))) (node (node (node (lf 11074183301) (lf 9371810764144247308312) (lf 11074183301) (lf 11074183301)) (node (lf 3691405331) (lf 8486529200181396406336) (lf 3691405331) (lf 3691405331)) (node (lf 186922681532436) (lf 1130512369530224682) (lf 186922681532436) (lf 186922681532436)) (lf 3227913)) (node (node (lf 14295441557) (lf 9371810779537410097204) (lf 14295441557) (lf 14295441557)) (node (lf 34638576050203) (lf 9371972922318135263308) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564942032) (lf 82472499068936) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3350935)) (node (node (lf 14832377997) (lf 7896107283534492270646) (lf 14832377997) (lf 14832377997)) (node (lf 46734412161093) (lf 1035951066711900256) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960547) (lf 11006705700) (lf 7449960547) (lf 7449960547)) (lf 3506553)) (node (node (lf 12148056197) (lf 8265096210403906191418) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 1130496975025029142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114800375) (lf 1008922871206674443))) (node (node (node (lf 106507) (lf 9150503878454858579992) (lf 106507) (lf 106507)) (node (lf 169328347742228) (lf 8265096218100487585864) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108003719927611542) (lf 138004682096688) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277077)) (node (node (lf 10256777044238889312262) (lf 7896161325630509187124) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 35738356211759) (lf 8412724220483030745172) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 7453178237092054122508) (lf 15369789635) (lf 15369789635)) (lf 3391821)) (node (node (lf 1827007) (lf 8486457137089800208438) (lf 1827007) (lf 1827007)) (node (lf 125907571875973) (lf 1130484879457419272) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438291503) (lf 12752191550) (lf 69826438291503) (lf 69826438291503)) (lf 918833285130780683)) (node (node (lf 15503515811) (lf 8486511182484352008250) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 138001058578458) (lf 114912724033677) (lf 114912724033677)) (lf 1153058410315284664) (lf 1035947767908483083)))) (node (node (node (node (lf 548875) (lf 139646433312779) (lf 548875) (lf 548875)) (node (lf 11476967565) (lf 7822338327135587500096) (lf 11476967565) (lf 11476967565)) (node (lf 101553310987325458780586000) (lf 16845635616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445881521099197104318)) (node (node (lf 3288604689) (lf 8486529178191163850776) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 9371954905720602493000) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843421) (lf 16443277380) (lf 1843421) (lf 1843421)) (lf 3260711)) (node (node (lf 101715094462613) (lf 9371954894725486215220) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 1008923971389489238) (lf 1581121) (lf 1581121)) (node (lf 57731273482311) (lf 828750302701420570) (lf 57731273482311) (lf 57731273482311)) (lf 3211615)) (node (node (lf 2885984291) (lf 1035927976967716918) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 16442785800) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007251) (lf 122059347443786) (lf 2007251) (lf 2007251)) (lf 1144016568389681163))) (node (node (node (lf 4630585349) (lf 7527109335172172431384) (lf 4630585349) (lf 4630585349)) (node (lf 1369129474381430800) (lf 8412679173491640680512) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698602707) (lf 1130511269750145062) (lf 14698602707) (lf 14698602707)) (lf 3252619)) (node (node (lf 46732801122323) (lf 8412553066105004310580) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711622839) (lf 963882477557563468) (lf 16711622839) (lf 16711622839)) (node (lf 15101321431) (lf 1130525566220091472) (lf 15101321431) (lf 15101321431)) (lf 3408183)) (node (node (lf 1269907) (lf 837769593363054646) (lf 1269907) (lf 1269907)) (node (lf 14161584323) (lf 8486529214475047567450) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 12349341728) (lf 135805189808295) (lf 135805189808295)) (lf 3309935)) (node (node (lf 1315079680977813508) (lf 8412616119798322495546) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 114912455614661) (lf 1130525561656688652) (lf 114912455614661) (lf 114912455614661)) (lf 2007221) (lf 109958276907015))) (node (node (node (lf 188423) (lf 8043681219631762702360) (lf 188423) (lf 188423)) (node (lf 12148170915) (lf 1035933474525855808) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 1130525563669954602) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149)) (node (node (lf 12147925125) (lf 8265042163909842763828) (lf 12147925125) (lf 12147925125)) (node (lf 1414162721943142426) (lf 1117004865827848268) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564843680) (lf 828755799051681800) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506497)) (node (node (lf 120957017735308) (lf 900819988146356278) (lf 120957017735308) (lf 120957017735308)) (node (lf 55531042021381) (lf 9372063005305799114848) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076604459) (lf 122056931524646) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 15369412773) (lf 9371900854828492554298) (lf 15369412773) (lf 15369412773)) (node (lf 14631403723) (lf 1130512368188047382) (lf 14631403723) (lf 14631403723)) (lf 17114783975) (lf 116555346771979))) (node (node (node (lf 1155085) (lf 8486457120597125791768) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319124) (lf 9371900862525073948744) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1558297154224275530) (lf 2007224) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293463)) (node (node (lf 12282175639) (lf 954862084163272756) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705591) (lf 8486529211176512684116) (lf 69823216705591) (lf 69823216705591)) (node (lf 1035953273856082082) (lf 8191120057635816423436) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375445)) (node (node (lf 53328528744465) (lf 8265105215404137693238) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377182341) (lf 1103469878763061256) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248936145) (lf 13960151120) (lf 17248936145) (lf 17248936145)) (lf 98963160465415)) (node (node (lf 11208532105) (lf 1026922976736215098) (lf 11208532105) (lf 11208532105)) (node (lf 990904631520952460) (lf 16442933274) (lf 990904631520952460) (lf 990904631520952460)) (lf 2056411) (lf 1026943867054456839)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264952076524132401176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11409850508) (lf 8412634137495366893632) (lf 11409850508) (lf 11409850508)) (node (lf 15101206729) (lf 1130496975964553252) (lf 15101206729) (lf 15101206729)) (lf 17249067201)) (node (node (lf 1812111379) (lf 1035911484293300248) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 9371972920119112007752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1130514570432561222) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 101715631349897) (lf 9371972909123995729972) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926222913568) (lf 1026938369899003990) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808365639) (lf 101165404913690) (lf 61029808365639) (lf 61029808365639)) (lf 3408225)) (node (node (lf 11208532131) (lf 9372062982216054931510) (lf 11208532131) (lf 11208532131)) (node (lf 126458200129735) (lf 1130485979237498892) (lf 126458200129735) (lf 126458200129735)) (node (lf 2023635) (lf 1071978764487688286) (lf 2023635) (lf 2023635)) (lf 1008911876090232843))) (node (node (node (lf 4630683653) (lf 8486340027006813945880) (lf 4630683653) (lf 4630683653)) (node (lf 1369129474381430800) (lf 8265123235300205346880) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569875) (lf 16443031590) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 10182836929063844724740) (lf 7527136372163099492404) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 9150566957436944203852) (lf 12416622745) (lf 12416622745)) (node (lf 17114587351) (lf 16846143582) (lf 17114587351) (lf 17114587351)) (lf 3391803)) (node (node (lf 14698111123) (lf 7822284278442500816950) (lf 14698111123) (lf 14698111123)) (node (lf 15235342531) (lf 9371981937213971415130) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 114359947362336) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424627)) (node (node (lf 12148056227) (lf 7822338323837052616762) (lf 12148056227) (lf 12148056227)) (node (lf 114362699792580) (lf 1130491477332590612) (lf 114362699792580) (lf 114362699792580)) (lf 8121147479) (lf 1026932871938015239))) (node (node (node (lf 9739988966106397196292) (lf 900803495471939608) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388627) (lf 9372062987713613070400) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 138001460478000) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162383)) (node (node (lf 7822230218758660702340) (lf 9371846808334429126708) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998078634) (lf 8412679184486756958292) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181475939) (lf 999900281473581064) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 1319063) (lf 8043699250522946633782) (lf 1319063) (lf 1319063)) (node (lf 125907571876035) (lf 1117018059967381604) (lf 125907571876035) (lf 125907571876035)) (node (lf 827469) (lf 101166478655530) (lf 827469) (lf 827469)) (lf 3441023)) (node (node (lf 56628540137507) (lf 8486466146488078221370) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 1130525562327777302) (lf 44535388921925) (lf 44535388921925)) (lf 16577781943) (lf 1026938369496236039))) (node (node (node (lf 13758472325) (lf 8265105198911463276568) (lf 13758472325) (lf 13758472325)) (node (lf 34638307680279) (lf 8486466154184659615816) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765570287405265141786) (lf 138004682702958) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277083)) (node (node (lf 14429642899) (lf 8412679166894570913844) (lf 14429642899) (lf 14429642899)) (node (lf 11732696719070832541742) (lf 1035944469642133588) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 57731139264549) (lf 122055186694156) (lf 57731139264549) (lf 57731139264549)) (lf 3490133)) (node (node (lf 1297089471455625232) (lf 9371909859828724056118) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8412670170696942895236) (lf 1130494775062216712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17181819088) (lf 107764890763326) (lf 17181819088) (lf 17181819088)) (lf 837769590141796363)) (node (node (lf 12349391012) (lf 1116994970223198266) (lf 12349391012) (lf 12349391012)) (node (lf 6376005711) (lf 1130494776672829472) (lf 6376005711) (lf 6376005711)) (lf 2105589) (lf 123152416636939)))) (node (node (node (node (lf 1335443) (lf 9371756720948718764056) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 7896161332227578953792) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1130512369127571492) (lf 6107603027) (lf 6107603027)) (lf 2105569)) (node (node (lf 10403094675) (lf 9372062965723380514840) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719541) (lf 1144024264971468872) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701911) (lf 138001997692998) (lf 69825498701911) (lf 69825498701911)) (lf 3260721)) (node (node (lf 828746454143238280) (lf 1144013269855191092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922720) (lf 9371981935014948159574) (lf 140750441922720) (lf 140750441922720)) (node (lf 108203214782563847118798886) (lf 101165405372442) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845)) (node (node (lf 11476983971) (lf 8486367067296275890234) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1130496974353940492) (lf 40136939708425) (lf 40136939708425)) (lf 2056371) (lf 105560230330375))) (node (node (node (lf 11074084997) (lf 7896071238244798824472) (lf 11074084997) (lf 11074084997)) (node (lf 3557187619) (lf 9371927879724791709760) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647172) (lf 138000118186026) (lf 186922681647172) (lf 186922681647172)) (lf 3547567)) (node (node (lf 12147925139) (lf 8265006135112823734324) (lf 12147925139) (lf 12147925139)) (node (lf 136902151184537) (lf 1008918473831350348) (lf 136902151184537) (lf 136902151184537)) (node (lf 193520556818512) (lf 138003608305758) (lf 193520556818512) (lf 193520556818512)) (lf 3162431)) (node (node (lf 10805797005) (lf 8486367065097252634678) (lf 10805797005) (lf 10805797005)) (node (lf 1613893) (lf 8486529217773582450784) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 12349374500) (lf 57731273498697) (lf 57731273498697)) (lf 3408249)) (node (node (lf 125906229436579) (lf 8486421110491804434490) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 16442884116) (lf 1663051) (lf 1663051)) (lf 8523800631) (lf 112157300195339))) (node (node (node (lf 10268778629) (lf 8265060162915189489688) (lf 10268778629) (lf 10268778629)) (node (lf 1482805) (lf 918844282260521032) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 2007088) (lf 122609976533143) (lf 122609976533143)) (lf 3293455)) (node (node (lf 47832446984211) (lf 8412634130898297126964) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564735) (lf 8412697198885266473044) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 114358336749576) (lf 6913024035) (lf 6913024035)) (lf 3293511)) (node (node (lf 1564827) (lf 9371864823832450269238) (lf 1564827) (lf 1564827)) (node (lf 117111747322053) (lf 1144040757645885542) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076833839) (lf 1507376) (lf 61030076833839) (lf 61030076833839)) (lf 1026904284635267083)) (node (node (lf 10847144912192639614982) (lf 8412697184591615311930) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12248998395249496195084) (lf 1130493676758532122) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 206716307161192) (lf 1117010363385823243))) (node (node (node (lf 647179) (lf 9371909843336049639448) (lf 647179) (lf 647179)) (node (lf 11437512784544503578646) (lf 8412697192288196706376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029609626) (lf 1130517868430622782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244321)) (node (node (lf 1253401) (lf 8265123228703135580212) (lf 1253401) (lf 1253401)) (node (lf 12953575607) (lf 8265123247394833252438) (lf 12953575607) (lf 12953575607)) (node (lf 57731139018789) (lf 9932963860) (lf 57731139018789) (lf 57731139018789)) (lf 3424599)) (node (node (lf 1843361) (lf 9371927874227233570870) (lf 1843361) (lf 1843361)) (node (lf 47833655337027) (lf 137997836484616) (lf 47833655337027) (lf 47833655337027)) (node (lf 974899) (lf 108864805060676) (lf 974899) (lf 974899)) (lf 1116992771199516683)) (node (node (lf 12349374600) (lf 7896107289032050409536) (lf 12349374600) (lf 12349374600)) (node (lf 7449731147) (lf 1103486373048336416) (lf 7449731147) (lf 7449731147)) (lf 2089087) (lf 125351439925259))))) (node (node (node (node (node (lf 286725) (lf 1117019159478976523) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 900825485704495168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412361) (lf 1130514567882424352) (lf 53331750412361) (lf 53331750412361)) (lf 9445881521099734106334)) (node (node (lf 2214731785) (lf 8412724187497681911832) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 8486511190180933402696) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810651) (lf 138001460822078) (lf 1810651) (lf 1810651)) (lf 3162407)) (node (node (lf 1261025489527685140) (lf 8412724202890844700724) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17114325179) (lf 9371927891819419615318) (lf 17114325179) (lf 17114325179)) (node (lf 1099004218327990436) (lf 107762206408726) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473755)) (node (node (lf 15101075617) (lf 1026920777712959542) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 1130511267736879112) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023669) (lf 13288407110) (lf 2023669) (lf 2023669)) (lf 1035930175722176523))) (node (node (node (lf 872488965) (lf 9371765728147973521432) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 9150539929242110165056) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 137999849750566) (lf 14698586323) (lf 14698586323)) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 7379535397975390371892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719513) (lf 9371900864724097204300) (lf 106115288719513) (lf 106115288719513)) (node (lf 12913153249393756520526) (lf 1130525565817438282) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3506485)) (node (node (lf 1270064574753816586) (lf 8264979114614571089974) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 5033746499) (lf 8486511200076538052698) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 828755800662294560) (lf 135805726941383) (lf 135805726941383)) (lf 3441003)) (node (node (lf 8338730055520019054755) (lf 7896107285733515526202) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 1130517865075179532) (lf 57729796874249) (lf 57729796874249)) (lf 2040053) (lf 1026930672914726923))) (node (node (node (lf 13221666949) (lf 7527172385566955733016) (lf 13221666949) (lf 13221666949)) (node (lf 3959840803) (lf 1026926275271098432) (lf 3959840803) (lf 3959840803)) (node (lf 1098999269653364932) (lf 1130514568553513002) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260681)) (node (node (lf 99516071190661) (lf 7822320306140008218676) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414164371814629418) (lf 1035940071595622476) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1013431976714698912) (lf 828747002958528520) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375425)) (node (node (lf 14832279693) (lf 8043681236124437119030) (lf 14832279693) (lf 14832279693)) (node (lf 55530505183301) (lf 9371981940512506298464) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960523) (lf 12349390886) (lf 7449960523) (lf 7449960523)) (lf 3539321)) (node (node (lf 15369412773) (lf 8412670162993851039802) (lf 15369412773) (lf 15369412773)) (node (lf 120410282221763) (lf 137998776008726) (lf 120410282221763) (lf 120410282221763)) (lf 16712130791) (lf 1026937269984591879))) (node (node (node (lf 221195) (lf 7896161310237346398232) (lf 221195) (lf 221195)) (node (lf 101716973740181) (lf 8412670170690432434248) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553853078) (lf 138001461477438) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162391)) (node (node (lf 10256777044238822162438) (lf 8265096207105371308084) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823350956087) (lf 8486511196778003169364) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 87970325725196) (lf 15369789603) (lf 15369789603)) (lf 3457357)) (node (node (lf 999903581619568790) (lf 954863183674900534) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 125908377247941) (lf 1130485978969063432) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503516619794991923246) (lf 13154844740) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1026919677798285319)) (node (node (lf 15503646887) (lf 1008908578226700346) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301325) (lf 1130507970409906202) (lf 121510062301325) (lf 121510062301325)) (lf 1153058410315284664) (lf 119853881704459)))) (node (node (node (node (lf 286739) (lf 1144050653250650123) (lf 286739) (lf 286739)) (node (lf 1392804) (lf 7896125303430559924288) (lf 1392804) (lf 1392804)) (node (lf 12396576851988690042896) (lf 1130525562998865952) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249067257)) (node (node (lf 5436088337) (lf 1026904285038542872) (lf 5436088337) (lf 5436088337)) (node (lf 135801968320663) (lf 8486529204579442917448) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 16845930564) (lf 14832804045) (lf 14832804045)) (lf 3309863)) (node (node (lf 101715094462601) (lf 8486529193584326639668) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356162593) (lf 9150593984532266614870) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 7453205266386399789082) (lf 61029942616135) (lf 61029942616135)) (lf 3277151)) (node (node (lf 6644080675) (lf 9371981917422762115126) (lf 6644080675) (lf 6644080675)) (node (lf 127008023044291) (lf 16845438984) (lf 127008023044291) (lf 127008023044291)) (node (lf 2007219) (lf 14899019870) (lf 2007219) (lf 2007219)) (lf 954868679756480523))) (node (node (node (lf 1409392645) (lf 7896044216647034552344) (lf 1409392645) (lf 1409392645)) (node (lf 167130062790702) (lf 8486466149786613104704) (lf 167130062790702) (lf 167130062790702)) (node (lf 14430134467) (lf 1130512369261789222) (lf 14430134467) (lf 14430134467)) (lf 3260675)) (node (node (lf 29138736029701) (lf 8486340042399976734772) (lf 29138736029701) (lf 29138736029701)) (node (lf 136901614297241) (lf 8412697194487219961932) (lf 136901614297241) (lf 136901614297241)) (node (lf 17114603743) (lf 138002668781648) (lf 17114603743) (lf 17114603743)) (lf 3424567)) (node (node (lf 1532059) (lf 9150422830154240180278) (lf 1532059) (lf 1532059)) (node (lf 15235326147) (lf 1026940568922259546) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 104464342564896) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023)) (node (node (lf 1315106070263537698) (lf 8486403096093294919738) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 110514274869385) (lf 1130534357749841932) (lf 110514274869385) (lf 110514274869385)) (lf 2023543) (lf 954875276826345483))) (node (node (node (lf 319495) (lf 8265042148516679974936) (lf 319495) (lf 319495)) (node (lf 12148170899) (lf 9371981922920320254016) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 138000118644778) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244301)) (node (node (lf 14295408773) (lf 8412616116499787612212) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276715) (lf 1144026463994724428) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214430625952) (lf 855785093397463048) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3522881)) (node (node (lf 120956615032972) (lf 9150485880549023481910) (lf 120956615032972) (lf 120956615032972)) (node (lf 97926681079912863791333380) (lf 1035953265735155812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355938164155175485482) (lf 11140923430) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3359103)) (node (node (lf 15369281669) (lf 8043744288718243676218) (lf 15369281669) (lf 15369281669)) (node (lf 119860459299010) (lf 1130514567211335702) (lf 119860459299010) (lf 119860459299010)) (lf 17114783959) (lf 1117009263874179083))) (node (node (node (lf 1206973497100812292) (lf 954846691000483864) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1098977826827436180) (lf 8043744296414825070664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275482) (lf 2056376) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490073)) (node (node (lf 14429659287) (lf 9371900851529957670964) (lf 14429659287) (lf 14429659287)) (node (lf 69823216672815) (lf 1026937270387376212) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 12349177868) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 53330676293657) (lf 8412679167994082541622) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172896167502018) (lf 1130491476527284232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17181819088) (lf 14899675230) (lf 17181819088) (lf 17181819088)) (lf 98963160465419)) (node (node (lf 12416508041) (lf 9150611983537613340730) (lf 12416508041) (lf 12416508041)) (node (lf 990906280989720716) (lf 1130525562596212762) (lf 990906280989720716) (lf 990906280989720716)) (lf 2056379) (lf 1026943867054456843)))) (node (node (node (node (lf 1204357) (lf 8412526029114077249560) (lf 1204357) (lf 1204357)) (node (lf 1343628) (lf 8486421113790339317824) (lf 1343628) (lf 1343628)) (node (lf 123159329734856) (lf 137999715532836) (lf 123159329734856) (lf 123159329734856)) (lf 2105593)) (node (node (lf 1812127763) (lf 9371981900930087698456) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1035937872572366920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 1130517868967493702) (lf 53332690034775) (lf 53332690034775)) (lf 3178801)) (node (node (lf 6789122479188201341064) (lf 1035926877456089140) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691389089) (lf 9150611998930776129622) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808365607) (lf 909811792090628122) (lf 61029808365607) (lf 61029808365607)) (lf 3440993)) (node (node (lf 11476967587) (lf 7379562422871689527354) (lf 11476967587) (lf 11476967587)) (node (lf 126458200121538) (lf 1130488178260787212) (lf 126458200121538) (lf 126458200121538)) (lf 2023603) (lf 1026926274868150279))) (node (node (node (lf 4630814725) (lf 9371783742546483036184) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 8412697187890150195264) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 16845684774) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3416479)) (node (node (lf 10268876947) (lf 7822284277342989189172) (lf 10268876947) (lf 10268876947)) (node (lf 16711622837) (lf 9371927886321861476428) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479638) (lf 2007144) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3440955)) (node (node (lf 14698373275) (lf 7896071254737473241142) (lf 14698373275) (lf 14698373275)) (node (lf 14161633475) (lf 1117012562409242714) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 10738270240) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506547)) (node (node (lf 15369281699) (lf 8043699252721969889338) (lf 15369281699) (lf 15369281699)) (node (lf 936859236700815496) (lf 1130494775867523092) (lf 936859236700815496) (lf 936859236700815496)) (lf 8121147447) (lf 1026932871938015243))) (node (node (node (lf 79791760533807327459983364) (lf 9371846792941266337816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550824099) (lf 8043699260418551283784) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672278) (lf 138001863180336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211535)) (node (node (lf 1237015) (lf 7822338320538517733428) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 963886875604074580) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778806307) (lf 107761266884616) (lf 6778806307) (lf 6778806307)) (lf 3211591)) (node (node (lf 1564833) (lf 8265060179407863906358) (lf 1564833) (lf 1564833)) (node (lf 117111747289283) (lf 1144039658134257764) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 12349423658) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 56628540203047) (lf 963872581952913466) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448843) (lf 137998776467478) (lf 5436448843) (lf 5436448843)) (lf 16577650871) (lf 1026938369496236043))) (node (node (node (lf 13758472325) (lf 8412679151501408124952) (lf 13758472325) (lf 13758472325)) (node (lf 30239992635415) (lf 963880278534307912) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 1103490773108179006) (lf 122610245001371) (lf 122610245001371)) (lf 3293467)) (node (node (lf 118209782145171) (lf 8486466143189543338036) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691405495) (lf 9371981933915436531796) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778806341) (lf 828744804740546580) (lf 6778806341) (lf 6778806341)) (lf 3539285)) (node (node (lf 10625756967207516176400) (lf 8265123229802647207990) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 8412670172895966150788) (lf 1103475376321282056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2097360) (lf 108864402407486) (lf 2097360) (lf 2097360)) (lf 864791188308672523)) (node (node (lf 11141415048) (lf 1144016568390074426) (lf 11141415048) (lf 11141415048)) (node (lf 7449747535) (lf 1130496975696117792) (lf 7449747535) (lf 7449747535)) (lf 2105565) (lf 1117015860944044043)))) (node (node (node (node (lf 1597587) (lf 6863008534118911098904) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 8265096213702441074752) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1130514568150859812) (lf 6107619411) (lf 6107619411)) (lf 2105537)) (node (node (lf 12013707411) (lf 7084369478396991160372) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 9372062992111659581512) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701903) (lf 1130534361642156102) (lf 69825498701903) (lf 69825498701903)) (lf 3309873)) (node (node (lf 828750302635278472) (lf 7084387493895012302902) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 140750441873568) (lf 1117010363385987158) (lf 140750441873568) (lf 140750441873568)) (node (lf 108203214755541699262988326) (lf 7453340374375221149722) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457381)) (node (node (lf 12013854883) (lf 864793390150582330) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 137998104920076) (lf 44535120453641) (lf 44535120453641)) (lf 1859795) (lf 105560230330379))) (node (node (node (lf 13221568645) (lf 8412580072309605793816) (lf 13221568645) (lf 13221568645)) (node (lf 3557187603) (lf 8412724209487914467392) (lf 3557187603) (lf 3557187603)) (node (lf 186922681647124) (lf 138001058709546) (lf 186922681647124) (lf 186922681647124)) (lf 3383707)) (node (node (lf 14295408787) (lf 8412580087702768582708) (lf 14295408787) (lf 14295408787)) (node (lf 16711622809) (lf 8486529206778466173004) (lf 16711622809) (lf 16711622809)) (node (lf 193520556818464) (lf 1130534363252768862) (lf 193520556818464) (lf 193520556818464)) (lf 3244351)) (node (node (lf 10403094669) (lf 864791191127326774) (lf 10403094669) (lf 10403094669)) (node (lf 46734143692867) (lf 1026943867457142880) (lf 46734143692867) (lf 46734143692867)) (node (lf 66527500755017) (lf 104464611000356) (lf 66527500755017) (lf 66527500755017)) (lf 3424633)) (node (node (lf 1482917) (lf 918836585679126586) (lf 1482917) (lf 1482917)) (node (lf 58829979623499) (lf 1130488178931875862) (lf 58829979623499) (lf 58829979623499)) (lf 7986798679) (lf 1117004865827602443))) (node (node (node (lf 13490004101) (lf 8412634115505134338072) (lf 13490004101) (lf 13490004101)) (node (lf 169328347856932) (lf 9150503904843137646664) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108007568553951430) (lf 2056240) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326223)) (node (node (lf 10256632912558071889926) (lf 8486421107193269551156) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356244535) (lf 8486484175180238897236) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459523) (lf 9127657480) (lf 7181459523) (lf 7181459523)) (lf 3342663)) (node (node (lf 1826971) (lf 8043735279319965663286) (lf 1826971) (lf 1826971)) (node (lf 125907840344261) (lf 9372063008604333998182) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826438324303) (lf 852016) (lf 69826438324303) (lf 69826438324303)) (lf 1035911484024225803)) (node (node (lf 10847144912193109417990) (lf 981886980462428218) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 1130494776270176282) (lf 114912724082885) (lf 114912724082885)) (lf 25233924214) (lf 1144031961552699403))) (node (node (node (lf 9961593105863934033926) (lf 8265123213309972791320) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11437512780695877238806) (lf 8486484168583169130568) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224362949183415074970) (lf 16443228222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277089)) (node (node (lf 18143619768341) (lf 8412697181293080428596) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200686117047) (lf 8412697199984778100822) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778560549) (lf 828750302432985110) (lf 6778560549) (lf 6778560549)) (lf 3490135)) (node (node (lf 12953329817) (lf 8412724203990356328502) (lf 12953329817) (lf 12953329817)) (node (lf 56630687899719) (lf 134702523547656) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 114362363281476) (lf 811091) (lf 811091)) (lf 864793387331960843)) (node (node (lf 1400875) (lf 8043681241621995257920) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1130507970812559392) (lf 6375989319) (lf 6375989319)) (lf 69826438225983) (lf 1117018059967332363))))) (node (node (node (node (node (lf 548869) (lf 1144040757645852683) (lf 548869) (lf 548869)) (node (lf 12550758563) (lf 9150485886046581620800) (lf 12550758563) (lf 12550758563)) (node (lf 53331750395977) (lf 1130517866417356832) (lf 53331750395977) (lf 53331750395977)) (lf 9445881521099734106302)) (node (node (lf 3288473609) (lf 8486511163792654336024) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 1008916274808094792) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 1130534361105285182) (lf 15101305045) (lf 15101305045)) (lf 3211559)) (node (node (lf 1261025489527685128) (lf 8486511179185817124916) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 17114325175) (lf 8412724221582542372950) (lf 17114325175) (lf 17114325175)) (node (lf 134155788124324) (lf 114359276273686) (lf 134155788124324) (lf 134155788124324)) (lf 3490139)) (node (node (lf 1335331) (lf 9150611981338590085174) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1130512367248523272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056437) (lf 999907975907491910) (lf 2056437) (lf 2056437)) (lf 102261695397899))) (node (node (node (lf 1409359877) (lf 7084387477402337886232) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 9371900858127027437632) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1103486373450989606) (lf 14295916739) (lf 14295916739)) (lf 3219847)) (node (node (lf 1220629) (lf 8043618184630142189620) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 8265105227498765598796) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195735) (lf 138002266128458) (lf 123710025195735) (lf 123710025195735)) (lf 3522869)) (node (node (lf 1270064576834265098) (lf 8412553067204515938358) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 13356277955) (lf 1008926170412744794) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 93469226123296) (lf 135805726941351) (lf 135805726941351)) (lf 3162479)) (node (node (lf 1351717) (lf 8043681238323460374586) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023300) (lf 16442818572) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 2007269) (lf 1035937872303685639))) (node (node (node (lf 13221798021) (lf 7822320290746845429784) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 9150611986836148224064) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 1130517867088445482) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293449)) (node (node (lf 117108257235077) (lf 7896107282434980642868) (lf 117108257235077) (lf 117108257235077)) (node (lf 1414164371814629402) (lf 9150621000632472748108) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214564941984) (lf 828750301493461000) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408193)) (node (node (lf 87971266199692) (lf 8265042165009354391606) (lf 87971266199692) (lf 87971266199692)) (node (lf 55531042054213) (lf 1117015860944126048) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960491) (lf 104464745218086) (lf 7449960491) (lf 7449960491)) (lf 3187075)) (node (node (lf 15369281669) (lf 8486457139288823463994) (lf 15369281669) (lf 15369281669)) (node (lf 119860459299010) (lf 1130507970141470742) (lf 119860459299010) (lf 119860459299010)) (lf 16712130775) (lf 1026937269984591883))) (node (node (node (lf 352267) (lf 8265096191712208519192) (lf 352267) (lf 352267)) (node (lf 101716973625493) (lf 8486457146985404858440) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 138001998348358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227927)) (node (node (lf 10268893331) (lf 8412670159695316156468) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956079) (lf 1008922871877861460) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007363) (lf 7010528436916257636364) (lf 15504007363) (lf 15504007363)) (lf 3178833)) (node (node (lf 1318945) (lf 9371900852629469298742) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 1103466580228128776) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718439) (lf 13289062470) (lf 17114718439) (lf 17114718439)) (lf 1026919677798285323)) (node (node (lf 126456052375714) (lf 9371954898024021098554) (lf 126456052375714) (lf 126456052375714)) (node (lf 990906280989769924) (lf 1130512368456482842) (lf 990906280989769924) (lf 990906280989769924)) (lf 140754200461496) (lf 1117012562409111563)))) (node (node (node (node (lf 548883) (lf 7379508360984463310872) (lf 548883) (lf 548883)) (node (lf 11409850508) (lf 8043699256020504772672) (lf 11409850508) (lf 11409850508)) (node (lf 14027432137) (lf 137999447556128) (lf 14027432137) (lf 14027432137)) (lf 2105599)) (node (node (lf 5436219409) (lf 9150611964845915668504) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 1026930673317609544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810645) (lf 1130525565414785092) (lf 1810645) (lf 1810645)) (lf 3195179)) (node (node (lf 88520954912905) (lf 1026919678201331764) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 9371954913417183887446) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 87971265249306) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 2886000675) (lf 1116992771199942710) (lf 2886000675) (lf 2886000675)) (node (lf 117661167575234) (lf 1130525561388253192) (lf 117661167575234) (lf 117661167575234)) (node (lf 2056439) (lf 130856782774366) (lf 2056439) (lf 2056439)) (lf 963875879145439243))) (node (node (node (lf 2483134469) (lf 8264979098121896673304) (lf 2483134469) (lf 2483134469)) (node (lf 167129056133136) (lf 963875880487796800) (lf 167129056133136) (lf 167129056133136)) (node (lf 14430134419) (lf 1130514568285077542) (lf 14430134419) (lf 14430134419)) (lf 3293443)) (node (node (lf 46732801155093) (lf 837768493851426868) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 8486484170782192386124) (lf 12953526453) (lf 12953526453)) (node (lf 14967070935) (lf 1130534362313244752) (lf 14967070935) (lf 14967070935)) (lf 3522871)) (node (node (lf 1794203) (lf 9371783759039157452854) (lf 1794203) (lf 1794203)) (node (lf 13624729795) (lf 9150612001129799385178) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 107762877497376) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091)) (node (node (lf 1315106069256880132) (lf 900822187169611834) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455614601) (lf 1103464382010146836) (lf 114912455614601) (lf 114912455614601)) (lf 8523817079) (lf 981896874993221643))) (node (node (node (lf 581639) (lf 8412616101106624823320) (lf 581639) (lf 581639)) (node (lf 12550856883) (lf 1116998268758081600) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1130534359763107882) (lf 1761367) (lf 1761367)) (lf 3260685)) (node (node (lf 14295670933) (lf 900818888634728500) (lf 14295670933) (lf 14295670933)) (node (lf 105015911211163) (lf 8043744303011894837332) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 936849886690279432) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 120957017686156) (lf 9371846809433940754486) (lf 120957017686156) (lf 120957017686156)) (node (lf 112713432342723) (lf 9150621013826612281444) (lf 112713432342723) (lf 112713432342723)) (node (lf 876645) (lf 999890383721447462) (lf 876645) (lf 876645)) (lf 3383707)) (node (node (lf 125906229436549) (lf 8265105217603160948794) (lf 125906229436549) (lf 125906229436549)) (node (lf 14631395522) (lf 16442900502) (lf 14631395522) (lf 14631395522)) (lf 17114783927) (lf 1144030862041055243))) (node (node (node (lf 9887797105876965343236) (lf 9371900836136794882072) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1098979476296204436) (lf 8265105225299742343240) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1558297154224209946) (lf 138003608961118) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195163)) (node (node (lf 118209782161559) (lf 8043744285419708792884) (lf 118209782161559) (lf 118209782161559)) (node (lf 11732696719620923932718) (lf 9150611997831264501844) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 7047258211) (lf 111060070252556) (lf 7047258211) (lf 7047258211)) (lf 3424597)) (node (node (lf 53330676293649) (lf 8486466144289054965814) (lf 53330676293649) (lf 53330676293649)) (node (lf 7822338331541218279556) (lf 1103472077786349576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2097390) (lf 1507432) (lf 2097390) (lf 2097390)) (lf 1116991671687872523)) (node (node (lf 12416491657) (lf 9371972912422530613306) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 1130534358689366042) (lf 5436465227) (lf 5436465227)) (lf 2105595) (lf 1035951066443415559)))) (node (node (node (node (lf 1335429) (lf 8486313005409049673752) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 918839884214009920) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1130507971080994852) (lf 1728595) (lf 1728595)) (lf 17249018081)) (node (node (lf 5570224147) (lf 1116976278525526040) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 9371981927318366765128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034767) (lf 16443293766) (lf 53332690034767) (lf 53332690034767)) (lf 3211569)) (node (node (lf 720660063086346376) (lf 9371981916323250487348) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140750441922744) (lf 9371972927815693402198) (lf 140750441922744) (lf 140750441922744)) (node (lf 61029808136231) (lf 855785094605422618) (lf 61029808136231) (lf 61029808136231)) (lf 3490145)) (node (node (lf 12013838499) (lf 8043645209526441345082) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1130491476795719692) (lf 1646665) (lf 1646665)) (lf 2056419) (lf 1026926274868150283))) (node (node (node (lf 9463472261) (lf 7379562404179991855128) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 8486484164185122619456) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1130525563401519142) (lf 1744981) (lf 1744981)) (lf 3449251)) (node (node (lf 99516071190675) (lf 7896071253637961613364) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526425) (lf 8412724216084984234060) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 2056296) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 14698373275) (lf 8043645207327418089526) (lf 14698373275) (lf 14698373275)) (node (lf 15235375299) (lf 1144034160576118874) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 91270471270436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619)) (node (node (lf 12148056227) (lf 8265060181606887161914) (lf 12148056227) (lf 12148056227)) (node (lf 110514207752328) (lf 137998641790996) (lf 110514207752328) (lf 110514207752328)) (lf 8523800679) (lf 1035940071326973963))) (node (node (node (lf 9740205138888510980100) (lf 7822338305145354944536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550824083) (lf 8412634141893413404744) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 138001997414448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244303)) (node (node (lf 30238247673875) (lf 8043699249423435006004) (lf 30238247673875) (lf 30238247673875)) (node (lf 1126004372998013082) (lf 9371909876321398472788) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181492323) (lf 108860778528776) (lf 7181492323) (lf 7181492323)) (lf 3227975)) (node (node (lf 1826977) (lf 8412634131997808754742) (lf 1826977) (lf 1826977)) (node (lf 125907840311491) (lf 9372063007504822370404) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324327) (lf 909820590197129258) (lf 69826438324327) (lf 69826438324327)) (lf 3539327)) (node (node (lf 10846928735012479320070) (lf 9371909862027747311674) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996997) (lf 1130534358420930582) (lf 5167996997) (lf 5167996997)) (lf 2039929) (lf 1035945568885194763))) (node (node (node (lf 1679501) (lf 8486466127796380549144) (lf 1679501) (lf 1679501)) (node (lf 34638307581975) (lf 9371909869724328706120) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 1130512370872401982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178785)) (node (node (lf 14429905047) (lf 963869283418030132) (lf 14429905047) (lf 14429905047)) (node (lf 12953575611) (lf 1117009263874359380) (lf 12953575611) (lf 12953575611)) (node (lf 7047258181) (lf 828750302298767380) (lf 7047258181) (lf 7047258181)) (lf 3359063)) (node (node (lf 1319065) (lf 8412697182392592056374) (lf 1319065) (lf 1319065)) (node (lf 8412670172896167501956) (lf 1130496974085505032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974947) (lf 12751536190) (lf 974947) (lf 974947)) (lf 1026920777309929483)) (node (node (lf 101166211170440) (lf 9372062984415078187066) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 137999447097376) (lf 5302214727) (lf 5302214727)) (lf 2007261) (lf 1035953265466703883)))) (node (node (node (node (lf 1597603) (lf 7084369463003828371480) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 8412670166292385923136) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 1130525563267301412) (lf 5839151171) (lf 5839151171)) (lf 17248821441)) (node (node (lf 14161191059) (lf 8412535051706494795828) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974297) (lf 8265096220299510841420) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451415) (lf 1130517869235929162) (lf 69825364451415) (lf 69825364451415)) (lf 3375413)) (node (node (lf 828750302635262088) (lf 7379535399074901999670) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1597507) (lf 1144031961552863318) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 10335617050) (lf 131407143526599) (lf 131407143526599)) (lf 3457383)) (node (node (lf 15235080355) (lf 9150449853951027707962) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 1130507969470382092) (lf 57729259986953) (lf 57729259986953)) (lf 1859763) (lf 1144019866924613643))) (node (node (node (lf 10000375941) (lf 8486367048604578218008) (lf 10000375941) (lf 10000375941)) (node (lf 3959873587) (lf 8486511185782886891584) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 1130507971483648042) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178761)) (node (node (lf 117110136283283) (lf 8486367063997741006900) (lf 117110136283283) (lf 117110136283283)) (node (lf 9150449853405433594008) (lf 1026932872340865100) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1585320401457250336) (lf 828743704423596040) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277119)) (node (node (lf 14832328845) (lf 9150449851752004452406) (lf 14832328845) (lf 14832328845)) (node (lf 46734412128323) (lf 9150612004428334268512) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500738633) (lf 108862657576996) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 1351813) (lf 7896161328929044070458) (lf 1351813) (lf 1351813)) (node (lf 58829979639883) (lf 1130491477466808342) (lf 58829979639883) (lf 58829979639883)) (lf 7986798647) (lf 1144026463994478603))) (node (node (node (lf 13490135177) (lf 8486421091800106762264) (lf 13490135177) (lf 13490135177)) (node (lf 169328347856916) (lf 7896161336625625464904) (lf 169328347856916) (lf 169328347856916)) (node (lf 999917328870719638) (lf 138003608223792) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178773)) (node (node (lf 10256777027746147745798) (lf 918833287144243252) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35738356244527) (lf 981901274113589332) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181459491) (lf 6272568601973985820684) (lf 7181459491) (lf 7181459491)) (lf 3457353)) (node (node (lf 1564823) (lf 8265096208204882935862) (lf 1564823) (lf 1564823)) (node (lf 125908377215173) (lf 1144050653250650218) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324271) (lf 882809992917844030) (lf 69826438324271) (lf 69826438324271)) (lf 1116976278524854283)) (node (node (lf 88859811120685952352403462) (lf 9371927876426256826426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 1130496975293464602) (lf 114912724082829) (lf 114912724082829)) (lf 25233924200) (lf 1008926169741606923))) (node (node (node (lf 1140957193) (lf 8412697165899917639704) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091763) (lf 981894677043822664) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305051) (lf 16845881406) (lf 15101305051) (lf 15101305051)) (lf 3195173)) (node (node (lf 13745439023113) (lf 8486484157588052852788) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114341567) (lf 8486484176279750525014) (lf 17114341567) (lf 17114341567)) (node (lf 13134550210374361710628) (lf 87970996813846) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359067)) (node (node (lf 15101075617) (lf 1008906379203444790) (lf 15101075617) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 138001058430984) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811059) (lf 13154189380) (lf 811059) (lf 811059)) (lf 918836583665713163)) (node (node (lf 10994520702000933650442) (lf 8265042170506912530496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 1103489671583268896) (lf 7449731143) (lf 7449731143)) (lf 1720444884563640414) (lf 1144039658134208519))))) (node (node (node (node (node (lf 286731) (lf 136347495776267) (lf 286731) (lf 286731)) (node (lf 12483649698) (lf 9371846814931498893376) (lf 12483649698) (lf 12483649698)) (node (lf 53331750395921) (lf 16442982432) (lf 53331750395921) (lf 53331750395921)) (lf 9445881521099733975230)) (node (node (lf 5435957257) (lf 9371954879332323426328) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 9150593976835685220424) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 1130512371275055172) (lf 15101305037) (lf 15101305037)) (lf 3227943)) (node (node (lf 1261025489527668744) (lf 1008905279691817012) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1144019871287689398) (lf 8486511197877514797142) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1892455) (lf 10067181590) (lf 1892455) (lf 1892455)) (lf 3539291)) (node (node (lf 2617548835) (lf 9371972910223507357750) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1130514566271811592) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007267) (lf 8781650087062056714310) (lf 2007267) (lf 2007267)) (lf 1116994970222805003))) (node (node (node (lf 2483101701) (lf 7379535382582227583000) (lf 2483101701) (lf 2483101701)) (node (lf 7449600047) (lf 8265105220901695832128) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1130507971215212582) (lf 14295916691) (lf 14295916691)) (lf 3227907)) (node (node (lf 29138736029715) (lf 8264979113515059462196) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416639129) (lf 8412679180088710447180) (lf 12416639129) (lf 12416639129)) (node (lf 140202833862871) (lf 1130534361910591562) (lf 140202833862871) (lf 140202833862871)) (lf 3359031)) (node (node (lf 10404369013426299748362) (lf 8486340043499488362550) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 13624713411) (lf 9150593986731289870426) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 855785095008075808) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 55528894275619) (lf 8265042167208377647162) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101532530700077023240) (lf 16845471756) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 2007253) (lf 1035937872303685643))) (node (node (node (lf 73735) (lf 7896107267041817853976) (lf 73735) (lf 73735)) (node (lf 12550840499) (lf 9371972915721065496640) (lf 12550840499) (lf 12550840499)) (node (lf 1098995421161226388) (lf 16845717546) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178765)) (node (node (lf 117110136316053) (lf 8043681235024925491252) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371814563866) (lf 9371981929517390020684) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9445746397716005126304) (lf 87970057289736) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440961)) (node (node (lf 120957017735316) (lf 8412616117599299239990) (lf 120957017735316) (lf 120957017735316)) (node (lf 55531042086981) (lf 1144037459111002208) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181459531) (lf 8191246172719034187814) (lf 7181459531) (lf 7181459531)) (lf 3219847)) (node (node (lf 12148056197) (lf 954865382698156090) (lf 12148056197) (lf 12148056197)) (node (lf 13691871426) (lf 1130511268676403222) (lf 13691871426) (lf 13691871426)) (lf 16712130743) (lf 1035944469373550603))) (node (node (node (lf 614411) (lf 8412670144302153367576) (lf 614411) (lf 614411)) (node (lf 1098979476296319140) (lf 954873079279550536) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232909840411) (lf 138002266783818) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 100615582834835) (lf 8486457135990288580660) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576148527) (lf 9371954912317672259668) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 7305676342096147333132) (lf 15504007331) (lf 15504007331)) (lf 3211601)) (node (node (lf 35736342700049) (lf 8043744286519220420662) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907840311429) (lf 1130488177992351752) (lf 125907840311429) (lf 125907840311429)) (node (lf 17047609574) (lf 13557497930) (lf 17047609574) (lf 17047609574)) (lf 1035926877187244043)) (node (node (lf 12416508069) (lf 8486529196882861523002) (lf 12416508069) (lf 12416508069)) (node (lf 990906280989769868) (lf 1130514567479771162) (lf 990906280989769868) (lf 990906280989769868)) (lf 2089211) (lf 1144034160575987723)))) (node (node (node (node (lf 548899) (lf 7527082313574408159256) (lf 548899) (lf 548899)) (node (lf 1392780) (lf 8265060184905422045248) (lf 1392780) (lf 1392780)) (node (lf 15101206733) (lf 1130534359092019232) (lf 15101206733) (lf 15101206733)) (lf 17249067233)) (node (node (lf 1543675923) (lf 9371972893730832941080) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 9150611991234194735176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810637) (lf 1130534361507938372) (lf 1810637) (lf 1810637)) (lf 3244331)) (node (node (lf 101715094446217) (lf 9150611980239078457396) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028256) (lf 8486529212276024311894) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273252903) (lf 7453250302382673575962) (lf 57731273252903) (lf 57731273252903)) (lf 3375457)) (node (node (lf 3422871587) (lf 1144014369366818870) (lf 3422871587) (lf 3422871587)) (node (lf 126457260597442) (lf 137997836943368) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023651) (lf 15972810856) (lf 2023651) (lf 2023651)) (lf 981890277923356683))) (node (node (node (lf 2483200005) (lf 8412553050711841521688) (lf 2483200005) (lf 2483200005)) (node (lf 1369129474381430800) (lf 9371909865326282195008) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569923) (lf 1130517866820010022) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 46732801122309) (lf 7379562419573154644020) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115288703129) (lf 981896876067078220) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114587355) (lf 16443490398) (lf 17114587355) (lf 17114587355)) (lf 3359035)) (node (node (lf 12550627475) (lf 7379562420672666271798) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 9371972930014716657754) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 111061412429856) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391859)) (node (node (lf 1351843) (lf 9371846811632964010042) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 1130485979774369812) (lf 114912455598217) (lf 114912455598217)) (lf 8121147495) (lf 1008918473160097799))) (node (node (node (lf 1122313) (lf 8486403077401597247512) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 1144019866924957760) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 16845832240) (lf 52232641372183) (lf 52232641372183)) (lf 3293453)) (node (node (lf 117110136283269) (lf 9150485879449511854132) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816351084699) (lf 8265105231896812109908) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 12349145096) (lf 6913040483) (lf 6913040483)) (lf 3195205)) (node (node (lf 1319067) (lf 7822338321638029361206) (lf 1319067) (lf 1319067)) (node (lf 117111478853827) (lf 9371981942711529554020) (lf 117111478853827) (lf 117111478853827)) (node (lf 876621) (lf 8781650069469870669862) (lf 876621) (lf 876621)) (lf 3408255)) (node (node (lf 1368103) (lf 8412679170193105797178) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 16845553686) (lf 1679437) (lf 1679437)) (lf 16577781975) (lf 1008923970718318603))) (node (node (node (lf 1155205) (lf 8043744270026546003992) (lf 1155205) (lf 1155205)) (node (lf 1499191) (lf 8412679177889687191624) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 16845832296) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244315)) (node (node (lf 12282159251) (lf 8265105214304626065460) (lf 12282159251) (lf 12282159251)) (node (lf 11732696719620923899950) (lf 9371972926716181774420) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 57731139264581) (lf 909804097522712588) (lf 57731139264581) (lf 57731139264581)) (lf 3473749)) (node (node (lf 1297071879269580816) (lf 963870382929657910) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 8412634141899923931268) (lf 1130493675550572552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1949904) (lf 15973417070) (lf 1949904) (lf 1949904)) (lf 1144013269854748683)) (node (node (lf 101166211170440) (lf 9371981919621785370682) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 1130493677161185312) (lf 5436465223) (lf 5436465223)) (lf 2056413) (lf 1035951066443415563)))) (node (node (node (node (lf 1597573) (lf 810731502924365848) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 9371864829330008408128) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1130511269615927332) (lf 5839167571) (lf 5839167571)) (lf 17249018049)) (node (node (lf 10134659219) (lf 1143997876692402200) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1117002666804592712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1130525565549002822) (lf 69825498701915) (lf 69825498701915)) (lf 3244337)) (node (node (lf 828750302635278484) (lf 1116991671688314932) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1153027620231119008) (lf 1035945569153761366) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108203214782563847118798918) (lf 12349292570) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 15235063971) (lf 8412580091001303466042) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 1130494775330652172) (lf 44535120453701) (lf 44535120453701)) (lf 2056403) (lf 1035933474257109003))) (node (node (node (lf 10000343173) (lf 7822284261949826400280) (lf 10000343173) (lf 10000343173)) (node (lf 3959857203) (lf 981890278997311552) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1130534359494672422) (lf 46734814781461) (lf 46734814781461)) (lf 3514795)) (node (node (lf 117108257235091) (lf 8043645206227906461748) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711688377) (lf 8486511192379956658252) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 16846274670) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 10805797013) (lf 8412580088802280210486) (lf 10805797013) (lf 10805797013)) (node (lf 8338874188302428700867) (lf 9372063002007264231514) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 11006246948) (lf 66527500755045) (lf 66527500755045)) (lf 3375481)) (node (node (lf 15369281699) (lf 8412634134196832010298) (lf 15369281699) (lf 15369281699)) (node (lf 114362699792520) (lf 1130507970007253012) (lf 114362699792520) (lf 114362699792520)) (lf 8523800663) (lf 112157300195335))) (node (node (node (lf 9740205143287027277830) (lf 8043699234030272217112) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 6863008549520194945170) (lf 8486421118188385828936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248573974) (lf 138002265882672) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3260687)) (node (node (lf 47832447000599) (lf 8265060178308352278580) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126002723126591642) (lf 8265123246295321624660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6913024067) (lf 111059801817096) (lf 6913024067) (lf 6913024067)) (lf 3260743)) (node (node (lf 1269911) (lf 918834386655871030) (lf 1269911) (lf 1269911)) (node (lf 125908377182403) (lf 1117019159479009382) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833871) (lf 104465953177648) (lf 61030076833871) (lf 61030076833871)) (lf 1026904284635267079)) (node (node (lf 10847144907794593103878) (lf 8265123232001670463546) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448837) (lf 1130491477735243802) (lf 5436448837) (lf 5436448837)) (lf 206716307161192) (lf 117654858416139))) (node (node (node (lf 139275) (lf 963853890255241240) (lf 139275) (lf 139275)) (node (lf 11437512784544503578662) (lf 8265123239698251857992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675162) (lf 1130514569895690302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211553)) (node (node (lf 963870386017198226) (lf 9371909858729212428340) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 140200686117051) (lf 1144030862041235540) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047258149) (lf 12349243412) (lf 7047258149) (lf 7047258149)) (lf 3408215)) (node (node (lf 1581217) (lf 981884781439172662) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 134699301601288) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 130854635290686) (lf 974931) (lf 974931)) (lf 1035927976698888203)) (node (node (lf 12349390984) (lf 7822320312737077985344) (lf 12349390984) (lf 12349390984)) (node (lf 6375989323) (lf 138001058627616) (lf 6375989323) (lf 6375989323)) (lf 140754267570396) (lf 125351439925255)))) (node (node (node (node (lf 106663500726404) (lf 8412535036313332006936) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228243499) (lf 8486457142587358347328) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 1130534359360454692) (lf 5839151123) (lf 5839151123)) (lf 3162371)) (node (node (lf 10403111059) (lf 819754095341912116) (lf 10403111059) (lf 10403111059)) (node (lf 136901614297269) (lf 8412670172889455689804) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451407) (lf 16443326538) (lf 69825364451407) (lf 69825364451407)) (lf 3391797)) (node (node (lf 1269787) (lf 7896044233139708969014) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 9372062999808240975958) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 90170691190816) (lf 131407143526567) (lf 131407143526567)) (lf 3211625)) (node (node (lf 12013887651) (lf 7527172404258653405242) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 1130512367516958732) (lf 44535120437257) (lf 44535120437257)) (lf 1728691) (lf 981894675969933323))) (node (node (node (lf 13221601413) (lf 864774698452910104) (lf 13221601413) (lf 13221601413)) (node (lf 3691405347) (lf 1008911876761583680) (lf 3691405347) (lf 3691405347)) (node (lf 1531270608053633044) (lf 1130511270018580522) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211529)) (node (node (lf 12147957909) (lf 864790091615698996) (lf 12147957909) (lf 12147957909)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 193520556703776) (lf 828744803935240200) (lf 193520556703776) (lf 193520556703776)) (lf 3309887)) (node (node (lf 10805747853) (lf 9371810780636921724982) (lf 10805747853) (lf 10805747853)) (node (lf 55531042021443) (lf 9371972933313251541088) (lf 55531042021443) (lf 55531042021443)) (node (lf 1621353597059760200) (lf 122056797306916) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3473785)) (node (node (lf 1876133) (lf 8043735281518988918842) (lf 1876133) (lf 1876133)) (node (lf 58829979607107) (lf 1130494776001740822) (lf 58829979607107) (lf 58829979607107)) (lf 7986667575) (lf 1008922871206674439))) (node (node (node (lf 109961364447364) (lf 918817893981454360) (lf 109961364447364) (lf 109961364447364)) (node (lf 1387137825643986964) (lf 8043735289215570313288) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553951382) (lf 16845176880) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227925)) (node (node (lf 10256777044238889312274) (lf 9371864822732938641460) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 69823350956091) (lf 9371927890719907987540) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 6272586616372495335436) (lf 15504023779) (lf 15504023779)) (lf 3293515)) (node (node (lf 1826967) (lf 8412670160794827784246) (lf 1826967) (lf 1826967)) (node (lf 117111478853765) (lf 1130480481410842632) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438291535) (lf 891817192172601406) (lf 69826438291535) (lf 69826438291535)) (lf 864790088797028363)) (node (node (lf 12282290339) (lf 8412724206189379584058) (lf 12282290339) (lf 12282290339)) (node (lf 112713566560397) (lf 137999044444186) (lf 112713566560397) (lf 112713566560397)) (lf 140754200477940) (lf 1026940568519524363))) (node (node (node (lf 2214731789) (lf 8486484142194890063896) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 9371927884122838220872) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 1130525565012131902) (lf 14832853205) (lf 14832853205)) (lf 3227941)) (node (node (lf 18143619768329) (lf 981883681927544884) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325111) (lf 981902373625217110) (lf 12819325111) (lf 12819325111)) (node (lf 134155788370116) (lf 855785094336987158) (lf 134155788370116) (lf 134155788370116)) (lf 3391835)) (node (node (lf 12953329817) (lf 9371954895824997842998) (lf 12953329817) (lf 12953329817)) (node (lf 98531217785703672605851654) (lf 1103486371437723656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 114362497499206) (lf 679987) (lf 679987)) (lf 963872580610506763)) (node (node (lf 10994736874783047434250) (lf 8412616123096857378880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 1130511269347491872) (lf 7449862223) (lf 7449862223)) (lf 1720444884563640382) (lf 1144039658134208523))))))
set_option maxRecDepth 524288 in
private def p27551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bbe0ac8bdf197239b41848bdb042e012c2f4815302c22f5c76a8beb0112371c5f3806707ee38e265cce6519723bb60f3820a9dd7179c77582db05d2293a775c5e7131e0b7c49d4ee985c624a2773ce1904b53b9620785709dc716dc24c86009dc308dc12d46218c421a0a76fc15117ad3b7635286cd0e86176a76dc023004a2e7409d8bb69db308f417482c48e971d343a58e1a9b7736ec5b34ed782ba0a4a76ac5950b1a179c769c5310acd3b3e10a821718413a5e74b8c211882076c2878c4a997339b42f68cb902a60c6a65cc5e70bd60c1c0f18e2c970b012476882151d1a2e1464b8b8d1d9e32e2768c04916ea312c6208ecf81fe0e7402b4b8587f60fdc5c28ecf19213aee1fd83f71d7537be11b8dee9cab07fc03d8e550d193b3e2f48dc707ba2f240118ecd81fe0142765c5e91886371c6204ec98bd20f241ee83cf1d8f008c0364ec58e6a1a1a761c08501022d7a760c6791d7f1cd43204ebd81fe05ba75dcc2d1b8e30aa75cc6510c43188434982309bdf096c6f782c4973f1d3435743dd8bd2371c1e48b9f07ba324a75bc089010a2daa75ac5eb0bce0ad415383069d67096c758ce190bb11a7e3468e810459043601b810c8c6718cc0d2869f04b53abe0448e8c9d5b1d1c3244eab811205545f8463b8c761d2c3004ea984363a32753c0650096063474981ff0d0a1d1c3464ea580963a4a751c07b00da19443a286468c631b6c03d86310cb53a8632a807a8c5301ec32886550c4218a431e86d51cef39dc02a4e9f80f60dfc32a8e9d8e6a1b5274dc68b0e1a1b6274cc62f04593a5e025804d18553a560c282069d2706340eb4e458bd239121c2c323089e0e12748c51506fd3a3e2f483f907fa315c6e38c549d1b01ec32886210d2608b2745cdc7192d3a2633280da9d0f024c0ac8bdc9d0b2f946e38be69d07014400080da9d031d1c34a4e7f9cf601ea73cce7900f539f639a86649cf7199439a86549cf3195c6e280da8c5f18bc34d4e77800a0dfa73ac06300ca2f72739c7450cc5189602486249ce30124013808301fe38de028807b1c6e18f2737c7270ce139b62f6856c982f305c5b78399183139962f581989c5f17ac7178e651cd7082c0ccc199040d39a628383849ccf0a041834e6598c238bc60f8c37030e05645f680631cce39940448153181d399e71a81611975399610b804b0bd6179c03d8e390caa0c2431483070d0e09bc0ea4e2f9cbe17ac2f38209189a3184032821502c205740a98cbb17aa303c71a8049011201ec32a86290d0e38bc61b8e391c760c2413783069c5f397c1048c4d00ca318410a8161197638d40ae8bd50092054c607808900f619443108693045217ac2f383091c5e0c1a71ece391c6a38f2731c7450d0539863a3866c9cbf17ac72ec20f0426396e0c982069cb31d143684e5787de013403d86510caa188431486e50daa1024249837c9cab1d1c3294e538cea05c2728c16f00f638dc33a4e4f8c4218f40284625812601ec32886530caa188431286290cea19b433281710246124c06e4e4d83aa392e33387270d11392606d80511c8f198c3a2863c9c8b0f741e44e438c5e1a2a390c7490e4139063458e3f80f618bc32c4e3d82aa32ea71dc18d03a938e6114807b0d2638de3a286509c6b17a41fd83f71936371c6534e339b46175a718c5950b1a078c2964da78b5a369a717c28118e138b62f385669c57159c2b64e298c1a159430246ad8b4e0d6424584428c7318e43564def9bde1aba713c43b1c4b1bc42ed86378c6e1d02711cdfd1c27384c3a54e218c3615ca70fc0ed0525387637882370c6e1a8c12e4e1b8b5a18026edcddb0d5d386639c8e178e921a7a70ac7390bb518d639d86350d8e0c326f5cdeb09711bd637a8e138c761cdc2ed4e118c421b942054e0f8b760dec2284e0d8c26171c6ec46178c6e1c5425d42a58b8e168c30b82a50bc517862d186130bc1382e2d186130bbd38262bf825c9c0f16b42ed4e05832a007a701c5a7014a1112700c6ed08751b2638a86370d920c3a6fcc5a3084237e26ffc41908d537f62dc86009bf705ac1874df9819a11126fbc63b0d860c3a353c74d0d4d37d606081469be7169c210848d018211126f8c74b1bdf1d3434e4ded891a17da6f5c4010ad537a611a825c9bcf01741db4de5890217da6f1c0d704f137862e286170b460adc2f147318e621602376c73d0dd919ae31b866a9bbf1c1438b86b49bbb1ba437ec74d0df9376e3a687369bb3168c2ef4dd78c6a1aac13c4dd58e9a1bd2350c73d0d41374e06b84529ba3175c6e7c4b91b9b1cec39e871289ff169427f4dcb8b720b8c13b4dc9882e10e21e2c32d0789371e19683cc8d7308b434187450d250b5e2f582d685db086411782ed0d261d1435c410d821a017a36bc6d71b8b1c9c3334dc3848e099a0cac195032e168222ec5cf071e11722f2c6170bc9370624383ea9b7f168c2f24dbd8bce17ac4f9446388c6164422e4dbb970e119c5c64db98b52070c2824db788be11742e78db5875236ce192838e9b630ebc02f4daf875a0e326d6c48f0bed1c663a487189b57121c2fb4da9893e11c41fc85fc9b4f17646d2c5ff1b471cdc6d0c74d0e95367e2d885da855716442c486150556178a6cec5b30bb5366e2128427003d366611e82db0585365e0cc81e49b2b124c6c9c41b08d10e96202837b0749) (q (ReplayFast.packedGroup 6 0x159a1edc0e1029e056402385e90bd60f6c7898c2717e22e1460b8c21040e00741e68c2d00ce308c1858c1f843238e260bc0e118222e1435e814f17e203fc0ac8c271e26011c032821f1c6d30460118025172e04ec5d94b858bd23aea1edc6bd029e17a42f38b8500f20fdc1ff83f107f638d42b38527192232646008c9307920f7407f83db0046321c1d08ebe970b1af40a78159008e305c36887450c7a2e140138c11183e2fea608cb85004e305c36887450c7a399435e814f008e30445f98c1f81063b32608cc170daa1cd432a814f008e013c032821f1dfe01ea5c2cc170daa1cd432a814f02b2011c5c281e7182230545f78065043e39a25c2cc170daa1cd432a8e65029e056461d8b8500ca3b1c60a4b8582b21af47328c3b182e1b5439a86550da21d1431e826f023e127c0a7815b02ae013c2f6819103ca312c63380670a92307c293857308023b1c5fd8c5101062e12763c047043e2fdc734c08300f531c6185823098cb018403e8ec6989717b42b98c199c8a083a60bc26f0d7a011c2f48c711896305c0c881e703ca319c2838dc7079a31bc632831d073a0dfa60bc047009e17a460d8dc7079a306418e8327089e305c1be4c119cca30ec0f38c1098971af4023815904de31c47348e650bd23c846218ecb079a113c625831d1e3939a62f48c771b8e0f3463a801d063a113c73481e49e43019463886bd029e011c2f4821f1ce2300c6e383cd181a300418e844f1e3b0e741be4c719cca1af408f849f029e05640338c710a9230f45f982271876079c7388c1098e309bc35e80471e3a3c842838385183e149c60c81e718c9307e60f81e718e13c862f381e50ace064460f4f1d80ce399435e814f02b2179c790856700ce39940238507070a149c63a8c011e3a3102790cc85181e313478ec21f1ce11af6070811f093e053c0ad815902ae011c5df8bbd178a2f4473280831e362f04032821f00f6194432a87450e6a18f436a86bd04de3c745e5854917a62f5278ec0470bd2371c1e68bc9003a0c7419381e5178e141c74ac39906fd1af60ab815b17a23c6c0ac8bc501c22efc7328bc1043e053c5de8083008e019403d86570e4e1af432a87350daa19443a2863d17a62f542fd82ef1cef0c2c5e14bd3808e179c2b385270a0e2f245e9839d1ced2e762f58e3b03aa3a545e040e182ae05640708bc50446053c5de8083173a16642c681cf052e011c2f6831917860c2c3b98f1c81c3053c02780e11dff020c75b8bf481c32e740a7815b02ae011c07082230c863be407f8bb1181604ec5ca80611d061a2c3868efe9d0717ac71d81d51c933a545f94643808e190c386868b03aa002c0018e488c87011c32286691d0503865ce815702b216642c681cf052e053c0ad80470bd2179c76d8bfb18fe020c07f80510c7a190432187450e6a1c9c33186791e4203844bc849902e13c962f485e70bd625e416f89209e47300c6e38c009e4319ec333804701fe038424981709e3f01ec17786570e4e1af25cecb9d029e05640ab80470bce17b42f58bbd178a020c11183191e320c2c78e877b05d21e7278ec157029e2ef40ac8bc50616056c5e88f1b1c71393e72786509e3717a41fb83fb1796371c5e44b9d829e056402382751db62fec04180ff00a218f431f87450e8e19443318649173a2ede10b8c50973b05640a78bfb01fe020c0ad8c7f008e17a45ce8bb7011e03742278c751b8e31dc03383f700f52e760ac814f17f6020c0ad8c7f008e04ec5ce806100f60fdc1f883fb1d9231da78ccc5104ea2f0a78bc09300ca0b0413a81211e163c5673e866e8db717ac6098e5b18711b061e68c568d7f064c107465b8cb60e0c36086da8ce71afc38686729e27020c03e8bf102722e5a788c091011e2f6c0ab8bbe9e1f30e41608c509ccf179c2f58e669e1b30241884ef981fa3be2760cec102dd3afe023807d00d6014c325cebf0c953c2e04980da9e13106c249846a9e0f124c59f4f0580ca07f2781c14f02993c0616f830c9dff1964327807b07e20fdc1fd8ec918053bf63a786b18e921ac277dc047010605bc06d8e7d0cf11a4639386909df304045de4c098e761b1a5e7cbcf181203fc5c54ef78832389a31bc6370de13bd66e684ba9de716b42ec4ef18e9e1bfe3a486fe9bef39f434746af9bee1aba39dc73d0e753bb65f1815717893ba637d87170ea51bae3a486ea9d4f03ec12e4cb9846e097224fc5e90bd632e424f81571dd231445e28049029e2fec044815b18fe3a9c61e82071cca007461383cd042e31dc03383f71d193a9e04485e700ca08547768c850ace141c7468ea707f6309c2938c749ddb0ffc10a80651d5d3bae1038c3c9dd3055c2f68eeb1dd23bbc0a783189dd316642c68ee89dd716642c68dbd1dd30a5c1488e651dd936f618485eb1dd63ba46de4eef8bd63bc224fccb917c617b47798bdb093e0c5418c82a11ddd3bce732820b03ce2f82778ceeb13353bbe2f485e702a205540be8bbb17d609d44c78977092e25f276fc04b0bd638ec0ea8e9517b9127e65c8eef093e3b7a777cbdb17c616642c685eb17760a5c13a8eeb1251127e5ed804b17be32e45f182190bd216642c685e70bd60c2c044899b0f3628dc5278eeb1c720a5c24f815f17d532e62f385eb1cda05645ef8cb917b6012c10b8eef060e38b413781530a0e2f5c0ed80890d71) (ReplayFast.packedGroup 6 0x11c2f3821d0aae2f542b385070c47075c345870d0cb201ec2adc0851785155e0298bbf043a08c45e88f1b07b603845dd8063008e17a42f385571796119c2a48b350bf62f140a98bbd010639522abc3db01c22eec03180470bd2371c1e68bc9063a0c9c28a8bc700520e641bf86d30daa1d1c39a86230caa004403d8091010601f45d78bbd027e2e42118c05302be05845e28155177a39dc029815f177e0f6c0b08bc5044605542cc858d052e011c11881d717860f6c0708bbb00c62ef40418bc5008e17b418c8eef126a2f542ab8c0e87b717ac0c2818d040e2f02118c04700a6057c0b08bc5177e05545de808307b6088c34187450d2608c478c43db84462e7434187450d2608a45e140538b321634069805307b61a6448f82d904ea0a5c60f855b0d120b6406980e102c6317404982750446011c2f385eb0cf60b0417781db03aa141c0c28567040e31342fd8177127d0bbe2f4868b0d0e1c3439a86690d76038c1778499093a0b9c0be89728ab7014c1ed8699123e09d406985990b1a0b6414b8c1f0446011c04286210cce1a242ad8cba8d1309d43448c1e8ab7018c11185e90bce17ac6158c4905822484496855b125130ae2f485eb040e00741e68e3907f2328a333c047044609d40428621183e018c3338e3d0bf60ffc78f46218bce159c283862103b5307e11180e11dbe1a0c3a2869317be0214118467b8bd217ac33d8920923f247c63e4c0f844a011c0428e38926b085c2f385670a0e18840eb491f80a61a641ed8153123e011c2f385eb17ea021449a8c0f0ace141c11886970e6a1a1c0eb8e931c91305e1038bf2926b154c736469980a6038434c893517c6054c5eb4bcf82aa05845fd49358d320c2449a8c7c972b0e3c1ca80548e5f1d243978580926b0f6c02985e70bd6054c183826f0cce247e10b8bf48ccf011c069804f0ccd1a661ed805301a603842cc858d05b20a5c34c891f0d1232c22adc5e9126a076c345870d0cb201ec1de855b194632ec6e38ed4926b179c28385550ace32ea344c2750446034c023804f02aa199e5e78f0b0cce1c9c3448e82923f2fac0aa8bd68d3309d416c80d301c212440b18f250b1a179c2cb867b05be05e44bf849308be25c233dc49101a616342f385eb0b2e24b424e845f123d0f6e02980d301c217a42cc858d0bce17ac2cb8bdb17e2054c0aa8297184e30d41ed866308ce30b46e383cd1856119400e844f040e3084160891f05c62752331c5e90bce17ac79282db05c627721edc05317e2055461a8b8502a6309c0708bdb00c6011c6118085183d0b9e2f485e70bd624d451c82e91329014e173805307b630ca321c63d0c821d1439a86630cf20374321817287b7058407f8083008e0f6c60b86790cf61cd439386410cca1a1c34c805101fe011c00080dd089a03fc041804700ae0e545ca86db18ba0874749844f0a0e0e4462a4b9581062e5260bc0ff010605ba5cac21704610f6e07f80831d820f6a326c67902dd190e2f485e70926126475a888087b7011c1ed42e780a603fc07082e70c8619345f1464385ce2e5407f80830446190a5cac2e701c2014c07f8bdb0c9b024c77d42e782ca034c0708163172a309c0708bdb00a603fc041804702de193433d82e70e4e1a641148c228c9b024c031864d02412e560b285ed06322e52029c30900a62e546194c118bd606140c68eea97670c941c64b958bd6179c137830704ea31f235ec0ff010619de02380568c9b17a42f3866f0cda1cd43a386650cee03740b8844d096a12ca1edc02700a10e06283856685bb159c630405380a6011c07f82dd1e16198c3a2863d01fe020c023864300a2085c10e80270db50b7607f808301c2190c10b8bde80a717bc0b280e1029203fc04180d3008e17a45ed806301263c2c33186670cca1d1439387350c7a195c337812102460b746168dc7079239141ef8c2b185e30a41cd802900a50b7603185990b1a119c61a8161052e309c6de82dd077a01ea070c5e90bd605640ad814f01c21af41c083db184e30d45f88c171842081c00e83cd185a019c326830b1845193607f8c111e2605bc77d867b1e221c9c5d9864d027601ac5cb43db8d7a053c0ad81570bce39941ed87cf172a0fdc1ff83f107f638d42b3852719262ec660c8c908f9f17bc2f4858d0bda165c032806100ce2fcc5cc8c431d96371c722844f08ca131c62284b70f9d2e5673283810d7a053c0ac8047176230f45f9808301fe321c03d8655172a1cd40008e88990f399410c8c38972b1af40a78e6517e603fc0418b9497631af40a7815902ae011c6438bb11df203fc5fd86d1043e008c03d86510e8a191c0354bb1990e0e0435e8159008e2ec40008edb01b6087c73f4c87829e31b60278efe9763053c0278eff02b22ea40238e369753087c10a8c50972b011c72746d1972a04ec5d843db9cca1af40a7815b02b2011c63f8c0b1892020c032821f07b601ec32887450cea3af41858c5c87b739940ad8c4900ca1af40a78c0b01fe17a46438ca31b8e0f3464b832707de323465480290732391475f8ba887031af4070814f02b6056402385e904de0f6c61a8c7f1816399404180ff189231b4032821f03ce307401381891ce2014431e87450da2187c6438ca31b8e0f3464b801d063a0c9c0f28011191a141c06c83990701321e2f383f507f2325c65d8c4b8a4e))) (q (q (ReplayFast.packedGroup 6 0x31842a482008463179c625405781c200047328e75000630e410f804700f6195439a86d50bd2317c1ce805706fe0c7419186c080af179c283850b05b9000e00085e71cda159c2938057000605541188534845f0e74117453581c200047328e750432011c74642318bda15cc0008e650462325c1fb8bb0846317b42b980011cca0fec1fa8c191945000e02b82190bda179c73680010ae6159c2938507000603847328e75181a30041ce822f07ea3064601422f808e18a202bce6d0002179c2b385270a0e000c0708e651cea011c5e7805717e62fec6068c01181608540ae839d07f62ef403d844f0cb5015e0018bcf1cda00042f385670a4e141c0708e651cea011c0a88153178a01b46418c7518fe0e7422783fb0c620e0a001c5ed000615b2029c65100f5000e2f680010ae6179c2b3852700a603847328e75008e083c722800318923104621816107ea08c2001c5ed000215cc732820f1c8a179c2b3852700a6038473a8047042a08bc0b0805700060c2c5f28be707ea38e2117c0010bce159c29380e11cca39d40238c9719460fd47464003842a17b400085731cca083c72285e70ace149c029816501c239d402385e90bd60c6402b830b058238e4117899513361a5c34a83bd0e6a1d1c6528c910c821a341ce81fd0006015202bc0010bce159c293804718fe320c63a815f073a2f1411680ff0d36015c386864480a7059400080e10bde179c2f6805307fe0fdc1fd8e350ace149c2b98c9107b739140a440538bda15b407080011cca39d4023805304633a34036cba9043230f2029c0010bce159c29380e11cca39d402380531cce0c2403682151c7101b60008e67061205747328047009e2f0474380ff0c863b42029c0010bce05740b28e650bda17ac18d830704de014c10a8c3a80a703840008e651cea011c03d86510caa1d1439a863d0daa19945e980ff1e162f82000c0e1008e08c41ed815d02a201b40008bdb17e2309c61a8b8500c6020c03d86510e8a1a4c6388c22800300041ed81510462011c2f580530a6a302c0418c5d061624d40c2818d040e312229ac06d0bce00042b3850707b6054407080470bd217ac29a8bd70106155c3238207003a06141e6866700ce2f9a323ce7517ba063433345578bd20fdc1fd8e848a6b01b42f380010ace141c1ed8151008e17a403185350c46155c33383f707f63c8a311c5eb030a063460b453580c6014c03685e70002159c28380470bd216542c685eb010614c41bb8dc70a6a0614005818d040e3b2c1fb846700f6194c3a3866d024514d633381d707ee1a0c3a2869318e2315a204c07b06163ae2029c06d0bce00042b3850707b605440ae823100a6011c7768bfb182231fc03180830cce04962f483f707f631dc6e38c7480db0f6c0ae806d04462eda036c3db02ba309c10c8c2280030f6c0ae800100da08941138c2680db30dc1118c848003188c1ed815102ba08c407080470bd217b42f5806d186e2fb46428cbb1c6a018c03d86550e6a1a1c0008c4d040e00740c283cd194e119c0ea826f0cc60c64173400181c22fb403180471c6a01ec32987470cda17a41608121024a00340008467194e371c1e483cd19360f3c1938ea3191e2eac1cc8e451cae32b2036c62307b6057411880e10bd201b461a8c7f17d6102462482c10a6a0fe41fe8e8b194514d62048c49031a03845f58063008e17a403d86530caa1d1c39a868d0daa080c2a48ca31b8e0f3464b831d064e145474a8c8c881303845f58063008e17a42f58207003a06140c983cd183a328c01383f90cce01ec28385150ca2325c3a2853480db188c1ed815102ba011c2f485e70bda0ffc18c806d0c8e018c03d86550e6a1b54204869917e2309c6168c230bf61b9234cc6990bda05740a883190bd2179c2f58185030e304410386db0bf62fcc62186e58616119c51c469987fe011c031807b0caa1cd434386510e8a1a4c2f6815d02a20c640ea826f0f3a17ec37286991806119c331479d845a3142372c5fb0d320c2c34486628d33018c1ff85e90bce28e4607868988ce315a323c5ed07b605740a8831907fe03842f38bdb17c62f5c5ef85fb06161e74607406d87b605740a883ff01c201940368bdb17c62f5c5ef830b181d14d631e8b948813011c2f485eb07720f3400e831d064e081c61f8c210d323b2a036c3ff0c46011c031807b0caa1cd434386530e8e1a3432887450c8e0f6c0ae85e90b2a16343448dc707920f3429a83cf08120c9c2008e4500da1b94764406d80c630a45cb802900d91b9602385151d251a6628a8e94881317a41ed815d02a20ffc023806300f6194c3a3868d0d120f3418e8dc70caa1cd436a840917e23014600839b1d21102611883db02a217b42f784c70bd205741ff804700c601ec32987470d1a1a241e483cf1b8e19443a286e50c8e179c2f584090bf60b044f789e5096e3b2428a8c2e881331e463a84b707361022344c0630d12309c6088c770a9207fa344c5e70bd617ec160854513e519ee2a489da8c470f6c0a88c6c8aaf02145fa43db8462014c07080470bd62eec5df8bd100c60f6c78d85571782081c00e867b17aa0894311858d0b2e141c28a8bc908be0e4a33dc05301c22eec1188bd1177e3c6c1ed8063008e179c2b385070ab6199c10b8bc28ccf39040eb455780a608c45e88f1b177e0f6c0708bbb00c6) (ReplayFast.packedGroup 6 0x55c0008b791d6e2d8c5b580490616156c5b0808f01f6056c5c683f700f6194432a87450e6a19d4332817301b60374137849305cd156e09d820e8aaf023c07d80da87b7006c1b94381805e0042177c00116f9075e2f785850b2e075c22180d0840701240258bbe80af015c732820300ae3994000820b03ce2df2101c1e904150616044807f1735037e1c4846080af06140aa818500ae2f9c0338e6d17c60f6c5f08bdb17be2fac2ab800116ce14d408881ed17b2037c0408b93006a017c1d68ed481bf061c06f418580ae2f6c0258be700ce2f8c29a8bdf0bda0c645eb8089030a2fb41fc8408830b02245f1830b17b6012c24f8185077a1a241378620830b019c044820280af015c0c282ef1cd9037e02580de85df318c0008b810bd604440f683db0416000c10383ad03bb005402f41d7807636c20c2c0571cda318c6288bfb0112309c10b804b00022e042f381ed182a061c2b385070d72075a06fc5e70702199a02bc0571cd901a602581d680af015c2f5820700d2061400e85350b3216542c685e70bda165c0a881550ace0a5c28380df0ae614c422f8dae81bf05540a8800116e236ec5c68b630096198c0eb809304ea0bba034c0570bd6081c0c280df00d230b206fc5ed00ae17ac10381930426061400e85950b1a179c2b3855b02be037c0ee85730a620eb46d784a900ea104a0eec00116e22dac75b804b061624d206fc507030a007400a8535000216542c685ed16f2308c5e18f190096024c0ee85730a621a2c1d68daf0e1a017c226866901f2037a2adc5ed0632007400a853500c616542c681630c52156c2b98531075a36bc075805e8ab700045c683f70ab518a600e80010b2a16342f68b7918ba119c2b9853105ce03d46d7455b80022dc45b58eb70407012c20440578b3216342f385670a0e015c6168c43040605440aa829717961b94651420398860634034c04b18ae300c18580891269015e2f385670b3216542c685ed00ae05440aa8297041e01a433d80350ae614c41d6805f02f618a4173406982aa05442838535184231245e0804b08ce024c13a866305de076a02bc5e70ace141c29a80630b3216542c685ed0bd60c64034815f052e0b9c02b855b0582195c01a85730a620eb402f80f90cda080c5f88eab177e0c2c638804913361a6c1de8e3e84070b04031804b031a3a4c34586870e1a1cd432c868f04060ef403d80891e2e2ef2336c53518462f0c78c804b1d26392c7854657800217ac5b88b7916d62d8c18582751235156e0af8535187230845f98bc100960c2c04482750c4101a62f683190d2a015c32b82c10ae601a449f8c3508ce156a32bc5ed06323084034891e83fb195c03d4069809617b418c853500c617ac34a805700d20b0449f855b08ce302c185808913360ef403d86530e8e19b434681fc8ab700d42f683190b0a17a42cc85950b1a17ac49682e7132a0a5c185810b1b6207b42818bff17de156c606493f806a16142f485990b2a16342f58c5d08ce24b41738297021636c40f68c530a06304c62f855b89f22762034c03500d217b418c84010a6a018c2cc858d18722fcc624855b01121a241fb892d00f609bc14b865502161cd402f8687075a3a5a34ac0010bd217ac5ba8b7916d636ec1608694925b16642c685ed051e0c54173491f8bda17bc26385e918722fcc6248c450616119c25b8a308f3b024409046e584ea024c111804b0bd2179c2f582c1031a248449681dd093a1a2c386866901c519ee2cc858d052e00042f485eb16e22d8c5c08dbb0cf507f60fe800b031a049c616846718691b6e05886618e4e19822a4c54917a91b5e208857280db2ea40368c388a9315245e046d59cb218f2360c07b1c22194234cce610da51a56185899485cf198c173468986160b9a33dc2c104ea248232dcb35164a126457f4647843a38ea321c07b1cf60372002c07b0ca219543a287350c7a1b54002837c8c8310042b94631881e15ca002c00500a914d610c822318450f767178c84845f02141fa822e87b717b42b94289851214c216ec5eb040e0074070c5e90799000e2ca858d0bce3994769400181c2000c0428bdf0006021c03e8085000217a42f583db02a6055429a83dd0c62190432182dd18fe328c65d82c10cf50b763218631000601f4043853507ba0f6c0a985e90bce17ac32389db13ba196c2fd82dc8cb7000400180850a6a190465b46478c860f6c0a982c118f9190e0008e65188d19061188c548c63000c03e80870a6a0f7465083db02aa18a62338cb08ab731245cc8c4508ce391462145358b2e0f6c0aa858d02a20ddc2328153000602140008e650bd217ac2ad85351e1e317422789ca8a6b00047328003010a021c61c83db02aa054c03e862918f20b0429a46299736317472286888a6b0f6c0a880030ab6165c0aa858d06ee1194043807d009e17a42f58ca9174632ac233844f073a32744d183c907be0eca1edcc6d00050b762a48c76840301ec32887450c7a015202bc5ef0291000e00080e1008e179c0018bdf00ae31440a9815d02c239b45fa8bc318ba159c11880ff0126141c62f8c55073a0fec22780dd0dae0e0a02bc001000603842f785ed00ae3a3c63082310ae631541fd83f518ba315c0aa83da80af000473280031872087c0708bdf058239d402385e900f6194c3a3868d00ae31546e38c570462)) (q (ReplayFast.packedGroup 6 0x16b42ed87370e82368433885fd0976154c060856b0eb6186c0b58796970f1d1440285ad00c6019c24b872d08d92e1624684429473125c236480180c6019c20a8423147115ee20080a500ce01945c287110dd61c8421d857b1002152c2a9856e970b02945c687e1170e2e125c6c06300ce1b6420c8e010e012e1e0528b870f061d1440285ad1c2a018c03286b10dd610ec5c5c57f05912e1e24184b702ca1d1440285ad0266052401e85db014a1d1440285ad0e721cdc3758da108761104300841505b211ec169809b04a6007c1e183d70f692e160528745100a018c03284bb0922125c24c87e10faa10a437387390d621bac21d857f16c3120c1648b6108ed1b9e3a28e071009192630d831a86970d2c32486e69707186c2fb4b818e221c4c375873b087615dc2ed4b7d837609aa5bcc16b097d1d16306874496df2dbc12e4b75819611225b8c4e309c2007a5b7c5790bb52dae20084b896cf10ec21c80a5067205341f58b6382ca100425f4b6182661e0a5afc42308e928e623787e09463302418749e5881e13024eec0cd04d525ce0608444927f0d74221493580c6019c23e84850f9d24b60318067091a120c3e747458e8a123c48fc7b51237153c40047cf8fc21e7636c87c68e9b0b6418747458e8a1d263fa87478a9a20023a2c5e70e7b16942fb4735846e0b22399c4830bed1cc6784872d8e021cae39d85da8e53033422246d9883211ba003c04b0db23a747218ea1000e01a2178c2c105e11b561e483cd064e3702191c323073a0dfc36a8054899300a404283a100a9130e26485f309850b9e18582e68e4f09d406d4725885211f425284748a470c9422c838c8a3b147429185a08e3b13a42d0433186620cbc2d0471b86560db238bc42108851c5620c84688e1b0914133470b87e61b02382c07d0046014237dc2c102411be621086ac8de308dc16146e581ba371431546e3803a0dba370c0b90362007a36ec0531ca51b4606e8f1502451986330862a8d9f0c941c946cd863e0dfa314c40d0ae518863148e4b0c411b2e19283708d773a64322432b86560ca42d046b980a2391c31046b78c1e172c25385e28d3f08540c4869f03fd1aae3098dbe8d4b19c425c469b88320d0421c429581fe1882146c28d0b260a5234ace9b06fd199e02586668d23012c49a41d7806e075a117c067045d117622e845e80db012c036468f89221f3a1c2c3f707091a360008dba80ab011c02a4051808e0142090c0630241075602581d483ff01940ff412380c6048a093c063024d0dfe026837e80d7018403543c180ce0f021bec04d06f90e0e026838283b3012c0ec41db8096076a071c04901c5037602480dc830b168c0c2468b8e7a1cc2344c73d0df11a1e39e86aa8d071d2437046278e6a189a33fc7350cfd197e39a865e80a71d14029461f8e8a187a340c7450e4919f636686ca8cf71b3435b46758d9a1a92338c7170e2919b638b87048cd31c5c37d46658e2e1bc2331c72b0e39196639586e28caf1cac36e46558e561c6a316c74d0c59194e38687288ca31c34340464f8e4e1c2a324c7470d9d191e3a3867c8b031ccc2c0462d8e5a1602008c62d002118ae31580108c4f189c008461f8c3e0042173c083008e0b9a314c04b0c8d188604980db8092036a304c48d1bf1181e2f38e288bcb168c2f245018b4a1402135c5a904d518162f386088c07179c30242d38bd60b4a2f1c5e70c05177e2f38606888b169c22244778bd211da23cc5e908f111ee2f4847a88eb17a423a45058b4a1412281c5a50a05112e2d3844a888f169c22344438b4e110a224c5a7089109a62d4826884db16a413642678b52099a2e1c5a30bc50b562f582d485a317ac16845858b86382a2adc5a91b8515260008b8c8a6b00045c5440980022e1a1f2c00117050f760008b78877f00045b843bd80022dba1c0c001171d0b9e76080508463018c3ce41858b8a177a092c219024905ce740868c80f71a44338406d84460b0471d82f10d0e1cd435d4057881a0f92016c02d18ce015c0a7802d18c6015c0168067023e16642c681570522127c2f6831505ce0ef403d8e6500da05cc0368c4f17ee01242a4417380ce055c5de8bc30ab60c2c118407b80ae047c2cc858d02ae00b4148849f0bda0c5417383bd00ce080c29a8c4f0a922fda016c05702ae000403d8b8718ee315c5e581eb03da14d40248c2d183609d40c381d50d161c34327817302722e840308081005a01aa0b9c05700f600045c381eb185a07b460d818718ee14d40ab8bcb009209d40ea86830e8a1a4c62b8c03024b0224638407b82e607ac0f6814f02ae080c03385e700f6309c5fd8c511906305410b8089030e056c63f81250cce141c286856707b901ee2f6831902ae080c2cc858d052e019c08f849f0a6a0b9c1de83bf0776156c0c28bf517e22fbc13a86231d061a2c38686590c5a01ec04086d1011e0e020c2c53502ae080c0c2813b0b0906160c284091736304c0168ea28b0b15241018c23176a304c78c81871c9a155a2adc157177a2f0c2a4c089081105ce033811f093e055c00085990b1a17b45c08b7916c6152410c804906323adc5b581730616399414b8e39077a1a222a4c067026e04e40ab800116f22d8c7618b5f16c20864024802b00d619243a3865300f60fdc0aa8b8c846339940268799179208c42a4417380ce) (ReplayFast.packedGroup 6 0xa5a5cec5c11739315607d8cbe98a7314c07f810119e5314e67a80fd19f514362868d4d1a8e142c6a7450d98a636142868d8698a7143c28a8d9098a31804352c6a50ea5313e33e8754989b120c09981469897385c12e42e185c209da623c0ad1001311610b86669887166c2cf81a29883081c61fc24d05a530f611280688dbf2e140684035806a017a329c0910245180e2e686028103086c0408ea087830f042b186530dbd049e233812681c7024c0714c3b885630e619a85a0986f024c07d86d0986b047c16244ef8d3a19d4316874309de175a619c5eb0bed30be2b285c90bc530b62d785d698571084614c5d30b41309e30e85f6984710941b74bef8ba6117a2bcc5770af22fba14ec29d12350c8e2e682fb0645308626f84fe983f174c22d4c1d849602f41354c1b803e366c05d84449833125c2344c1780ea083a60ac35106c2007a1edc01307b5304e171830e982306ec1364c0f80ba07e2303c5c90c0d3036052843a8b031604332843887cf123c1f34c0b83861402602c0ad18073b7412e40df8b9e037a600c2e91b4d2ffe39c8e171dc12fee1dd846897ef106421d4bf58b7e378a5f9c419015a2fbe21d8bed84ba19d437943f5884611ea191c6110bbd008e01183f506452f962d98be497d7375c3a84be397c609e25f2c2790bb62f8e31c874297c316a42fb4bdf894e13125edc49708d5170e2e285c2833f067c0d085a097b317c42f682530b42068416b4bd58072017a5e9c6190ad92f461a28d7c8e971d2c39b4bcf8a76363c6a585151b052e1e2148b86979712242108728979328c46ce4bc79de211aa5e2c39f1a052f0e02080d0977f149c0f24ba78c2a17da5cec60b1bb124d60a085f68c870124321492d82423c5406e491f808a007a114c4e50ba216820b9c215045205cc782491b848a09a214fc5c7053e170a350c6a10d8d20161748e229007123c03a814c9003105c21d47e1882e1f823fac4991dc61fbe25d86710ea51f86771843b0dda1d423eac4890989179615b85e48f8f02fc13447b58376099a3a3c0c7055e09a23a2c48508850f7e2d68ef6855710a423b413785561fbc2448137100618542d18dd90b1a17da155c3df0fc204dc4018745100a018c0338a390e021bb415587c708321d1c3fa8613026e200c6ec858f0e9313fc19c8438855712343a482ab0f4f0d743bbc4430eb7166c27f43df890617a409b880307b3168c3ad42ab826e200c30982aa85930cb41c742ab8f4e0aac1ec848d0f8d0aae3d381371006168c15587c705921f842f485f685570aac09b88030b46110c2cb85f68557247c15587c706c61d221bac07504250aae15580a50f4e04dc40185a307b22e343f085e90eb50b26031806705921b621b5c36b002e0dd2155c7b50f4e0aac3e383d9026e200c2d180610eee0f7c3ea47778f4e0aac3e383d90eed1ed63d382ab0f8e0f6440083410f6a04dc40185a300c201d43ea48018f4e0aac3e383d9026e200c2d18c8b0eb51f565d3875a8eef04dc40185a300ce32843adc6130bed0f7e01f83df064e0db2381cdd90b1e1402164c13710060b2420c86598e021bb421c43d987b212243f743d9925a019c03087030cb21d6c3f084810f6a10141a083d88eb71c0437685f3026e200c20c843905930ce41a287f509fe163c6ec42ab8556122c48f42ab8f061f843a2880500ce01842258445082a108440087d50e0219b437f85b7093a1a243a9871108a6180415587ef096612e46c48cf1080a0f7c3da42ab8b2204dc40186150b8604dc40182ab0eb6035c1548776855704dc4018745100a0aac15c82c90eed1e7624b84ba8f0711fc21184448dcf06045ce4137826e1d22238c49d08e11a0e20b86eb087104de34187ef0c3204dc37387390dfe1a0c3f7893512361ed439e806300ce17a43c187e106c61e725dac42308912e2e16f82c68f9f0724135478380c6019c2cb85e908921f3a341c91f00ce1b9c39c86ff00c604dc3418bb50f8e1b643f084810e8219c437586b100ca01d45dd8b6717161e0a5ddc48100ea2ede099814a976b1d14402806300ce01844008a390fc211fc224833906ba0d8c3d387b5080a0f625d8c0ed0ba611925d7c5d305212eae21084469753126425d4ba386ba112a5cec6190822132a5cac23505c609e25c0c4850ecf108422242998922386a09bc0a5026e1fbc5c087e1172a1d9c5ce878305321acc3508cb8973b12242f58b9d0f8e169c3cb4b9d8e8a20142d6806300ce1b6420c87010d421cec37682610bb210fc0d284f7067214143fa4b9b8ba603b41484b9597021f8405280cd171a1f1a5c7c49108ed2e0609b87ef08fa17a43a387f50b4a1e5e30c85f685930b8c3cb42998e8a2014031806505923b6416382370eee0b6416f87670f2e0a6430e8183062d2d8616c82d2826f2e3c3e380a51702029409b8b8f0f8e2e545c687e10972124437387390d621bac21d857f00c601945b04b9789062e1a5cacb8d0fc21d144028415085210ec3ea86eb09322e4a5c7c1370e8a20145c7842310021f8437f849717271c4425c4b918ba603b422f4b8f826e02943a288050b5a123406687670bb61ce43a08e170ce232e425c87830922125c3f08b87826611da2bdcdcd0bb515ae1ae84fe826f15ec3e38061170e1f842b58491096e11fc2118477027604dc671456b8af61f1c2008745100a)))) (q (q (ReplayFast.packedGroup 6 0xcb619683c69dbf120c099847706660f1a76ec481066a36c276dc1bf04152bee20c841715f53b562a68b3c9da708d47734ed19b36110a766c7390dfe3652765c1f103e60ad402f4e719ce2176a764cd9b0886111419380bb003d386670c85dc9b9b12ec6e685d69d8f126457d4ec3825a11da760c48b06ca2dd2359c6b31d7f16b43954ebd85b62f222e0c60b0b813ae61718bc897271bfc5c94e69814a32e239ac11f0e69391600d801701a1390620c8e3d80ea30665b385dc866b390419a8e92976315545944ba782ee0c625acc35b18d927962d18ba68dab166c29546a38856007a19ace410daa123c19a8e451c7a1a8c5ac8c19176239a42a68eb913ca2b8275dcf0d0bb53ae62d68075091e0ee424b85db0e721d0437f8671147212ec08f8165029139a62d680750772123c20c8e689d6b02b477b4bb1976238062a68aee976301d46e38419091e15345d889e5167d2ec65b385db1b3a16ac2d785b10af2261c5a78b15015a14ac447859b1761306624785eb07b23064700854d15d9380671e85eb0a9a123c1ec83b91c023a8c59e4e0188323aea60cc54d16a92d6671e833516b23064700854d15b138062d68ea300ea15345908eab1d6930662a68b2e96b3123c2f583d90a9a2cb2351ce411c7a123c03a8e45066a17ac1ec86d51b8e0ee475c8b5915ee2bd47218aeb091e380435189e515c91a8e24b8ebd1472306408f857f02960524052816504ba185c3514ebd8e0219b439d87531de62f9c29b89631cfe2bc25acce3d091e371c4f28419091e01d41dc8ebd16b216b47344b5980ea2d1c5b38d9d131e176c2d78e7f16b13af620c848f0bd60f641dc8b4516ba3aee24b8c190e021bfc3768711097610ec0b280a510053ae671e848f00ea39142f583d90daa2b7459a8b330b5a3aac75a8ea316493ad62ed873916ce385c2bf825a9d5706941094ea58b720b8c2ff4e9b8b66176273fc1e30a5d38f62f58075091e0f341938c6d0ad217dc095858b1c7a052236ac3350da939a62ed87390dd61bfc21d86d91c9f029408f814a9b7b15d42eb43359b7a13fc19a83cc96cf123c5b34dbd86aa0f325b3c7390e821bac3388b668dab17ac03a848f077236f473f8e4f0a9a3a6c48883d9121e16b436a8e691d46240a734c419091e39a438086ff0dda1c445b346d58772154c36a89031cd2125c33687530bf9393e4868e9b1c9d3a8e20786190ae1390e247812b1c85393e03a83b9079a1b541938e4f18da0d1420688cc9d37123c7224e7f9cfe23fa658c4d50b5e32c274cc48713cb18644f24ddb85be3bcc6ed86f09bbf377c36c4e979972386477941a18342081a74ac335064e13fa0d0c1a103261402749c207003a0f32396c5ad0e5a39a2748c42d003d3a3e07684629d170d6c6104e89867213fa743c2e3113d3a160d2850287f3176c39c8e170dd60fe2741cd951bba2002740cee70bb939fe2a688fa9cf715344884e7785fe0a4273ac1ed04252b3624b8499159939c629987389cd3106460c4e67887211441cb84b89caf007c12a8e53885a1682727c8ff120e246432cc4190cb23062726c49d160d39265a28497166539162f583031c89391e2a68a3a8e1f1bf438746d5881e1b52722c60d0bbe160c2fb4e438bd62e0c2c582f505a5389e20b8e269c8304b471f80750902052c0a48477013a390400a82069c8305d406846058c1a181271fc075090204cc0a484770b3e38f60a982d28e971d2c2ed4e3b89aa15542a54e3585be27aa719c3451b9138be06984529c4f16c47134c87990e3672379c6f30cea37a2714c3670396140a711c1a504c137be16f8dee9c2706fc2824e11837e1402700ca1d1bf315345104de38a9a29ca6ebc05d022917062e085de9b872b842a68ae49b7f240c2a689069b7b23942a688e887f3382421d43c187f20f02402c5b910091b860e086e085e310a45c8408180c2020210fc21f05e1340e2d88d029857169c61547d583021f525efc60f17bd24b6049892c88e3106c23846d78c321b5a347c0d30d1d0e1602683849b1311fc6c44c6d891e31b25f3c2e31bf92e1e2418b868aaf01242ab4bdd80c6019c5f3806505ba2f7217dc61105f50a7605f829c985f18346174dbb9b5e1e026d8c13308ee167c16b4daf80c6019439a4d9180ce1f5c6ca87e29b1f28e43f14d89826633ca6c3c24d051d0bee17d86029b0b025c009801b06e231de63b836e9ad316742984d4f84b615fc21c42e7820200941734d4d848e0b4a6a3c60f0bbd340e20b845499f712142224b5b8b7616c42db8b5a99e7108c23b4cf189ce007a671c5ad1c6617f265fc61b0ae11e5e2448796997706440f2431782fe184418b4cb78c8e1a12658cc850bb130f628a8c3c995b123c0a64cab89161122654c4190871194670985fc8c87022432141ad8ca206b2653c44f01b91bd62d886f508a1328e2e98296994312343b34c9d8dd610f264dc59f0b26119264cc39b1ad1325e10e8ea499271d2c7794c918b823762647ceb11bd132360998c3e99173b7465c4c878e72385c6f44c858c5a1cda641c4df0a0131fe2cd858f08c131f62d48dac8d4b1a942fe4c798c3630ca299ce1704c114be299858f0a5d31de245876698eb183439e4c718b5a17f2636c07507d531160c38c4498cf0b7c70d4c619c2e096a62fc1650225317605684408d570aec3554c5785b2) (q (ReplayFast.packedGroup 6 0x394e2e98e52a08314042ce84e109c609ac81fc0b9003d40f6124824b003d26761ab899ca077093c81d50218852408281dc251003d409e30c87971c5b38b42b64da58b5a3692328c5ad0ca115de2bb8438933b033460e493d933a0ba449e4b0189322c02566cacd204d40e676b828ea06f054c0ac8146a06b40cc2594c1d983a09ac124801e84db03341365033825a05d40a34ca38836127470749218bfe24842fe4c1b891a306a491c1610966057c65149219d4a0b7c4918497124140c60ba81629c3f174c70f502f93923b8447543e780ea0f9a816c0ed051940ae05f826ca0530b7c161483385b620ca813cacf093a2b5a437c86f10f6127443850259102124c43c492b85c60b7c49549e58912279204dc09b013a1682811c48f07d140862418474a03f2ffc779501d886211da80dc5af1631406621783c6a02f093409982ff05a540362448619081e4032261c179098540562e7852ca02711840af845a9f83167c76081331f81404649d883f01ae28b2807c13308f53f062cf8fc108f540360bc84caa01707dc5ea81f098af16dc62b4dd3893a374a804c70f0bad401e1568648a00b035c68050038382099a7f6c2e306193d4e04180549ba7106c6e94c0d894e30ba37bcfed102d16fe20b85bf01ae3d4c229811f0dee051c3758c0c978f16dc24e841b178e17f2800c3031fff04ac1694a53868e0d145294ffd891a11127fdc2e31f9923562a888d49ff314f44574ff78b9e1684678c4e519e1015e1ac805689df16cc2774fa189ce3e8262bcdd51b42106c24e84530c02034c62b4ff582660b4a7f9c4191fe312745b04fef893a35aa7f6c5b701ae2f9c7f5cee908a53fa620c8b618e721cdc37f8da116c211aa360c08b0d811d2e2d6874a9fcf169c2468c789fcb0a847f1c61b06293afe7718ebf0ea107060d881c1003d3f862e881e309ca3f7e1c385308d1708d42dc868a9fbb0ad43244fdb885613947a84fd9814a20027ebc161185d13be11a862d0b0213bc39b825b09f2175a7eac54d12f93ce62d98f389fa7162c099830305a53f466ea87369ea716fc06b8f529f9f106c7a9cf5308d5193e0fe864f09453f362db841b093a2f1c3004fcb846a02b412e4fc9823e051a3f7c7ef0c013f1e2bb846a9f8b123438b45e1857617827e1cbe71be23c6a437c497093221ba7e0c3c31f191a866fd86a104b93efe1ac8f729ea73d4c2294fbd98720f321fac48d02660fd27ddc1331f213ee624984ba9f6f0cc41c94fb5828e3ece0a4803d01a136966d285da8e6316c439847c785621f1a7d8c42b0b412f6e24b85ad0e561c043a88bdb1c36047c16c8d4c9f5f03240e6826a9f5b00fc0a54fab89060f627d4cc1509fd2fb60568bec9f4f123c1ec4fa5868237227d1c3c708f50ede1c483b69f4307842984f9f83d20ed27cec5d1071214c27c3c5cb1f0d0c5e15a83169c4b16cc7128ca89b9f373c2ed4f9b807607ca5edc41917b507160e285049f330d542814f97846a16cc13b4db782a236da7cac4ad170d3e4e2598d6a8e1f16b42d985af131511b625c870f08d923b64768901092623da476c499092e23b27c8c2d302a6051a7c7cf8d05a53dde0958f769f1b094c12a801e9f1716cc2d889329f130f341f44f878c220bdc2ef4f858b5a300a5c9c493172636527b9c48d1ee53e0e2e881e309be14b27c0c49d18e1388e0528e229eff0e342984f7d8932338a7bdc1e90a5d3de608f846e9eef093418082d29ea71a243804e198b5a16cc4c742619c32098219ac3351ea60f227bac9831d9315444ab4335866a3d4c7644f738182112a7b8c5530ad93dbe2a88b3a9ebb17ac7ae4ec7892e3b1a764c48b1d920f327b6c2e31dc53dae2e884e70b412c2e24e849716153da611a8c029ecf169c2458c789ecb101425c4ec9803a005c7644f638c1a3cf27b0cdf314dd185e0b5861686c7122c1b187769ebf02947384f5d849a30aa7adc49d16093d6677a85da9eaf11fc21184430f060c9c7aac04306dd3d4e6c483348367138c0d985009ea3173c2d04f4f8a9a29127a6c30f189e37f27a5c54f12a93d262a78aa69e8f011402084489e8b125c380875114722d8670d811f16c10ade15b81f08c6b18d42ec4f439b9e3bca36ac6d508b53b3676685d69e833cfc5954edd815a39c219acedd066a0f2279fc551155d3cf62f58dac9e77123c63c4f39846a1cbc70a4d8783c6361a79bc54f15553cd62068c6c866b0cd460b4f33815a0fe2798c40f07913cbe2a8890c9e5b15445654f2b8a9a153c5604f29893217f2793c37b0a76176c39f86630a2d3c960b2874c9ccf08d42de862c9c03380457b46698ce219a433285b7082e12647334f2382a60522379c6f310013c862e28e0a9da73b4c6ce4edf8bd604cc76f4bed97da311a78fc40f098d3c762e7838908b515c620085530ae13c6e11a825a9b63120c6d84c39866630e278cc1a5190519fe33f81a89dbf11dc2c485f69b0f17446c34edd9dba3b7a78bc54f141130b62a7854d153d15e629b8c2c87f315e41fc4f159e262cec2a88ab89e27153c2a68ab49e233be45a84f0f8a9e153455f4f0d8a9e15345084e959d2a0f1a785c5550bfd382646c854f121910fe704843e9e0b15445504eff953e153c5754efb8aa2285277cc55115913bc62a78a109ddf0d1c6e44eed8bd609341144e879d0e2462775c55111b9) (ReplayFast.packedGroup 6 0x20ce37e82e305be249a411c81b1066210240dc81b104524ae4958a508dbf36744c346cf895a0b9a197c0f517dd0b9e2418ec28123183486c40178a4e159c30690fb0a4e0e4c00e81e50722159c2e685df02be055400b805d054e046a00bd0fb0a4e159c1c9801d03ca17342ef815502b6057c2fc826f065e005c00d83910d9e319410581e70ae60eb436f8c5319ea02446ab8ccb1a2a33fc6ae808521fd024667b8cc3012235441738cc8998734441738cc299eb33d46848d230122349a87fc0290d7143ee29390fb21fb18342b350fb8a4e43642b350f981121a7a1f6c3d107d943de0af80a382b6028a365c03f0d9543d682a833486fb0c9c1b8400d801a0df2168c2d702b20b4240dc81b10392476171891c939325944e482db144927564ea897105b628ba879c8c91972269a373c4890dcd43c60f181f6a0ff122483f50ef8c362f82609cc1317cd35a62c9859d0a551b4e0f98c8303c91a662c98d68870b1b4c7308120841b078c298859d051d049e1c28699024d07760f181f103e60a9c01a820d03ba081a876c1bb20550f0e1a983c307d143ae2f585e913b531960dd820a8c97192c6324c618be215ca38cc71918c215f427e418f830e063c12d4eb18b663ac478d50e98aa22182873c183098943962d98a30a04b055426546cb8b4a169c36548878b0616240aa815108bd03ae075845e90df21bc8128886a1c7174414b50e1855a3f8a86fcd9921bb07ec10550db8136007a371c20505ad005600a86e29ca7394c00f50d98b9612c42ef50d783e207cc02e82bca0ab056c82a506188424182841c5a70bd2420a7f5c49718e137462d884931ba101fe2db8feb0c0101ae20b85b71dc612647f5402b805601fc0354ed1891a3b4286ac0e1064e00b2869cb81090a4346021844285870ba411e82c2a19f106c5fd470d85361c32866c5f5028d076e11181da800f02241fd8006a197085c28780069f8f173c7d090b1003d1bf6525899905d224e22fec4971b421bf47e385fca193122c2254c4f8afe1152609cc4f1825431e66780ff1a01037604980dc97670ea45d950c5847a0b12861c62f02490626032806319bd05ce0c48172a183007400d8257065542fe0a881468ccf00dc068400f81ee004c02f4007800e0dfc004800f0ccd0fce1ff83f3097142f6024804b04f507be01a81eea17739f4313841d0df542e615a8fe28213042485bc09701ed312e0568c4aa16b03b408d50b3810a1aec02a4fdd891a112a31bc6371b3d387e0bf8fdc881742c481d8e1e87db0fb42054269a07a007c05a8268876f01741db50b189ca0e2c29850af818e111a856c5af0aaa17f27d5c5e91f55190632084be8e13164c22f44a38946048c7308708a157277c174897aa153122c1f550a78c360c62341c6831c0d027e7c7809f003d2fae2dc8beb1bf93c467878f108403011c1005099a1321b12679c47f19e542963088ded8b4e37b2851c60d0bbd42862d88c8aa13f16dc5f58ee2a137426c14b509d9be232e261acc4f20990c4611e8c34811b1d0c33e87410ce205b425e808d06211466047841f08a5074e0e985189f77120c7dd451587fa061c28a509b85b21d2a84cc6b1212f08dc1625095823e3b62849c48b0885424624b8fe8a11f16742c78292a10f08dc316508388fe17da840c60d0c05408e11e82db04ed407630d856c8d071a0c39c4e7981f61bea098c483026131d603a902280af122c02b47d58bce31d230ac6150fa9129623e84a4987b120c80e4695809239e2312c0630c49145628a86951879324620783c68d6f183c35b817921011ade84186b7094e30bc2a889830b4a409a35bc60f12de10444a486b70aca26241c8837b192225244c690871b05422e01b805e8d6f252435b896f211626342f38d9f0e721bac7d28963211b169c3cb508b8c1e3242844c1610989421e29d89891faf3f5c303508589fe06cc60a5083881e255a840c489099534c61e88d30946328c42ec507f8c1e179c2fb4c0b89be302a83eccf7199e03f4680507b892e37f283cc1c320ef14042ce8faf208141d638d907380ea06fc1094e53a076394a838c0e50145039e073829286cf0d9c0e2471b836616940df85050a02084c2ca859d0b1e138401f8c1b0e353dfe2e881e31efd41be270835709fd41b60c1864880fb141428084e106d9008e6758d671aca01f4011506b8366306a834c369038925ce2468972a0cf0af480550658a4a1682831c4910989206e16f881aa0c3174c0768460a0bf3c0c0a5505d8ba214c24cec36913392c9e04e814a9617010c0684b0196162c04593504fa092007a528d04f14a1416e0a9814489c7138c280501b803e3ec60978f8e997b174c7d84b5b96b6406a62ac2070421129625282aa98a7314c6628c55197941661e4802ca0af17ac3cb478381821e0a82ac16105a5414e16f82c4826302e4098814aa03b04c480e4c29885230a2828c04509fd33f61238268998f0c9c00f457b8b5a15ea37dc08f01b919ce3398cc1020233f2339c0fb01fa331a10fc01d02b20386070802c8123024437d8673043d2e562dc8b94a09f27d416d8990932b125c4ca504d85be0c3a824c4832091412e6b08d6b0bf635ba824c43102623e8a823c14304d54116209857297c716b45f18e0694b72a5c2a78a5a927b174481d85a0925724ac49e491d85be2472821c2df1251))) (q (q (ReplayFast.packedGroup 6 0x246445f816b097a245c48c8e0d113e3a1c7a644bd82d6381c32887410aa619c42b784010979440e1ae80b7018a2dc427f510182d612ea87fc23d17e911ae20c8bf708d643ee0528fc88dab0e2436a50e78912439a812c48718653cbe26087448e371aac40b44c38e36237426190751e5d1c6e38d8e989e3f381c48c44c388221c6c2614d7f8c32121c78f471b9afe104420788dd0e363cba6bfc4890c32409228bc4cf0a72145a1cfc39f1afd3f8e2e68305051d39560df8c830acd37760a18be08c933f8c0a986489b6f019472a44c1898236dc26247338bd21cca2f0c5c50bc111a620d83d307ae11a46ee8dc8a1b30bcc1268b9aa19308f439750c797d61d3c3aa8e170d6219f465c904d186e414a84acbff1c0d421647a88bf115a419616f8ee2a0b71674128824f1f5140d6309856c8807100c24d8f4286b70d6c2824eb38a6e16bc759502b86620e327f9c0c9017233c22bbc5770bb53fc61578cfc9fab269c0b5899285830b6c1748a0682e7022418582c102e538de0a4803d028d1a8e02382171c6d027604e86a29fa315442a78b529ed32dc40e485029e332c045a44ec38a16114273bc2b1205536ae30c8daa97632cbc5d88b2a90e303244384df1837a084a6bdc0c919e9357621084251efd071684281b316e230540e24d279e3637c47524cd581d2093473b4caba07a09aa59ac36519552c96064826a95f30e2473f4ad7965e25fe2a68b3482071774081866b0e811396272838b0a55254e0f19038927f06ec386487b864e0f32438c1c719e920b657e8499164520462c8859f05210e7e1cc839f19a91f1e8638d288eb7092c05c87ce8ad709346ab44d386b24322138c35d0eb6111a06cc58f0ad501ee138807b09a625fc2c8859301b2355c47c8729893a106c5b08e0680f701ec24685910e511b4620d8ff089a716442e7807b091a134c138c93f00f616ac7b4848d0b22380a06cc07b12fe173c2d585930b2203644e6848d04e2381c39c8e171dc2134e39488ee84e312340d289dd11de11140528c8a81b301ec2c880d9170a278c06c807b1a4e09c21a3c59112e509c62a689de81b301ec49f897f0b9e17242c88b8f01b225cc174848d10de37f43a78e17088a02940668cb91021036603d8591091a25fc06c893e80f724fc4bf85930b2209c42418d5700f6270406cce070e721ac4586407b84e216444bf80d90b26174449f807b1aae0d1c2c78952868f120c4ef90ab1c0e1d2c39c84910d62425423b427181b201ec4bf85d10b26208c590849d1c0e1d2c8558ae11fe62c8206cc5cf00f6208c582407b8b56385449f897f0b9e17242d586b115ae09c411e82e9068e105c7038be30e963694397873701b2127426884d30d4e09dc11282c31db207fc03d8122868f24fc4bf827105d208f42e485cf15ae1ac42c8834715f2120c3e380f91db2047c23b86d109222faa368c0930da11f1e2e7893f12fe0ba411e887117c61d2c6d280d507fe128c76c43478dd60d1a138c5c90b9e25fc49f8ad70dd620b443d827115f20d1e6548339068a0d1c5368f35154909c643d84170dd63bbc37f893f12fe164c6ae8271093a2c942688f390f8e23e2138ce070e6e375420b85ab0b261d2c22982710e5e13445b08b249abb105c4eb89b5093a32a42348339077231d243dc93f0b9e164c2c8887b082e355c4f184d11e721f1c453482d8b92173c4bf893f15ae20b42c985911aae2df62a689e290f7355c4e6482d8b9e16ac2c9882d10e22be475a8ef710f623ba416c97f0b9e381c49f85c90b2620b424e886f189623e4375880110f702945be482d882e1cdc6ea85ab0b26114c06b887b16c220b256bc5ab159e357456b8acd1af621946cf8fd11ba535ee6bd82d905c642e450d4d7b8836164c6fe87510f8e238c34584d115c9357656786b11c2e164c2c884831aae27041748b8f10ca35744718cb9212e029408f903508ed35762c987c6971f0ba411e80d717c52c3676c82e9023e2e3c3a5496985b2369249fc5d1127e35724a9c4ff06721a0a49fd07512fe35ec77987390dd617442e789690b1e16447458953161a2574246893e9af717442c88d7b091a3b0c4bd893f20e93b0e2e88ec30aa2254a761cd7b0ba235444bd853d128a38d6206835918d935ee2e885cf12d225fc2c7895d1c0e1ce43758b0d12a635446aecfd512f535467459074961b105c21c8339068e13fc4bd497f8b9225fc4848d510b9e2c342d585930bb61ce437587cf014a03344008ae692ff17242e8897f046a16ac6a885db0e72385c78c825a9aaf41545cb4c4b846a312c39c8d9e9aa3172459f8b478a9a2d1a693c35d20e9348e00f8d9b1a2b0d4c2234071891a01c41b283e89a2317ac6f648258b3a163c1474823837e320a366c0890d99206e40d882305c60ba44124d098be6053267fc15920b533d6123826a8d9b086c750428787de0e5c366419b83360a1c0f24cc985a6081a294c5210a5216821f8c51f20c90e8e0cf820684030e8c1f882008707113c1c14087810e08021c9c527072532ee10c8052923f0cac48f400b801607521cdc47307990e661cc8cd3073635ea1ccc3970732336200bc0170a4e32ec18285669977149c65d820a998738d4522498b943a0b7c4e1446f88de2cba37ec6fd13de0b6c4c54c53930e291c16d89ec94a3249c49b82e9132d249e17182df1249) (ReplayFast.packedGroup 6 0x38745fb491398ce3bf43b4490d85b64312483c54d14cd23fe433854d10d5170e15485c291eb153456546b38d661da2474ca470a9a293a46ece47147d233619c8e12917f0b6c11e90c717cd22b684e8c66913f06946f748179b6a31fa3fac2df0e951dae5288c528ed30b7c84b47278b26162c39347498b261c9e2cc859f07451c6e20d849d08a11bde1748ee28ddf0ba46fe46db8a9a25aa356c5b30b5a25c2355c54d150903165808b36816f02dc062801e8d4b05ac08a438387f60e0a33bc5b71e510f0e23f83c28ccb021433b465f8c3a439a32ec61b210513962e784e48cab0ac487646418b9e42c2261c5d50985187e23f8b5e831301840c445c78842434a2d5c5b71ba515ee2458fc089fb17a461444c38b5a2d6a1d3c48320650e7e1278f6a873329ac53f849914ed0d1e1d48412854b01047024271875a09c2145c28b066109c6087908a801739f4762800b0e4d090e1cc839f1af107f606580bb19e103ae881827080630d1c48b84c3120e03ac01881fd092212ec389873b0bb616bc6f541fd8986241c0758347122e18340188c2f122616bc2ed87410ce21902075c4c3120e2464075849711fe120c2618907054a22fc1a3891703fa2464075849911ea125c47f8031085211d419a88ad022b41346048e0681d7246401884c3120e12ec1a3857b122d00c61a38917054a22fc261890702d6205c1d38919006203ac08a9107192504561d38919068e245c01880eb1de61ce435881fd0986241c15288bf02da1da424d849711fe10a42418b8708ee22b408f82df20a62e2c6d38243044236da018c3a7123204541a38917054a130c48388f5093200c2075c4c3120e0a9445f816b102e03ac4868347122e14f4466805d0a6e244c1d381fd022a23a41c48f1d076a3a3c2148339113e389447f43a7874e233430680eb121a154431488dc874f045447480eb121a0d1c48b8eeb068a14f40b2880300ea029422082130dde19940d286550e8236f427e4115822a0c8e2f3860d1bd904562618907054a22fc0b588171be623d4075890d022a23347df8eea822b130c483891909320a9445f816b102e0d1c35540eb854a22fc261890702d6205c07588e9091a03045d1907481d703ac47a82a50986241c1a38917086a00c4248849311fe30f40e280eb11ea171c37584c3120e372419c8c21122616ac39b8dd50e7e195c1528347122e10d40188499123212dc40080a5082e16c445f816b102e05944668e2f06f611541d380d3009e0452075c3230986241c15288bf02d6205c6f988e90b8e1bac32e84b10b9603aa191c61f122616ac39b8da10986241c15288bf02d6205c6f988e90b8e1bac3588347122e24640fe865d1722227c743907b11fe120c5c383228cbb10542cd87488c3f130c48382a5117e05ac40b8df311d2171c3758347122e3f5c61085cf03fa41d419c83890872105422d45c7868e245c39c85ab12263f5c78f45ab868e245c2d785da897b105c5b343478c260d1a234c48318650d1e1a388dd0986241c2d58f2111ea12f447485a3173a246424c84690e6623fa2d5c4c3120e0a9445f8dd9173a06142d585c712323a1c47a849918a112f625e88ff054a22fc26189071e42382c5ce88f50b22171c48c88ed083625cc37b889e897b0a9445f84c3120e108c4b9881702d63c847058b9d0b2624646ab84bc8b7b0b6c87f4347830a23d415288bf0986241c1a3816b0e3515e635685911c150d1e2d18f3d115a0a9445f84c3120e0d1c48c82df0fe90d1e2d185e71b59040e06b8102864711dc18888ac854b186c2618907054a12441a388f50932124c48c88ff185e0c8c2418913113e1f5448684cf0b7a120c7d590831dbe245c47488ad082e08f46428578868f0a9424884c3120e146448c849711fe10a417342fb8aca0bea152c51912320d1c48b84c3120e1a9415285b9113d14660bb82fd214d0fbe06b86da85c3186c5d342879dea367a018c8e911ea105c2d884c3120e1da43b588bf0bb63d6439c87370e8205ac0b686eb0d4e375433888011b92114c2288519097200c418f80b107de197472c8e730c3e014c143855703a208fc170464d882e16c42ed8f590e721cdc3a086eb1baa19c44008dc908a6146425c803101f602c4045865f0c9938be29d8deb9fae244a0fec491123216b40fe4811882a38bc4084c35884615aa25ec8bf0986241c4568c35210907f67a684c3089a12cc0fe8907102e246425e89171c1616442c985c7113e035c36d8d5711591b6e174823d213d12f6261890712320d1c25e88be868f130c48389190c3637aa0fec0f909863d3422684b3120e24643b4876b068e382c48b8ebf1b3e194439c87370e82089c3758dd50ce21e0c47484170d063d6440084b907e6114c047803101161b6c0fe46ab8986241c48b8d9f0e8219c448c866911d2030426189071eca237425d816510050d1e7a689190b1e0d1c47491050d56245a882c4c3120e1da43b58ebf0d06367c3288f5906721ce43a0822709fe1bac3388669121a3bbc25c83f30d813d367a6881711ea17848828916a2170314884c35f088d441e74382a7220d44162618907220a2462883c2d905be2e6c12688aca20b381c32887410aa619c45b5856e8d4b4074710855308021a927a6c8f51e9a186c48c84c3120e378448b8deb9c0e19443a085530ce237aa7a6c4c3120e)) (q (ReplayFast.packedGroup 6 0x100465f44c18b662a14268855521922a0c20a807b08bd0b262d983990bd243bc16486f7108e23147478a5c8593212c5c78a6c842b0ba4540821520f60b2453c445d811e0b041888d730b66130485382d9134e381c39b8da10e963afc83d849108b913064d38e070e8219c40b28f590f3a124424c845d934a0b244d143118582023c794894d08ba0b6485381651c0e1d0433885ad128a3d643ce849109320c4222ecf29129a25143a58ebf0922125c188c94112860b2624182ab855610a416490208583023c12ec65f02c2187210ac84d171e29ba047cf29058234ec047831108ba097410a89fd1c0e201439b84971a5a27ea1ccc399092e12745364215847a12346ce8115042a2f9439c816501f61a9470b86b121e6414c0668fc889473d84426425d9a76117411e8f290582023c188848d0b6618647c484a3106a2e3c4fc842117962e043a288af014a097426044a3891a18644028a510229117679482c11a76023c18889a9132611744d38ebf134637cc4138fd51791117622e899284bb0974248863b0d3911763a584911d7205946bf899e86233ca44d78a0706222a242468d9d1d7a1ce40b2816b0d62214c86280c11f910c464d786191f12214c11e85b317ca3af406b80fb14ea300c5e588d0811f34ec2d98f29058235cc77a808f08ba27f440285db1d7e124424b873913f227ec358848306220aaa22ec4a308ba2982312c4830555128e11e85b31b3a20146d1811517ca085439c83ff01f61a945c780d50d623bdc251905288bb1a9410a408f9dea3ca41608d3b1ae611740474215847a36744028da3022a2f9439c874307fe1ac433e82c320a63c0410a862488bb3cf44028115092205946bf8d46811f122430c85b314c627fc04788cb1d1e21340c084c5092222b448980a5023e36f2047c7a30f42122430c84b5151a023c4268181017e051c08f8ed90cf61d548318e1a811f16cc5c788051b46045404783ff0aba059c77b864e8593055c231845d07160b226b9cf291a8a2a426b8c075091e05226a2c54d153134ee4a38d318a9a25225f5c0d7047a0ba45f58bf49a5b0ba46d08b9f1a5a37f25f5c6a917d61ac4696c491218a047c67946258112189266bc0cd091a34b2225c44b00ea335a30ec61d03060c62614ce87192524762478efc85832474497891d0582264a18fcd771ae2351469d831f1ae5247661482db123a2532697c24d02b60b4a696cd79088933362248ccd084e10940e04cd9840e083a66bc48d20bd334e69680ff19a633641e88cd69a5b34b46988d2e9e07179c852444b891a1114225842506de3d5c01f8f029a47056418c41b5891a01d40a5812f10e233d40da8d22a0333de478d4fc1848e391a7abc74706dd3b067608d228c3f3d5c30f4c4383c2310a7d6c0cd123535762cd8d5c9f1312340608181098a056c0a3461185ee18445d346378c6e311a7bcc1a506e93cf62a68a029e533ca4608860d1e7a162c8004f6b8b621caa75dd01908f1351e2a88eba8c0717341828d468b03180c52a44ed89da13d42c04f5b83f6305a4cfc551133d3d3670689469d0313ec27a8e809e53304478fc3751cb6305a77ec07518ea052c1dc8f7894fb153453e4ef5935215344d64eeb8c1a179c63e410d855a06ec0864edf80ea0842608cc1114aa3aee2a68a589b63153454b4c118aa2180e2a78a8c8bc7173430181610bc5043660881f9021a0c6a593c0a519e91b264388b968667183c26243298d9212fa166c205091e01d4166832906660fa2166d01b003e0b345934b979b622e5c102842e9d3f0d4c84940c9819240fa748c075091e200c0a7814a863f0c7c28a4e8f815a322a743c4910cbd394e20b90c8999b394c1354cc5819a27742cf8446896f331466884b719992ed623f8bb49cf30b647fa4e538b3e1122723c1bb13b9374e0b582869b9b091c7fa474780863eb2157c4991b9909a606387470b3e111424585f3055e33ec7239045221609a41a78dd29c8f09243a34e2f82ce3aec04281068eef0d746ec85f30eed387630987029b6b0c1404846e18036246c370870c91db23b46da88f89c172cb424b8b3c9c0b2b345124ce180c2019c6704def967a2c4c57687e116a91ab62d886ac9bd7366c22443fd863e0ff265eccbd1ca50ff602683fd1d3d10c62f484309ba7366c85744318b4210be218842e81bf037c2158e909b7b06042448146885f10bc00f439b892635aa10ec3270735002e13a81250432002c34b41ff831a08740ff4db78412435a35dc0850d7613226dac909093a23ba6d9cf5b167d2ffe5ff85d69b4736746d18ea481070cd430f4037806e436a028c025010604040284ce780ca0184673491b8536246a6bcc59f084a109c0e089dc990b164c2ce852c98a701d47c44495823e12522dac5b5092e1802163c1fb058d314616d86af1219245e0568916986f10842218db320c12ebe07682a7175d30a648e89ae9813153c46c4ba385be2e8a321c0891b6d172e24b87f4892b42641874171899a140a047c2db047a36745e48be50e721d0c07d808f1cf21ac433e8e7d1b324314186867900ca085461b80890c8612540b844a78b96129c2ef815317bd2e8e1878c091de52e464f5854d13e12dbe4fd853d14652d7e1c78c7e96b715340184a6b835e06f400f474588421d12528c16520c5246618786c50d8e385c39d8b6e922f) (ReplayFast.packedGroup 6 0x29a429e8aee814f223c29e8852804300842bb804b0ba2078c08285ad1c0e1d0c33e80a705b20a0c6d2830f0aa6059473f852d0ade166c2068347075a07cc0d28e71014a19cc22388fe85f3369416f8b7c814f012c0f185d10a120be40538455159e27344d382df115d11560f185d10a12381c39b8da11fc211544d382930aa6438c6d286511fd6055c16f849119e6272a22ac8630d4a26f2053c1e30ba2142470387371baa36842d68fe108aa029c4d382930aa6438c62b8da50ca2055c16f849119e6275a053c7bf138221943e080a688ab078c33b849908a3154c73f8c8506ee438c069845685f3012c17c89cf160a10f6352887285f3141c1ca853f0e3e398470387371b420be44ef86b3214210f432942f99d7e19dc4c58553134d04162bb810505b20ff45a384511b3e1d0c33e8dfb05f10ff659f8919111d0be62a68896820b0be47f085770ba2078c149850921c6055c070810507fa11462a68b1c87fb438c24685a70ba216c46cf87371baa11542d081fd217d041659f888f162a27b40828d9f046e069477342f98096380213ec4670a9a196a106c0c11d81076e503853d148d012e025808185421922035c2f9051d012e7eb83fd0096076c035829b1ff202020edc04b07fa15dc0ed8e070e721bac106853d106a311c4fc420d88a220ea0edc759148d012e1fe804b00d60a6c018854d0103244448188cb11e2381c334874080d70ff40f185d100d6091481c406b80d614f4341404b87fa15dc0f185d10c42012c04082d904fa36942a98e6d031f14b429785872055020631085ad0c0e0204284818e810310d40408940831f220c74789de8103381c3a08f330cd22132025c5770c42381c3a1867d0e72385c0f1850704de350c025818f03b23b140ed82d921e236943a5830d006a0ffc0408cea83b715dc3108e070e6e37540f185d1041a0a346c38d6106ee034c0ed82df1a06273a310c6211e66223a1fecfd707f91d6642080ab145d0ff61fe857700420a6c5ad81e30ba2076c17f86068c433ccc4fd88788c0f14240ed406b9192234403588c48aef1b343ac82a718d2078c6a18c6b0ba2039c07c826f21e201646788f7f20ba0cc40ae824d0e4e05646808d530c42345a0edcf3313f621e427c882a80b70c1430340219fc2078c2e8802121e2016c81d8ed68043078c6a18fe1072a1744283826f1ac20a3c14681db2076398c010805b02a218f46678f531a5113d618686c50d8e1bac39d84f50aed1d6615381e301d20a321fec4d907fa3ccc48188f1117605ac1438491093230bc48844518c6e28a21fec507072a1b3444188730eb220ec6cf85b1082e1ce439b86eb1baa37247eb888f118e126440282e508a202341fe46cd854e017487846839222240c03588f089f313dc84a44f1882e367c0d38738887b1274633441d8bb639c4601873909f215fc64e40a7814e04520d3ce17046e3b84278872e8157105c05685b11b3e1ce4375843c814f367c3a1867d0e6e368439c8e170b62322c7708c6705be3c0434180ab014e069c25085ff0d9a10743134a519e4a313221ec43d1ce127ee6cf87390dd62092341cee109e2421a145c4f50d05066e0ef819b003e0d3c14583b480d7105c24c85d100d5209627a8dc8852712342cf903b06be2dd2035c9fb0b3a209414982d901a601aa4fdc5ad0ba2417429683770aa611447748c7089db08dc20b84ec935f12646e949a7891a078c2e8852d134b166c0fe8444887b13e421e49a39c2e13dc770499f9d6a3bdc48580a51235264e24e85b11b423754638850b0e3502f605e801e92a72444577888f1d1e27b222ac5d1082a166c2cf905d052e0ddc069845481cf09440734509849a0b4c0ab829689b31744122829b12a50e7e2d385e908460e7c223835f06b20d3c82744d78b5e19446e78f590d0615842af83d70d81036e28484d909ae340c3158dc501b5251616c8c8c928702ec6f541059b3e1d043358fe103c605ac0f9804f00b6041481d80d321c525064398f3315a124660b58919061e029405686c715de1cec2468d9f0ece2c52489c24d191a0b4c5cd8b29023e1cc458748c7911e3afc6d288730aa62be2457c5531b4922b65238ebf1451212e7038a469093078c7ce4805893219421bec40f06ea0f9c636804506f91e7e7948a9105c63db483d8a6f170e29e232fc11f1f9918ee04e8f50899710ac7fb44c1848e0ab43da445d9bd200c21ccc1bb06e90c466e681610d910b266f681591cbe38dc02f816100ea0f2434642c1830205a2155c08f044b36c454742158842121479741698c3205a206ecdf701b905a620784870995023e04782c102d235cc1128ef5042a1aac1748e070e6e368483d8d2d14f9089632e89451c0e1cdc6d085ad1286125c7f58dcf0aa618ea0b4c08f05820c446b9845d1c3e05a210ac2e91c0e1cdc6d087390d622a0437b907b14de29e42418429161905a61748da50aa608f45f180d3100a124470387410ce21cdc6d087390dd63ca410a81690906123c1cc84c120f6197c52f884914a603ec2204169900a0ba46d283ff1c0e1cdc35385b3047a09dc1128be3092242f46d0861b06120b2445682ab109641ec52f88490f3e3a3c0b488c71c72316c5f0484b94c2212c53b80fb1ded22b61748da50aa608f45f180d3100a124470387410ce21cdc6d087390592130432fc4bf0c77))))) (q (q (q (ReplayFast.packedGroup 6 0x884153805d09b20304074811889b314dc00084d9049a14dc6cf8ebf05160b6464686d115b513662a68b1684430a9c2e98cd4834f0bc429b8001095a08842618b1913de0a7448a84f11b3e2bcc39c8973082a069a147c93f1229088617882a7095a000429b8137051e136470387390e861ac433e84ed13c21fb458382df022a1fd43788f011b4a12841108eae89db381c39b8dd50e721bac2d6853709f2274424c8ebf104a0b644e2881112e5136614785ad05e20a9c02e84ad0a6e000414e8905115623cc83284990e9e1d443758689104a239c0608973023a054c408428f8b5a020417884ad0a6e00041478a2a898f24fc45e428f93320174153829d117a13b450f85a7033703047b989730a6a046408e835f0b22167c213819b02a60a3a256c05d054e05d485a42f1800214dc29e808114022a0c54a82f1109e05ac3528e0713561d043a1824d0ce219f43ce8a7b0e9a3fd2178c4ad049a0a9c00085370a7a2a0c70382f114e23afc16c8ff50da229ea178cb9b05b21d2c248849705e229ea256c0010a7a14dc3d28a830102280409b89ab05be12b42f98ebf14e230dc53284f5022a1fd46d280890436126c74644ad8a7a14dc000808114020b7c252cf711b4911f628586f488cf11f42fb421182760842179c2f31fc9116e76384ba88b310842324455961e242c444863715d110ce548853b169d0d1e6d98b2084ff10a436741dd9c8a120c824812d1f65076e80e85531b4a0b6430e41d98b4e16842f7844481c70ce46e440cf870e10cc29440bd9fa22b02036c205041501ae51d8feb1465012e06780bc808312344d240398b3614842324037884231dc2234021a1a21112000c5d103c600043208021054207c48788039207601aa010c0010082078c025802109b2063c01b806d073e07642a9856501ce1a946d2817905b2038a0ecc1e30a5e3214000804b09b200842e881d903ba3f5c073406d8096008400084d9031e078c60680e70b5a381c39b8da104fe154c2ff82d905be038c0bc4037901a14f440940219fae000402581e30ba200dc0ed806d006e00840008041009607d40ed8e070e6e36842d681e30c8217442a985ff0ca20b6424880e1068e2dbc75a840b0b4e10842e3874520763fdc6c2845e881727dc29e8a1c868f186423e84a50e4a32440a784c68043012c0ed85d103c60004010806d990a14bc0ee806c852716b424b8dce851b17cc2b641f5907614f441a4021809600840008e070e6e36842a986511fd612445b78429065d00de01b81f504ff000425481d883eb00dc30c80010082012c0f186410aa607d46d282d905be18c4071828d1e6609fc4c5853d1341038e12680e2851b209c29e882e83eb029c25481f484ff171c13f41f583ea171c74c827f86de1d120facf33020907762488459213507660ec8000806f00040f180370a5e32142e881d908b2058414b41d983c601b680a859b065d00de00081e30aa600dc6d282d900da038e07a90e280db00042a986510922369416c859f03ba09fc5f740378096000402081e3068e029c799816b020a00dc02d85a703c609bc126874902c205540ad8d0d1a4234ac0368d24806f141c0f180010c82012c1a38041014e05ac0718f33020a00dc0fa40e3889a09bc07080f502a605645de8bf117ae188c0718e4b03b107d621085a70ba2147422d40378002012c02080a71e66041421081e30c8217442cc859d04a2093c81d848d0b4e07d422482a5006e07ca0fac0451f3507760f180f50519012e00081e307122be434c85650096016e25484ad1245012e424859b0712307a020c1e30ba203b4153840b205a01640fa81530082044a000c0810096000426c805b031f3fe445d405b80b6000402584d901ce078c0c785d10aa6369416c82df0a1205e6451853d1151000602d8081000212240258619031e154c0bc829300b6012c2e881e308aa0774233445585fe14220eec05b00960774228c53d1a8907766cf87391c2e27b477081a503b90a4e8318650831f078c2e88e31190a063a025c05b01021b5c000c1e30ba20004025845505260be4228839e88ab1364073439f919214f448142f9918a14f44784283918614f447240e791a214f4488404b8002012c07384d9050622e2149c245053640e2141c1e308a222d2073c04b00021364460404b80020a0c02584d911dd012e00080e705063f8402585d103c6136448188e31c0e269c14987370aa6315c6d282f9128a23e2141c04b0002039c366828309b223844d384550aa625a2141c28301cf00041cf80e709b223da1cfc4d91211039e00080e70096367c3a086711fc2174426c88eb1032169c149816b1f7224042f48423073e07f42d040e79fc217440f182a701ce01740fa81c10a5b39ec0184021947614f44fe400180020084514854d14590086010800111ba0a0e0f18450804323a4000c57700960084141852d00022c1429e8a6c8003381c3a0866b0b5a14fc29e88470002297229fce070e8219ac2d68ad1000221ca296c1e308a214b429e86aa8a5b012c5708d5d0b4e123422280a503fa42847bf8eed13bd114670387371baa36842d68ebf0cee126416c8450850700841a3828308cf2c5429e8a74868f2cfc29e8a88850715dc0108d9f0e8219ac2d8804b020a029c000c16b1aba169c2468445014a07f460181071efe08cc0008228820b) (q (ReplayFast.packedGroup 6 0x80640986a51151009e26385db0f0220bc3a087430ece05ac33586710cfa02946fd81071c5e39c417284bb097e009c1004287834e01fc14c85af01d202044cb828f14520a1c7d688ba850f126441d85af046e381c40287390e6e142c1438e171baa3a9c22b428f891a1d9c05280cd191622ea0d3c07f1be60a9c07481a6811b12642d7826f1b3e3afc4028737011a0b64172855f0a1637544c98c8d0dea115c3ef841f0d29069e3c184b31d8e35aa043cd9b12e501fe14c85af01d202040d3807f167e28ec5828d9f0e6e36844c98b21051e323416c8086851f16bc4ef82df010f17fc2aa8b3a80ff069c074807f010e2bbc3108b151b3e244439c891b0dd63f62043c07f01d2069c043828f10ce26bc568428f81d20a640d3807f010e16bc178841d087a12641478dd310250a3e14d828e887b24fc47842f18442126439587130ea24404832882e844310f44e74087810220ec50e8a290c6e0bc203fc0e9034e0a642d7853b010209bc07c82a7044201fc5488a4715de2c5402e8417053a24442ed83f90e6e1d0c05280af1baa19f426b84b3165e124c398808d08a61ae4668407f844203a40d3829908fa01fc5688d9f1d7e1cdc16c899309b101fe12682a7053216bc29d80e9053a021c46588f100ba01fc16c82d3191a047c39888fa810f093415385af07f2176c05280af0e821d0c338867d09ae12cc763845b0e9619446e78fe914f21f7c0b282e50abe1004043805d096d135e5288c8c88fb093415385af0a7602044ff8a1d1452017403f82d905a6323408f873114650a3e20b84990b5e33f40528f6b10021d4437486771baa3b0a110c0f901d2069c14c826f044211f4147829d122111f613780e90532069c07c8221051e11f414e88e488fb0a9c14c85af0a7603a414e88a9119623c416f805d00ff126420b807f0fc21fbc05280d318bd0a3e2d7828f13da1ffc3fe8aef162a08dc1fc84171b3e0f7e05780a90e721cdc3978dd501b50a3e26389c3139e126420b847d100908860d382990a7603a40408795148e1e4c50e8a290932135a0d3c0e9034e0a3c110888307be24fc48143df9e662b82147c3df01d20a3c4478aef1e6624fc488428f851e0f7c0d382990b5e03a420e893f102605ac7ac8491092e2e1c47d441d849a176c3a087430ce219f420e886702d637ec3ce82d909b3323456c441d9e660fe40528fbb212221f2147c3df034e0a642d780e90102291c50e82f110763ad42ed8a330e6e0a3c64643df8442069e22682990b5e14ec0748081034e277c59f87e90fd628ec5408ae105be12b44418e8f022a1fd46d2890302ce15842af864f123602941ef41a7853216bc07481a7083a24fc4a9441d8b5e14ec20e84d909da05ac3528e070f02270c45487390e821d0c7ac891b0dd619ac338867d093602942208107097e0c3c01482e5010d13b649f881289b3131c4e18f33105d131e70387430cfa1ce435882df212a045478086f11b4a05b42a2869e883b16bc040883b132e287474782f1927e22ea0d3c2990a7603a404084ad152226a44ff81a7053a232a0d3c6b30b961fd408f81a714f10a6607480010532279c5a78b39010229041788b0f093210746e98888883b0a9c75f82d912250bc617880e900020a644f38b4f167237cc4448081000229040b58e070e821d0c338867d1bf61e7416c8c8d16510bc607480010532279c5a78b3915d20bc449f890a85e33ccc44482a712260b6475f874b161e124424b8b8716510a660748001010229045a78b390d4a222414c829d12150a6652082df0d66172c75f874b023e2ca458781a789221892074c001010214dc07481a7053213645a18a4b112605ac178841d09862c642ed87410ce23ee461a8b30842310842f58ded091a1d9c38b802101760d3c60d82a517b2067c10842998a6e000414c854d16810a660d380e905e214dc0008299098e13b40b58e070e8219c43ce84f10976124424c8d8915f913c627686f902d6381c3a086710f3a1d0c33e8dfb05b215446468aac89db13d443a824d1b3e3afc16c8c8d0da221fa263c24d09e2131c0b58e070e821d0c338867d0f3a13b42d68f59093224fc47944f1849a131c0b58e070e821d0c338867d0f3a13b42d68f5909222e1c49f88fc89db3ccc6fd8e7915b5131e2a688908533069c17885370102000414c8a1f098e28ac1268537010200047038ebf05b232343688a34898f0004040853709e10a66000853701d2020441e85370102000479984c6851f2e1c6d082d90531069e0748537010200040d389e1147a2d0c44285ad05be1fb409b81150fea36942ed816707fe1d0c33e8ea91e01069e07482f10a6e00040d384ed13de13e426185db0e72268c14744f98a6e000420ec6f9083913d637c855110b913b627a80010a6e3eb42768e350a6e13e42a889b889eb14dc0408001133213e426344f18df2154450941a781d214dc00081a709b3224c5798f33051d069e29b8001034e136443486a51389136629b800109b224fc276c8ab0d4a205226cc5371e6613e441841a78b5a14dc0408001107a266450f8e8f098d03a617885370002069c11080e9163227ec5798fbf083b154456340e98002069c11082a70a6e03a4583841d15c61e0c2598fef1645107629b8b07053a24146cf87390dd616b41268729083a3bbc59180a517762ada074c2f1034e) (ReplayFast.packedGroup 6 0x34c4116810514ba27dc1718da31d7e154c5e98a60845b14f46a2803d051614f46f141db8a7a00f41168907000214f404781db14ea2a64260841709a23ce4468422d8a7a00040ed894c83eb0c1c3b58d60814f000458a810501ce029c6258986807b3f5c01e417b9b462f9c077c55d02f500f60fa80ef0b52173c0dd8c65042600d40f981e1033239941238cf5007a0274294901284230b8c39b874b1b4212446d185530f3e2f4c54041f58caa03ba0bdcd9d0e8619f46d183ff1d723abc7f640ef82f603bc08280e7014e07d400080fb130d07d6000853d129a03ee2d98235180903be0bd80ef03ea084470387391c2e1cdc353886711ca063c07d840a842307d470387410ce2063c10888131176368c2a9856d0ade18642008b79073d084670387430cfa1cdc3538da10e72385c226841f17ce3f2c11641f5800216b42e785d5113a207c4af80ad1d6a39c44ba81a50852084c01a81f903e60af40d8901d214e149c0a8815508c903be0bd853d1c0e1ce439b8e170d4e08440778283108a063c4fb80fb9bd22e5407d8eb8831f06c417040ef800214f470382110e6e36842ea808f03b60af40778da317ce0ffc24883351ab2359c75c80890436019c746854d0f5103be0fa818f015a03ba0edce070e8219c429e8e21080206c48538165097e076c355417b82f6039c1b3c00108a2261c76981a506ea02f2108c53d000234c20bdc21106ce381c3a1867d0e6e1a9c6d087391c2e03e4226817b17ce08b66d183ff1d723fb4044821b045a1a5c73e843d08ab1d943b18e8c887b37a437d8b9482f708440bd8367031e107e5218ed3034a10761ba8ef086cf000444e895f1306153c1fc89550533029474842118a0e000429e817b1c0e1cdc3a18da10cfa34c41088da317ce0ffc75c8fed0112086c11686930d0215342b142118a7a00047038739011e16b4205818f140608d4268872f08323e545b7417b8c3606c40bd8318822f43840a9900681df08d47c240a3a0d241bc83540018422023400081bf04220c1410880010a0216742cd8117038a0a6407781c50c1a173405185de8533000408b81c50a02167414c81a183423b6a08bc117042218348224117842218342e685df000214042ce859b03660d9c08b90f700020d9c0d981170a02167414c8f1e87fb23bc40088e287bf18342f1439b82be0a5a178c4cd1d110a06150906c84230a0436b8210853302641694281800208440d981c500260a041ae8d9b0176111a140c2110002071400d80130366416c14c80811c2606fc1058281075e15cc2b785f30aa6081c80d812f1f220b640528097037e0d54709833905e2130c2ed87390e6e1d0c3758da10cfa17fc220886d144a37ec573428183e607e4140901b03310d5602e82a703f10bc67098e11102e39542b742e5914e0b7c45c429990460002143c4b9052623b424c90951395099e4378d6a8443070446f4211a0ea00020e0c54f006106c630d82d90949069e6678cf7020234a208bc01f16e20d5427f402789c22d7a000c001004e0236255860280030004013808d0b4e409a06dc6191f11023604686d7004d0236000808d022e130c0d3853b1522298c537893f082e14ec3d087a300020204074826f1196367c39b87431baa264c33e8a791e660fe405280af0152135c06d90871351069e08b8001011a009c5458ae9161e367c39c86eb1f4a403455d4117811a045c29d8027201a160208bc5d3000202340138b4f15d216b408b85a90536091414e86e104ce22240e0899f165217a461d8724822f242c79983f91112029415380ed0302045a074ca410a7627fa046c53d000214dc013900d0aa2295a013c0270c1a179c6f681a7004e09bc04682110b5e08847bb81b101d22c4457587f70ff227a401884171b3e389c31b823707bd06c62e685e70b520a6c12286e10e1a400c7f181b1123e0cc47cf40e98422009c1108f77011a0a1c07484d50b5e176c616854f0e6e2a9c4db828f882e421a143c027034e183431442219b6a009a108c08d034e009c3068001169618a40cd420191b623cc77788e6834f009c30685e71bda00040138f290a7a14ec5a5860d0bce36d40cd8c7d08aa0a9c6348dac8337153c55d41678aa64202074c54f127e2362046c0270a7a3ca429b860d000218a403fc5510a9a2b0a013c08101d20a6429d85af00fe009c59f8a3b15023eb4481808d1106066c5828d9f0e721cdc3a186b1132619f459084230ad6277c16f9095022a3c046d286f102ce155434f419b891a08043b389df014a0b7c65c869d16763684785408d81d2009c03f82990a762a042d38001054e01740cd402780fe0a642d7853b01d202040138a91148e0234447816b0bb61ce43a08e170ce212347d6891107fa0b640d38b151f722cbc2118c8d13da380c65c41a7891a08043b38e6913d90236074802700fe0a9c6f98b150f0612cc1cd8b2e804f01fc14c85af0a7603a40d38027042208842d785db0e821d0c338867d011a05ac6fd82d9191a116a046c08d10e5088622682010946176c0b587410e8619c433e879d1bf6251453c4211804e01fc14c853b01d202044ff8201010228a4456884b05b21cdc6468993146508062d385d30421009e0d3807f01d20a1c0138221051e3eb4100428f8932367c26387410c2e20ba013c287034e01fc14c85af01d212343b380cd004e))) (q (q (ReplayFast.packedGroup 6 0x11942c4859b0856395a069c0e905a5008e0008fd70d5a00dc36b83eb0256008c16c815d02c2054c5cb833501a6069407782d1041233fc0a480a5051a154c6d28e71044103be2cf859d1f1a0e1c19b8699075e079c08d87c704cd034e0118161066a0fac5cb815302ba0b6409585eb057e141c01b80010baa435c10582cb01a60eb40f58d011aca359c6b58d170126049a069c5d5006e000486b81cf1fae1ab420081f90bb61ce439b86eb1b421a9c06985530ad236941108f9702f625944b88eef12b1034e01b86d70baa3f5c00086ad0bb61ce437582bd07d615b414685f1028e02940598cf1019e14ac1da807b0672373c22088ed190e03ba011c12b0bd600dc36b8fd70a0e0fac00082d31f1e167c119858b0b2616741c3852b0d3215a40e78469079212cc19b8339075e034c10981e70046333a069c6ad126a058c06985db0e721cdc37586a704f603bc6548dc912cd0fae0378df087d3365c6db43cd9cd6435a1e1c17d14d50e7e7e884f7158104d609a900f08f2167c82a438d9cd607ca1b3c53700fd004e00d80131f6108b60e281c9045a02d413540c3838e030c67a42f990661bf2048c30301210b364ef853713c100f62d7803c859312343d3428b845a0a0e7d7827183864102125c82d092e3932116c59d0492092c7d4421588322fea106c5cf071206e62109012836316945c1419b825a3aec173417d8856404a074c59f2025039e1c485cf0daa14ac0af8c7e81b705840ae846280732df44ef4037807200dc000808f98ca06ec6cb821303e607c41588034807b16c42d9896c807300f401c8037000241d40478c110baa12342d38c79000201d41ba8c171be206bc6cb82cd1836006c1069066807b00e401b853d0a7600f4051890a807b14ec29e803720ea2d2c29d853d000241d44c085b30bb61ce470b819b0a7614f40009019130100e601e9075006e0004794808f0072036c29b8a8d0f461e844a38433014e03a206dca930a9a2a2a01ec53b0a7a00dc073803d01b6242a073c53b0a7a2ba406dc1bf06ea01f6109806f00f900f683a853b0a7a00dc5a583f90a9e02947488aba807340743088566806f000401e80370072302c7e0808e807300dc01e85a70072415c06d4039806e00f40518c11006e00f40be80e70146169c2468c331e5201d41ba8df1035e306c1a981b107d615a401c417d807a3f9c073c03701b70004411808e810706e46cd4073838639da01bc823007a169c01b84850c3230cc7eb800100e60c1c2b6855301061ab40be80db035e06f46cd81a5000214f43b58cfb014a369473880e681b700f4242861900023f5c2d38c33060e05f42ea80db016d05f65f08c6502f30b7401640b7816e084a041c4a9042901ce30c803d090a169c32e8e21184e3cc4016817d211100de4118037037600dc01e8073048e2772039c03718ca1954109819900b300d40f9403780e614f47eb803d0002016401b86ad0bb61ce439b8e171b4205e40d2822d1ce202941388553042231c403584910105084678d898680d73694638806b05c60842138c1af037a366c1468444845b000444e88bb01ce0e7c7b682f883630d4c1e181b107d105e6000807300b200f42ea821302f202da108cec712f506c6259833482f3082c102821302f210944b9417980de306a01bc05900e600f40bc81af037a00e401b81bd007a10842e780010baa0af410884210bd6169c7c683f1201500de01b838b0c82079c0f48d65073a333a01cc5cf02f206f40d785eb0b4e00042ea84e5051a29ac7c68e5703620af42e7900b01e2415401c4179800217541098df3016f0af401a81f880b33f5c03980010a7a00f43b5830700b21ab42ed87391c2e02dc0d281af037a366c5c281790aa636944c38f1b01cd05e62b78bb30a5e079c0f48d5f073a332a05bcfd700021ab42ed87390d621dac01e80b70aa63694523898721be27b205bc5a70ada15bc10585ed0e92066429781f103e640ac1c6841304e2164468a40598a7a3f5c03985d5000200f402c81bd035e10842e783070ed6169c05b82bd03b6318c2d983a30bb6083c39b80350d4e07dc0e78f9704ee08f40bc40b79ac2079c3208037816e00da0d8c0b70ecd0166105819903e219040f982bd00b2043c01b40738c9200f403981e71c42186c0d88ded0b2e16342ca8b85176614c20d8c649007a01cc0f3861b0cba3f5c29e84210c820f346f6848d12e600b40a981b105922cba039ce210416084c2098f6700e6066476542118716404a0edc93712f6261c40f86a5124905ee0008fd70ada261c2a985ad0bfd04362ed87390dd6385c26f84ff19060ce40d28d4e820b385c37584391b9215fc12d88f681df253c2a78962807b41d47eb803c814f0b8c6d180ef0e9500f6000803d0d5a076c0538a9114de023c4a3810513fe08442ed4105a03a154c0d88805214e05f454040a783b600f4000810d014e257c0828ad108160b8c6d18ebf0aa62f4c57040a7807a076c000817b162a261c6ce87390dd63e94560822d0732029a116c3670caa039a0bdc03d03b6043411680010d5a176c39c87370e821bac6d0817b0cd23e941418da317ce154c2b6861916761fac3f480ee850728ec8068a1082f728a43e887d302f62c42116c00112d6367c39c87410dd619a47d2897b201a2552086c18f0c36387c08680a683b714f401e800103b6) (ReplayFast.packedGroup 6 0xdd453580231cb9001e003806b0ae6036e87e856e800f00dc208806b000e00040dd83eb18ca084c1388d9703e207cc15683ad075e036c06f85e70c1a2f84393904681bf00046cb8037072a159c183831f0ed614dc17c40db806e0eb4000807b19ea0b640b080a50606036c364870f0bb61ce437580df01ca2bbc29b8af281cb2fdc4008b0281bf00043878da50e96092c56685371dee2ec2035c00100d638847eb80df060e001c60585a9006e06ec32a83eb18ca15cc2b7821303321d2410385ed04d6006400e80a5027604fc1b980e507123f1a072c5530d5a03dc2ed816307621ce424883770a3a1bac32884150dea10ec56a40df80d63f5c00385a90002091c43885eb181600dc0dd8c650ade33d410982050aa602947f9813b019218ec6a683870d5a0b646d285db07621ce419c86eb08823802067cec7068d01ee0958d4c80d7001c01b8003098201aa001c1bb042631942d4838d03321d241d6852f04d6000c2b48ddc80d700dc2088fd7000e06ec1098c6507d6195420085a9000217ac188824719ea08141e480a51fe6050c31d80c917c21ab41c385db0ad214ac39c87410b2201ec3758671066e373c25f833910de11040b58e048047004c097825505ae054c1048148800f00dc00085d5000e005e41181bf1c263b6c0598d971c420ebc0f94007800e15cc2b7860d0ace001c2b785530ae618342f98e2107d600dc36b80010baa005c1e681af004604b4217847b05ce0cb41e3832702aa006c1d9805d1f69008e0008023006239ec2d68e071b4a194439b82e51b42125c49088b6804700040d2803700460edc03580cf1da615444ac40cf8b5a381c84a86510e6e368401c8921132901ae3b58da501bd008e00081a50d5a01ac2ed811f0e721cdc70b80d31dc200e42a689f30bfa276a00bc0070ade15cc30685f30bda318471083eb006e1b5c00b812b0ae617cc1f58037172e008c0aa832d078e0c9c0a383b300ba077200bc553006e005c01880cf1cf6369432882d911da173c1c480e4819f00042ea90d70a4a149c28f8de7019e0af44768f92802f04ac2a98037002e06bc03585cf071203940ae8161206e027423240e580260f0a035c001034a0f242ea86ad0966176c39c87371c2e368403580e5057a345c6b5827d1acd03960ba8f5f028d005e2a980370002175486b85250a4e147c06780171bce0af469c406b80d6084200bc4f7002d033e2ea800121ae07840be8e56802f000435685db0e6e3684035839e800f005c80e8007013714642b34007802e05dc8538161000e120c0cd4007802e3f5c0c7852d002e05dc853816102ba00dc17a86490dae3f5c2838e1f08020fac00080cf000e07b40f3809b0b9e0e247e3842d08c9026e356809b10de19cc73840df911e2cbc4f6891715dd001e1ca820b071a06641d68d351a6e347c69e8d3f042e001a067cfd7002e063c1cf40178baa000401b80170166069406780df00620d9c60440df80020d9c06986750e86176c2d985af1301034e7708f1b1249033e06980170baa000401b80b3035e0fac09580910ace0a3406780e502ba054c81b8149013a0fa438482d081a717540008037002e02cc0d286d7080200f42ed87391c2e034c24180e701be3b841668dcf0922066a073c4830baa000405983eb172e03960b080ce81a700dc36b8017000200f42ed87391c2e175405981a50802034c04d80df1dc20b341b389d90926273a06fc6eb000200f401880df0a6e080206fc90b113a23c445488e509aa394a069c017000200f42ed87390dd6385c2ea80370166069420086d70256034c3069001060608cc2c982d50bbe0fa42488155028a373c052825f07f9034e0958001007a176c39c86eb1c2e175401b80b3034a100436b8567051a033c0a99037029202941f482d10466097c4768dcf07f9033e09580010baa004c16a83e9029605240ba8bc28167435c6cb820a8047120c09a4017802e09fc0008fd700460c1c01b83c9005a17541e68017035e0fac103820f016615a406980cf0b123c72069c15f01bd033e2fb8935027a058c078801f04ae132a059c0e7006d02ae2a681da8137176c6e787391c2e00e47708dbe802f008c0008fd70d5a175401b83cd034a1b5c20080170906066c096849102aa051c05285db0e72385c3758dcf00723b841fe40178baa000401b83cd035e081c1078fd7060e1b5c1ca83c9096600b404d8569002e0eb40f681e918d235646b38d431ad6359449a83f7219602246944017806e175400083cd035e081c10783c9034a026c2b486d71fae1ab42ed87410ce21ce470b8307005a12cc20083eb002e07dc15e80ab0bee04f481880e519e2007c1c38531076a01ec19c8287020a40ba055c5890b16160c2c38531070e29ac09480b320e1005e01b85d500020f340d78207041e0f2404d8fd7060e141c00b81e71ac235646b38ccf1aca0864117409b9fae1b5c2b6828d015617c404d40ab875a3dea04dc001060e00b40d785d5013602ac29781f7070e0af45358175016603946eb40ab8966000418381e7019e35846b581f52096272440d88ed01562752067c02d0a0e05d407481470166033c06940e982ae04ec08940d39ac235646b28d671ade333c113822e81370c1c2c9859d04ae321404d80a103ce046483e881b1ac1008e01b83eb0bd604ac01185cf07123e84069815d02c2)) (q (ReplayFast.packedGroup 6 0x6fc41190770125028611e88a0809703a40dd80070a9a012c05083750a9e2b040778aba8143029c074404b8096153405081bb0839029e0dd8c6500d6084c0a18cf50e4e09aa050c0030b66175c39c8e1710763f2c45d4093857a02cc0ee406b8bce18345f0404b81d206ec03580e90a9a012c00185b30bae1cdc35387390d6206ec7e089dd0b3208cc85e8ded21be18343c080a713d9012e2a681bb04da27740258ef0807b1834619400f81d241e4074803d001e260c047c5510732255a01ec0e9007a001c027c28b011d00f607481bb000e00f400780e70006175c39c86b10dd603dc02780a1012629cc588834521be110459389d28127039c00780e9000e013c0508003007a175c39c86eb01262144719888a8127039c00780e9000e013c05081bb000600f42eb80f70e6e1a9c39c85bd01ae024a050c003007a175c39b8dd50d4e1cfc3318aeb10d62b4c5338af102260dec28b811b08ae154c2fd82d90922181457b404f81ce003c07480070376000c01e85d7009e03da049c1bb0006024c76f80a11a0d024e3758801014a33d4034c9e90aa226ea027c069000600f42eb87410cd61ce40dd8c650dae365c0f98d4b009e0284683827304ea35d4080816310ee2c24135816b0125040620b80d70e5e2244267888a80d3000c01e85d70e6e1a9c0dd886b15a616f44e38cf5014a1b5c03440f78e6e375439c86eb007a28848088a49145a290c26784172192114c4cd849119ea1b240528bf7146d038e20b85b30201028607b815702ba028400c8cc8801f03a4003800f011d01ae1ba8c2c801f000c00780e9000e09640dd8c651b2e35046a58d5b030e085c0ea86850c8e15340d5400f81d20a2c003806b03a6039c0748007001e367439c86eb0006038c01984171b3a1ce42d98103021208f48648cb109a22222084c54d105d040e6ce87390dd6200405281bb19e9038e14588fe8067038c6dc400f81ae003c0018d0702ba05440948d5a801f000c2ea8033001e040c49789331f16175c39f8663127213541bd8f270a36154c0e78391179d003e2ea8003001e040e00381da801f039c019800f1432023c0e6400f81ce3e2c00185d700661cdc6ea873f0cc6003c41b883d106a105c080c4d519620dec28d82731a05003e001803301ae040c6838109001e054467c8cdb020234ca081c1a7001e4012019cf8b0006175c39c86eb01ce00cc498881d1266040c0038c471135040e00180331266039c4988417127232c411980e90a9a0a0c49b4033820600ca0e6c83901f622d20d3d005216e05440d341c38b521e5a019c0030baa35b415e828b0006039c7c585d70e721bac0e68033067215345148dc9143900ce2ea80031afa35b415e8f8b0bae1cfc33181c304b206ec6328d411ab6365c019822b1a961a5c0e8867e83a715347a441c389aa15640e940e78baa335c07340838386020a0eec20b0426365c0f741db857a35b20e6c54d1481009e26f8026836b0bfc69741a9819a06d20d1c5e91bc9066e2db871a810726740414199881e37020c7c01b209105f67948a9082f7018c670416385961c9a026c4251a2900160268004812b025485d4145810a1a8a083c0891975040e00380e98baa039e15e80031ad902e630c8c3281270294083406980062b944b1886b02d6040a003c655037601a467a855b048e0afc49f85a90a0e000c6bd80b91fe6001c85b8145072a039c064838701d20c4436b8213096604ec6c58d071b0634741c18093070903a61c38ff3048e17ac2d485c90a620cac0744145927e06ec0348cf50b52091c6bd80b91fe6001c85b85eb0006341c7eb879704260c442598035027e362c66d8d3301fe21ba003c5eb0c76001c7fb404b8b3e098c0254069822e0e6403440e582ee1ed2034c14500d2173c1c48fa1040e3192034cfd701ca24fc0dd82590a0e000c1838c65033201a2074c1e103d603a406440e581ca06ec41185a902c6179c2e4817704d60cac021837282ef16a43a48c6482c724fc072882307b603dc632819902c501a66a58d751a8235f40c38223006606a465b8068828b06ec0a240e5837603940a24163860e000c6838d4b1aea09d43b5854d1276410c4c74145871a00d4109412f868a0d0c4d841299a660c2c6ba404b9a2a09240258b352079049e30784a68237035c6278bf482272b4c06b886a81cf0784073410586722472078c483189a2edc0b2806f097612445cb4083819a331422381cd010503be2aa8da281d30e1c1da40e7840a068a01bc41709dd001e1028c42800700dc003800301cb12340668ccd06be0d3c0dd8c1c81370d7428240038006039404d901c81cb000c0038037000217541f580e50165037e18582ec8007001c01b8e35000e169c06f800318ca1d247234003806e000c06f8e21000e00042ea80e681bf000c2b985f3006e001c1f580df035e008c60d8d9b19e20e1c1a783b3066e07a41e486991aad037e01b800707d6082c10280db81be306a001c007006e036c00180e90c92387c30d848d008237b4170858d206e02ec0eb838d03ce3f7c53540e9806e175406d80070002039e1f583cd01cb06bc6cd8ffd017629ac06fc34f1da1036e0038fc10bd600dc00383eb008237b42b480db040a06bc0f082530345036e60d8d9b070e0d3c19b8d6921e901ae20680db0c51001e0038037081a31b41a68075091e) (ReplayFast.packedGroup 6 0x3bc6e440a18b66000c2ec87390dd61ac40e480a10066437c4e940b1814a02fc22e4037820216cc00185d90e721bac03e800701f2040c3dc8abd15521edc20b8dc906920cfc27980370162035c39741059e8203c44dd41038b66000c2ec87390dd6040403e81030aa22c4440080a51b92001c1eb8dd1074e3d02081cb091dde2cea080c5b3002e000c2ec87371b421ce437f807d0202028c5728aa115a63db457b80030faa120c56e8d9507a63742080c07d00d216cc00b80030bb21cdc6d0807d0646040455c8acb1eda2aa2080c5511fa22c447b68b3a802f01f4003810300fa001c0808df3144216cc0018a3f0bae005c50a807516ce106413f8a36802f01f42ea80070aa2290c83a822d002d040603e8007145a0404081c1810186290c2a881691429040603e85b3000e000c51f85d70202285403a8103097a2882081c0c11d2104062d9807d000628fc2eb87390dd61e6c3cc800701f204045278323144215446e488cd148504062d985d70e8219c439b8da109323b8c33b8f4309760bac1f984071ca103de20c8e2501df3ce419c817081072fdc65480a5020901f603e907300fa000c04180070b66176439c8e172032153478f80e9858237cc03a848f0bd63e540748be1017e34240a9807a81d323944818e4111f5039e0e4826b01ce16747cc40e7839209ac655859d1c5102460488f1e80fb039c074800300fa020c00386190b66176439b8da10302122409384c509222f9c79540e7a0ea01f4373800680fb001c32a80070106039c6f985d5002e01f2059c1bf016601f2073c007010637cc0748d9d0e721ac470b8003185a153c2a68f1311b208d47588de9034a00bc05280a921be15343d887b31b3a1d0433887390dfe1cdc2d980e701e22aac20c862d09b613742a386270db219bc09040e99e1a001c0398003000e020c6f98f0d016e153c50488b1141a106407b40e78a9a038e2a789b681af090411f8660818f031c269844a8107001c32a808281871b9c83a40b18dd616cc20b88010e5e0904058407d837e01f205bc18f016b071483a40838106023e83a80878baa005a041c08f010e16cc00185d90e721bac00380830a9a23c447286e711963e941be88d8810716cc00185d90e72385c80c854f000e023c2d980830006176439c8e171bd2029406b8eb1034a15340c080870e6e37546d0873f0cc61bfc3588c2d18222a9c6de841701c6437c08f8f39157626dc2a085471fae3134752846e811f15340438003011e240c47888e5082e153c71e88d8811f153404385b30106000c2ec87410ce21ce437f86b11c2e1cdc75881a50a9e37a405282350b66406486f8c2d1e2626dc553841701e218b455585471b2901be06080d700dd021e00380870182112a043c0070baa25cc2138f7306be0d3c0438a6b011d029e11a80a6814307240618cf5014a02d422083391ed1023e1e6806d803a29ac0364083800e023c0398083000e023c00180a120e9029e37584171b920bc439740a1814216cc06b85d9014a1ce470b86eb1bd202da050c07320ea16cc07580d7014222ca047c0a70006001c0418181011e035c2d985d70e721bac40184350a9a03ba047c0a5017e16cc00185d90e72385c04740a78006001c04180a701ae060440180e700df0604244814d00de200c4b98c231fb9039e0748a1c81af12240c08dd702ae051a053c5b3014a030405f8c8f1165020e041907501cd020e07380030b66029c2eb8737000e020c50d8a27082e153c5078e8b147a1354733822d1171020e07380030b66029c2eb87410ce21ce437580070106035c5ac8b631005020e07380030b66029c2eb87390dd6001c06b8f170a9e282c0e28417031e03dc080864d01063f5c47640f78b6608d408680f6820307243ad87cf0b3a092460a850281ef32c45094083882e16cc2eb87410ce2193445e8493196222dc078808281df287451489ff1f4a2842074c5511411039e00185b3014e175c39c80071e1a3a4437580d7814a02fc64388b3016f200445a40a78146029a055c4231f45029e46e80030b66175c3a08671000e0304786854d064622b4523876b10062eec0b2879d146502860528c8e812715347a5408f8a9a37a445d4083846a0282034cf0515d5012e0c781331f69008e83a80230389003e6368cc707cd001e073800f000e260c0078007011e003c003893b1042175415e8031010625f435b8069009638640d28edd12c5020e00185dd0e8619f43a086711e6605ac6fd896305b20c8c4c784c70aa21e74494895712ee15ec7fa40698dae02da003c0e9000e12242d481bb0f2e02e405385e906ea0c1c82c400780d2003c0748007000606ec02780a704260dd405590090e6e368439c86eb048e0c4467a80a502760b4c16c808317ee25d42a88950810725744b089650b6a256a034c00f01d2020c7e083230155012e635908c801f003c00185b30096175c3a086710e721bac35885d501ae03a42d481bb04260dd486f8093014e03dc077806919ea0c440528bf71e8103de36b879720ae0aac01a836b07ca04bc4f440ef90d6271c5728af7062205ac3ce8adc81273f04034400f809620fc00780030b66175c39c85d50126001c018823501de3ccc51040ef841a18cc05b40938096175406b8a431492024c0dd83751df5024e2ea8031012608d40d28eb28097012c073c5d501af)))) (q (q (q (ReplayFast.packedGroup 6 0x4740a881188187186406140c796262cb45a890cf157d02c619580b081832dc421840b1832a1c72053c48f18a5027601f8c54812f035c0f9404f809e031a047c1591e4501ae6618b54809f023c132829b00d6013a047c1bb19ea05dc135406b80d6050c109407d802a0cac2744069803e027404b845e809f41e40348117009e0c1c2d4861903861ccc0168f310ae501a608b80c70566013c003892b0562023c0348b4900fa07ec6324069822e031c1598007014e023c08b80c70566013c003892b056202c40dd821300ea0304034816b061e1b0c6d08ee30d8e1a1c36286b10b7208f46288c130586408c83d8ea504f2047c24880d5024619bc7628c970aaa39243128b1a8163045c06382b3009e001c5c8408f822e031c15980e480fb27d444c899102d61abc6cc404f80fa013c08b800700fa31946cb81bb19ea039c063824701ba17ac15985a90f2e0c44064831d20aa159c047839503e615bc1d68463016602c46c6408f818e0acc08b8007062206ec1ba85a90bd61e5c123821319ea03bc1e482b11c8e04fc06e836b006a104c2a68895152e2b24669808e81e33c3c77c40ef9e1e2d4203ec117018e0ac412385eb056616a40038c0b03760fac3cb80e70622391c67a82131fe6050c09f863b096602cc03e8d8b09ee34fa075c40d06b242a2074c16b0651039e102824705a103960038f4f149903760ab815d05a501f64468aed130a2d545898b2d00fa16fa034c0691319035e01d805e818f039412387b4818b153459940c38bd2119a060d0e9111902fe7838b2e81672c0478c80c509262c7a058cd811a92145469f40ab86621182053ced51689028657083411569024e1a18345153902466e39012811f34145e28cc0810f0c6c0a9831480fb2cb424e8b1280f7359464c8cce80e7010c1b8406f96262cb424e8b5480d315344c2405996e240ec6154037884602ac193847a80670e8c76f40238b9a428a00bc1e300b2084a003c01700461224003818100ea103c6bf8199029208741f340178066005c0118007006e030c4c140378066005c76440238066005c01b8957000e008c03480bf1d2101a600b8033000e37cc4b1803105320fe201bc017006615444c19075002e00cc0038551130608b400b80330aa2021c4c140238066005c4b785b1000625f42eb87390dd61d0439b8023129200dc4b18e33082e3e946e486691306255c19c898f0b4a3bac7b180311252421c5ff84cd1d0900de019801712de008c4a4897d000e030401b89570b62000c1918803131e059415740378b62000c2eb87410ce21cfc32b84051eca3744248849912ee263c5da8c2f06720e944c44023802e00cc003802312c603ac7df8f74804716c400185d70e721bac6e483391e6a005c01985b10006175c39c86eb1b920ce420b873712ae15444c184ff0a0a13340348031210e00dc49485f3004501a600b803312ae15440e48982806f000c4be8551130616942d885d70e721bac6e484170e6e421c1eb83d512522e4c2348976806701bc003801700660b040494033800e01a4039803700d200cc00b8007000617742a6897b12be24dc3a1867d04b202fc401807b1dd605940748987124e0c3a03dc075097a1b6a034c06900df41cc019406980d200cc00b80030bba1ce470b854d12f622744af8e3d0afe3de412d406980660d8c01bc033002e001c001854d12f600dc6f9896a806f17743a0867100ea03041918cad130e05945d44033800e00cc039808e8067024c00bc07d0b66001c00180170bb21ce470b86b1016200cc24780752032200c0a5803102ca060408f80e7018e243487282d905c600dc03d809113e500de4018165091e01d40a587410ce200dc03d89d3097a278a01bcad315ca3ee401b4033800e01f400b85b30006176439c8e1701621d0c33e87371b421bfc35880f9006636f425a81810912047c48680690f721edc4dd8133155e01bc6f98bdf15422b2c20c82e31d4a36a47f6830f0112086c36e406f80fa01a40038033002e16cc00185d90e72385c0588dbd0d62047c48689bb02662abc37f86eb155201bc2d2907f1ff62b2a037c489000e06040378aa9154211ac248849d06662b2a034c0170b66000c2ec87390d62001c019807d1c2e02c46de811f121a127c37580c30aa227a484686e7026601a4608869b165500de4e3813315b900ce01b8007006637cc03e80030baa19540188eb1034a320c0594037800e00cc6f9844d00fa005c2d980030bb21ce470b80b10e6e1a9c35880f9006e2a84053803101ae02844dd40d7957237cc55085b30006176439c8e1701621d0433880f1048e3d045ed90011595029e55c8abd0b66000c2ec87410ce21ce435882351d623a040d28e2521be041201bc07d1ede001c019844d0b66005c00185d90e6e1a9c39c86b100fa03e42a8803713d2028611e82db121a36648118be501ba07fa01bc5b30006176439c8e17016237cc0348037006215443a0867101e2091c7a08bdb20022d4a01bc5510fee1fe42d980030bb21d0433887390dfe1ac470b8eb11bd202a405781a521be27a40788f410832389479c833d07aa062c31586d91cde08c2019c037020216cc00b80030bb21ce4375807d000e02845848033014e00c2050c5b30006176439c8e1701621d0433886eb0d6202840188eb1034a437c07b80d713a603c457f40d7882e) (ReplayFast.packedGroup 6 0x10c02c84210bde110a02cc1b90ba610842308bef064a0e3c02c816101c101660fe8c2a8087009c0dc85d30842169c0798fc500860164195836f003e067c76f40598bd221ec02c40f58bd608fa02cc15d0059009e07a81bf004e03cc02c8504804f06e407a8c2b0592009a07ac5951c2100862e980210bda3762010c48d055206e42e985a704620cac61587670842008405d801f033a03d484741b9847a06e412780cb1da108fe02f838c847b2eac0dcc23d049e094400f83250ba606e211ec24f049a0112118c7170be6170a117c0010bb908b61a08c5c845707dc608421d8bd60f6424183c8842f013c15e4215853210fa0f7c0010bb107162a7854d000607bc10a885b20ea028c0e2821710aa3bcc12a909110ad08560f7854d000604d4839887d092e3bcc671873b0a861cb47a28867049a3f9c00341ef842a385c2a6821d009e07bc8398075105e3aac770421d8a9e1534001885b1052013c01d81ef034a407a10bc18f038908562d68e14806b00d473a421190a208442a680d28423153c839884281ef028407b41fb8b62175c3a0867117523df424c85610abe1b0425c41cf8b623b320c6c2a321b102ae21580aa82fb41cc1be414183ee034a090c0011de5034e0a089ff01a6179454740d3828227fc30d80d3135205f454680031de61ce437f8d1114c606342c581cf02422a0417a861c839f1cdc6d0817d1c363fa416c8ff514f1063630d8d1114c61ccc79d818d14f2085452a418da0ae0484540414182820c240c68007151d06360a0894701a626a42f583d90c2605f40279035119615cc2a98d27034a30441f18212828306344ff8e0d0281063606982f31351050654780d3042226a2069c21d02823d340be82e9031a1a7477081a501a61aa435890dd0de1034e0c6869d1dc2069406989ff02fa0ba42dc8141046e073a0c6c0d313fe05f417481411b421a9c0c6809d0dee43fc540884d057241b20c6c0d313fe37840a040d382fa0ba42dc82370f42034c2ff8be707fe07ec34e8e170d4e2e7c36282771b323c04826818d042e151432141fb8282034c0fd884d02fa2f9c6f48fcb014a298c2468767013a12745f58a7881a709bc15f874f1c2e1ac40698d990447069486e41fb82fa2f9c248861515021bdc790809c839f09dc0e782b6828305f454785ad057e0aac00085d90e721ac480f81a5044627fc30d820b03f61bc416c8140844705f454782bf05560886000901f034a43746ed412182fa126404e8491170e048210ec04f11950846108817d05be26a416c824d1ffd08460be85eb01fa0844540908d06fa3042108c49102fa3afc0908b87013905061508314802706cc30d907304220714709814121aa004c39e4141a03a0bf472a4013a14e004c0a08cd88423104c71040838dd61bfc041420d837e3872102c0310a9a153c481907311ad036e21080da8073081401c412f837e04ba102d073136a153c4f14201a1823d520f7c03103de153c40741c18382203a0ffc2f505fe001a0fcd0510a0107de36b9074826b120409a8e3f08e605546b841f5809e0cd20f9c4831fa600f2047c035011d07c680b800683df00c42a690731025020e20c808283c33ccc577414b891e01d40a58ede83bb0b7c09441db95ca370c2a790731539041e09281070d2500ae31f8ead0055075619c8c748297052c0fd873483a73bcc5d182df0e7205943588d71023e0b1c60b41cd837e00ea07ec001192503060db81cb0181035607e80d48393001c526898d05b627c20e1c24d175d06ee4018e2306e906ae0d580a519721a745cf8f5b0de106ae24780751006052c0b28494834f0b7c03a81a70d8a385c3588cb91c9e425a0d3d04d02ca35c41ba811f113d066630d873283032d5c2a7854d158a41cc5a64177925604143b54171809e00c200ecbbf003a0e4a0b4cf83000d053611a82e30d4103de21085c51f8a0d5c1c79012819f06fc093409d9bc641d4537409987a20fb4190834a811f05340a480990ccd015e0018041820a17440204045808a0272020c041009e3f74052854d006203dc1304041820a078c02b804120ba0c940478d5d06be0eac60d81af03e5023e27585a7020a01040f1905d07d60c941b7893d07560e0202bc105008212342d3805706b20d941a98f7f1aba37cc49e838121aa00d404740578b4e424c2cb859f084635747de8056817f02fc0678b1482c7059482641438712173c809400d9ce6396422783fb001a329a05fc0cf017d04be1ad803a825300046d3412786ea00ea091c4ff0a02011465e412182fa125c53c411b98da0f9c19c83b90cb1046661c83ca81b7043406d4113891a032c3a38446821b032c884406d80da007a084c5990b1636b2082c0e5000d040e70b86b101cd04060d781bd128629aa07bc4fb1af9039600180e481e3035c60d40e581ca186c2478cb5196617da073ccb921f6425a072c519203a03942a68f2c81cb154c6d382d905c1037630e82d91851036627580f0806f11fc01b40d7884a3a7a050c0d90eed025602790d68093012404a405b8962016a025c4830095026e7f585710525025e2a98c008127024c050403ba0ea138c01d81a10a0a0bfc04b405986d20d5c02c409786c20d4480d403b800e025c282850109c6388427086d300760ebc1b64097800e1414641809b0366079404b82b503e1035632587048193)) (q (ReplayFast.packedGroup 6 0x10c1848007009e013439c86b10e423f5c09b805f0602016402d855307bd017e7eb8137009a1ce439086b1009e00240218309000e017c02c816700b5017e00480430612001c0da802280b7019c032805a80870024034805f0006010c03b8e9b0ee9010e00480e5008501de00480690242000402f80430ffe0bec2ec85af026d01a6021873900be01a402786b100ee03940044077801201dc2418c790b1607fc7fa40798a9e1eca034c739009e1bfc358806900ee153402c40779b761d92034c00901ca17ac30d806300ce1f7c36c8ded0f89017e067800880b713542a5401383ee004a02cc0311b5e1e12021c79b0a9a1e5402687390d621bfc02c804f00850166004800700c6019c12680a320e61e2c01d86d9036e072c3c7842f1aad013600480030bb9010e3af8daf0ef500260048807001215343fd90730a9e1eea004c00900860134030806719da01a402f8fab009a01dc0c4805902b2170202cc18900c201945cc815919ca3e9c03280610312055c66e8ce917320f1402c8ce7089e016a03bc05f1f563a4a034c05f1f560134031806100ca056c0bd8e9319bd017e2f58fa71f560f24026812b02f5016e3c687db05be1dfa026c5a300b6182c399805f00b6182c027804d17ba01d40348ded00f201dc2a887ac80ef018c03380770db101e62a887aa80ef01dc2a8876080ef1c1c33d8daf0aa21df2034c05f00b6182c027804d17ba018c03380690f021f7c3b28daf0d6a37b433686d90f8901a602f804d00ea06cc031806700ca0f241038d0e80bf013402d82bf0c1617e45ee80750b4601dc031806703e60f2449a8d0b1a260c0c06f8d1a80b7013403a805b00be01a43d9854d0f7101a62a785510ff1017e309807500c6019c032821d1a1e0824381405b9f5601345ee86131bda01d4031806700b61e243f387bd0f9a1b6438385510cf61ffc6d790790edd016e7d5804d17ba184c6f6807500b6017c3d6854f0fc5017e309806300ce28e424b87070cda19ec3a9805f0ef636bc377875f053e1dca02fc06300ce28e433687530e0e19ec24b806517162f9c706877080b7018c03380650f221f7401c81db1bbe2e2a026c613009901660ab83c50b46171464d8118809b04f42d1802d0bed010e4f2802d80ce0184032802d17320b745d0402d97ba087c2f58139040e2f740ab806517821a3c0ad8c488013179440380090a9a1fea004c1f70bca016c3ae80430f0e002417b83168013019c031804d005a17943f280590f961b6433687531016016c3ae80430f0e00243ec818d0ef241ec16c90b8801300b402685e500861e1c02f806700c61f9402c87cb0db21bfc38887010d121bb420c805b0eba0c2403b800900f22f1c2db8e831b9211b47dc819b1f9e02941cb8ff10eda05bc33c8e9d1cfa0dfc2ab85110d15010e0338063009a17943f280590f961b64383867b1b5e010a02fc06700c6013401685e50fca01643e586d90e0e19ec2488493092e1f644058f87009e1e1c6d7876c80b3179402c804d005a179402d875d04d21db43f2806300ce017a02dc02d009a17943f2806300ce013c3b6805b0f963c0c405805f94721c1c33d8daf1fce1e1a02dc0ad17190166781880a809b17942f48483100e15340d887fa8087013c3b6402d8bca1fca013c16b0f39008677987410ce212647b287371baa3df464982270336073c651801f86f20f0200bcca108422e1400b8df3004e044c02f802d019a02ec052801f0646005400d908d042e001c021804d0042035c192841300f50136183892b1ac1010e1088a0515362a1c4a5814d119d00b621085e90b1a0244016815d02c2117a00fc01f0bda061200fcfc5091a1d9c00a84210b8a404c19280bb0c12009c08980170b4e007c01082a5033e3b7c1008c8301ed009e650813b008a083c013801502b2010c00b8df30c26085c2f680cb0176007c2d38207059e3f6c0f2900a808705e46f640278c36010a00bc027002e006a022c6bf0425010e0a78d22804f005c8468f21004e3f141ae804f1be600542108ffd06460294003890f148a22344c28b3d029a2d52013cf210df2036400a80068043007c7c686e2802f179c21081430ace39b200ac015002e06bc06d401b8c3637b200bc017002a009c0dc85d30842169c00d80b10bda38b200dc0150042009c00b80430bd6006c00081811e3e0112021c48d0ba606e40138015008604040f685a718720cc463a804d0b4e12342e981b9002a040461c8c750e8a104a026c2431821010e00a8027084212347a385a70ba606e46f98043032a005c0588ed0808b03bc29c8a5a80872f54177401b98de07b41c04017802a06f400b85a70ba60054210819501e210840dc85a7002e08a42e98015004e0dbc246844901760a9200bc015084217bc7a380170086006c02282ef03ce005c3208042808b07a47e340438b2a174c07081610512116200bc38b01c2058421080150bde3d1c2ca81b90ba607640d78068802b37cc00a8fc5069e10840868ca10176007c0ef8421065e06e402d4015802e005421085a70ba60114021804d004e06e461584e9033e082a022c0430842005459a80f4802b010c2108447004e06e400a80590bd6011411f40598ba6169c03e8c2a808702ac0dc80591856009c0ce80430372016461580ab09ce2d7a0cec01709d102ae0dc80590086174c2d380aa80b3) (ReplayFast.packedGroup 6 0x14c42d38023030231cc612850f190100ae2c58047000a00942c1815f052e00aa023c161000900a60ad8004804b00140ad802516ca014c5bb80050b06162c2f8905502c2057c0aa8b7f16d20c64014829103be079c103804716d9014e0128b77000a3f5c029830516f6077c0f3815502b62dfc5b68b6916ca3104023c17316e5009601280471fae014e0f28d970322082a023c025005700142c585f120aa05540b0831918f600a62d285a302ed00962f881e30ada159c2d38023000a05842c1858b0b46057c0aa8291054e010c5e680ff180d00765c4800d18c20ea40028c8918b232cc264864502c218bc63d812502aa301a006cb89000a16942d3800d003a32241b586cb064a148c1e78ba500e62f3406a8bb8803b023400a400d992a007400a40059712001400a800d192a00761ce8cb2801b001400a8b89013a00145c48c610b4a169c1b583e1064a2ecc0398ba5177200ac4438c06800b003400e8c61081a0e545c480470b4a169c2d48caf18b231ec64a808504320fec029863d076a0f6c3328055000a01e407c8025089e301c58581511759003600e8395171205740a98bcd195e301c64a80ff0d7a003431e401d971231841d480b701763224659815302b2316420685f50b1211dc1e280290b06117c2f8856d099218f47398bcd195e301c64f8be901fe0fdc14a806904de007461840bb98f631841d48c89196602ec62c40c18002041205dcb8904321aea05bc15d18c22e2405b80bb02a22fe205dcc61171202dc1ca80bb0052316410c90b281770ea40a88bfc816f0ea46448c59196613240ae8645218631ea059c50f03010276644808d874232ca03dc0031965017e0e38b248077125c01d40418a9a05c200ac095011a00540a084eb00be041200ac01500fe034a00ac08d1a8e15345428105009e00c41e7822f0e721bac70b800300ea005453383f90166306200ac4eb1e522a643d4810500060054020809d00f62a4a050cba302ca0282036c3f900da02ce21b821481430b7c073405f80be034a046c22500ff013c01f402380460282036c0011c79008e067822f0e8219c439c86ff011a013c0558f771b6a0c147eb8023092212bc78a84b900da382405989b7046e01fa059c3d30a9e2bac38a8b2a80ff000454f8abb157a2bec658406d845e1cdc2a8854d00fe2a840188aa91376133c03640b19de2290a055c60d0212400478f408d811a0282008c1ad0021028628c8006813f05640a440958c2615b42c28b9d0acd01b62dd828e805b013c016403f834200b601f9055005900fe2ce8e10805b00b404a85a5036609342f5812309c2166c70981bf042600fc03680f317dd025601681b30026208c1068e131db638440df8d970b36163c270809504260e3c01f846502ba027a016ce11005a13840d983eb203500b62ce84df0b1e166c19a80a10bd606cc0fb85a51f6e02ac2f9861308ea159c17f81ff03ca00b2055c4df1c5602863068e110b3a163c82a83030bbd02462e683050736177a041d073016d019e7528be707fe0b8c11a867d0cea18e4186830f1e36372c044806680fb01f46fc81bf143901f603e8a231bf2049c50e407d9bf2083450e400980121c2a03dc00903f501e6004810680ef0024372406980120512002c00900090126004804880cf002462240538012014a032c0091d410046004801080c700247464061801238e202fc05f0a9a15440be8a5880bf169c115848900be020430c8c331d4615342a989ad03ba280a02fc4eb1e52351202dc1611afd01662a88a0c80a3017c59b805b14fe01640508b2f0af2014202cc05f166e016c53f8adf009e2404030897900c622042f08b030de6029402c406380be2cdc56f804f120201844bc823517da3c84581406180be383459b405f92fe2cbc839897f039a2cba02dc39520ea2b5a028c551156500ae015805080b30aec02e80c8809b07dc7884043912a15342a7888d20e6218201dc08302361c445b5402d816614340c04009805a002401d85510f7100ee2a6802c801300b42a6800900860c24003800300761fc42ee87390e6e1bfc6d0804d0f92005419187d71b22202483281350f09013600480030bba1ce437f86b100c6019c36c87e3026a013c02c403b80761ce4026403b809e1bfc358848700c6019c02c81350fc602e436c85a70f9100b601d802d00c6019402d880900860024184800702421ce43588b8b0f0a1bfc3fc806703ee04d46c787f0807700240218309000e00b4031806500b6202409087390d622e2c3c2824d0dfe1fe42d2800300ce00ec0fb87f114721f8c0998c8d031e346414280c0805b0024001802d0e461cec2ee402d80b6017c09b802d00f200240218309000e1744001806700c201942d28c8300ee17ac1268069023235541048cee80ef0024001806700ca396c74a8d5480d317a426f81f91842320c2d2800900860c2400385d10006019c032824d065610c41e381931aa900b600480430612001c02d805f026e00b426685750afa07bc39c86b10dfe3544021806300ce01943ff90290f0204d43ef86d908e21f147ae87d2805b00240218309000e016c02f813700ce01942a5855300d21ffc0168739024100b6016804300c6019c03286b10dfe2e2c3c081350fbe1b6451c87c5211a1faa034c00900860c240b4405f80ce019471d87ff0a9e41cc3de405b8012))) (q (q (ReplayFast.packedGroup 6 0xcc0408023009e08bc3a086710e721bac2a8805f001a2fdc013854d015a217a02fc0330102013c10980430906008c2a6804b845e1ce43588e17000226ec0188a1501422b2a021c24d009604fc7dd4041801a063c0688fba804f237c10281c1004e22c201cc023045e1d04338803300fa076c2a88aa3004e2152019ce91008204141178739014a3de429940098012022c7ac401f8436018a00cc7371baa368439c86ff1f02127400c82271c35006620d819b1c1e007c6c9400f8bda17a42f7800d001e0dd400c817f06320c6c0ac81610792051c087868c8033003c1ba80190066192200cc00f0072013c10585ef0bda17ac18c82071c4200640eb90368073003c1058e6506ea0c241ee82ef077a0efc0c380331d6e1a4473640338bd20c4c82c400f8bda003c0f68086801f0bbc00785ed174d003e2f785e906120c4c04f81e702ba01d410483dd04063b3c75b81610a920f2403083f70811001601c8489000a29140c1800f13d6014c5aa8033130a0ba403481030e9e1bbc01c80051d0e291201cc005148a01a402f8043167a003c4f5823700a62d5401c800d17e62bb400b8b1307de02044c2405f800a387c522400f81de00147218a44800b01a4007805316aa001402a8084800b014c5aa808f00a62d5458985b7000a01bc300874f0eaa385c37f867d061e05940dd80c6801f014c002830916aa27ac0358237001e2c4c03785b70c021d3c70b86b11dc2088c814400f80a6017c0078b5480bf27ac029830900d601c2029c0ab1e2100160028039148a17a4033860d16aa01440074005800a2d543068066800b00145898039148a013c4878b3d011e02447718499130a1d3c11a8c131c2e1ac40b28de9014a31344f5806d0589001625a800480670a04522400f9e22005c04289eb00f6174c0478b3d00ea06ac4878245053a017c446807301d2003420085e90852014c098800f032e00ca042c08d00f72cf44c2808513d601ec04c8c1302d62232042c04f011e2cf44878085092e41ec7e1874f034a1ac486f4085921e11340478309001a22fc2418429092211dc0428f10813326146f98aed01f211340478b3d057e01ec6fe8c130e9e1d440b28e170dfe1a1c027890f172a37a449680a51bfe025e626800c8123023c59e8b131dc61d5433e80911bf62232048cb3d011e2c4c77187550cfa1d3c358829d121e0c3c0b2816d012227ac3b4806d001a2c4c20d8b3d1dc61d3c37f84991f9a364c08f8097091a37d204bcb3d16263b8c3a986710e9e1bac24c85f915da37bc33480af0872026425c4091811e2c4c17f824d191a0b4c32f800c811f0c242fc806b05c62614046c0451e2102164878085025627aa042c1ab148900160028b3c80f712d424884991c162e1c589407380762bb2038c1ab009901b64f58e171972120c87d4069809e243a002c0050185019e0028732807b001401e4033800a00ca032c0050171016e0028daa80b300146d64055800a415a029c00509f901460028796809341d4016402f806a1cdc3a18da10d4e321c769802f046a16cc85e867d1d72368c171874b17c6019c7f68dcb07fe086c28981d1011201940248f38805b00b400340478046261c44780fb15dd00e60028198806b381c36f402d805a00d4023848f06ea0694028909500a6001463c803880a7381c015c7371b4200aa028c51901ca3b4c4c34047802a00b401a851901ca011c4c38b3f158216cc20285db1b9e1ce43758e1f09222b0400a888f045a2bbc00b861f017d011e002802d006a03942d6861b1c3e1ccc00685db0e6e36846ea802b12f6220c75a85ab03b6005c58240358006037400180e50a3200145a9818301861e5c853800d00b60f2456083bb194900b608b851901ca244400180311de61cdc6d0802d040a001430d85191222026c2a7800d03462362016c1170006186c28c80e512222274704801d1dca025c454402b800a186c04d8733001b0254006802b00a20c8c011400d806a00ac003802d00aa014c02389d920e6003202ac02d057e1534006804580ea093460b804502560bfc66440538a9a00b2012cee1046e0092016c02d1656014c246802d006a3cfc0278029146e276c0d38030805301d4075804f049a43d463a807106a600a2029c005008e43ac3cb802b045e1ce43758e1700a6013c02a824d006243d456e81d504290156027802b045e1ce43758e17114a00e403689be80a700b47a04047805a014c027804680a700ac11787391c2e32e40528e91006a00ac11080591465011e016802b000200d447d88b703a6235201ac51900a2013c0168035008e23ec4ec802b00062cac7798e97203e1ce405281a50d62052c79b404781ca00aa01ac02b01ca001415f802d16563cec006402d819e00ae0158ab10a9e2cca015c0c520e62cb2014c075008a029c60d8370804b1d0c33e87390d62413478090f9205100760029024801b153c4d9802d1555002e0278910800b01ec6348005001607ac006400b801600141d68c60801b30c465985870b06168c64a85310165002e0068c69000a07ac087810b01f200746038c59179a30c40058c7b02b24332006c00d003b31a400281110069003600285f50b4e16a404740058052003401280050b4a162c2f885a30b4e3184206804705a600ac011815501220c6400e8f0f0391007602385830056168c00e8587004a) (ReplayFast.packedGroup 5 0x7400f8015008600ac052822f0e6e0a9c011802700c601a41a080110b5a2b02034c36b1ac500460138341136e002c05780a9004e0cec1a084370f62421c0c5801080c708bc0118027049a31340068f15008a02f2021c02b014a08bc39c86eb1c2e002c011802704b63b842bf82330872024c1a08ac1136e01140ba8096803f00741538c6b00a1007670f80068013033c0048023004e2bbc3e1802d1c3e287400f8619003a00be00085ad025203f4518863507fe010a00ec98b003a3bfa00fc009004e00b470f8a1d054e00040118aef0f8600540ed8403005e007c16c81c31315007e00085ad025228c431a816d003d00be013802d000200540118aef080608bc3a086710f862b4475f8ba900f23562004ce1f0dae04bc0138a1d00462bbc2d687c3072a03e40ed802f095a2b44575854f100a12642ae80091b9d00be0118027025e2bbc005802f12bd009639c8e17004900ae1fc800b809e009c00581f70dae05f4704400b8046018c067804f0c920a841028027001600ac01a4063809e009c03180cf115200e470440638046009c03180cf0015018e027802700c6033c45d40638b5a013c102802705be176c3fa85cb022a36943a18491093600340b6867d187a3c0410d80b508a9018601389c300fa1a9443340198e6e368439c86ff003212746c985431f01017e5d48aa680af02f405080b08097009c05e40458e76009c24b86d11e8a3fa40228017154e0eec588404595d60eec54f40399c860114003403381c627a2013c551009600e40138033002e015c00d80c1142e282c5098ef30e6e368402f908d141e12648568a1480bf17a450a800d093a42b200dc00f0035012e19180268073009c191803311ea0c24003803901823bcc3a1867d0e6e36840198027002e15343db8aa91376319c8268f0103ba1284021c089003d00e601385eb211a03040198027002e00e401980270612005c00380431de61ce437f82d9187e047c2a68aa915723c241fa800c8087010c16c8c3f02b607d2021c033007315345548ebf1571009e082804f004e153404080230066154402a84890095009e2a680810066154450a80330aa2008c2a68acb004e00e41178739034a15442a68e170066010c0188ee11375010e2a68031049a000411787390aa21d0c33e8e1700663ccc12d87190a6615fc11d823906920cfc05284d7001a1b445b084970f5e2164552807701da341a01cc54d00663c12013c027006613ac1b580011afa00e40198027002a0d0c2a68aa0807313ac000802700660dac5e88014804f00cc0408023009e0d5436b8213004e01f401c80430aa2234c5518221136100e601c800c804f)) (q (ReplayFast.packedGroup 4 0x3c42001c04f007e014c000c01d000200242118b85025a00da000c00320ea00340048003009208bc00080150016013c0138e09002e0c8c05e80070a9e290c5888025004227a402a8f14800f01241178015004e006455340038dae002c027802700120b240038e35091a000c2ee87390066382470b86b10646015a003c011001a00241648e3500161234003822f049a3c54022803d009500460f8800b8036002606780090022009c005883b0eae008c447801f105e0b7c0178011000d007e2f58009004e002c011888f111607140288882801700ac0058f33003e0044005802700fa122402a89c3131600d411786d7005900d639c8743020619f40b1401f803e00ae0058023004e078200fc0090022002c00e801f1e2a3ccc030401f87d6004400380091c0e013c78a824d008a010200ecc1706ea00e472d4011804e002412e800b0046186c033800d0c923884150901d080200d42a987371b42004402385ad052642ac2ff401185ea0b82004c0cf001200ac052801102ea200a008c009003a08bc39c86eb1c2e0a9c0058011003e10e42bf804304b5007e00e801100ba002401580a5054e007c08e4043834a303a00fc01d002212b400f822f0e8219c40118165008608bc3a08671004e153c1eb84bf1675010e0138ac100be2ad2008c1750012) (ReplayFast.packedGroup 3 0x95000201fc00d4001a0e6000c2a680008007000c051800c8007000c004800f002e001409a800d0916019400c8007002a06a41ba8029006206947e18010800b000c00380150012002c16f8004801f1544000400d801e00340038015000600242418083003604d400581a702e1003e0018009003a003c009801f0076006a00fc17104b200fa00ec01f001617ac02d801c803f000c0048007002a0b7c00e8005835605c2000c00100090076000804c8037000478840198002392200bc001159100560008a4c8027000457a401180022632007c0011689002e00089f0801300045ae40078002186c009800f00b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27551 : (runProg 6 (evenMask 217) (s27551,get4 s27551 0) p27551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h86 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u86 (R u84 Z1221 84) 86) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u94 := (R u126 (R u86 (R u78 Z1546 78) 86) 126)
  have good : Claims4 f s27551 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4695 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1047 u22 22),Z5593,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z2030,Z6324,Z2030,Z2030⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4882,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5687,Z1372,Z1372⟩,⟨(R u126 Z2382 126),(R Z6594 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3495⟩,⟨⟨Z557,Z5396,Z557,Z557⟩,⟨Z1592,Z5794,Z1592,Z1592⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3737⟩,⟨⟨(R u78 Z797 78),Z5494,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1789,Z5996,Z1789,Z1789⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7827 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4399⟩⟩,⟨⟨⟨Z35,(R Z4809 u117 117),Z35,Z35⟩,⟨(R u7 Z1145 7),(R Z5613 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z6404,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3318⟩,⟨⟨(R u65 Z427 65),Z5327,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1425 84),(R Z5713 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2418,(R (R Z6660 u44 44) u108 108),Z2418,Z2418⟩,Z3566⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5423,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u1 Z1666 1),Z5817,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,(R (R Z7419 u44 44) u108 108),Z2655,Z2655⟩,Z3803⟩,⟨⟨(R u65 Z856 65),Z5522,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z6080,Z1834,Z1834⟩,(R u121 Z2964 121),Z4489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1251 57),Z5638,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6468,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R u78 Z479 78),Z5351,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1461,Z5742,Z1461,Z1461⟩,⟨(R Z2501 u108 108),(R (R Z6760 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3613⟩,⟨⟨(R u78 Z693 78),Z5445,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1723,(R Z5843 u117 117),Z1723,Z1723⟩,⟨(R u54 Z2720 54),(R (R (R Z7562 u44 44) u108 108) u116 116),(R u54 Z2720 54),(R u54 Z2720 54)⟩,Z3863⟩,⟨⟨(R u84 Z904 84),Z5544,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,Z6188,Z1894,Z1894⟩,(R u121 Z3045 121),Z4563⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4857,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5665,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2239 u108 108),(R Z6532 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3417⟩,⟨⟨(R Z518 u15 15),Z5373,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1558,Z5768,Z1558,Z1558⟩,⟨(R u121 Z2541 121),Z6926,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5468,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1754,Z5960,Z1754,Z1754⟩,⟨Z2843,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2843,Z2843⟩,Z4271⟩,⟨⟨(R u84 Z947 84),Z5567,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1963,(R Z6256 u28 28),Z1963,Z1963⟩,(R Z3119 u116 116),Z4631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4719 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1108 86),Z5598,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2052,(R (R Z6336 u44 44) u108 108),Z2052,Z2052⟩,Z3261⟩,⟨⟨(R u7 Z342 7),Z4889,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,Z5692,Z1384,Z1384⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6614 u44 44) u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3503⟩,⟨⟨Z575,Z5402,Z575,Z575⟩,⟨Z1606,(R Z5798 u117 117),Z1606,Z1606⟩,⟨Z2616,(R Z7297 u28 28),Z2616,Z2616⟩,Z3752⟩,⟨⟨(R u1 Z817 1),(R Z5499 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,(R (R Z6014 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u121 Z2952 121),(R (R Z7837 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4419⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4815,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5619,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2121 121),Z6420,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3322⟩,⟨⟨Z450,Z5334,Z450,Z450⟩,⟨(R u84 Z1429 84),(R Z5721 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u79 Z2434 79),Z6680,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3574⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5427 u117 117),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u65 Z1694 65),Z5823,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2659,Z2659⟩,Z3824⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5526,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1845,Z6092,Z1845,Z1845⟩,(R u126 (R u121 Z2998 121) 126),(R Z4497 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5643 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z6484,Z2187,Z2187⟩,Z3373⟩,⟨⟨(R u78 Z483 78),Z5356,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5748 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2505 u108 108),(R Z6819 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3618⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5450 u117 117),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1732,Z5852,Z1732,Z1732⟩,⟨Z2735,(R (R Z7627 u44 44) u108 108),Z2735,Z2735⟩,Z3875⟩,⟨⟨(R u86 Z908 86),Z5550,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6208,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u121 Z3055 121),(R Z4575 u117 117)⟩⟩,⟨⟨⟨Z247,Z4863,Z247,Z247⟩,⟨(R Z1337 u94 94),Z5671,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z6554 u28 28) u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3428⟩,⟨⟨(R u79 Z525 79),(R Z5378 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1566,Z5774,Z1566,Z1566⟩,⟨(R Z2556 u117 117),Z6979,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3707⟩,⟨⟨Z776,Z5474,Z776,Z776⟩,⟨Z1758,Z5970,Z1758,Z1758⟩,⟨(R u120 Z2912 120),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩,(R Z4297 u117 117)⟩,⟨⟨(R u84 Z999 84),(R Z5573 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1975 u118 118),(R (R Z6278 u44 44) u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 (R u121 Z3156 121) 126),Z4649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4792,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z5602,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u120 Z2073 120),Z6356,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u1 Z392 1),(R Z4894 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z5697,Z1390,Z1390⟩,⟨Z2401,Z6632,Z2401,Z2401⟩,Z3522⟩,⟨⟨Z589,Z5407,Z589,Z589⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5803 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2625,(R (R Z7343 u28 28) u88 88),Z2625,Z2625⟩,Z3759⟩,⟨⟨(R u65 Z840 65),Z5508,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6036,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z2956 121),(R Z7852 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5625,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2128 121),(R (R Z6434 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3328⟩,⟨⟨(R Z461 u14 14),Z5341,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1434 84),Z5730,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u79 Z2446 79),(R (R Z6692 u44 44) u108 108),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3591⟩,⟨⟨(R u78 Z632 78),Z5433,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1701 65),Z5831,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R (R Z7479 u44 44) u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3837⟩,⟨⟨(R u84 Z892 84),Z5532,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6112,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z3021 57),Z4529⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4845 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1277 121),Z5652,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u44 44),(R Z6500 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3382⟩,⟨⟨Z490,Z5362,Z490,Z490⟩,⟨(R Z1495 u94 94),Z5755,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2512 57),(R Z6845 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5456,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1741,(R Z5858 u117 117),Z1741,Z1741⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7633 u28 28) u88 88),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3883⟩,⟨⟨Z932,Z5554,Z932,Z932⟩,⟨Z1925,Z6224,Z1925,Z1925⟩,(R u121 Z3059 121),Z4597⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4869,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1353,Z5675,Z1353,Z1353⟩,⟨(R Z2321 u61 61),(R Z6568 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3446⟩,⟨⟨(R u79 Z532 79),Z5384,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1579 u15 15),(R Z5779 u117 117),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2564,(R (R Z7031 u44 44) u108 108),Z2564,Z2564⟩,Z3713⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5480,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1762,Z5980,Z1762,Z1762⟩,⟨(R u120 (R (R Z2928 u88 88) u118 118) 120),(R (R Z7772 u44 44) u108 108),(R u120 (R (R Z2928 u88 88) u118 118) 120),(R u120 (R (R Z2928 u88 88) u118 118) 120)⟩,Z4315⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5582 u117 117),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u7 Z1986 7),Z6300,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3200 126),(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4798,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),Z5608,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6376,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u65 Z418 65),Z4903,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1421,(R Z5704 u117 117),Z1421,Z1421⟩,⟨Z2407,(R Z6648 u116 116),Z2407,Z2407⟩,Z3548⟩,⟨⟨(R Z596 u108 108),(R Z5414 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5810,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2635,(R (R Z7360 u28 28) u116 116),Z2635,Z2635⟩,Z3776⟩,⟨⟨(R u65 Z849 65),Z5516,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6056,Z1822,Z1822⟩,(R u121 Z2960 121),(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1244 57),Z5631,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6452 u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3339⟩,⟨⟨(R u78 Z472 78),Z5345,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1439,(R Z5734 u117 117),Z1439,Z1439⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6704 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3606⟩,⟨⟨(R u78 Z680 78),Z5438,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1712,Z5838,Z1712,Z1712⟩,⟨Z2669,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2669,Z2669⟩,Z3859⟩,⟨⟨Z899,Z5537,Z899,Z899⟩,⟨Z1871,(R (R Z6154 u44 44) u108 108),Z1871,Z1871⟩,(R u57 Z3031 57),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4852,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1288,(R Z5659 u117 117),Z1288,Z1288⟩,⟨Z2233,(R (R (R Z6518 u44 44) u88 88) u108 108),Z2233,Z2233⟩,Z3388⟩,⟨⟨Z509,Z5367,Z509,Z509⟩,⟨Z1553,Z5762,Z1553,Z1553⟩,⟨(R u57 Z2522 57),(R (R Z6874 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3649⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5463,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1749,(R Z5865 u117 117),Z1749,Z1749⟩,⟨Z2838,(R (R (R (R Z7693 u28 28) u44 44) u88 88) u108 108),Z2838,Z2838⟩,Z4027⟩,⟨⟨(R Z941 u20 20),Z5560,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1946 u46 46),Z6240,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4615⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4875,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1364 u28 28),Z5681,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2345,Z6584,Z2345,Z2345⟩,Z3471⟩,⟨⟨Z546,Z5390,Z546,Z546⟩,⟨(R u79 Z1585 79),Z5789,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2576,(R (R (R Z7168 u44 44) u108 108) u116 116),Z2576,Z2576⟩,Z3719⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5487,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1767,(R Z5988 u88 88),Z1767,Z1767⟩,⟨(R u57 Z2941 57),(R (R Z7799 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4363⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5589,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u7 Z1993 7),Z6314,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3211,(R Z4679 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4703,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,(R Z5594 u117 117),Z1049,Z1049⟩,⟨Z2035,Z6328,Z2035,Z2035⟩,Z3258⟩,⟨⟨(R u7 Z339 7),Z4883,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,Z5688,Z1373,Z1373⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6596 u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3498⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5397,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u79 Z1595 79),Z5795,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2611 u118 118),(R (R Z7268 u44 44) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3738⟩,⟨⟨(R u78 Z800 78),(R Z5495 u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1790,Z6000,Z1790,Z1790⟩,⟨(R u121 Z2949 121),(R (R (R Z7828 u44 44) u108 108) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4403⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4812,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),Z5615,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z6408 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319⟩,⟨⟨Z436,Z5328,Z436,Z436⟩,⟨Z1426,Z5716,Z1426,Z1426⟩,⟨(R Z2423 u15 15),Z6664,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3569⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5424,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u1 Z1672 1),Z5818,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,(R Z7424 u28 28),Z2656,Z2656⟩,Z3805⟩,⟨⟨Z859,Z5523,Z859,Z859⟩,⟨Z1837,Z6084,Z1837,Z1837⟩,(R u126 (R u121 Z2992 121) 126),Z4491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4838,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1253 57),(R Z5639 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2183 u108 108),Z6472,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3355⟩,⟨⟨Z480,Z5353,Z480,Z480⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5743 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2502 u108 108),(R Z6769 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3614⟩,⟨⟨(R u78 Z696 78),Z5446,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1724,Z5846,Z1724,Z1724⟩,⟨(R u54 Z2722 54),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3864⟩,⟨⟨(R u84 Z905 84),Z5545,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1902,(R Z6192 u88 88),Z1902,Z1902⟩,(R u121 Z3046 121),Z4565⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4859,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1317,Z5666,Z1317,Z1317⟩,⟨(R Z2240 u108 108),(R Z6536 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3422⟩,⟨⟨(R Z519 u15 15),Z5375,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1560,Z5769,Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R (R Z6942 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩,⟨⟨(R u79 Z754 79),(R Z5469 u117 117),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1755,Z5964,Z1755,Z1755⟩,⟨(R Z2848 u56 56),(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4289⟩,⟨⟨(R u84 Z952 84),(R Z5568 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1965,Z6260,Z1965,Z1965⟩,(R Z3120 u108 108),(R Z4635 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4731,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),Z5599,(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118)⟩,⟨(R Z2053 u56 56),Z6340,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z343 7),(R Z4890 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1387,Z5693,Z1387,Z1387⟩,⟨(R u126 Z2391 126),(R (R Z6616 u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3505⟩,⟨⟨Z580,Z5403,Z580,Z580⟩,⟨Z1614,Z5800,Z1614,Z1614⟩,⟨Z2619,Z7301,Z2619,Z2619⟩,Z3754⟩,⟨⟨(R u1 Z821 1),Z5502,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1805,(R (R Z6016 u44 44) u108 108),Z1805,Z1805⟩,⟨(R u121 Z2953 121),(R (R (R Z7849 u44 44) u108 108) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4431⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),Z5620,(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨(R u121 Z2123 121),Z6424,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3323⟩,⟨⟨Z454,Z5335,Z454,Z454⟩,⟨Z1430,Z5726,Z1430,Z1430⟩,⟨(R u79 Z2437 79),(R Z6684 u116 116),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3575⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5429,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u65 Z1695 65),(R Z5824 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R (R Z7457 u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5527,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1848,Z6100,Z1848,Z1848⟩,Z3018,Z4515⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4842,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1271 121),Z5646,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2188 u108 108),(R Z6488 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3375⟩,⟨⟨(R u78 Z484 78),Z5357,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1484,(R Z5749 u117 117),Z1484,Z1484⟩,⟨(R Z2506 u108 108),(R Z6839 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3619⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5452,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1735,(R Z5853 u117 117),Z1735,Z1735⟩,⟨(R Z2745 u61 61),(R (R (R Z7628 u44 44) u108 108) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3880⟩,⟨⟨(R u86 Z909 86),Z5551,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6212,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z3056 121),Z4583⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4864 u117 117),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1339 u94 94),Z5672,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z6556 u28 28) u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3437⟩,⟨⟨(R u79 Z526 79),Z5381,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1571,(R Z5775 u117 117),Z1571,Z1571⟩,⟨Z2560,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2560,Z2560⟩,Z3708⟩,⟨⟨Z777,Z5475,Z777,Z777⟩,⟨Z1759,Z5972,Z1759,Z1759⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u84 Z1004 84),Z5575,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1976 u118 118),Z6284,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 (R u121 Z3157 121) 126),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),Z5603,(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6360 u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u1 Z398 1),Z4897,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z5698 u117 117),Z1391,Z1391⟩,⟨Z2402,Z6636,Z2402,Z2402⟩,Z3545⟩,⟨⟨Z593,(R Z5408 u117 117),Z593,Z593⟩,⟨Z1638,Z5805,Z1638,Z1638⟩,⟨Z2626,(R Z7347 u88 88),Z2626,Z2626⟩,Z3760⟩,⟨⟨(R u65 Z843 65),Z5509,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6040,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z2957 121),Z4445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z5626,Z1235,Z1235⟩,⟨Z2131,(R (R Z6436 u44 44) u108 108),Z2131,Z2131⟩,Z3331⟩,⟨⟨(R u78 Z467 78),Z5342,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1435 84),Z5731,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2448 u103 103),(R (R (R Z6694 u44 44) u108 108) u116 116),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3593⟩,⟨⟨(R u78 Z635 78),Z5434,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1703 65),(R Z5833 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R (R (R Z7484 u44 44) u108 108) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3840⟩,⟨⟨(R u84 Z894 84),Z5534,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1867 u116 116),Z6120,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z3022 57),Z4531⟩⟩,⟨⟨⟨Z163,Z4848,Z163,Z163⟩,⟨(R u121 Z1279 121),Z5655,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u44 44),(R Z6504 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3384⟩,⟨⟨Z493,Z5363,Z493,Z493⟩,⟨(R Z1496 u94 94),(R Z5757 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2516 57),(R (R Z6859 u44 44) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3644⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5457,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1743,(R Z5859 u117 117),Z1743,Z1743⟩,⟨Z2825,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2825,Z2825⟩,Z3885⟩,⟨⟨Z935,(R Z5555 u117 117),Z935,Z935⟩,⟨(R u54 Z1927 54),(R Z6228 u116 116),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u121 Z3060 121),Z4599⟩⟩,⟨⟨⟨(R u86 Z292 86),Z4870,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1355,(R Z5676 u117 117),Z1355,Z1355⟩,⟨Z2336,Z6574,Z2336,Z2336⟩,Z3447⟩,⟨⟨Z535,Z5385,Z535,Z535⟩,⟨Z1580,Z5782,Z1580,Z1580⟩,⟨(R u54 Z2566 54),(R Z7043 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3715⟩,⟨⟨(R Z783 u15 15),Z5481,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1763,Z5982,Z1763,Z1763⟩,⟨(R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120),(R (R Z7778 u44 44) u108 108),(R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120)⟩,Z4319⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5583 u117 117),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u7 Z1987 7),Z6304,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3202 126),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),Z5610,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z6380,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u65 Z421 65),Z5314,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1422 84),Z5707,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2409,Z6652,Z2409,Z2409⟩,Z3550⟩,⟨⟨(R Z597 u108 108),Z5418,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1658 u88 88) u94 94),(R Z5812 u117 117),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2637,Z7364,Z2637,Z2637⟩,Z3780⟩,⟨⟨(R u65 Z851 65),(R Z5517 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z6060 u88 88),Z1825,Z1825⟩,(R u121 Z2961 121),(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1245 57),Z5632,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6456 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3341⟩,⟨⟨(R u78 Z473 78),Z5346,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1440 84),Z5738,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6708,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3609⟩,⟨⟨(R u78 Z683 78),(R Z5439 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1714,(R Z5839 u117 117),Z1714,Z1714⟩,⟨Z2674,(R (R Z7535 u44 44) u108 108),Z2674,Z2674⟩,Z3860⟩,⟨⟨(R u86 (R u84 Z901 84) 86),(R Z5538 u117 117),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨Z1879,Z6172,Z1879,Z1879⟩,(R u57 Z3032 57),Z4547⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4853,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5661,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2236 u108 108),(R (R (R Z6520 u44 44) u88 88) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3390⟩,⟨⟨(R Z514 u15 15),Z5368,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1554,Z5763,Z1554,Z1554⟩,⟨(R u57 Z2524 57),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3651⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5465,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1750,Z5868,Z1750,Z1750⟩,⟨Z2839,(R (R (R (R Z7728 u44 44) u88 88) u108 108) u116 116),Z2839,Z2839⟩,Z4031⟩,⟨⟨(R Z942 u20 20),(R Z5562 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,Z6244,Z1951,Z1951⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4619⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z4876,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1365 u28 28),Z5682,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2346,(R (R Z6586 u44 44) u108 108),Z2346,Z2346⟩,Z3472⟩,⟨⟨Z547,Z5391,Z547,Z547⟩,⟨Z1586,Z5790,Z1586,Z1586⟩,⟨(R u54 Z2579 54),(R Z7192 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3722⟩,⟨⟨(R u79 Z790 79),Z5488,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1773,(R Z5990 u28 28),Z1773,Z1773⟩,⟨(R u57 Z2945 57),(R (R Z7808 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4371⟩,⟨⟨Z1023,Z5590,Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6316,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3231,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4707,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1054 86),Z5596,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z2041,Z6332,Z2041,Z2041⟩,Z3259⟩,⟨⟨(R u7 Z340 7),Z4884,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,(R Z5689 u117 117),Z1374,Z1374⟩,⟨(R u126 Z2386 126),Z6600,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3500⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5398,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u79 Z1598 79),Z5796,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7283 u44 44) u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3739⟩,⟨⟨Z811,Z5497,Z811,Z811⟩,⟨Z1791,Z6004,Z1791,Z1791⟩,⟨(R u121 Z2950 121),(R Z7830 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),Z5616,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6414,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3320⟩,⟨⟨Z440,Z5332,Z440,Z440⟩,⟨Z1427,Z5718,Z1427,Z1427⟩,⟨Z2428,(R Z6668 u116 116),Z2428,Z2428⟩,Z3570⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5425,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),(R Z5819 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R (R Z7430 u44 44) u108 108),Z2657,Z2657⟩,Z3818⟩,⟨⟨Z864,Z5524,Z864,Z864⟩,⟨(R Z1839 u44 44),(R (R Z6086 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u126 (R u121 Z2996 121) 126),Z4493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4839,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1265 121),Z5641,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2185 u108 108),Z6476,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3357⟩,⟨⟨Z481,Z5354,Z481,Z481⟩,⟨(R (R Z1470 u30 30) u61 61),Z5745,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2503 u108 108),(R Z6783 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3615⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5447,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1726,(R Z5848 u117 117),Z1726,Z1726⟩,⟨(R u54 Z2723 54),(R (R Z7601 u44 44) u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3866⟩,⟨⟨(R u84 Z906 84),Z5546,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6200,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z3047 121),Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1328,Z5667,Z1328,Z1328⟩,⟨Z2241,(R Z6544 u28 28),Z2241,Z2241⟩,Z3425⟩,⟨⟨(R u79 Z520 79),Z5376,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1562,(R Z5770 u117 117),Z1562,Z1562⟩,⟨(R u121 Z2547 121),Z6973,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩,⟨⟨Z758,Z5472,Z758,Z758⟩,⟨Z1756,Z5966,Z1756,Z1756⟩,⟨(R u120 Z2856 120),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4291⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5571,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1971 u118 118),Z6268,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z3123 u108 108) u116 116),Z4643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4787,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5600,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u120 Z2068 120),(R Z6344 u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u7 Z344 7),Z4892,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1388,(R Z5694 u117 117),Z1388,Z1388⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6620,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3519⟩,⟨⟨Z583,(R Z5404 u117 117),Z583,Z583⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5801,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R (R Z7303 u44 44) u108 108),Z2620,Z2620⟩,Z3756⟩,⟨⟨(R u1 Z823 1),(R Z5504 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6020,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u121 Z2954 121),(R (R Z7850 u44 44) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4435⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4819,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R Z5621 u117 117),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u121 Z2125 121),Z6428,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3325⟩,⟨⟨Z456,(R Z5336 u117 117),Z456,Z456⟩,⟨(R u84 Z1431 84),Z5727,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u79 Z2440 79),Z6688,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3579⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5430,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u65 Z1698 65),Z5826,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),(R (R Z7464 u44 44) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5528 u117 117),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1851,Z6102,Z1851,Z1851⟩,(R u57 Z3019 57),Z4523⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4843,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5648 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6492,Z2189,Z2189⟩,Z3376⟩,⟨⟨(R u78 Z485 78),(R Z5359 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1487,Z5753,Z1487,Z1487⟩,⟨Z2507,(R Z6843 u28 28),Z2507,Z2507⟩,Z3620⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5453,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1739,Z5855,Z1739,Z1739⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7630 u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3881⟩,⟨⟨Z910,Z5552,Z910,Z910⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z6218 u44 44) u108 108),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u121 Z3057 121),Z4587⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4867,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1340 u94 94),Z5673,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6560 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3443⟩,⟨⟨Z529,Z5382,Z529,Z529⟩,⟨(R Z1577 u15 15),Z5777,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u54 Z2561 54),(R (R Z7023 u44 44) u108 108),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3710⟩,⟨⟨Z778,Z5476,Z778,Z778⟩,⟨Z1760,Z5974,Z1760,Z1760⟩,⟨(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120)⟩,Z4307⟩,⟨⟨(R u84 Z1010 84),Z5576,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),Z6292,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3195 126),Z4653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R Z5604 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6368,Z2083,Z2083⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z402 1),(R Z4899 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1392,Z5701,Z1392,Z1392⟩,⟨Z2403,(R (R Z6638 u44 44) u108 108),Z2403,Z2403⟩,Z3546⟩,⟨⟨(R Z594 u108 108),Z5411,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5806,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2632,(R Z7353 u28 28),Z2632,Z2632⟩,Z3762⟩,⟨⟨(R u65 Z845 65),Z5513,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6044,Z1818,Z1818⟩,(R u121 Z2958 121),Z4447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4826,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1239 57),Z5627,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z6440,Z2136,Z2136⟩,Z3333⟩,⟨⟨Z469,Z5343,Z469,Z469⟩,⟨(R u84 Z1437 84),Z5732,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2454,(R (R (R Z6696 u44 44) u108 108) u116 116),Z2454,Z2454⟩,Z3595⟩,⟨⟨(R u79 Z641 79),Z5435,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1704 65),(R Z5834 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R (R Z7497 u44 44) u108 108),Z2665,Z2665⟩,Z3854⟩,⟨⟨(R u86 Z895 86),Z5535,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6128 u88 88),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u57 Z3029 57),Z4535⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4849,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1280 121),Z5657,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2213 u44 44),(R Z6508 u88 88),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3385⟩,⟨⟨Z496,Z5365,Z496,Z496⟩,⟨(R Z1497 u94 94),Z5760,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2518 57),(R (R Z6865 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5458,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1744,Z5862,Z1744,Z1744⟩,⟨Z2836,(R Z7676 u116 116),Z2836,Z2836⟩,Z3886⟩,⟨⟨(R Z938 u20 20),Z5558,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u54 Z1930 54),Z6232,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z3071,Z4603⟩⟩,⟨⟨⟨(R u86 (R u78 Z293 78) 86),Z4871,(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨Z1358,Z5679,Z1358,Z1358⟩,⟨Z2342,Z6576,Z2342,Z2342⟩,Z3469⟩,⟨⟨(R u79 Z538 79),(R Z5386 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u79 Z1582 79),(R Z5784 u117 117),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u54 Z2572 54),(R Z7072 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3716⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5482,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1764,Z5984,Z1764,Z1764⟩,⟨(R u57 Z2939 57),(R (R (R Z7792 u44 44) u108 108) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4347⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5586,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z6308 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3205 126),Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4800,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),Z5611,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),Z6392,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z422 65),Z5321,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1423,Z5710,Z1423,Z1423⟩,⟨Z2413,Z6656,Z2413,Z2413⟩,Z3563⟩,⟨⟨(R Z598 u108 108),Z5419,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1659,(R Z5813 u117 117),Z1659,Z1659⟩,⟨Z2651,(R (R (R Z7393 u44 44) u108 108) u116 116),Z2651,Z2651⟩,Z3789⟩,⟨⟨(R u65 Z853 65),Z5519,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,Z6068,Z1828,Z1828⟩,(R u121 Z2962 121),Z4467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1248 57),Z5633,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6460,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3351⟩,⟨⟨Z476,Z5347,Z476,Z476⟩,⟨Z1443,(R Z5739 u117 117),Z1443,Z1443⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6738 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3610⟩,⟨⟨(R u78 Z687 78),Z5441,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1717,Z5841,Z1717,Z1717⟩,⟨Z2680,(R (R Z7548 u44 44) u108 108),Z2680,Z2680⟩,Z3861⟩,⟨⟨(R u86 (R u84 Z902 84) 86),Z5542,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1885,Z6176,Z1885,Z1885⟩,(R u57 Z3033 57),Z4551⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4854,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5663,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2237 u108 108),(R Z6524 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3412⟩,⟨⟨(R Z515 u15 15),(R Z5369 u117 117),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1555,(R Z5764 u117 117),Z1555,Z1555⟩,⟨(R u57 Z2525 57),Z6905,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3656⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5466,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1752,(R Z5871 u117 117),Z1752,Z1752⟩,⟨Z2840,(R Z7733 u28 28),Z2840,Z2840⟩,Z4043⟩,⟨⟨Z943,Z5565,Z943,Z943⟩,⟨Z1954,Z6248,Z1954,Z1954⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4623⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4877,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1368,(R Z5683 u117 117),Z1368,Z1368⟩,⟨(R u126 Z2377 126),(R (R Z6588 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3489⟩,⟨⟨Z548,Z5392,Z548,Z548⟩,⟨(R u79 Z1589 79),Z5791,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R Z2584 u58 58),(R (R Z7198 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3733⟩,⟨⟨(R u79 Z794 79),(R Z5490 u117 117),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1787,(R Z5992 u28 28),Z1787,Z1787⟩,⟨(R u57 Z2946 57),(R (R (R Z7813 u44 44) u108 108) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4379⟩,⟨⟨(R Z1044 u22 22),Z5591,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1996 7),Z6318,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3232 u61 61) u64 64),Z4689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4715 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5597,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2045,(R (R Z6334 u44 44) u108 108),Z2045,Z2045⟩,Z3260⟩,⟨⟨(R u7 Z341 7),Z4888,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,Z5691,Z1381,Z1381⟩,⟨(R u126 Z2388 126),Z6604,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3501⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5399 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1601 u87 87),Z5797,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2613,(R (R (R Z7288 u44 44) u108 108) u116 116),Z2613,Z2613⟩,Z3741⟩,⟨⟨(R u1 Z814 1),Z5498,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z6008,Z1794,Z1794⟩,⟨(R u121 Z2951 121),Z7831,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4814,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),Z5618,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6416,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321⟩,⟨⟨Z443,Z5333,Z443,Z443⟩,⟨(R u84 Z1428 84),Z5719,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2433,Z6672,Z2433,Z2433⟩,Z3572⟩,⟨⟨(R Z625 u15 15),Z5426,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1692 65),Z5821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z7444 u28 28),Z2658,Z2658⟩,Z3823⟩,⟨⟨Z873,Z5525,Z873,Z873⟩,⟨(R Z1843 u44 44),(R (R Z6088 u44 44) u108 108),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u126 (R u121 Z2997 121) 126),Z4495⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1268 121),Z5642,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2186 u108 108),(R (R Z6480 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3372⟩,⟨⟨Z482,Z5355,Z482,Z482⟩,⟨(R (R Z1471 u30 30) u61 61),Z5746,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2504,(R (R Z6789 u44 44) u108 108),Z2504,Z2504⟩,Z3616⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5448,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1729,(R Z5849 u117 117),Z1729,Z1729⟩,⟨(R u54 Z2725 54),Z7615,(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z3868⟩,⟨⟨(R u86 Z907 86),(R Z5547 u117 117),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6204,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u121 Z3048 121),Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1336 u94 94),(R Z5668 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2310,(R Z6548 u28 28),Z2310,Z2310⟩,Z3427⟩,⟨⟨Z522,Z5377,Z522,Z522⟩,⟨Z1564,Z5773,Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z6975,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩,⟨⟨Z775,Z5473,Z775,Z775⟩,⟨Z1757,Z5968,Z1757,Z1757⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z7755 u28 28) u44 44) u108 108),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z4295⟩,⟨⟨(R u84 Z998 84),Z5572,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1974 u118 118),Z6272,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 (R u121 Z3151 121) 126),Z4647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4788,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),Z5601,(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨(R u120 Z2070 120),Z6348,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u1 Z389 1),Z4893,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z5696,Z1389,Z1389⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6628,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3521⟩,⟨⟨Z586,Z5406,Z586,Z586⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5802,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z7337,Z2623,Z2623⟩,Z3758⟩,⟨⟨(R u1 Z825 1),(R Z5505 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6024 u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2955 121),(R (R (R Z7851 u44 44) u108 108) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4439⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4820,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1206 u22 22) u56 56),Z5624,(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨(R u121 Z2126 121),Z6432,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨Z460,Z5340,Z460,Z460⟩,⟨Z1432,(R Z5728 u117 117),Z1432,Z1432⟩,⟨(R u79 Z2443 79),(R (R Z6690 u44 44) u108 108),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3589⟩,⟨⟨(R u78 Z631 78),Z5431,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1700 65),Z5827,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),(R (R Z7475 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3835⟩,⟨⟨(R u86 (R u84 Z891 84) 86),Z5531,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z1857,Z6104,Z1857,Z1857⟩,(R u57 Z3020 57),Z4525⟩⟩,⟨⟨⟨Z141,Z4844,Z141,Z141⟩,⟨(R u121 Z1276 121),(R Z5649 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R (R Z6496 u28 28) u88 88),Z2207,Z2207⟩,Z3378⟩,⟨⟨Z486,Z5361,Z486,Z486⟩,⟨Z1490,Z5754,Z1490,Z1490⟩,⟨(R u57 Z2509 57),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5454,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1740,Z5856,Z1740,Z1740⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7631,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3882⟩,⟨⟨Z917,Z5553,Z917,Z917⟩,⟨Z1924,(R (R Z6220 u44 44) u108 108),Z1924,Z1924⟩,(R u121 Z3058 121),Z4595⟩⟩,⟨⟨⟨(R u86 (R u78 Z290 78) 86),Z4868,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1341,Z5674,Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6564 u28 28) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3445⟩,⟨⟨(R u79 Z531 79),Z5383,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1578 u15 15),Z5778,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2563,(R Z7025 u116 116),Z2563,Z2563⟩,Z3712⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z5477 u117 117),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1761,Z5976,Z1761,Z1761⟩,⟨(R u120 (R (R (R Z2927 u88 88) u116 116) u118 118) 120),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u120 (R (R (R Z2927 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u88 88) u116 116) u118 118) 120)⟩,Z4311⟩,⟨⟨(R (R u84 Z1017 84) u88 88),Z5580,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u7 Z1984 7),Z6296,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3198 126),Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4795 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),Z5607,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6372,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z415 65),(R Z4900 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5703 u117 117),Z1393,Z1393⟩,⟨Z2404,Z6644,Z2404,Z2404⟩,Z3547⟩,⟨⟨(R Z595 u108 108),(R Z5413 u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1655 u94 94),(R Z5807 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2634,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2634,Z2634⟩,Z3763⟩,⟨⟨(R u65 Z847 65),Z5515,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z6052,Z1819,Z1819⟩,(R u121 Z2959 121),Z4451⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1242 57),(R Z5628 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z6448,Z2145,Z2145⟩,Z3337⟩,⟨⟨Z470,Z5344,Z470,Z470⟩,⟨(R u84 Z1438 84),Z5733,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2463,(R (R Z6700 u44 44) u108 108),Z2463,Z2463⟩,Z3596⟩,⟨⟨(R u78 Z679 78),Z5437,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1706,Z5837,Z1706,Z1706⟩,⟨Z2668,(R (R (R Z7518 u44 44) u88 88) u108 108),Z2668,Z2668⟩,Z3858⟩,⟨⟨(R u86 Z897 86),Z5536,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6136,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u57 Z3030 57),(R Z4537 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4851,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1282,Z5658,Z1282,Z1282⟩,⟨(R Z2214 u44 44),(R Z6512 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3386⟩,⟨⟨Z503,Z5366,Z503,Z503⟩,⟨(R Z1498 u94 94),Z5761,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2521 57),(R (R Z6870 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3647⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5460 u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1746,(R Z5864 u117 117),Z1746,Z1746⟩,⟨Z2837,(R (R Z7688 u28 28) u88 88),Z2837,Z2837⟩,Z4025⟩,⟨⟨(R Z940 u20 20),Z5559,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u54 Z1936 54),Z6236,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4872 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1363 u28 28),Z5680,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2344,Z6580,Z2344,Z2344⟩,Z3470⟩,⟨⟨(R Z543 u67 67),Z5389,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1583,(R Z5785 u117 117),Z1583,Z1583⟩,⟨(R u54 Z2573 54),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3718⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z5484 u117 117),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1765,(R Z5986 u88 88),Z1765,Z1765⟩,⟨(R u57 Z2940 57),(R (R Z7793 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4351⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5588,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u7 Z1992 7),(R Z6312 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R (R Z3210 u94 94) u118 118) 126),(R Z4677 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4807,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1143 7),Z5612,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),Z6400,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3317⟩,⟨⟨(R u65 Z424 65),(R Z5323 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1424,Z5711,Z1424,Z1424⟩,⟨Z2415,(R (R Z6658 u44 44) u108 108),Z2415,Z2415⟩,Z3564⟩,⟨⟨Z599,Z5422,Z599,Z599⟩,⟨(R u1 Z1663 1),Z5816,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,(R (R Z7407 u44 44) u108 108),Z2652,Z2652⟩,Z3794⟩,⟨⟨(R u65 Z854 65),Z5521,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z6076,Z1831,Z1831⟩,(R u121 Z2963 121),Z4483⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4834 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1250 57),(R Z5634 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6464,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3352⟩,⟨⟨(R u78 Z478 78),(R Z5348 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6754 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3611⟩,⟨⟨(R u78 Z689 78),Z5442,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1720,Z5842,Z1720,Z1720⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z7561 u44 44) u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3862⟩,⟨⟨(R u86 (R u84 Z903 84) 86),Z5543,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1888,Z6184,Z1888,Z1888⟩,(R u57 Z3034 57),Z4561⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4855 u117 117),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5664,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2238 u108 108),(R (R Z6528 u88 88) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3415⟩,⟨⟨(R Z516 u15 15),Z5372,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1557,Z5767,Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z6920,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3668⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5467,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1753,Z5956,Z1753,Z1753⟩,⟨Z2842,(R Z7734 u28 28),Z2842,Z2842⟩,Z4263⟩,⟨⟨(R u84 Z945 84),Z5566,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1957,(R Z6252 u88 88),Z1957,Z1957⟩,(R (R Z3118 u108 108) u116 116),Z4627⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4878,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,Z5686,Z1370,Z1370⟩,⟨(R u126 Z2380 126),Z6592,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3491⟩,⟨⟨Z551,(R Z5393 u117 117),Z551,Z551⟩,⟨(R u79 Z1591 79),(R Z5792 u117 117),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7248 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3735⟩,⟨⟨(R u78 Z796 78),Z5493,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1788,Z5994,Z1788,Z1788⟩,⟨(R u57 Z2947 57),(R (R Z7823 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4387⟩,⟨⟨(R Z1046 u22 22),Z5592,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1997 7),Z6320,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3233 u61 61) u64 64),Z4691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27551 ok27551)
