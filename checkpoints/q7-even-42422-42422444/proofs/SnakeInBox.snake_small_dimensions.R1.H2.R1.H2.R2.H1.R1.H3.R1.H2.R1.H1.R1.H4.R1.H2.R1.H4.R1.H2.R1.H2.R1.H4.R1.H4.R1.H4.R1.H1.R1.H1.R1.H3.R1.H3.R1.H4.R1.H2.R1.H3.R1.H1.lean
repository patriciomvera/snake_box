import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s38494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 87046201075363972919820304) (lf 1117021359509012586) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356211743) (lf 1053942375476985910) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 1071933684510261260) (lf 1876069) (lf 1876069))) (node (node (lf 684626317392527492) (lf 3408231) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282290339) (lf 8855473066865280729112) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 8043744292016778559552) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726061) (lf 891803990382395412) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456905) (lf 864776894657298439) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488486540) (lf 1026906483659112476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1117024657037197388) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 7674755344256643710998) (lf 2040055) (lf 2040055))) (node (node (lf 12416393353) (lf 131950724382778) (lf 12416393353) (lf 12416393353)) (node (lf 846777897163571364) (lf 8855473077860397006892) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135804653068439) (lf 7231817306008113594376) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162383) (lf 891813892698193962) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 774702703623634968) (lf 2617548835) (lf 2617548835)) (node (lf 1441187619047604256) (lf 8855473083357955145782) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 65427854647335) (lf 828750301761896460) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 8043591149838238384156) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 117653516157000) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194347) (lf 891817184522125332) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 94567060160556) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 819749695282135084) (lf 12819243183) (lf 12819243183)) (node (lf 62127843385361) (lf 9150639022727563657306) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105581) (lf 7453250302382673575962) (lf 2105581) (lf 2105581))) (node (node (lf 2214830107) (lf 117656804573256) (lf 2214830107) (lf 2214830107)) (node (lf 101717107859607) (lf 981883680853655604) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244874) (lf 828753600028393480) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326231) (lf 936856486981271620) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 1026904284635545624) (lf 29140078338083) (lf 29140078338083)) (node (lf 9445602264933595545760) (lf 6443073594) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941351) (lf 936849886958714892) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 85768349892636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 128649974775880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317723713616) (lf 828750302432985110) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 47830836387863) (lf 819754091852234763) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702701) (lf 8412580083304722071596) (lf 11879702701) (lf 11879702701)) (node (lf 12470404365078690807826) (lf 6124949611188743929864) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105593) (lf 828759099197227040) (lf 2105593) (lf 2105593))) (node (node (lf 2214846491) (lf 125353654517836) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297269) (lf 8486484157588052852788) (lf 136901614297269) (lf 136901614297269)) (node (lf 105784551419033653416149022) (lf 855785093397463048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260709))) (node (node (node (lf 188423) (lf 3178845) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 1035911484024651800) (lf 15369347237) (lf 15369347237)) (node (lf 14161600707) (lf 136347495694394) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 765696601867108372) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187857) (lf 864774700399067160) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458380) (lf 1035913683047874588) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 1035947767908483148) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 828759098526138390) (lf 811059) (lf 811059))) (node (node (lf 7896026205551489900678) (lf 1116991672695062580) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691421747) (lf 1116987273641558060) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907479) (lf 999873890375335944) (lf 65427317907479) (lf 65427317907479)) (node (lf 3482023) (lf 7674737337554715590692) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 1080983766665396314) (lf 14966579355) (lf 14966579355)) (node (lf 34638576050203) (lf 8043645207327418089526) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 7674755336560062316552) (lf 1859683) (lf 1859683)) (lf 3391789)))) (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 106113677910169) (lf 6715317487938654404632) (lf 106113677910169) (lf 106113677910169)) (node (lf 11732412989545260630046) (lf 8486466144289054965814) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603336999258325028) (lf 6493929530858903093260) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 3441003) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 774704902646890524) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 8412697187890150195264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080994218402152620) (lf 909820588183601172) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14027202705) (lf 981870490002604060) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 1116978477548699676) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1053959967663194198) (lf 1712209) (lf 1712209)) (node (lf 2023639) (lf 7010483408616565243930) (lf 2023639) (lf 2023639))) (node (node (lf 85232590831888008332066826) (lf 105562445021248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103366442524836) (lf 8412535051706494795828) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761433) (lf 6125039683181291503624) (lf 1761433) (lf 1761433)) (node (lf 3293455) (lf 882806693846089776) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 8412490000317058220056) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421857) (lf 981890277923356730) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040911075) (lf 7674584201973245181964) (lf 16040911075) (lf 16040911075))) (node (node (lf 774698310208405636) (lf 3424627) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1351817) (lf 8855247889082935050268) (lf 1351817) (lf 1351817)) (node (lf 1477224663142154308) (lf 126450682921032) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 132507192058031) (lf 909835981346619412) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29138736029715) (lf 94563100622859) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 8855256905078282829868) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298487312) (lf 1117018059967332448) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17248936159) (lf 7453277323980437848090) (lf 17248936159) (lf 17248936159))) (node (node (lf 2214830101) (lf 125353654517832) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 981883680853688372) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 7453232278088559411208) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 999907981276201030) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275589) (lf 864774697781821464) (lf 55528894275589) (lf 55528894275589)) (node (lf 1597507) (lf 131948912148538) (lf 1597507) (lf 1597507)) (node (lf 16175128805) (lf 7453376395475658784780) (lf 16175128805) (lf 16175128805))) (node (node (lf 1433745) (lf 105562176487435) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 1116978477548388380) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058124478159274122) (lf 1117018059967332424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 6493992586751244533782) (lf 16175194349) (lf 16175194349))) (node (node (lf 84023517438318590189256710) (lf 98965375221812) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607919) (lf 981879282807144492) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728659) (lf 7305541231908302716936) (lf 1728659) (lf 1728659)) (node (lf 17249018049) (lf 936849888300892192) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080595991) (lf 131948912148491) (lf 2080595991) (lf 2080595991)) (node (lf 12416639129) (lf 1035926877187604532) (lf 12416639129) (lf 12416639129)) (node (lf 122610245099727) (lf 936849886690279432) (lf 122610245099727) (lf 122610245099727)) (lf 3211559))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 963853889584152600) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 1080990361923141690) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307900137643) (lf 936833390257324052) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5435957261) (lf 963853892201398296) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 85768350040092) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 125351037239372) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 882806692101259286) (lf 2023603) (lf 2023603))) (node (node (lf 13745439023113) (lf 963870384875814966) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 8412697176895033917484) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248573974) (lf 6051207670890045292552) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3178761) (lf 7305703377987562766374) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 126452897726560) (lf 1318945) (lf 1318945)) (node (lf 1414162721943142426) (lf 100060658991158) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 720652908340871180) (lf 7181492323) (lf 7181492323)) (lf 3178801)))) (node (node (node (node (lf 286731) (lf 3244351) (lf 286731) (lf 286731)) (node (lf 106113677861009) (lf 702645109854011416) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575583) (lf 8486484158687564480566) (lf 12953575583) (lf 12953575583)) (node (lf 125909316706469) (lf 6125012663782550487052) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1400971) (lf 3260783) (lf 1400971) (lf 1400971)) (node (lf 1368229) (lf 774704904257503260) (lf 1368229) (lf 1368229)) (node (lf 98531217821735768159698950) (lf 1035933474257371200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929839) (lf 936845484885409812) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812111379) (lf 1026906483658555403) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 9150638988642703196188) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 8855473100950141190230) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 828752501724708890) (lf 16577650871) (lf 16577650871))) (node (node (lf 711654513434574986) (lf 105562445185088) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 65424633159703) (lf 98962489425972) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 7231844327605877866504) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 7305766433879904206896) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 810731500911099928) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 5100863546) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040911047) (lf 7674593209172499939340) (lf 16040911047) (lf 16040911047))) (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (node (lf 1515657) (lf 819740900531290140) (lf 1515657) (lf 1515657)) (node (lf 58829979623499) (lf 117654187327560) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 936859778536783892) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83417800140907063963435012) (lf 94567328907308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 94564442914860) (lf 1450033) (lf 1450033)) (node (lf 131955422773392) (lf 1080992560946430048) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577847487) (lf 936849887898239002) (lf 16577847487) (lf 16577847487))) (node (node (lf 103914386186381) (lf 117653516156939) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076653869361651925158) (lf 1053941275965358132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794701) (lf 6494019600652427411464) (lf 794701) (lf 794701)) (node (lf 3178785) (lf 1071971072872398928) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 83567984574488) (lf 11611185315) (lf 11611185315)) (node (lf 5033746499) (lf 1080981565829988410) (lf 5033746499) (lf 5033746499)) (node (lf 2040039) (lf 8191291194421656813580) (lf 2040039) (lf 2040039))) (node (node (lf 1695883) (lf 117656804573195) (lf 1695883) (lf 1695883)) (node (lf 1053936882281627786) (lf 864776896805077020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5167996997) (lf 981902372551442508) (lf 5167996997) (lf 5167996997)) (node (lf 141303419363505) (lf 828753600967917590) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100615582834835) (lf 963869282075574283) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751766673) (lf 1116987273641525292) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 738665108095533064) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 7453376406470775062560) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 136348770959436) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703129) (lf 8855473082258443518004) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967070879) (lf 7305766411889671651336) (lf 14967070879) (lf 14967070879)) (lf 3326247))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 40133852209157) (lf 40133852209157)) (node (lf 8412526040113556504708) (lf 981868288093667352) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 963875879145537600) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129207851638955) (lf 891800691847462932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 83572212629528) (lf 3288604689) (lf 3288604689)) (node (lf 130303739125901) (lf 1080949679992700956) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 136347495694412) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 999900282413105174) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1261025489527668744) (lf 1080963975187660854) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 819754100241744018) (lf 1026915279752134700) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14967038151) (lf 7231799291609604079624) (lf 14967038151) (lf 14967038151)) (node (lf 3293449) (lf 909828290939273254) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777241) (lf 131950455947360) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685058221) (lf 1026920777310076982) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 792710503452540940) (lf 15369789635) (lf 15369789635)) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3408193) (lf 548899) (lf 548899)) (node (lf 864779649745649808) (lf 8412417942723020161048) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1581121) (lf 1080963973644025910) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 7305604284502109274124) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 80999653353768227677749252) (lf 3375473) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508041) (lf 9150359765465805717532) (lf 12416508041) (lf 12416508041)) (node (lf 1035941177349128326) (lf 8486529200181396406336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503521126143666798638) (lf 111063023042580) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5570224147) (lf 1116978478555529244) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 810742497369554988) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 1080983764853325914) (lf 62128917192781) (lf 62128917192781)) (node (lf 25233924214) (lf 6494019610548032061466) (lf 25233924214) (lf 25233924214))) (node (node (lf 981871590588432522) (lf 9060319304) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015777091763) (lf 864790090944610356) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 6272631650169745866760) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 909831590682116158) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 8855256894083166552088) (lf 12013887651) (lf 12013887651)) (node (lf 141300197695649) (lf 131948912115770) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526599) (lf 828759097855049740) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385035) (lf 3506553) (lf 385035) (lf 385035)) (node (lf 58827831877675) (lf 8855256896282189807644) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 1053962166686400584) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911023) (lf 6272586621870053474326) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931263069331460) (lf 1080958476085461003) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11215908654132681342992) (lf 864785691287486508) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 630578715964833800) (lf 1728595) (lf 1728595)) (node (lf 140753999085758) (lf 7305658338692754096160) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 846764701413228684) (lf 6443073547) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9076653868811560468630) (lf 963869282746941492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 828759097586614280) (lf 1826911) (lf 1826911)) (lf 3326241))) (node (node (node (lf 13221601413) (lf 3342675) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 963853888912982040) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 125351037239354) (lf 13624713411) (lf 13624713411)) (node (lf 136355549855972) (lf 891795194289242132) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1433759) (lf 810731504870522904) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 8855301932278463594524) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1080981565829988428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 828755799991205910) (lf 16174948529) (lf 16174948529))) (node (node (lf 118209782210711) (lf 98965375418420) (lf 118209782210711) (lf 118209782210711)) (node (lf 16174686353) (lf 1026915279751970860) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 855758700151996424) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 119853210615819) (lf 12819112095) (lf 12819112095)) (node (lf 12953526425) (lf 1026920777309962294) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 7453376393276635529224) (lf 6510338081) (lf 6510338081)) (lf 3260715))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 1080947480969609240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125357547602052) (lf 1035933474257207360) (lf 125357547602052) (lf 125357547602052)) (node (lf 1062978719843958954) (lf 101166075904020) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805715085) (lf 774704900767711243) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 8412697168098940895260) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1053968763756265548) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 7674728322658879438870) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 117653516009483) (lf 10268893321) (lf 10268893321)) (node (lf 1387137825643986964) (lf 1116987273641721900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430036119) (lf 8781325793804024987656) (lf 14430036119) (lf 14430036119)) (node (lf 3244301) (lf 7305766428382346068006) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293657) (lf 136347495694347) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356244535) (lf 981884780365316150) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 891789696731086860) (lf 15504007331) (lf 15504007331)) (lf 3473717))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 90117) (lf 90117)) (node (lf 87046201075363972919787536) (lf 1117021359777448042) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 34638576148527) (lf 1080963973643862070) (lf 34638576148527) (lf 34638576148527)) (node (lf 55531981545509) (lf 5682272791614206427148) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1138699) (lf 3457383) (lf 1138699) (lf 1138699)) (node (lf 15503515811) (lf 6715389547731715719196) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 963875879816708160) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 936839987327189012) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940553) (lf 85770967285788) (lf 14026940553) (lf 14026940553)) (node (lf 8707709974640019669132) (lf 1035913683048071196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 981902372954128470) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 6125039693076896153626) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302635278472) (lf 136348502523962) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103366442524850) (lf 819754093060210740) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804116066455) (lf 7305604282303086018568) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211535) (lf 936849888971980842) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 774702703892070424) (lf 2885984291) (lf 2885984291)) (node (lf 1441187619047604256) (lf 105557948629050) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219142) (lf 7010483400919983849484) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95118293049477) (lf 3539313) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450149) (lf 810733701276532764) (lf 1450149) (lf 1450149)) (node (lf 40136939708425) (lf 119852807848008) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090831) (lf 936853181466918932) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013756563) (lf 864785690750451723) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 8043600165833586163756) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192721) (lf 1035953265466703968) (lf 62128917192721) (lf 62128917192721)) (node (lf 2105533) (lf 7674611231267590848538) (lf 2105533) (lf 2105533))) (node (node (lf 15944730714125) (lf 6443040775) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841255) (lf 98962489540660) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244826) (lf 7010510420318724866056) (lf 122060489244826) (lf 122060489244826)) (node (lf 3408153) (lf 999906881764573252) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 1080947480969297944) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595480224) (lf 125351037075514) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 1071957875780075532) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 3383707) (lf 1187979) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 1026906483658801180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053955576127045770) (lf 131948912312392) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 202317723713584) (lf 7305631311597431685142) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47832447000599) (lf 98959939239947) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 9150449846254446313516) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761491) (lf 6272523563778688778248) (lf 1761491) (lf 1761491)) (node (lf 2105585) (lf 7305703374689027883040) (lf 2105585) (lf 2105585))) (node (node (lf 2214846487) (lf 126450682920971) (lf 2214846487) (lf 2214846487)) (node (lf 12953526455) (lf 8634058110177997701172) (lf 12953526455) (lf 12953526455)) (node (lf 12913153249393756454942) (lf 882806691161735176) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309861))) (node (node (node (lf 319495) (lf 3342685) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 1053925882802569240) (lf 12148056197) (lf 12148056197)) (node (lf 15235342531) (lf 1035953265466703930) (lf 15235342531) (lf 15235342531)) (node (lf 1630361895557480490) (lf 101165404733460) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 83571943997464) (lf 1140957193) (lf 1140957193)) (node (lf 1351104630041640972) (lf 1053928081825792028) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 1053962166686400588) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 7305703369191469744150) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551422750854) (lf 100059450884107) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 963864884700430380) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 1071931485487005704) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 8191246171619522560036) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 125353386082400) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371814629418) (lf 864791190456238134) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 8191291192222633558024) (lf 6913040483) (lf 6913040483)) (lf 3440941)))) (node (node (node (node (lf 286727) (lf 3440955) (lf 286727) (lf 286727)) (node (lf 88521223381137) (lf 702645108646051864) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691372719) (lf 8855401025763917086774) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603336999258325028) (lf 828744804203675660) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 3457387) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 774704902915325980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 8486484164185122619456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 936842186350477332) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 85770967449628) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 8634103132980131954716) (lf 3288719399) (lf 3288719399)) (node (lf 44535523156041) (lf 1080981565830070358) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023607) (lf 7305631313796454940698) (lf 2023607) (lf 2023607))) (node (node (lf 85232590957989897410068490) (lf 981890281211904064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 8855256909476329340980) (lf 1499191) (lf 1499191)) (node (lf 16711868569) (lf 6272613635771236352008) (lf 16711868569) (lf 16711868569)) (node (lf 3326223) (lf 891813893100847152) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 8855211858086892765208) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 105559559241786) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007367) (lf 828753600296828940) (lf 15504007367) (lf 15504007367))) (node (node (lf 774704907479523466) (lf 3506547) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416589961) (lf 819740899189112860) (lf 12416589961) (lf 12416589961)) (node (lf 1477220814650114056) (lf 128649974612040) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194319) (lf 936857579513495572) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004465171) (lf 94567328743468) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 94562832302124) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298454544) (lf 1053968763756265568) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248936127) (lf 882806692369694746) (lf 17248936127) (lf 17248936127))) (node (node (lf 2214830093) (lf 131950455947336) (lf 2214830093) (lf 2214830093)) (node (lf 135802505322647) (lf 98962489573428) (lf 135802505322647) (lf 135802505322647)) (node (lf 794715) (lf 7674593206973476683784) (lf 794715) (lf 794715)) (node (lf 3244315) (lf 1071965575314260038) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 8412580072309605793816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 136347495530554) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 7674737324360576057356) (lf 1892581) (lf 1892581))) (node (node (lf 1695889) (lf 9060286475) (lf 1695889) (lf 1695889)) (node (lf 783720904639398026) (lf 864776895462899740) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 1117019159478976584) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107185) (lf 828752501456273430) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546404981246148614) (lf 98965106819124) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953460909) (lf 94564443029548) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 7674476113383164837896) (lf 14698602707) (lf 14698602707)) (node (lf 17248952513) (lf 999900283084193824) (lf 17248952513) (lf 17248952513))) (node (node (lf 4228112411) (lf 131950724382796) (lf 4228112411) (lf 4228112411)) (node (lf 16711622839) (lf 1053941275965521972) (lf 16711622839) (lf 16711622839)) (node (lf 14967070935) (lf 999900281473581064) (lf 14967070935) (lf 14967070935)) (lf 3227943))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 8412679151501408124952) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 105558217130048) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 765699900402040852) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731785) (lf 83569326358535) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059301) (lf 1026906483658948636) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 126450683084876) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 891813891356016662) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 100064618610742) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 8486484153190006341676) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 6272568599774962565128) (lf 14967038163) (lf 14967038163)) (node (lf 3211529) (lf 855785095410728998) (lf 3211529) (lf 3211529))) (node (node (lf 35736342749209) (lf 126450683084811) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559221) (lf 963870381587365942) (lf 12953559221) (lf 12953559221)) (node (lf 6913024067) (lf 738667307118788620) (lf 6913024067) (lf 6913024067)) (lf 3211569)))) (node (node (node (node (lf 548875) (lf 3309887) (lf 548875) (lf 548875)) (node (lf 7084274890716363292816) (lf 7895909108658213191704) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819292335) (lf 1026920777310273590) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 6272586616372495335436) (lf 15906676933) (lf 15906676933))) (node (node (lf 1663115) (lf 3285391) (lf 1663115) (lf 1663115)) (node (lf 12416589991) (lf 8412490002516081475612) (lf 12416589991) (lf 12416589991)) (node (lf 127008023044291) (lf 1053947873035288640) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856897071) (lf 104465953177620) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3422724115) (lf 1026906486276390940) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 810742495758942252) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 1026940568519573594) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 7453223280784909303834) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 1026926274868150283) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437512784544503578662) (lf 1116991671687921716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586635) (lf 7305631303900850290696) (lf 6107586635) (lf 6107586635)) (node (lf 3277077) (lf 7674737344151785357360) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 810731502253277208) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171361) (lf 6443040826) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 828755799320117260) (lf 16040911015) (lf 16040911015))) (node (node (lf 385041) (lf 3424633) (lf 385041) (lf 385041)) (node (lf 828759099600830600) (lf 8412535038512355262492) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 1035945568885194824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 999913472794427412) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182728842672787832836) (lf 1026915282100977708) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62126769446959) (lf 1026915279751823404) (lf 62126769446959) (lf 62126769446959)) (node (lf 131955422773392) (lf 1117021358502264928) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577716415) (lf 7453340374375221149722) (lf 16577716415) (lf 16577716415))) (node (node (lf 103914654638221) (lf 119852807847947) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076653869361651925142) (lf 1080962874132234292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794653) (lf 828755799051681800) (lf 794653) (lf 794653)) (lf 3211553))) (node (node (node (lf 11074084997) (lf 3260753) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 83569326751768) (lf 12148056227) (lf 12148056227)) (node (lf 5570617411) (lf 119853210615866) (lf 5570617411) (lf 5570617411)) (node (lf 1974501) (lf 8781587004781436207116) (lf 1974501) (lf 1974501))) (node (node (lf 1302663) (lf 9060483083) (lf 1302663) (lf 1302663)) (node (lf 1053937981793255562) (lf 8412580074508629049372) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 42336231399437) (lf 117654187327564) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 7305658333195195957270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118207768879251) (lf 98962489376775) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607917) (lf 963864884029259820) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 747672307484491784) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 7674737335355692335136) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 117656804655190) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184565) (lf 9150639001836842729524) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967038159) (lf 7674701293364533772296) (lf 14967038159) (lf 14967038159)) (lf 3162411))) (node (node (node (lf 40133852274697) (lf 3375461) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 1026904284635856920) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 981890277923455040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071986469458690250) (lf 936836688792256532) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5436088337) (lf 1035911486239457304) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 1116978477548535836) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1053967664244621388) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 1071957876451164182) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929289) (lf 105557411708939) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 1035922479141093420) (lf 1482805) (lf 1482805)) (node (lf 16577716439) (lf 7305586267904576503816) (lf 16577716439) (lf 16577716439)) (node (lf 3326217) (lf 936849888703545382) (lf 3326217) (lf 3326217))) (node (node (lf 53328528777233) (lf 131948912312331) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685058205) (lf 1035927976699035702) (lf 12685058205) (lf 12685058205)) (node (lf 15369789603) (lf 101164465160204) (lf 15369789603) (lf 15369789603)) (lf 3375413)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 8486204919017992585240) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356162593) (lf 1116992771199860790) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 3408241) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515687) (lf 810733698726395932) (lf 1515687) (lf 1515687)) (node (lf 1035945575395639430) (lf 8634103152771341254720) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503521126143398363182) (lf 114361557975060) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5570256915) (lf 1116978478823964700) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 8855247897879028072492) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418129) (lf 1117012562409160794) (lf 62127843418129) (lf 62127843418129)) (node (lf 3080313) (lf 828755800259641370) (lf 3080313) (lf 3080313))) (node (node (lf 1286173) (lf 5100863499) (lf 1286173) (lf 1286173)) (node (lf 101717107957911) (lf 8412580087702768582708) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 6493992579054663139336) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 936853188446388286) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 83567984459800) (lf 15235113123) (lf 15235113123)) (node (lf 141300197630113) (lf 136347495497786) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526567) (lf 882806691430170636) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 3539321) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 85767007715356) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461699) (lf 1117012562409111624) (lf 129206509461699) (lf 129206509461699)) (node (lf 8855513644349823500462) (lf 828747003898052630) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 1080958477897957420) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 864785691555921964) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 5534653800828964536328) (lf 6107619411) (lf 6107619411)) (node (lf 140753998954686) (lf 7674593220167616217120) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 103364630364300) (lf 9328918604) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115288719541) (lf 8855401024664405458996) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034775) (lf 7231916385199915925512) (lf 53332690034775) (lf 53332690034775)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 981868287690899480) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 126450683084858) (lf 14161584323) (lf 14161584323)) (node (lf 1925227) (lf 936831191234035732) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 819738704125280280) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 85767007830044) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 1117010363385823308) (lf 5436448781) (lf 5436448781)) (node (lf 9445818464107209818288) (lf 7305676347593705472022) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6715326495144419672198) (lf 1026919677798285323) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607889) (lf 1035922479140929580) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470487) (lf 882780298318872584) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326211) (lf 828755800930730020) (lf 3326211) (lf 3326211))) (node (node (lf 14966595743) (lf 119856096346202) (lf 14966595743) (lf 14966595743)) (node (lf 16711688377) (lf 1035927976698921014) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 7674737322161552801800) (lf 53332689952801) (lf 53332689952801)) (lf 3309867))) (node (node (node (lf 9740205143286557491204) (lf 3506533) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 1116976278525444120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1053947873035124800) (lf 1630279) (lf 1630279)) (node (lf 1071985919098699946) (lf 891802890870751252) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 819740897712504839) (lf 11879456909) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 8634058096983858167836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 1117019159478976588) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 7453376400973216923670) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 9328918586) (lf 12416393367) (lf 12416393367)) (node (lf 169328347742228) (lf 8634103141776224976940) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577650839) (lf 6125012661583527231496) (lf 16577650839) (lf 16577650839)) (node (lf 3260685) (lf 7674737338654227218470) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293649) (lf 136348770959456) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244527) (lf 100062001201206) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442819) (lf 909804095509004300) (lf 15772442819) (lf 15772442819)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 1117024658043895920) (lf 88521357631641) (lf 88521357631641)) (node (lf 96111964126363120197550110) (lf 1116992771199696950) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542276) (lf 6051207673089068548108) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 106507) (lf 3359083) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 774704901707366428) (lf 12282355879) (lf 12282355879)) (node (lf 56630687883331) (lf 8412679173491640680512) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177901) (lf 792726996127137812) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 85767007469579) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 1053928081825988636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1026938369496318038) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 6272613645666841002010) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 136348770959418) (lf 1269787) (lf 1269787)) (node (lf 101167217918116) (lf 819754093328646196) (lf 101167217918116) (lf 101167217918116)) (node (lf 9076798001593970114710) (lf 7674539163777948139528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 1071957877793341482) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 7895981166252251250712) (lf 2886000675) (lf 2886000675)) (node (lf 175926222913568) (lf 105558217064506) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219110) (lf 7305631306099873546252) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416491657) (lf 8412526031313100505116) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 6443073608) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090799) (lf 891820483057057812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161240211) (lf 94567328710700) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 819749696624312364) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1053967664244621408) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941693) (lf 8191120065332397817882) (lf 1941693) (lf 1941693))) (node (node (lf 1946378261) (lf 9060483144) (lf 1946378261) (lf 1946378261)) (node (lf 105015642841239) (lf 1026919677798449204) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489179290) (lf 7231871349203642138632) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490073) (lf 909835988728627270) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338053) (lf 864774696171208728) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602264933327044768) (lf 126450682921018) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805189808295) (lf 7305766414088694906892) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 83571943604235) (lf 1187975) (lf 1187975)) (node (lf 129204361732267) (lf 1053928081825677340) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173398212746) (lf 136347495694408) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657386792661942320) (lf 7674566193072293806102) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47832447049751) (lf 98965375107124) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460911) (lf 94563100852268) (lf 12953460911) (lf 12953460911)) (node (lf 1794259) (lf 6493884492663606050824) (lf 1794259) (lf 1794259)) (node (lf 2105537) (lf 891813892027105312) (lf 2105537) (lf 2105537))) (node (node (lf 4228128799) (lf 128649974611979) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719513) (lf 8855419039062914973748) (lf 106115288719513) (lf 106115288719513)) (node (lf 12913153249393488019486) (lf 891813890416492552) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326245))) (node (node (node (lf 581639) (lf 3162463) (lf 581639) (lf 581639)) (node (lf 15369412773) (lf 1080947480969445400) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 1053967664244621370) (lf 14161633475) (lf 14161633475)) (node (lf 131407546245323) (lf 855768595756695572) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 2214731789) (lf 83571944030232) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510409228) (lf 1116978477548503068) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 1080983764853276748) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7674638250666331865110) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 100064618414134) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 8855401020266358947884) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 5682272789415183171592) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 828755801064947750) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 125351037239307) (lf 14966579351) (lf 14966579351)) (node (lf 1414164371814629402) (lf 8412580088802280210486) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 675616911396077580) (lf 7181475939) (lf 7181475939)) (lf 3457325)))) (node (node (node (node (lf 548871) (lf 3473723) (lf 548871) (lf 548871)) (node (lf 106113677893785) (lf 7084252369413516525592) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575607) (lf 981884780768084022) (lf 12953575607) (lf 12953575607)) (node (lf 195719848296484) (lf 7305586270103599759372) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1155211) (lf 3539307) (lf 1155211) (lf 1155211)) (node (lf 11879637157) (lf 7895981168451274506268) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821732469624815622) (lf 8855419045659984740416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856929895) (lf 101166881308692) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 85768349646859) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 8855464061865049227292) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434573) (lf 1117010363385905238) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781975) (lf 7453205266386399789082) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407194837147) (lf 105562176749632) (lf 120407194837147) (lf 120407194837147)) (node (lf 30239992635415) (lf 98961147248692) (lf 30239992635415) (lf 30239992635415)) (node (lf 2039961) (lf 6493974564656153624584) (lf 2039961) (lf 2039961)) (node (lf 3178773) (lf 936849889374634032) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 9150359763266782461976) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389089) (lf 1026926274868150330) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007335) (lf 7305658327697637818380) (lf 15504007335) (lf 15504007335))) (node (node (lf 774704907278172292) (lf 3252619) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515697) (lf 7896026204447548293148) (lf 1515697) (lf 1515697)) (node (lf 1477224663142137864) (lf 131948912148552) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175194287) (lf 999907975236206612) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004497941) (lf 94567060471852) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 94563100737580) (lf 16040452263) (lf 16040452263)) (node (lf 16107839694) (lf 1080990361923141728) (lf 16107839694) (lf 16107839694)) (node (lf 17248805055) (lf 891813891624452122) (lf 17248805055) (lf 17248805055))) (node (node (lf 88521223397517) (lf 136348770959432) (lf 88521223397517) (lf 88521223397517)) (node (lf 135801968320663) (lf 1026919677798481972) (lf 135801968320663) (lf 135801968320663)) (node (lf 745549) (lf 8191102041038283653128) (lf 745549) (lf 745549)) (node (lf 3277083) (lf 936859785516154954) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 8633941001194523066392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 117654187327546) (lf 5033730115) (lf 5033730115)) (node (lf 16712081639) (lf 8191246158425383026700) (lf 16712081639) (lf 16712081639))) (node (node (lf 1302667) (lf 9328754695) (lf 1302667) (lf 1302667)) (node (lf 8633859947400709554314) (lf 7896071240443822080028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448843) (lf 1117021358502264904) (lf 5436448843) (lf 5436448843)) (node (lf 16175194321) (lf 7305649325995941199894) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517546408279848181766) (lf 98961147199499) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686289) (lf 1026915279751938092) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 675614712372822024) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 7305793446681575456800) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 136348502523980) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297241) (lf 1080962874132398132) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245099679) (lf 1071957875511640072) (lf 122610245099679) (lf 122610245099679)) (lf 3260711))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 8486466127796380549144) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530236715075) (lf 105559559307328) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407411962027) (lf 101165807435796) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473609) (lf 83571944194072) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 1035913683047907356) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 128649974775884) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 909828289865531414) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 100062001020939) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388643) (lf 8634058105779951190060) (lf 12282388643) (lf 12282388643)) (node (lf 14430134471) (lf 6493929528659879837704) (lf 14430134471) (lf 14430134471)) (node (lf 3227913) (lf 882806693175001126) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293663) (lf 126453166162016) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559213) (lf 981884780365283382) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 747674506507747340) (lf 15504023779) (lf 15504023779)) (lf 3244337)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 725166411895472272) (lf 8043483061248158040088) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12819292319) (lf 1035927976699232310) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 828747003226963980) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 11879637129) (lf 8633850931400998748188) (lf 11879637129) (lf 11879637129)) (node (lf 127008023109831) (lf 1080969471202164800) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076833839) (lf 107764488110100) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570207763) (lf 1035913685531148316) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 810742496027377708) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1035947767908532314) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924214) (lf 6272640667264605274138) (lf 25233924214) (lf 25233924214))) (node (node (lf 981871590655615114) (lf 1080969472745799744) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11437512784544503578646) (lf 864790089602433076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586587) (lf 7453205256490795139080) (lf 6107586587) (lf 6107586587)) (node (lf 3293461) (lf 8191246178216592326704) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 7896026202248525037592) (lf 12013854883) (lf 12013854883)) (node (lf 106115557105825) (lf 125351037042746) (lf 106115557105825) (lf 106115557105825)) (node (lf 16577781959) (lf 7453250294686092181516) (lf 16577781959) (lf 16577781959))) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 8486322014807327686684) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 119853210615880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 1071971067906097172) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836929063844724740) (lf 1035922481355735084) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 62126769446957) (lf 1053936877918699564) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955422773392) (lf 1117024657037197408) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040845503) (lf 7674584212968361459744) (lf 16040845503) (lf 16040845503))) (node (node (lf 87971467575436) (lf 119856096297036) (lf 87971467575436) (lf 87971467575436)) (node (lf 9076626847213796245654) (lf 1116991671688069172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 630813) (lf 7231889363602151653384) (lf 630813) (lf 630813)) (lf 3244321))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 1026904284635660312) (lf 15369281699) (lf 15369281699)) (node (lf 6644359235) (lf 1026940568519524410) (lf 6644359235) (lf 6644359235)) (node (lf 2040037) (lf 693636807732150292) (lf 2040037) (lf 2040037))) (node (node (lf 1433735) (lf 702645113813434392) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 8486367050803601473564) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 1026938369496236108) (lf 5167996941) (lf 5167996941)) (node (lf 16175177937) (lf 7674593214670058078230) (lf 16175177937) (lf 16175177937))) (node (node (lf 118209782161559) (lf 98965106982964) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953460881) (lf 981879282807177260) (lf 12953460881) (lf 12953460881)) (node (lf 1728709) (lf 792708304429285384) (lf 1728709) (lf 1728709)) (node (lf 3260675) (lf 8191246169420499304480) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 117654187327499) (lf 10805829787) (lf 10805829787)) (node (lf 12416622745) (lf 100060658876470) (lf 12416622745) (lf 12416622745)) (node (lf 14967038111) (lf 8191237149027105013768) (lf 14967038111) (lf 14967038111)) (lf 3195179))) (node (node (node (lf 9739988966106397196292) (lf 3391845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239724199971) (lf 1035911484024815640) (lf 30239724199971) (lf 30239724199971)) (node (lf 15369543875) (lf 105559559340096) (lf 15369543875) (lf 15369543875)) (node (lf 1071986469458690218) (lf 765702099425329172) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5436219409) (lf 1080947482513244184) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577741) (lf 8486466129995403804700) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 1080989262411497548) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 7305766419586253045782) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349911) (lf 9060319290) (lf 101715631349911) (lf 101715631349911)) (node (lf 169328347856932) (lf 1053936877919010860) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038103) (lf 7453160220494521352200) (lf 14967038103) (lf 14967038103)) (node (lf 3178765) (lf 999900283486847014) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293661) (lf 136347495694343) (lf 53330676293661) (lf 53330676293661)) (node (lf 12684992669) (lf 1116992771199664182) (lf 12684992669) (lf 12684992669)) (node (lf 15772475619) (lf 855760899175251980) (lf 15772475619) (lf 15772475619)) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 864779649611399312) (lf 8633778871607937433624) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 175926223028272) (lf 8486529194683838267446) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365639) (lf 7674539165976971395084) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368201) (lf 810733699665920028) (lf 1368201) (lf 1368201)) (node (lf 1035945575865442438) (lf 8855464081656258527296) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13503516619794991923246) (lf 122058139484180) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403111059) (lf 810742499986800684) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 9150395803058917769260) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 8486529214475047567450) (lf 62128917192777) (lf 62128917192777)) (node (lf 2040055) (lf 7010528444612839030810) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 9328754760) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091751) (lf 98961147363380) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 828752500516749320) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 891820490707484740) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 963853888912834584) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7121298999747529801888) (lf 117653516156986) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 127008828350631) (lf 891813890684928012) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 963856087936090140) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314800843) (lf 125351037239368) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 7305604289999667413014) (lf 1974385) (lf 1974385))) (node (node (lf 30238247673875) (lf 1116987274648551468) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494649641645491191824) (lf 8043645201829859950636) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839151171) (lf 5903588682303826657288) (lf 5839151171) (lf 5839151171)) (node (lf 140753462083774) (lf 828755800662294560) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 103364831715468) (lf 125351037075463) (lf 103364831715468) (lf 103364831715468)) (node (lf 12416639157) (lf 981883681256456244) (lf 12416639157) (lf 12416639157)) (node (lf 53332690001951) (lf 7305703361494888349704) (lf 53332690001951) (lf 53332690001951)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3408215) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 83569326784536) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 128649974775866) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 999881586956746772) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 819738704393715736) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 85768350007324) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 119853210615884) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 7453250300183650320406) (lf 974947) (lf 974947))) (node (node (lf 7895918115861830975622) (lf 1035926879670681652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 1053936877918847020) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 47834326425623) (lf 891787497707831304) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 936849888569327652) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 1026940571136852058) (lf 10671579287) (lf 10671579287)) (node (lf 16711622809) (lf 1080963973643714614) (lf 16711622809) (lf 16711622809)) (node (lf 6510223393) (lf 8191246156226359771144) (lf 6510223393) (lf 6510223393)) (lf 3326251))) (node (node (node (lf 9740205143287027277830) (lf 3539301) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 8486529178191163850776) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47833655337027) (lf 1080969471202000960) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177963) (lf 936838887815544852) (lf 16175177963) (lf 16175177963))) (node (node (lf 14026940557) (lf 85765799510023) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486564) (lf 8855419025868775440412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1080992560946430028) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 7674737329858134196246) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780617) (lf 125351036928011) (lf 10805780617) (lf 10805780617)) (node (lf 101716973740197) (lf 8855464070661142249516) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 6272586614173472079880) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 8191246172719034187814) (lf 3293453) (lf 3293453))) (node (node (lf 87045020344130017658339344) (lf 1117018060974129252) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244511) (lf 1026920777310109750) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442787) (lf 936825693675880460) (lf 15772442787) (lf 15772442787)) (lf 3359031))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 6346382606463792283672) (lf 106113677910173) (lf 106113677910173)) (node (lf 11732417495893667069982) (lf 963870382258569270) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 195719848542244) (lf 6272568601973985820684) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 221195) (lf 3391851) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 7084324429206577840156) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 981890278326222912) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676909) (lf 101166478606356) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 85771235721244) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 1080949679992864796) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1035945568885276758) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 828750302701420570) (lf 2023655) (lf 2023655))) (node (node (lf 85231410240267290920763402) (lf 105557948629003) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103366241173668) (lf 819754094670823476) (lf 103366241173668) (lf 103366241173668)) (node (lf 2040023) (lf 6051252706886319079432) (lf 2040023) (lf 2040023)) (node (lf 3260687) (lf 7674755355251759988778) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 774702705234247704) (lf 3422871587) (lf 3422871587)) (node (lf 106115691421881) (lf 963875879145439290) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400238163494748198) (lf 7674566187574735667212) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 702640716170477700) (lf 3391859) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515685) (lf 8486313007608072929308) (lf 1515685) (lf 1515685)) (node (lf 44535120437257) (lf 125351037075528) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194343) (lf 936856480001851412) (lf 16175194343) (lf 16175194343))) (node (node (lf 945853788618670227) (lf 94567060308012) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819226795) (lf 8486322023603420708908) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 1080989262411497568) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17181802684) (lf 8781415875692177211418) (lf 17181802684) (lf 17181802684))) (node (node (lf 18143888187405) (lf 6443040779) (lf 18143888187405) (lf 18143888187405)) (node (lf 100617327796375) (lf 1116991671688036404) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410617757850) (lf 7305658325498614562824) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 936857586492899398) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 7896071238244798824472) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602263833815416992) (lf 128649974612026) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870067985174806694) (lf 7674701295563557027852) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 100064618266635) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 1080949679992553500) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173196812426) (lf 1080989262411497544) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 202317723467824) (lf 6272631657866327261206) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84022336846697872777953286) (lf 864790088797028363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686383) (lf 963864884029227052) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 828739306377019400) (lf 1728707) (lf 1728707)) (node (lf 17249018097) (lf 909828290536620064) (lf 17249018097) (lf 17249018097))) (node (node (lf 6375612447) (lf 131950455947340) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 1026919677798645812) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913148743045081579550) (lf 909828288926007304) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162407))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 1116976278525280280) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 1080989262411497530) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245291) (lf 891797393312530452) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3288473613) (lf 83567984181259) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 981870486714155036) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1117012562409111628) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 855785094336987158) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768341) (lf 100060658843659) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 981879283209945132) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 5903633718300100444168) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3383707) (lf 828759099599880230) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 125353654517856) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371814563866) (lf 8855301946572114755638) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6778806339) (lf 693631310173995020) (lf 6778806339) (lf 6778806339)) (lf 3522861)))) (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 106113677893777) (lf 702645109585575960) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575599) (lf 8412697182392592056374) (lf 12953575599) (lf 12953575599)) (node (lf 15369789637) (lf 7674521151578461880332) (lf 15369789637) (lf 15369789637))) (node (node (lf 1269899) (lf 3244399) (lf 1269899) (lf 1269899)) (node (lf 12416508069) (lf 8043555121041219354652) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848774) (lf 1026926274868412480) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856929871) (lf 891809487940616212) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1543675923) (lf 1026906486007955484) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 8855491083462813499420) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 8855464093750886432854) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 7674566195271317061658) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407060603027) (lf 105559559241739) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 981883680853540916) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644751512) (lf 828750301493461000) (lf 16644751512) (lf 16644751512)) (node (lf 3195157) (lf 1071957878195994672) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3260743) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 810731500642664472) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 1035933474257109050) (lf 106115691323553) (lf 106115691323553)) (node (lf 16577847527) (lf 7453232280287582666764) (lf 16577847527) (lf 16577847527))) (node (node (lf 139275) (lf 3375481) (lf 139275) (lf 139275)) (node (lf 1450121) (lf 8043600157037493141532) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 136347495530568) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 1071965570347876372) (lf 16040943847) (lf 16040943847))) (node (node (lf 29139004465157) (lf 94564442800139) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040583343) (lf 981879282807029804) (lf 16040583343) (lf 16040583343)) (node (lf 14027440272) (lf 1117019159478976608) (lf 14027440272) (lf 14027440272)) (node (lf 16577847519) (lf 909828290133966874) (lf 16577847519) (lf 16577847519))) (node (node (lf 103914654638235) (lf 117656804573260) (lf 103914654638235) (lf 103914654638235)) (node (lf 7010591510958326464662) (lf 1035926877187440692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 745501) (lf 8781397851398063046664) (lf 745501) (lf 745501)) (node (lf 3293467) (lf 999913478834339920) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 8855301930079440338968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5570601027) (lf 1026938369496236090) (lf 5570601027) (lf 5570601027)) (node (lf 1974503) (lf 8781559983183671934988) (lf 1974503) (lf 1974503))) (node (node (lf 1433739) (lf 9060319243) (lf 1433739) (lf 1433739)) (node (lf 1053937981860438154) (lf 8043645193033766928412) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388921869) (lf 1117024657037197384) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194289) (lf 7674584207470803320854) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517546408279781031942) (lf 98965375254580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686381) (lf 1035922479140896812) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 720650709317615624) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 7674728328156437577760) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 136347495530507) (lf 4228112407) (lf 4228112407)) (node (lf 12953526453) (lf 1116991671688233012) (lf 12953526453) (lf 12953526453)) (node (lf 14967070927) (lf 7231979435594699227144) (lf 14967070927) (lf 14967070927)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 8855401009271242670104) (lf 125906229436549) (lf 125906229436549)) (node (lf 55530505183301) (lf 1026926274868215872) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411765419) (lf 855771894291628052) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957257) (lf 83569326358539) (lf 5435957257) (lf 5435957257)) (node (lf 130303739125925) (lf 1053928081825824796) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 131948912312396) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 936849887629803542) (lf 1728691) (lf 1728691))) (node (node (lf 1261025489527685140) (lf 1035927978913873974) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12282388627) (lf 8855419034664868462636) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 828744803935240200) (lf 14430134423) (lf 14430134423)) (node (lf 3260681) (lf 891813892429758502) (lf 3260681) (lf 3260681))) (node (node (lf 35736342732825) (lf 128649974775819) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559197) (lf 100062001168438) (lf 12953559197) (lf 12953559197)) (node (lf 15772459235) (lf 765688905285664780) (lf 15772459235) (lf 15772459235)) (lf 3260721)))) (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 864779649745649816) (lf 702645111196188696) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 864796144030826654) (lf 1053942375477149750) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497435301) (lf 7010456379322219577356) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450151) (lf 8855211860285916020764) (lf 1450151) (lf 1450151)) (node (lf 963883583311200390) (lf 1116998268757999680) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110620845065368920025317422) (lf 108863999754260) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812127763) (lf 1080949681804935196) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 8043591158634331406380) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 1053962166686449754) (lf 62127843418185) (lf 62127843418185)) (node (lf 25233924214) (lf 828753601236353050) (lf 25233924214) (lf 25233924214))) (node (node (lf 981870491076804746) (lf 5100863495) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11437512780695877238806) (lf 8043645206227906461748) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107521051) (lf 7674566185375712411656) (lf 6107521051) (lf 6107521051)) (node (lf 3162391) (lf 891817192172601406) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3424585) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 819738701508034584) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 126450682888250) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503777959) (lf 8191120057635816423436) (lf 15503777959) (lf 15503777959))) (node (node (lf 253963) (lf 3473785) (lf 253963) (lf 253963)) (node (lf 58826892337187) (lf 8633895967397272535068) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385788735498) (lf 1035947767908483144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 5903651740395191353366) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836931262867980292) (lf 1053936877918584843) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446929) (lf 1116987273641410604) (lf 62126769446929) (lf 62126769446929)) (node (lf 16107839632) (lf 8855491123045232099428) (lf 16107839632) (lf 16107839632)) (node (lf 140753999085790) (lf 828753601639006240) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 103364831715482) (lf 9060483148) (lf 103364831715482) (lf 103364831715482)) (node (lf 9076653869361651826838) (lf 8043744285419708792884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567305452923486236) (lf 7305676339897124077576) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 1080947480969412632) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 1080983764853276730) (lf 13356277955) (lf 13356277955)) (node (lf 2040049) (lf 101165136265236) (lf 2040049) (lf 2040049))) (node (node (lf 1695879) (lf 702645114081869848) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 8633941003393546321948) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 1035945568885194828) (lf 5436448837) (lf 5436448837)) (node (lf 17248952529) (lf 6494019608349008805910) (lf 17248952529) (lf 17248952529))) (node (node (lf 118209782145171) (lf 98962489376779) (lf 118209782145171) (lf 118209782145171)) (node (lf 16174817457) (lf 94564443062316) (lf 16174817457) (lf 16174817457)) (node (lf 1720516) (lf 101164196724744) (lf 1720516) (lf 1720516)) (node (lf 3293443) (lf 7674755349754201849888) (lf 3293443) (lf 3293443))) (node (node (lf 10805829783) (lf 1080981567373705302) (lf 10805829783) (lf 10805829783)) (node (lf 16711622837) (lf 100062001053750) (lf 16711622837) (lf 16711622837)) (node (lf 1004422578034032798) (lf 8781532959386884407304) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244331))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 1053925882802733080) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543813) (lf 1026926274868248640) (lf 15369543813) (lf 15369543813)) (node (lf 1071986469458493610) (lf 792723697592205332) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9731940489) (lf 1116976279532273688) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 981870487116922908) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 1117018059967332428) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 7305793441184017317910) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780631) (lf 5100748811) (lf 10805780631) (lf 10805780631)) (node (lf 169328347856916) (lf 1080958476085887020) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577650887) (lf 7674521149379438624776) (lf 16577650887) (lf 16577650887)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149))) (node (node (lf 35736342700049) (lf 136348502524000) (lf 35736342700049) (lf 35736342700049)) (node (lf 1564735) (lf 963870381587398710) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 882782497342128140) (lf 15504007363) (lf 15504007363)) (lf 3424565)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 8855139800492854706200) (lf 1335331) (lf 1335331)) (node (lf 175926223028256) (lf 8855464076158700388406) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 6272613637970259607564) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017453136196747268) (lf 3457393) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416589989) (lf 810733699934355484) (lf 12416589989) (lf 12416589989)) (node (lf 8486466157489704943750) (lf 8855473088855513284672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090855) (lf 130854232637460) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013723795) (lf 810742494416699403) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 819749695013699628) (lf 11879702695) (lf 11879702695)) (node (lf 53331750363153) (lf 8855464095949909688410) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039993) (lf 7305676349792728727578) (lf 2039993) (lf 2039993))) (node (node (lf 18143888236557) (lf 117653516124167) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015777091735) (lf 963869282075738164) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 6494001586253917896712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 909834889216999492) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 83569326637080) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 119852807847994) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941383) (lf 909828289194442764) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 981870486714007580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 126450683084872) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 7674539171474529533974) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 1116987274916986924) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124835161333678096) (lf 864785692898099244) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151123) (lf 6051162634893771505672) (lf 5839151123) (lf 5839151123)) (node (lf 135255903944894) (lf 7453250305681208459296) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1302559) (lf 125351037075467) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 8412697181293080428596) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909938767) (lf 7674638242969750470664) (lf 52232909938767) (lf 52232909938767)) (lf 3227941))) (node (node (node (lf 73735) (lf 3490135) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 1026904284635693080) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 131948912312378) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 747682203089190932) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7600842271574581133446) (lf 83572212318232) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458404) (lf 1026906483658915868) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 1026940568519524428) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7674611229068567592982) (lf 974899) (lf 974899))) (node (node (lf 7896026202252887867526) (lf 1080962874132037643) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466419) (lf 1080958476085723180) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 936823494652624904) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 7305766427282834440228) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 1035947770391609434) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594008) (lf 864791189114060854) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1585320401457250336) (lf 8781541966586139164680) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375405))) (node (node (node (lf 10268844169) (lf 3359079) (lf 10268844169) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 8855464059666025971736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56629748359235) (lf 1116998268757835840) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726117) (lf 101166210138132) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715081) (lf 85765799510027) (lf 10805715081) (lf 10805715081)) (node (lf 8707655931444491223180) (lf 9150566931048665137180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1117021358502264908) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 8191246163922941165590) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 128649974464523) (lf 12416458905) (lf 12416458905)) (node (lf 103915996995749) (lf 8634112148975479734316) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976533143) (lf 828747002958528520) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326221) (lf 828759099868315690) (lf 3326221) (lf 3326221))) (node (node (lf 87046200935750735069642768) (lf 1080992562758418538) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356211759) (lf 1035927976699068470) (lf 35738356211759) (lf 35738356211759)) (node (lf 8634112179769926238370) (lf 999876089398591500) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p38494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a61a280dea24f0d1c06f479391261e4a892c4a522471afc2935121883607f288fc0892161447641487688ebb017c045875d2205446e4518821103e109288cc06b0c6e127287dc45121f541e683c80c0a22f0c44825507b821241ea88ac82b107f22fc41f507b81220c7406f478180be03043c088bd0ed201e400390cc905b030483d81488f0b03043c08785117a22b43b4882d00ee0024244510f81821e043c288bd115a1da4416910f0911132604984c8a22701ac18f80dea223129c292510b8396021c885510f801201e2262c09309fe1312886c38f20c5442e08b9109871e42c2883c03d0139440e270805f08a2440a882c05f220712942455101909a149a82ad05501811e2e3c580c0a1ff03043c088bd0ed201e287ec05f02d6052287dc65d096d43e61fc81fc9fcf176c7f350f78eda214287ac78101814116822833ea19b413c13d48a79182229c37147cf813243343e750ef80be43ba879c76d0fd943c6075807d80be01f2877c04100e943b60b580eb0616418a875c05f113d43a620d833ea10f176c295506380be421c43587cf04f200540039062a10f017c3b8879f210d41e683c827ca1cf41f43d550678036030483387508fb721ac3ed50e581ba14d2871c06903ca15d40ae50e18396021c8704825915a2092419c815106543862028187102621ac3d75099a132030286fc783018141a61f080c120d2061a7f3c0c10a563f9c3c050dda066109286dd0b503f9436602f80e3013201dc86bc76d0ef10afe1f082bea1ab022415f480991822022869c8930fb1434642b88150efd433e3ed90cd90d61df2853c08d01f60bcc85350339166206a3acc75910ad201e8198806916722d445947898f120302809c36306ed1f4e3e990130671432e1e1843ea06f107481b8806a1930a341d8503da07a0dd2863c36306e943163c788bf0ed51d9e1b183e50ece201a861c4fb01bd41d607b9074a18301a40f1839f02b542fe07f8212a17b0b0485dc0c120ce1f5285cc8bd0fa542de112861f04fd1f2e45687caa16b1ed43b6c8ad0ed942a603190a8a16705ac0fe50b180c2030483d814ea15f230c40350ada07a1c5a855c7d521060cea854c03f00e91dde45f8776a08f411c19d40a9811a02a282bc6e320ae21ca853c057014942460448063044a424416090a58f92428e45f87d4a0f341e43e540a981fa02a2850c0632121427e04984c4a13b07040cf909b8182026c84cc781117a1dd283ac08d00a202923e3c05103751d76419875981821d743c5474f8f8e1f3c3a787590ed220c483a50978f0a030283ad07500f14256456882ca1271f3c4358830a123089413d508f85aa02a2846c2b918d1422e228855f09214226083821aa10f01d40028146a10b026419c8777210722fc3f55081812641fe27a80dea0ef41dc060507d915a1e6a83dc79b20f322b43c250778f0e40240a347f18eb21fc283ac009091541ce04680a88f2f22f43cb507180c20104075816b113f01d4060889f0ed141be44987ac814f0234053505fa0be1f1a836c1c9028d41ae45e87c68f5322fc3d44829917a20a2834c7a920cf22fc3c150658f6207fa82ad0550f11065604781948f3b1e7444987cca0c7051c03a90618f2e417e45e8768a0bb07f4098905b8f66416645f878e9fdf01447f7505791862292826c09120993ff60498ffca0ab09e4829c7590f9d221e4608886a0a303cc0fe504f8f9e03043ac8788a09b0c9c1674199811e0662825c22504f1066608e8198a0930ce4823c0c1208b1fa444fc8bd0f011d863b0889ea057023c0cc48058e861a9c39c47658eca201211bd02b100d08d611a82370de1410e0aa83b4a0831bd438a5021a042201a81fc71906ee40f645887f591821fd23afc8b30ebe206c20e485b90b61d9e3b388af0e3140ee37d84830ac940e61b38382a06f1d9c40b503583f2107a819c767102e107a818c41f072a40be40b87fd91861ff2816c20b036d40ae46187f2a0530d841bb502782860e525accb710b622d62812c5b3152522a645486e2a0471c0439c47a582461bc23b1c7630f49408646188ae8fef230c42d435b916a1fda1a4c35b0692037a80fc033006a17fa80ec23b06520b32437c327059507de19b81f7084914de45988b510dd14b629680cb0a6d0bae11682eb059540662819018a03715fc2be81269fc7117c7f150198ae23fd280bc09309fa117c26450158f8e404e45e87e8a0231d14807c3ed0e4d403606580db0429402e417900991261e72803c499200b18ac31a86f0a007034406b8038a00308bc11886f09fff01b427e84969ffb13fc2644fef80ce041c7f74ffb81fe075c0b982129ff3141c06f4ff789f23fd60ed85d69fe713842944ff181fe019c7f7c17d0101219645e8864843b03140698218842f087406382169fdb13e429a4feb886a04141ae4fe98a4a20a47f3c8bd10993f9638087070cb13f8e04984fd09813f6e04984591fb53f8627b8fdf80da115c24c4fdd80ce040c0404fdb89ea13027ecc26f04b600e27ebc3f50e4d3f561f787269fa7199c7e8c329059d3f3e11982ca9f9b1c5c3038fcb916221d646088749f931bdc38c4fc7824a064a7e2c6f90e313f0e2a3854900713f0638c86df06e93efe19a86c69f7b0d941fc83e29f7708cc192828a9f7314547d94fb7866a0b7a7dac5170a3a33c27d9c4830951) (ReplayFast.packedGroup 6 0x16ec0ff51f782f6438a8fac22121de47ce82f8278a3e30d9c1c051ef8a06127a8f6c4e5107947ae03481e301bd47a601e84a709b201dc8f3d0d7013547960f2815aa3c705d410951e18d661cda8efc42b082d477635e8696a3b7007405350658f2e41928ecc67d23af1a8433b518b862208940448063212e1f2c8c551d5869641d289ec0692279474e071803d00e9474618a9096a39f037429751cd8e8a1ce28e5c6d90a6947260f38416a38f1e3409951c587c2072c0c351c38642079c89851c183ce3fe2885c2230582442c12651bf8bea19e28dec44b091146ee43587d0a2af078c0349156a373057401a84968f6707fc04d87770f6546de1d583a50de13fe61978ff8a36b17bc33c51b3813204c48d8c7910ef146be85a81fea32f465c09851ad813646ae2d881fea3530d8c1f151a789b2026a8d2c1a30265468e27b8496a3430dd43fa88190839467e0a490090ea91b5e36a86d6a33b13dc29746d781f214c236ac6d70daa1c9a17bc2f905ee1c9a8cdc571092d466601b8478a32f1e5c3c651958abe053a8c9c83d20c9440641e9100a1cf05248738188a323218c34c5177a2ee105a8c7c57502c1463622b849ea31709e48c4c38b082d461e2d58188a30b400413851838eda01e28c0c5051fbd45fe0cd8132a2fb42a48bdc03f22a93d462718f50a2f3105c3849177865e1cda8bac44b091545ce384873685ff1a0417e42fb85fe1c9417d50ab861242ac16051718336029a8b7c05701f20bdc8b6c1b3014945ae07c9072a2d30cbc20b46e390be1b8a8b3c419082d45963b68074a2c700fc8b0d15500e9421616c83090112421400387d2a2bf1a041805141a0c201d222dc45d08b61bc2899c1cd107944ae02b82f920e5449603a906120d944463fe87f2a2171efc3eb510781ce011c16e9084a20b041c29750fda1d2057287dc579093943d60b5906ca1db455485450e98e220ec21dbc579092d0ebe1d786e9076d43663cd833aa19b09f4849848a8183074406047d386121f4a842c08521091f3e04287cea16f0214895509d80c6433283cc06320f11d9e37c8766a123039484e500780da401a845c0f522491d76274875c8e9f01943a75071838641c215fc089057d421e07791109187139484348c1861a43a245fc08b21f522f627985c6916b0c5c88548ad80ca42da455c4eb211522a604290d8914b070c8a048a180da44ca44bc1c321f922560e190ec9127138c882488b810a441a442c311212101e602f807880eb017c03a407b80be01ea03bc05f00ed061e043818684f3018c13c409d810a027204fc085013d0b0604482c08313021c0c4418b810e062a246c0650919122e032848a8133021404c44b5811612d2244c065091112460328490891f0194247427f80c609fa13ec06304f9053e030814e829301840a4414b80c2052a0a6c0610299051e03081468967022c259409b810a026a161c089058512de04584b690ef22d44544837916a20da400c8b5100121c645a88769093230442447e191821f823a9c8ad0ea51efe45687be8f2322b43c8483d917a43d23a6c8bd0e99208645e883c903f208440f480f9042203a3fdc8210ff51f9e41087e690bf21c442f484b90e2212a41dc8711075220e450888a90ff22844414839914220e243cc8a110f12166461885890db230c4424815918621fa3adc8150eb5150640a854090d7205444b4869902a21b242bc81510ad209e40a882690c721ac44a47c390d61f0a430c89310d11ede44987b68ea322fc3a84823917e208a3dec8bf0f791b8e45586e290b3229437145b790c216da3adc8630b6d150642c854080371d6c00d47578eae006a3aac75500351d4e3a9801a8ea31d4400d474d8e9a006a86dc0eb00be436a8aec3e103960c4c202511780c6445a836c11700c241b28a7c1c1229d446627b9118a03b024480e486f812221ba175c09105d5456e0838fec8983024c26040ad811a02b2261c0930985131e04984c6851701ac14542d381220b4a165c09105950b3604882cc859f02441674fcf81223f3a168c09105a13f4e0488fd2893301b424c415b80d2056a0b0c06902c1058e0348162814b023405240ab811a02aa0afc06902bd0576034815c9f8f023c7e34193811e064a0c8c08f0321065e0478196893701b424d449d80da127224bc06d092d3ffe22f8ffea2b301547f84fbb80d63eea8abc32f21851f4e3e982c0a2ab1dac3c7c8bf0f1e04ca8a9c06903ae05d40ad51518be211a286dd0db00e9453e0438111033a061a8a6c5fb0071452e3fc87e591421f92854c0ed215145261f682fca1a701a40eb817302b5420e18680f108360ce23ead0830fa9423e02880f7014d1e6e046908e8f07021c86940c18fae1f5445688bf0f361e0c0608148a28f1b3429a45bf83b6085224fc06d093d03062df80c0a1a7062c3d682c290271d0c39e47ada1a61eb2222c86b102510f62228723087945167b8838f1dd9211e40a8846a09f1dd43d3c8bd0f4d412e827827e8f9f0c2c073904b05b21f3a8a1c08501ce0b740238098a283043c0b38146a27f023c0f091308103019c040513d83ae037a85dd0bb05853f460488fd0a27701547ee504581821afc82251398a06191a13dc06304f51e1e3c380c0a26f0b5489ac05101ee41ca899c10909ee037a898c109225f13e406f512d8abe3342895d0990139)) (q (ReplayFast.packedGroup 6 0x6229bbc70b0e714dd618780e7212d4dce2ce902aa19f0f8416c9373030e001400a90cea6e71ebc83787db0ef60afc0038098a6e316640c550cf8612433a9b7c1c9022e053a9b6c06103a21e229b5c4670de14da62cf8fe2a6cf0c4413f5365839e053a873c1c9022e06740b390e6a6c707e492bd2570e354d861fa81bca6bf1404335846709854d76034815d005a037a9adc8b110ea18129acc6a726af1c1c39b53558a864d4e38886f0a6a31794302534f877e4a5a72fc70b081a397a9a6c54b0b4249f42c2534b88de18129a4c1d925654d1e39281b6a68b17bc1628674a4f7179493d865ea6870dac1c353418d1a17a432f533f80b202b28dfc093012246fa99ec3310d854cee6d08f6d09463dba99ccf651ee219747bb533790e2227299ac5e50c0e49e693c887ca6670234048868704d60c0a998c25d0711417e82f8078900b1c1c402532f87ee1ce2990c2dd1c65385e28b86c09213024c04785a4920f4c844838e551c2d241e72a89090b5a241a788ce1505b63c428ebc67d23ad4cb63418726a62302340479310a65739b4731819f1be54ca645887f52025385e2da85af1369380e7308e1707c2380a993c8790ff14c961b0812d06ed4c8e046808f03754c86046808f07de06ea909c4ed204f1a6c43187889c0702340478e031c2d3c0e45887f5218d39ae15c8e6181223984781819f034639aa781ce61011a02446f7819d1c3d3ade37f90269cab024c04792129c23179415c84b10cc5380e708838f1caa3adc0d38e029cbf1d1439d46298c521bc2711c3f11c453846046808f1e06397c0d38e10a63f1d84360531d8d02404298dc2b907d2198498cc883101939860468091011e384c78281a71cc1475e049809123ad4c362f286069c4709741814e17811a023c7118e169cdf033401681630b12056a3b2c6f90ec9388e9868e6f0346388a784c8090ffd385e70b8f088ecb0e5438c876511754c5e112874ca62b024c047854b0b4d4c4e01e807721ae222a988c3ef041a06e2888c6f906ca0ddc8888394a61f023404781b89c3b069c0ce8e1ca5130fb49444e658d421b6a70bce65034e385a986c19d033e37d2985c23904761bc2984c08906121e22054c0a907ea029a88ac4e908a2124488a84b6a60f018c110874ca60b13b4228861f09214c0e30f848ea603045c41652ffa502132297ec08b09d620f297dc31703a6425a97cc22104954bde07d82e920e54bd60ef8190a5e70414978c1d901bd4bbe08292ed83b6037a74ace9b094e3a52975c50509394ba618e82e725cf08b416552e583b24aea971c1d906424b862178416a5bf10dc2168f909037107c40c881b0fea4b764598fc0a5b7014c04052d98bca3f3296bc60d1f973f2c38b52d583b2086a969c5e50c154b4626784cb1bed4b3e36192cd8ec222da965d2571f89393e7278488a593130433d52c7820e03e46fe52bf871605fc95f50ab8cba42aa95fc42d257d4b1601e84cf01354b0e2cc84b2a19f0b6486750d58eea0262867c099219e4352960c64305154afe0ec84170192086a95ec1c9022e061a95dc321082d4ae68b28778a56f435c04c52b5a2820522959c091064e037a958c0ed00e94abe08781171bcd4ab683986850a654aae091902a9af31d443b54d759af219746ba482d80c220b2954c05b00714a9e2fb92a58e1e1bc23eac30906721f5486a52a38612088c16b82c0a5431afc19f529f8af24a760ee811d02c54a6e2b892998a06127293ec4fd24f9397672e85711cb14a5e1b3929587e60e0a949c1df064e105a948c2f5251f03ec839528d86b6206a945c5e30c0d4a261a58446a50f09741c0528587a20e0a941c7490e4d4a062a585a2a4ff19f4393527d88be126293dc60510e222223a3c7470e4d49e63fd8374a4ef15142ab527587a20e22939c7110b0949c61f5926f84ca0e22936c3eb0e4d49ae1b38384a4d30fac1c1526790da1f7a932c80b06b6404a931c5ef0ce549863a58357088d497e3a587268be717cc2f88038a4bb15142d0525b8dce168292cc6ad01bd495e819841ea4ab202c4598fc493d70cd417049c3938627aa929c36307d1494611682cca493022c0449248938716c44e1524f879e0e22926c8b31111492e1a5843ea493179433152478e121cfa922c063106242548299097002209ea921c08b09da20f2920c08d01f2037a91fc457092d48f607e923b80b2029a91cc777105548de245911d00f148d628181d50afa16742eb523383b6041c89748ab80c2157c455900b029d48c63cb8774a45f069c04c522d8bea19ca202c30d08361e242228404a457039c2698049013948a602184a30916393e88e80769c93393c30f8e48a44f047486945c98b9248962a585a0a447077408e8190a443048c0c850db8836071486d521f839e0e3c0a3521d8c2a11e290dc57502c54866074804909b202728dac67f2369485e0c88195024a1682855c2d7044642aa90ac05920e541560438063062e072c82a514d83ae10bc10d463f8bfa453231cc6390c7e1bc2909c5450b4d48462ff86f0a41f0c841ae520d8e161cda905c46308c21bc2904c833091141a6044831320d142ee044831307c242ea82fd05f04f5481e835878ca40b0e3c08791170f3a051a8a2c17f04353e668a28f98a40704440995201887610d439351ff8e861c9a8fec2af1b8d47ee3558736a3f3) (q (ReplayFast.packedGroup 6 0x1b4034898312e237540b2894b1cb23bfc01f85d7119e164400b81111d7a167c70c8efa929725c428f851511d2260c6ea817f02ca143c06b80d300da252c7568e710bae16444e389cd002e001408b8e670b3e3aa470cc4b322ca21024e6c06d1ce2273487782a71cf527362c881c300d601b4740805d0ed21e5c3d3921f03123a8473387350b3e3abc75483192485271e069806d004e066c4ba8df9033e06447334975818a476a4a5c51f0a2a23a44c18dd502fe0594062806d003a00fc08788cf1eaa240c726917100d601b47be803f02661e4c3b790ef21523d8c14f8f949207069c8d848cf930600fc4b888e30a3a14544748dd502ca035c06985d70a8a155c467802b003a271c23c874313f9233e02e89cd135e233c38d86f7116222bc3fa87f70aca14f4481819b07ea0fcc099892712ea252c3c690c704821d326efcddf1e16068c7124ddf834e067470c4dd78ca611e26eac9711b17238c2c749fd8e4e1a0c4e3497193fa05944c184a711d2034c062806d00d2362c50293af043610e46ea81691dee15544b84dd591d2260c4fe80691b1628140698165018a086c21c93af00da356c756856b12e325c430987269b1705b40b58e5c940b01b40348ec302d239c2500c5e526b61c6a4fec5892799260e28e851511d2019c0368ddd119e01ac6d380691ae6143c28f80d701a60174015898302ca05fc6ae8d93021e070c50085590bae16444fe907721be1e2c1c6838f107e21ac6e887351bbe1a6434d865b0bd24e7429e84b3098637624fec06b00da019c4fe8da69403019c03680691ae6070c087806b1b4e20b44fec319062e377c39a8dd0930701b4474806700d6369c0348d730a1e147c47180d3018a163c2ac85dd1b26085410d842d1ba2073c1c78317116a360c0d68d491aba021408790b092c310b410d493d84424e5a474c51d11d214544e348e98e861284252850f0a3e147406b80d300ce009c4748dd524ee175c2ac893d2056360249ec06700d235c40358da500ba021c0e488b51b9e1cd46eb83190c3e409a49ac0d700562592499c451096524860e49300923b0fec1f148e9940a23a425084a50a2a142447180d500ce00a4393890307ea0fcc16582ad054e193c32986db123a248438d88b110ea24cc49e8db105b635142ee81b31b1924ce49a9329126524f616e82d71a8606cc2ee8d8a924324f44b0824713f924760338d9b00ce00a41fa80d50596366448e88b10e36260c49e82b90d42280248ec06700520fd406a82cb1b320fcc3fa939f123a431c490539f85b234fc0d985dd1b0d240e2d98902a653178c3024995a6521c6a47ac2470c1923a625084a50a1e145428f80d3018a01ac034806700ba009c00e8da11ade370c2aa8d57119e23d44ca874b11d2281439383ed07de02940c88d471afe01140d1809b03924262502c02b003a26863098478932b145428e89c691eb019c0348d6f1aae043c6e5806b1b42143c28a851f0a3a238c02e93d1134228144ca88f50e36060c45d81e9103e107c0e7838f062e41da4d0d3d100d6019c6d088e900ce01a46b78d57021e034c06289a10ab21624479821b0386363a4d0c06700d235bc6ab810f01ae034c2c785d703061d0c10e819b1342351c02291b1813646c409949a181ae00ac0d981ad0e4e169c4b2c67d098523ce41688d10b122312474c319061637343678db891c7034c062939f12ca1c7c4d085870b1a086c47189d72786193447448e38b1a1c7c47988e2a7a73e746e253cfa79e25aa4cac98d0a3a26529e8c0d3018a059410d89d6a46f0064003923692cb25949cf858d11c7195c9e188e2a79b145447253b980ce370a9cdc4a702d23ba26adc06d1ab612942538ea49ab701b40338d5d0942356a4ebc06900ce4ee24b2c71f27361c7c9cf896513421294036806913573bac0b48e9693434e7c4d289990a32195c4d54971805600744b7c4790aad25962c3896f12ca4f444d0496f8b0e1c7c9cf806d00ce4f3428e89d727a225c4326896f090637129e8c14327a1275e32b89d6a7a31c7c03480671add4f364b593cd13a54f3e28e8970a79b01a403381431add04f609f813d20cd3e7625284a71f394f2e3b4882909114f2691c809aa78f1a1c80853c58d0e1c9a9e1c8ed0a3a23d29e0d0ef0ed209dc41e51a186c24682914c44b24514efe93c928aa77b43cc19d53b9a76e4ee46ab806900ce4eee0b38d6ea77301a49db80671b1d4ede9db816b02da395a9dbce6d02d23b029dac27f0f3a053a9d9cd7702ce357a9d8c1691ddd3d2e0b58f4aa75f034c06293ad84360fbc10a53ab81ae4ea6062852ea74f034c062821b042a0fbc06b93a58daa14d29d1cdcb1de205a474e53a182d605b472d539f8e3e4e7a862d0c500e94e7e2c3858d01ae0314036806900ce194432b85351dde3e9c6e488e902d23a6a479c06d00d2019c7758dc502d63d12474c8f311c6120c474539d8df61b8c81d539b80d601a420683aea7331dbc41784a50912002403b5397861642723a7c74f04f540c60e481cb20614e56817841ea7271bac377823ca72307749c7c57902f20572827c0e9039a068c2cc91a7209e4de29c6c22127170c6413d53898a4a460e8c18850a70f014407b8080a70b20944205383a00612629c0c50509314dfe2fa867aa3f71d0c8fd537d88b213029bdc105085e08629bcc1110346) (ReplayFast.packedGroup 6 0x5fc033806d0a1e13842888dd913e224d46ea4ddd82fe034c062821493c701148d24903826622e63c887aa8f6711ac93b4561809a413a2adc19d117112ae0d387b287bb01140728902848b1bac2ab4227a756019c0368dc51d060f74033806d1bb604f46e28e8300d235cc0bf8d931bba176c272855b0ac203cc087806b1b4e27dc255804d0e2a22bc11389e304893a3e357864693c7234c02e86bd1d1e194c4f14e8f88de11b429488570035377603680670ab2035c0698ddd11c6233c2eb89f70a8a1bdc2ab846b09571c5477b84aa9d0715646c5413d81ae0314297813c9ab7163c468c5430aad04f609e88d11ab5364603680671b22365c2508d929d0312846d54dbb9b7612846df4e4d855a36326b8c30b1c99357e03480671ae212846bb4d5b80ce356c6af4e4d862236c2468c0d72752393425388d100da3aaa73dc38f112939c60b58e67a35e01d272dc76900e9396616e809c9c9b234409e806d1d49386641c88f71aab22dc38d4d4f8b8221a43d049fd871641e2468c13d094612949d58ea6827b27f4726813d01ae031403480671cb205942c4817f0a5e23446a68d4f1aaa357a468c06b00d2129472d8e8311a2386272cce4d0e3e163c2aa813d0b7201b403487090b09357603580671b5603cc6c447598eb214a24fece4d027a034c062806d005600749d58eab1aba176c28e85151ce205fc10d93af087227f423c4d5d80da019c6ae8e8f0e3e01a472c81d109ca03bc0358e8100ba00ac00e8e671d22425c3b687bf0f9611e430086151cf6010411090ef049e41c413c816506e639c41c5838f07be10b47504e6780da019c6ae8e8f09ca01a472c802b003a399c73884790c2a234c8388e7a9ccf164403680671aba3a3c38f80691cb2074427280ef00ba05fc733878b10d21704759c5590b1d3aa611082789ccf0314036801d010a021c6fc8e671d4706b40534e8f80d601b4740830b055a3a3a748c0d700da022c9be8ea89cdb0ae47de4e5d9dee12a2726ce4d00ce04f406b80c500da01ac0348d571d2e395c73f84ef03a2157c72e8e6d0a6a4e9c36c81650b1223447464e5d80d639fc0348e5700ce355c06b80c500ba07a40b58183118a35648e58e8c9c9b01b40338d639aae3a5c2528e9a9ac31bbc374858491a313bc02e81d10abe23446acc0ed061620f44168769000a01d26aac5db0abe274a6a9c22521393546123837b138f4c9c30649a1862242824aac9a10e4d22e60c88d828fd71ef43f547f78f9609ea3b1c6f9215a40a2310c66f05a515ce7a484a51e8915ae7a684a51e9d1576235806d00d622c445b887510723e5425686470d4e091612289f088a70fd449642458a2e26da09ec9c700da00ac00e813d048a3aac6ad838d936e11e428b865313e109164e3813d0a12035c06285350c9e27a447189f70dea1c5445b88af10721fdc254846b0aae14e42a1903b13a504f609e84a5138e4eac75984a501a6031403580691cb63a6c741824511da05ac739821b085a0f0c751838f12d5091672e83d9055a39347484229a0c2225a09ec8e3138e019c6b0855d0b1215642b5857300ce01ac6a980691a9a355c02e88d311da27dc9d58d5f09c608a46ac9145071a1e246b187f108a6188423f871511721d8c0b882ad1aaa0a9c6a8813d131a106c825413d91a6017420c83c3079e0ce44b589550482091409e445391a6114c4f4514581a6031403380f301ea353c6aa84370435356603480671a9a034c06281cf038635644b08d4e88a7019c6ab822900d6354c0348d4d00ba0e342298d6306be18a22aec55d1b1511562cf937c8453019c0358d5306160ab46aa42278452089c42c4453a12e4254248801708aa114c858839121210e3630f8319212e4254248801708aa114c8588391071a424638a8859115d15760338d570aba05fc6a7504b8e6a35622aec06900ce35340e1806b1aa635844e380d701a601b402e88e311a6274c2eb89f7090615742b184810a8a27a42ab87072756357c0798715116221d47ca86f10c8e0d7c39a88a71ab208a418b838f20953e5623585e10c1e18144f149c781ae031403388cf138e14bc6af4f7d905e42548049097001e05227b1d3ab1bb53d5638d88f69e171c6c2568ef7907622e275ac2ad1b7d3abe04390909d5b20fc3e44e7d862e443248cc5b31231375671293af24bd271e46780d7018a01b44e3852f1d55271e4e388cf0056007425193ab1d4e375423c4e5d854e39f2726c06b1d060c2c076822100d2396c7128e732742070c877910d0ed23a8c835873504f6187c75a4e2581a603148a24dd580d63a0c06980c50c02185473e80410442375416a824d0f7e1ef43f6876b055a3a44076830b067201d420c81f902ca086c7394dd5818a00748398dfd1baa0b7470cc2ad1d2137562d88926939b05fc9d749c7919e035c062852f1d3525c67d3894b89463e82467c06d11d2233c74b88cf00da23a40338dc500d23bac0358f6f0a2a147c28e80d302d200fc087894b0ed21dac3b887970eee41643f8921f1f2e25c471e89c7139a060c8bf937a939b23a4033806d119e37140348eeb02d24f324e3c06d00d63dbc062801d1f160c2c86c497180ce01b46e2803f01a600a404d888b0336069c16a8f4510de4dec7c082d91f15252e033806d1b8a00fc0348eeb02d201d2467c8e90a1e145428f80d701a6)))) (q (q (ReplayFast.packedGroup 6 0x4f40b493ab1b9200ac00e84790c2608740b289d7275e497c0358067043a04f40b48da113ae059403493af0e4e10c41d78dc1071e4f3a10ec067044e04f40348d6f021e4eac6e4802909c612846e1839103a2157c3ca8db90bd61e6482c84370056007423c86130c2a48046ce804b0266066c10e479580ce01a46b7806b1b420c2c07a88f28723089c0338029275637242508dc300d6368403680691b9623a41c8896b075e1cd43998dcd076a187c376864713d10e4647189f700ce372c0348d6f00d63684036838f0722370438a88b10e6a1ccc43a8dcd0c3e27a47ca86468bd7089c0338029275637242508dc3027a01a46b7810f00d63684036921f1b8201cc6e588e911c627dc39a87331b9a187c4f486470dda3e541da887912d622dc1c88714886f089c03393ab1b9201a40c18d8f049f156c4764227844e03ac07680e30052129421b8f8d1c72093c7a0443781ae03148e5806d005212944b8822701c6390409e80691dde043c0358f73007e0a8c7ae842384420314015801d08f241cc2f5860105aa1e543e1824c844f04f401f80750ed64eac09e8029094a01a4777810f20b200fc06980270bd6390409989e303360644798407383a2157c0a44029844e01cc036813d00d23bac0b493ab1f4e03bc087806b1ede019c02e802908463ea40e884e50f5e10dc7c5830b21521da441e8089010a3e0471e82b305da21ba21bc073044e04f4034806d1dd605a4087803f086e4eac7d380ef08463ea40e884e50f5e034c062842f0432066c8b048c5821e1e3e3c787988f5f01a40368eeb00d63dbc02e83af1f2e0c5c1c788c720ed108e039806d086e01a477593ab1f4e01ac7b785b911c6233c4fb87af08460fdc1c783af12d5108e0368f8b03d23e5c217898d0846206e819871a8f5f089c09e806900da01cc7758169007e10dc9d58fa70b72233c47189f701de043c0358f6f03d2019c198830b21521da43b5877105661e5c82c87f1047e487c7cb813510361cd49508faa8daf1dac82c85eb818a00748bf80a6849f035c062801d01521b5a039cdb7027a089c21b82ad00da01a49d5871f054e093c0b480731dfa3b8c76685eb1dea231470689750f5e06b40888ebc918b01a4036806b02d23b4c0bf803f018a017404282dd118a066c09685bf25f23bfc3df84e525f5231616e82210616441c28584190ef21efc3e592f904f20dcc1c583de8f5f01a4036806b1da60c2c9d58efd018a017400e8975035a231475e87af20de021c0e587f10f0e144486c48c580d201b40358ed30616035c06a805d0052066c0d68ebd010e072c8e281891db616449be82cb1df60b54270904908323892285c2dd0131093e113813d086e0ab4036871f02fe00fc0348dbd01de01d43b487970a16093c771810f243e4b7c712450b80da0ab401f806b1ed201a4036806b1da603bc0bf88c500ba01d43b485eb1ef20c340e7883d0a1623922f5c42d1c49093e07788f7118a07a401f806d00d20c2c85487690ed61dc43cb906b0f7a1fc415388d907161be438a88b7117621fc40f88e11baa088413d824f1dea043c98385eb0c46107c950424fa0d60c2c110827b118a01b4034805d071e376431185eb0bc64c1c126824f02220b740958ebd1c1a06b446a4dd9a542139c200883c9bab01b40348ecd1ebe043c90f48e181aa034c46dc42d082d2366036806911b647d413c83c3077a3b3400a88e111b2487c40d4dbd844e10dc0368db727561c7c0bf88f708d60ab40358f7b1f2612a418580ed107222dc15387151ec21be48fa4db7886e1c7c0bf8d5a9b270cd4212485b83661c9a21bc06d10b63d1421b82ad1e852816062801d20e5143e0e78e7c886f04f4036885b044e034c0138a050336143c09e822710b610dc502c06d00d23b0c0878a0500d645f479c485b827a089c01f806d00d601a40b693ab1b26216c6db80bb038607147758ed31dfa3b8c2ad90a90ed21dac38f906b20b204cc00a811304f21d944fb4db7844e04f40b6803f00da01ac0348db71ef63bf47c9810f21d936de113813d02da03ac01f855b1ccd216e6c9822701d604f401f806d00d236dc2ad82ad10b63baa6dbcd932756089c09e806900da3bf4087816d01d6458a6d3c10f02da45ea6c9c13d034e066c03680c500d200746c980a71c19364e0cd813d034e01b4062806b003a364c0538e2c9b27070c09e819b004e089c6c981a702da03ac03689751c7a0ab46d3910d25ea39126d3c06d004e0c2c18b92f51f21364e0cd806d018a00740538dde90b7070c73845658dee216c2b24d498ab6242a469c0d3004e06c40c8450f8322377a21bc19b12e9089e033806d00d235cc09e8dc5044e10dc6c981c3021e059c0a4907d0f6a4eac6ed80f30ab607fc0cd81a70a1e35222adc5db119d143e079806700da01a46b981c3021e059c0a4879f0fe240240358da7018a017400e80a50a1e36dc6ea82e90a3a14446de88d306161e1a287c0f300ce01b40348d730386043c0b3814920fa1ed40358da701a6009c0448311105a143c2ad81fe9bab031400e80a505aa01ac03680671b4e0ba46de830b01e20cea49ac1a71269374604482250ea1360e022893581ca026a21bc06d00ce01a46b9810f1ec63894033806d00d235cc2168dd1039e01ac6d384371b7a0c2c1c78ddd01ea24d485888b5010a360c0d68d48926b) (q (ReplayFast.packedGroup 6 0x474860421d807e4ac209ec22b0515035e10683ef0e8a110206ac0550101034e37a85e326b61c5a02ec61f271500a6034806700ba0874014802b003a089c09e80d51ace4eac13a895501a5035603480d7018a00ac00e84a50a5e034c06a8ec4827b017410e8029027a0e340b680eb094a00fc03480d7018a01ac015801d0a5e034c76a84790c0218541568ecf1dca0884877876b0eee1ef41c8824d0f36383a1c6c06700ba01a4113802908a6034c6bb855b005600741c6445381ae03149d24227843a2734034806700ba00a409e80d7018a089c6b384530a5e35da229c06700ba01a410e813d0ab60a9c6b482ad1ada114c69d88d3140a35941fa819d1215114e2ad813d034e0b742298d48844f2734034803f094a4eac1538ecf1d8a4e8407590ef0ed21dac3bb822720d601a40358ed504420c2c13d847f0722383c4698ebf010e04449834391834e142a113c2ad1dc9034e0348d5f0946129477c405d81a601744688d8a81a7017410e813d08d6034c38f822702ce23dc785821d0e3e017409e822702ce070c087803f01d6163c2ac92b4844f087438f805d027a034c1c884ab08d6089c70c84ac844f04f401f813d0052087402e80d3072212ac38f82270a6e3d521c8c21d00ba0e42113c10f11da177c11380728957035c062806702d214bc6cb424f8b461322069c05d027a034c0b3824e88fb011425540d38052129402e813d021e087403380d3072234f438f82ad1b1a03d4033806b1b120c2c062802b003a11e483980a70c02185416a819b1b0e012c110824d0f761f043df906b0f261fb413c813706720e2c1b9841907bd0e46015801d072110de3e4827a81a700a402e813d021e0874022802b003a034c1c8d3af01ab09d44aa40d3894a00ac00e84790c26034c06a42758872389206ac01d005611e404a80670c2a0ab46c383051b1a0b744968515124d034e3008085094a01ac03393af1b1218541568d871b1a088418582dd049a1eec835930708fe09ea02ec13d005208740bf839108fa0354069805d01d20214271850900ce0ab42c486d7086e363413a81d10f5d09d609e8029043a0e4406a847d01a616244c1855c80bb00a409e821d0722035423e80d309c614240bf806b00ce09d46ae8d891b5235042ad808b00ba0ab46cf405d80ce01ac0bf8d8903860594087802700ba0524416907d061a1ed46d181ff0336067497a8d7a80bb019c035817f1b1205942af8dad00ba0c341878da30e6a36ba02ec1c3021e031402e801d0bd645c40ff41a9835207fa13ac589005204f410e839101aa11f406984e302fe0594087806704ea3654045855d119e147c0e8855f105a0c2c726455d81aa08741c880290e3e274c4fb84830ac61c544f487070ab91b5e015801d0a2a145c464847884eb04f4014821d0722035423e80d3005600742ad89d3090627a413a851708f219244f84275805204f410e839101aa11f4069855b136d034e015801d08f205fc0b2810f00d6019c02e80d3010a01149d58de11b56365c27484510386069c07281330dae1e343cb874d04ea2292069d3ab01a51cb62c885d681a705fc0338d971a963ad40e180671bc213a4045806b1b560594087805d01e20c2c3c790770ab2157c1c78de31ba6035c06980c5003a175c39685550b4e41cc46993c488fb03541c8821d02fe059409e810f0052035c062806b00ce00ac00e93ab08f213042c488d51b56365c0e1847d1b7e231c18580f11a9641cc05383f5036e167c6f184ef0abe23ca46ac02911aa26dc4d7855f119d235628a85171193274c4f884830c9227a2463c0450b22043c6cb81c3034e04cc3c687970f4e01cc0c48de30b3e36123d7c04500ce01ac6c4830b00ba42dc16e87ae8f87167c0c9443783860e440b2813d021e00a4035806700ba01140d380e51b0612ac3bb855b086e36ac1858dbe8f5f0a9c6c3478f838603c441640d5a75603522b5c7430e6d10de3cc856b21bd03560148391086e019c23e8dbb061608740bf8d9101e2070c0b2813d021e017406a878f0ab6080c2f583d911911e3e21b830b02fe364407881c302ca043c0698067004e1e3c90f907d0f6a07f40cd819d032236123c7c06702fe36440b28dd307b2070c087805d119217ac3c781fc81ab019c1c8847d005236ec10e817f1b22106c20c8437061603c40e18165027a034c01380d50942156c6e787af03fe066c0ce81911b011ebe0e1810f00ce01743da85eb20fa022404388a51b6a36043cac38b252503560bf8d910836019c06a8dd28f1f019c013819b033a4bd46c240d58832035406983c9082d1b5e087883d238d17ae3da87b120fa20f42b5c481029111f6156821c886f01ac0338e811b490e469d5839088470c3c41e4391805204f401f821d02fe05941c880eb084601d401f810f0dad108e153810f084603ac252806b1c6238a487787690f2e41ac0398897243e39442418e47271a1cd4729442381d600fc03a81a71b4d0e4625184a5007e043c036806b00ba15ac79d84231c4e021407182a71e6a08841c890ef08fa35e2211c423054e3cd2211c06b1e7600fc21143918442021407190ef0ed21e5c8359307029211fc05d827a844f16cc3c7421d827a0874033802900d2089c6b784a527564ec2113c13d043a05a41138067043a275c0b28029277212849d38dc8844f08749e88067043a) (ReplayFast.packedGroup 6 0x226c20e921b0d854ad63a08da5256a175a7b0c5391ec14c060c281b6a5f720ec43d52f98b622d528d8c33523614bce2f28660a5bf408c45352d5848e4cd288dd11b0d8d497e19a8fbf24be1072960d3370d8d4ade3fa87a2a56b1d044c185071b494ac627f85d6a55b16c467952a58b62329a950c1f914514a1622d8478a4e31a2439352678a5e041c0da52638a3a231a92fc761103948de06d852ea45f141c2eb521d8242057a90dc68b07ee260a906c54d1ca148161ea9294a3d345ac8edc0590375472e19a86c2913305fc0db4815902a22628e3c4ff09853e5e0c28f96a36307e421251a7830a06d28b5c1b722d606ea8d2c5ed254945fe19a875ea2fb0d8437c8392a2f7187c9cb517182ba0eba4ccc029133216c44d2516d89fe413a8b2c5190a3a2e72816d02d242a06ea84fd09f22c713fc2808eb4a29b17a43468660976316c45d851458b622eca551d10d1545449e0ec81b6a21b16c42d58ba8a1db150c72850dd8186033410d930ea1b3032c2eb4e19a02e427c70c8584a19f06dc0dd80f9043542ee2d885ab17f142b619a841ca1430c7416650918dee1be4603508b8e421ce2842c0dd0bad416e099905b03fd1a0e34191fea10716c468050698b6233fa827c4590985412e1518618a07b16c4668503b8b623392819c20f0885408e29c8556a03b0d7c1ba4ff9916e145c98f4fcf8a0a125a7e5cb670b5a2d5a7e0cc0d0b5a2fea7cbc1e9036d3e5622c84c69d6b1d0475a4f9382b616127bdcf7b1f2316c42d58ce29ef7345c2d68cec95f73dec2d98afa9ef7345c2d78b049ed33da45824f639ec63de62d98f698b622bba7b1cced0b6a2c1255bc5b3156d0d1e1a382b29a3716c42d58cde99cf339c2d685ab19e1339e68d85b119cd2ef638785f90de12bfe57f8d1b0b5e2c2257fc5ab0b662bfa551cbab0b5a2ef2550caa1154616bc5de4aa18b5616cc5504c0f982616ac6074c7398e631d42d68c8698e716ac2d88c7295a333a42d68d12959f2b3c2d58ad09ec321c47a1860a9ebf11ac77c4f558b622c0a7a7c70d0de13d3624181431dd53d0e23585569e833cd479ccaf30b622c2279ac5b50b6633c2785cf0b0b6216cc5754acb959631d42da8ad0959716c42d98aca9e1733a42da8b009dff3bfc5d585b515453bfe2d885b3153d2a965d685b515493bf62a28efb80b6155a3afc75f0e2d3be67e593509def08340de4afb8b562bea77ac36121213b962418719116e21fc3114ee38bc61bd47e64edb86c21bf442c4ed590fa21e43fd88b71f813b4e1ab843e9d9b1c3c1da4ec381b2084a75fc2471ca7394c7e24ebd86b2449a75ac7010e6d3a9e02b80ac9d4b091c750c36106e93a46232936a9d071b9c2d14e8186620bf2738c4f50a021b6a733c45f09fa130a72cc26105f9394e1b0903c9ca31c243784e4d83ea07bc5394e478dc2198a722c51d1e91292e5258ad2943b07d450e4e3187860eba716c88910e24d42714c3f9259538963a08da49c33036c0ad4e0da1ba1c626f1c20501bd37863a287369bbf17a437a90909bbb1c1c2f686469bb740848d44dd58a020ca46ea4dd98e0e191a6eac2d3006e1322467c6f5119e4d026e9c1070a69374681e871a916722cc38d4dcf91621c6a6dfc88711361b026d4c34b1b51206e40d84249b7b153c3784dbb81b2086a11bd253046e431a6dbc4830c4521de43b88890cc536d624b86469b5f09b430c4dad83aa037a6d5c8091f7936a61308304949707c45254da784660c941694da58e021cea6d1c1d50431367e1fb84429b3b03bc9c44d95861a433a6c8c05b243936360f2921a9b17072c8344d89839642ea3e7c0630f9d1f4e04487d2871b14041c6439181e20e4223ec0e508f9361e07793989b0b02149ba4d8381ea4a82455c1d1115536060e792049af7039c8424d7989ce422a3aec0ef0eb9158e04685629aef04148a649e38222278a6b4c0471cb1359e0318dd09abf07349b84d5d81fa4ab26a5c4f12605352607491a69a830c849794d3d808a48ba502c0e923d10afe18982be918703cc46148c181e2230245fc4e9117d22f60e988bc915b0c5445648a9807a22a2255c4e109551f0e0f087c2926b011449a49f78d024d124f8c11d272127a61f5928493af0cb496040a981fa02a24e9c3cf24e1222e071888a91c31d1447049cd8cfe498a2efc1e10bbd26de19382ea93670fc499949af8e864d624c6c66d2039260e3a0902292eb0c947e749718b5616c44d94927921a23ce2da89b88cd319a417888f291cb1a0c35e88e5137d23ce479892720e525ae327849892ab427c261854508b2155a4a6c8f712f924b60bb900c924f008c01282cd01ba130a485c61f0e9d23de043808924a523ce06480cb059a00dc26148ed8a0615c491f48e9848e0b8a472c8e5010a02244e489290cfa091c4e282e324ce4922472c6851391238e4a685b112ad238620693768f0b1e1400180131c9d236638491cc91ab03e48b648d3907a004c24448cfa49a1c62464c16b1cf9231e36392cd0e35229683080768f7f10b496a47af85ae420a3cdc501065219bc35d474fa46e1d3a36bc22526cd17ae2e5928084eb00f413a45df824a4dca2b1c06701ee3fe22aec221062e09e22adc5450b4514de2fc80388a17115c8d144ab889a132c25944538c624e021c6c66f25fd09d607192b700e908ae9068416844f))) (q (ReplayFast.packedGroup 6 0x411618790448fab088c16b87d4a9ab0c4421b54d3806a11e2a68c479299f00dc01a837108b52abe55785ad155553360b38df2a997022418482d720912b565818a1b03f22b52a64d0cf03ae06daa0ec11d2839531e07f821aa98b05840af80c72987008404054c189fa117c24f54bf80262b3600c909c948f291c0fc81f51425291e52381f11599525633f94949acf13cc34e439780c2018c1cb44379ace10da8a4c685229152f683e87530a7a504aa5dc1e302c14ef607693bd00f14d6e10683ef26b552e62708526a96f016c13854b58b662d5aa59c6eb0b46169c23391c6a9631c2439b94af8b9652b627f84c0a66f145c2378e718d824cdc30243c186ce0f02351ce710d4619ca72ece5d0e29529e1f594a6a95712fc2d054a9877640e2a53c3bb23e151be07a84e5209136fe2f28879110651bc303465f9b7e197aa52c05b2829528e2e59224a94308fc182507f83aa023c083907ea93f4804109512383aa06423eec0f52245002e07a865d062a1384043800b108e133425a400b8fba1e2c00582c0a1ff017c87f4bed97da16ac5f7549d8c6e3f7a09ac79920b204d2897c10300ce079c897549b89d211442445499822207040c4423b859e0b2c11d8672a92f10c42148726a32b07448ca54958bde19d2a43d4871031524e3508674a90b01a40339484902b205431154918d0a4042a47c0ed00f10fee1fd841ca91b0fbca454567821e14fc2b34f4b9de23d2c6e5548b8e9649faa44c66f0985521e4049482a90b08340c1544f86c2513aa41c36307c9395e0968e56a16b03ac0fe90b500ed52062a59480934b00a44d254818b961612966d2cd0e2d51fe7b7855f1ee951f637686e5076951ee1b18858a8f30d9c38583b4a8ef0d8c8118858a8bb22c4235945ca8eb157c72754738e864ddaa38c36507f20e4aa37d2f3047e0ad417e546d8d0e51ae1228618a8d30ca4a33d30b05a536a61f68da8872301141c84d8789c6361a6c1c30f1b05518e0b394628d3f19f434f546587e60e226eac66f1ba9158e0f385629ad3039c6b44d3d81ca34f26d2c7411b494f0603193c0a427022c909507780c241da818c1c1206110160e28404818301840604f7d80c23df2849c61f260a424c13e54638386504aa30c4a7008601daa2fc7cd0ede01d4003827a9c9f05ac6c384a52012225c00b80051c9d248604389209b4b1c0439b832f1b49517643a860ca8b71e2c435869ca50f0fc494354598e0e1ae439c54578d161b02a2ac3f10e4d514e1b58382a8a308fc3064421866a1082a27c12d207d49663559258a89b0c8c977544b8822103c06f54498cea25d4323544782ae0ed2a22c3b3051e0ee2a21ccbb0b5633129e6c08f011a030c06693cc82a305441da544187f21072a1fcff1037950f6a0a85a69b2b039c6ca543b850208f2a1cc7a90ed550de02287ce8c83190437845c98b42169c2e481e101bd4fc623b93f0a86b15142a4902a9b7703246dd543383aa40aaa18c36f205550be0ec81b486870c0c182834305a5501e1379406a7770d9c95342df85720b7a9dbd3b71b1e4eec6ab542d85ae10728d3c1e9234d50ae23a85470aad50a6a148c530b5a3102a14c5ab0b6230faa13cb2d0b622cc234fc69f0ce94c8686382d7235136f63868dbc9eff1c8c0de4f5b9efe4c847ad541581265052a12c3f3041606f2a11c3f907c94d4e9f69352a78b063c9e253538a964d4aa10c31d064619d2a0fc31d059548de0639236a83b07740ae4d4980923522a0dc22d05a150660ee811d02b5505e0ef902aa82b116401c5413821e0522a08c3530609503e19382d2a81b2e4c58e540b88ca1302a04c3b50762078c0ae50e186264382a03c3f327fd43861f090e0a80b157c490528da51a431a87ed0fd075d15ce2b98d8ea007154c0c790032807471c2d350038b42168c261818f200550060c685a2a7ff4fcc1c153fd8e1e4fb437853fb807e01da9fcc45727e54fde1da8bd382421bc25c9cb9305722f4a9fac7111b791a9633c86a505954fce1b4836b00714fc61f9847527d14fb61b693ec87370e6c37853ef8af615bc37853ed86de00e29f5c4f90a5d35660318d58a7a34f4486753e9a6860e1c1b48038a7cf1c442a7836f0de14f960de81bb040a40aa80ec7f52039410e388904282ab05541d753e38a2e3eca3c2c0650f094f8639a81e5075d4f7e0c685a6a7bb056493953db8e0a4f529ecc0cb01b6086a9ebc17f03794f561b783b09bc7082c6f153d183b606da9e7c36306c22f5a9e6c21b036936261128d88a6c302849b053c58aa6168a9e1c5e5048e3f3436f9334a77321d49a849c7938e0dd29d8cb450b5a2d2265cccab0b5a32e29d7c46b26a12e865d085ad17394eae2f2934aa7534a740db4bb3978a16b45d953a781fa48523acc6bf0eb14e962658d9ca73f115c24d5399848e4e466e886e125a54e2e9b383809b6f1a346db5389a1a214a29bdc24724f13ba638f8ee8a6eb16c45d653738b564be2870c11121c138662628e188a6f1c3437885f70a6d4dc65de8038a5a74c7c3034ed38e963b4a93cd27925a5109619a8fbf0bba10929b5c7090b1d4d9e129826300714d6e1ec9260a6b315349535345a1a21492999c8210ee94c7e43c8d54a61f0b5c9794e2d9c5a4bca77ac6f91de94c1e35683492066037a1e0c3c107054c0e3c388610b81486e43e8875103e) (q (ReplayFast.packedGroup 6 0xae47ad4d759aea35aa6ccc19f03fd27fe018801f08f126061f6924a927724ec4ff82b91301350e6a18d9905ba36c2a99c037006a0dc2a98c25d28c91d1e3428746aa5f0fac9a1552d8e3e3b02a95c6f71df1537e2d394df0b412afea958c530b662afaa95c5af0b562b02567cacf0b6616bc64355298b6216d456055278122024c8da4daf8d0e11dc6d7552581f6029aa8ec3f104ba0bf28b9c5cb22e5546e07f92daaa2b191c32c54618a021682a20c10f03a205229e4c59f1fe9052e087814aa7871b841ba41a5834a29d22a0c0fd09ea14c200dc5410035415e82b8604a4ab08848f8c30b04f5473600c827aa23b447403d504581d2526c26793c89dab0a2c1594e81839e504a6edc105060936ae07794609aab133c6ce4a498ba647ea51bc15b00660a2a500c0f5208923ae9c0858490db0d8c15c83e8902f1a042fa867485c317d43578674834b194453d82e11daa193c53c864b14e61c1c30d881714ee17d4357922d10da289c4758a49034a1c8c1f887390e6e0f7c1cc839d2a221bc432384650afa125a475ca770d5e0b843288a7b1daa17d433a82b5147e1c1c3a283c3079e1ce451983f71bb6546a0d2c81714ee1abc30d864b14e6193c53c82e10ca229ec76a85f50cea0ad44368a27147e10640d283bd11d628dc6d58818834b194453d8a331b9e205c53b86af1daa17d433a82b5147e0d8c38387f51012404c8d483e9034a0fdc0c28a1727a21cfa475c3bd04ba28dc92a88f090db23ac477939914660ef41e78a3714921be419a8717116e22ec3b0881f1b263efc361841d038a03cc27383ff28b5205e3258a730c9e29e43288a7b05c2205c3a28a4910da0ef451b86f90e2e3be445b87611402289c7df84d714b9280640b87230c9629cc2f2865114f60b8443683bd146e1be47e6823f1daa1d1452487171162202445d881f147e23c61fc8fbd083a0ad4740486d8c9629cc2f2865114f628cc51f8d5510f21814235871b115e51dc2ab86f70a8629a240bc64b14e6194453d82e110da0f0c1e78817146521b63258a730ca229ec1708ed510da0ef451993c3144e28cc39383f5147e285c3ef86f714d2373c2f288750b5e1814538846b0a96155a3efc5e50fbe1c5a436ca4914f628dc1ef86f90e2e1c9c45883f11012289c7368a3e85c30b843288a7a90b315c47ff442188ca166c26442e185c229dc2108a3310b228dc81c87230bea1c1c1b386f11daa1abc91687390e6e1054a88859b26aa175a42cc42114663b541708a770d5e17d433a95250df20ad438b88b110123ef451f442185c229dc35785f51daa19d415a8707084228dca8d83611162202451f83e31f7a0fdc8e68a4888430b8453b86af0bea3b5433a82b5147e10841fb91a91166202a210c2890d5e17d421083ae902f179451b951b0df20d844578ef910b2113e235902285c3192c53985e5147e0b84519844f146e546c37c87df915e3be42359476889f192c5398707263e0a24227935108d609141d883b503c64fdc9aa815c889f4d4423584378dde155a210c7070c8e1cfc2bf850303ca46e21c0c74507da103492542e185c2289c1c08a3706ce4a1a1c0c2e1144e0fc451f864b14e6179476a861b084221e49a88607047e013c1c084372022292221bc3650df20fe438b88b1115e22ec40488a70ffa207c7de94e1089e51c4a208309044a046c21b44218df222dc38b42e19402192c53985e50c9e29e438388f1134a28fc15c95270dbe1be437b8a3714d221b443987df102e181c11f824714660a248f883672a2a0fcc1d88a49142e0fdc19a842103560b82436d0af10da5472a93c64b14e6179438a88b1110e198c2688a5caa4b29243a2926c9403192c5008a72aa3b0ae41f48663030a165c2f58a70a8af4c2c166532f883a1a2c9974ed594ba54743288a7b0aae11aca2b8a330c9629cc76a8247144e1a045008a769dab192c5398ed50c19515e3258a730ca229ec2ab846b28ae08fc02d860d08f221e49dd88b72a35515e52e864f14f2294c28b865114f6155c23587250e0e542451b86f90e2a39741c38389116e11ec376829b0ec2515c323519980464662a91c0ed21dd548611f8fccaa3f1abc470551d8b5a1514538551b9f8a28daa8cc0ff0429545e28b86c6a8830d9c51b9441147d54561f58745081a397c4708441087e5136283944ca5834b0430655138e12175439d55118a0e13fc916550f8a96502a6b9c05f00c201946b947eb81da0c24111804105ae0ce43f5824aaa1b176c100550780be03b41848786a20f106c1869106a9d753ac87753859d6a470c4c1505b821e070c82d4f07889a12d49c284728d3f17d434f4e21aa0e3c1c71046cf8d9e1e6aa85c5b51ad154261de91f0aa0f069c710490b89e2242aa82c0e300f1540e35d85070e75540619482d2a06f3ef41fc9036a9ff1d14a25873a9c4338840ce8e149af7068c6bd4f0783463c1a966d2cd0d8d53f63db87eea9f700f404c4a8f8b5a2a3aa7cc117029153de08b8188a9eb0fbc0dc54f3a6160b2a22ac4ff08a953c627f937c88bb117423c54ef8c2a52daa76d30b10dd53ae8798338a9d31144274848aa9cf00f403b4beb8df21bdc5f5504f89ea413aa72c19129a70084a6954e3806a008433f8478a9c30d941f254df83c20642a6ec1e502c1536e02d803908ea52daa6cc089010e384aa6bc611296d) (ReplayFast.packedGroup 6 0x7640f181df1bd2571c6f250fbaaee37d2759d5d300be3acc6f481d703aa076c0ec8de51bce37fc6fa955d1be637b4ae882ad2b9a5752759cdf31d660a6c6f64eb381b60594ae9816b1bca37cc38f95d71bf203ac0df805f03c637d418d81dd1bce021c84b87cb212a43ec75991cd0921575e2bc923f2a92125a87dc61b0c3e43ec6fc55d58636021c0df80db0f1622d443585590abe1a6c6fc861b0939574e27884f309da37e46ff88591bf5574606d80c70d7a0ab46f886bf0a6a37f2ae7d5af1a7157360768df0ab9703b4ad855c9861e56c2ae3d0f51bcd57168778deaab870a4c6f955c1ab7643aa964c0ef21fd10862cd92c9084156fe282849eab7b078c0b155bb8082563aadcc30d063637c4700810909f6444aadbc165028e070c0bf8de8ab6b0f246f9513d820a44f2ad9c4e1089a12d2ad8c2971be156be14c8df2ab5b37c4ad5c2ad1be556a61f0818a876f380435f84e701ea186c18380dd0ab20edc6f28061039e09fc6f683251bde4c24ad3c8630d3509fe0e78061071e4ed484b90b10f96005413f53b5801e00449da50158d7e03d4183832b064e37b46f7956b1bd6268480a9100876f124c1db55a5860e0c7c1908ded1bea08941c7936f84fe1e749b755a39c0213c42798df92b4315c46ff559f8abe567639a8dfe97a7047c5e9559b821237f427084e309ca139c6fd8df91bfe380422f857f1f9d566639a8e00ab2f05940b5959582b637928b3c30905ae459ca7550558ab2157c82a4fe789ca3f9aac9d31d05a50cee35f833aab23477c6f9558f9be60a3c6f5558d8cb60b4a152c2a51bd5562e00a827a80cf019c08080deab13066c0c85587838a0c3441e55858f361b3c366810aab0702241899096aa8b138c27084e71bf237ec7008631298141ee18583111be241ec6f752d182ee438a954c45b25510e866f983a11bc9489e0f2815c82e7088418584e300ca03d406585070a0237fc6fd808b02e637a40e385db107a425c4269095244e12846fb818101a9489e271852529364b442af80d502f237920b9c08b09c60194abd817310624254829909704f207440e6838b1bca489c6f345bdaaf601946f880f5008201e43b4882920d616f46f6830b0442559c13c8e010716141c2808dff1bf64bf4a4d81d1039a15646f2929d1bcd16f6abd8df101ea010403c877310ae1da441484df0b7a186cab08e010a0e14046ff8dfb0116526c2ac855f1bca05dc51b941d0752379c6fa81cb2a894d7616b8dee8b7b137c07a91031bf6140470086bf0b7a14aa897c0ff258e34e4abd80412afd41560b18de49fbb13bc8978dfe82e71144274949b091605cc700861f053a37b20b9c5592b063f746f281d702e53f762ac855f1bfe456493b8ff482e703fc0b9815d283a05849ae80211bce0e2c191832f06520cb47ee8df11bea37bc6f68dfd01ea089482a55838ab2036c2838dff0abe37940be815d2b0300847f8557f81de01e2abecdf1055637caabdc4a5094234e48ac8df6a2030b5c19d488f874237ca2dec4a509e2224c881848f220237ec2de888f1bfd55e60bc913aaaef0e746f955759ffe37e2ab9c0630f1642744238019096d354e0448d52aae337bcab7d2931bcd555602d81bf038e07140e181c11bfe37d46f28de709f215d4034808f023a175c94e87330b3a0e948009554aadb09f483c906b0006396aab5d567237555a600c805c830306046f9556781ea0c64252890aa25f13a42718dfb1bfa024c89755658616018c84e9047043e089416a886f1bdd46ee69c82a5854a37ca82fc0030022417a447c4e32aca223c84a848b0892006422591bb1bed559618786bf09c61a6a8ddc30f0d7e138ca7891c70b3e196c6f381cb039237d46f295651bda187c34b91bb04f555961d4955f82ea37ca880c013061e1afc07a84e300ca1e2c88088572abd55866f8830f01ea12944858ded2ac2558e1478df2aac337c425286bf09c603d46f5804100f21dcc42b87dd2abf16c4295555d853637caaadc1e3231f463caabc17b1be505d60df95571bd2454c0ba811d1bce072c6fa842d0f7e55660648416aaaf07046f3817b2831555622d8038aaa701746fc5551856237caaa7c61f089613c42485265a4ca520aaa6c3f510dd18a63178628a65716bc66f48eb8a8623aa710ce21265542ce2bb856d0de13b269408fe29c1303ac8594e059c0a0b6c16b8e089c0b381416c8ec8aa97160c378554988c2155a758d5491d62134c6fe554989b2132c6fd55478e86544aaa2c30d21fd460e07791832971550e18891f48f831e4c3e0554189e620f2989c0e3262552e626594b8a3f30724804906f0f6e05248fc8188aa7f434429350f9905a3df4810c01709112ab65fb85b515593d3e52885b114a5398608b87790eea1dec83e87a70f6e41b487c81869207240c0c4493b8a863d3a48bc08d011e06d448b893b1cc1388e7e290211f79277604680911c4527064e085ad13b954f6046808f29e936a672a89b493771a1c6d449b5aa7a26ec2d589b4aa7b16b42d889da9cf33a6c73c8e8d1d0e03d43ea553b87e64c8a489c9dd0b5e244a8afc08d0122457a73bc2db05b239da9bfc09301224dfaa9cc1691d25366e06880cd1caa35162c385d69a870ae44c24d3f9a86366c69f82d71a89366e16c82db1b3554de2aa86f0aa6b033c0668907082d492e3a5926c9b63))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc4968de88c8b380408e8de703960d646f68063010e02cc80b92ff0f0e425c43090950c8a156445e8df90c3e2b3424848bd8ab204746f3857f1bfe22f42c885991fc637ea322c11d1bce021c05981cb06b237b403192ff0f12218c01a89fd1bfe191430f849b1bf119160598d670cb619124fed2ff006a47bc6fc8df313fa05eca6e49fd86b237b430f811d1bce021c05981cb13f94bfe08f811d09e613c42768dff1bf237ec80d94c0a02f1c1c80b4645823a379c0e583591bda018c05980330c89405e30d8e01023a379c0e583591bda018c090811f016600cc37885f50c8b0b4c6f7822507c21914161865d1bf6354c01a84df0985191604380b3021a1f64851906f21be062c27884ed0b2237e480b8dfa86b3223c1ac4641853a43ec69c43598242047c019828b06b237e431ec63d0c8a1bc21acc121023e00cc145863b1c0204746f380b30c8256bc69c95cb06b207346ff84f91bfa43ee14b95609d67563425b43598c7656bc69c8e0109e2019404383591d651906ae7802d004e02e406f80e10242047c019828b0c7638042788065023a379c04380b306b21904759d5bb113d190601680270172037c0e681c11bfe37a496383ada5de55821acc0b902ca0584386862d0de102ce1838359075a380401980b30c821abc14546418166570c6f8830d21f50eb6ae480b286b302cc1ac95c91c010d660598307021a00cc1ac84fb0a0a141c2808dfd1bf237fc6fd864105160e2c83d83ad1bca157c8ca900b29350eb601980b3060e19041458121075a0ea46fa94691d6541ee25295c68c831adc1acc0b3060e009c01680330172037c1698def061237c431983590d7518ee31d864086a3156491f8df8816737b41858df1017200b418392ff00ce34e418b8df5004e35046f480df20f637f41888def0632380405f80b3006a00cc169886f0cda0d4420b836f27ea1cd495786af1bfe0484adf8de528ea37e297fcded063238041888def060e00cc35982d2a0f70c6470080b909f641ea957c7310cda1bc28fcc7370dca19ca1c6c4e50b7202e4113839f2182379c0b0811f0a9e15642bc857b1bf21bc4252838d1bf61664a4d882f228f21842e3438da18200d405c839f02c2089c1c68df12186380418c82931bd9430e280866b25fd0e3618783091c020e346f74fe783a605d41cf8df49efb071c7f348a18632157c30f936e9023139c27884ed1bfa37e46fd80931141101e6f481c3071603840618df1017201bc0b5810b1be60e746fa95b90836101c408876d051e5712759c3131bdd3566273831b212d232619190c28f0305dc84442779efa12220c0d0530dad02e6ae380b91ab237f48e691471bf255746f680db094e37dc7ef923f11da186c31885590af237fc7008de52a823acc18c827f124237d40ef8de6817335646fe80b909c237ec2728dff228e21646fc40b98f0234e40c087811a7235646fe91cd04ee02e4aae8ded037e031c96d8deb127a55f205ccd591bfa47348a38df92aba37b406d808b010e02e46fd8de708be07740ef8de51bea09fc452c559092d1e06abb8de91ab237f48e6955d1bda1e040438003001e379c0ee81df1bca37d40b588a5243d1e06abb8de91ab237f48e682772aba37b40df88c90f0237fc18b8df503c6077cae88de51bce4abc03e876f034247e2abbcd591bfa473413b955d1bda06fcaa881d503b234e46f38df5010e0c5c3c051cd81de571a13bd5c70c36451c6fc81bf01b609dc24c927d08ae37ec6fb808b2aed09deaae8ded062e09dc6fa95d12baa4732abbc04321fd451e6ac8dfd2aee37940eb8de901e6138c0ee8de7010e06fcaae8ded00c6078c6fa831703ca37fc2ed91471a7212943c3886101b6170c2c885991bf643fc9be80431bed451eaae8ded00c635646fe95771bca075c6f480f309c607746f38087037e078c6fa8317212e1f2c84a80c702f2451c040838b00aa53146fb85592baf12848de55779ab237f4271955d1bda018c0df95771bd203ccaeb855f1bfe079c0f08df51bce4abc18b838f010e425c83b87cb02ca05ac69c9147aaba37b406392db228d0ac615894ccabaf35646fe95771bd2138c0798e4f2b8d55de6ac8dfd09c655746f6955103aa076c0ec8d391bce37fc6fa80ef0abe22d2aa0c4ef2a8237e28a3c55d1bd53566ae3955d1bda018c0df91471bea07640f181df03ce57446f48de51bce4abc6ff80eb010e35646fc95412aee402444b8df30ab20ab42858df11bee0c2c021889eaaef451c6fa81e71bfe57440ef81d91bd203ac6ac8df92a82379c043955d1bda018c0df876f21de37acabb8786aa8313cc2758e012a8237eaabbd55d1bda0c2caeb4d59a28e37d40ef8de7010e07646f480eb03ce37fc0f18de5255e5744aae8ded037e13bc2af80731ab240246f8876f21de57728a3d1472b59550622f8452a28f451c6f281d71bd203ac0ee8de7010e07946ff80db018e14d4aae8ded062e018c0df86bd0d9a230470095410fd1451e06d80c72aee3acc8a38e00aaef55746f6838f062e576cabb8de901d639ec8fa95d8abbb0a8c6f555db8f3e414caae8ded071e06fc73e855d01da57666f595d7854637c2369c6d30a695756830807caba307640f18de902d63792464d55d1bda06fc0f281e703b637946fa88c91bd1573607695c7aaa234e2abbc1d703aa37948368de6a39b) (ReplayFast.packedGroup 6 0x379c0ba81531be20c846fa831d1bde0f8418f8ded044a0d2406e80b3021a00d485187a90586062c32d865d0b2213246fd4153854a37e40a98ded02ea037401a82870af2127a152c1531bda554469c805f023a379c0ba832b1bea0c946f783e12b9a032408680b909e2362c0cd82a50832106c6f491e31be50a96ae687d52b1d054eae6834902ea037408e8de7010e00d41ac8dff09e6054c69c87831bf20a9430d8498854b57341524783ab9a187c152c93d0549054e1a48063023a379c04380b3212e42543c490530172054c6fc861f00ba41e400c80070716124444f855902ca05820a9c17501ba02e40a9869d8af246e20a9c03502a6125a1acc03506b2139c2788dfd117a37e21acd5cd069204746f38087016605d406e803501720d646fc861f20f20e2c8c743598afe125a1a4c17501ba032408e8de70242047c01a8027005a07340e081cb1bfe37a46fa91c12aa235041958e011a7237c46f683491bf2559c0f9d3eb1bf905d608e8de70242047c01a81750d3a37e40f981cd1bfe0d262bf884283e700b401380b902ea037c3f78de9258e0d24700913d1be21afc27380e103e637d41ac8ded023a379c04387832ac91fbe34e8df90692380401a87ef09e6139c6ff8dfd117b15fc8d147ef823a379c0e08783069238040168027017205d406f80e106b237b40318087016600cc4fe47838d3a37e43f78dfb0c3615e4a60469d8fde37ec1a48e01005a009c05c817501be03840f98df506b237b4031811d1bce021c09080b3006a187c27888bd1bd207043c4878310c6093c32d869c8fdf0d24700802d004e02e40ba80df01c20d646f68063023a379c04380b3006613b43f78df90c3e22f46f481c113fb1e246a988631bde563434e48bd81c255449638891aaf6242c69c47ef82ea048408f80350fde210e802849e8fdf0d2470084ed005a009c05c817501be03841ac8ded00c604746f38087023e02cc2ac901b1bfe07342cc91470f0d1e0e04390790716556a1a4c02d004e02e40ba80df01c207cc6fa83591bda018c08e8de7010e048408f80b3006a00cc39887350de237fc0e686391bf613ac97e85990f0e1e243c587e910c2414c42385c70ab21e0c1698def1aa6445c30d838b0d76105c35e841906920cfc6f847838cb617d425b95bf08a237e231cc66b049d05d61ac8ded108605d46f7822509be07cc6fa8063023a379c0438121027602cc08680b9112237e428184fd0a0a37fc2d48dfb1c0207342cc865d0f121e2c3f787832316414c42391170c72274c32a8bc322223482448c8bd1bfa0d646f6884302ea37bc26f8063023a379c04380b3021a224470085070a0237fc6fd81cd0b3211443c3878b20de211c0c485b50965224611284df023a379c059802100ba187c3e88d53106607344488dff08a213fc6fd48bd908605d46f784df019607cc6fa83591bda04746f380b3005a13dc8ab84f91bf238046ff861f039a354a421c1f31bea02e48e68dfd2aa234e407680eb1be237a4217878082eb07cc6fa88431be60e7c0ba484389be0d646f68063023a379c04380b300421e2484b878b20a6425442385831c02210c27e84f51bf237f430f95691123032c4498d3902f20202421c11d1bce021c05984df06b237b4031878b108e160c01982d30fdf37ec70084df010e02cc031878b108e425c84a878910c6196c4e686390b3237fc28184f91bf237f430f84510d2e122c28b84b48c73137c01a8021096e113423c8df68b07137c01985050a0e14046fc8dff1bf616642288eb283e70d646f68063023a379c04380b3021a00cc0e581f30c8a1fbc837858309be141428385010f1637e46ff8dfb108e16646af845107c222f425b45838fde41bc0f98645023a379c0e583591bda021c090811f016600cc2c1861b0c7237e44488def05a6210c32d866f1bfe37ec27785992ae522460e580b3021a00d411283e11aa626840c584e90f9216446fd90a30992196c161484385a619b449645838fde41bc0f98645023a379c0e583591bda048408f810d006a00cc4218583112237ec4fe82d31ffa37bc2c895a8912300d40f985830c8a04746f381cb06b237b408f812110861fbc837810d006622441698def07c2165c0c5489180c6196c39786f10cda22422c1c1f30c8a04746f380870166072c1ac8ded00c600d408f812110861e2c42387ef20de04340198dff159a37ec2cc8d5f07c237bc169866d0cb61bc425b84511bf2160cadf4acd9bce093c4fec0630cb619bc448cd891bdd210e4218dff09de13ac6fc8dfb2b7e430caa54843908637e444884e91bf522464fe86a1238d210e2bf95be8fdf07cc322811d1bce072c1ac8ded00c6021c090811f016600d43c388911bfe1fbc27184e11bf237ec2bf863929811fbe01a811f024207cc08e8de70396021c05983591bda018c3228787005a009c05c84df01be22446ff87ef0f9a00cc6fe92c7226237a46f8841b067e1af44218df909d237ec4fe861b134218846f749fd8d7619ac496c72f0de122462778df9108718e49c04645804e00b405c80e1239a037c27d8dfc83e704746f381cb06b237b4059810d004e00b401980b91c02191407091cd01be37f427b84f909ea37e46ff8dfb0c3e16640f988911086359c45f88bd8cb60b4c6f741f3a39a37f427c8dff09ea37ec2cc80b520de21840c485c30336)) (q (ReplayFast.packedGroup 6 0x37e41558e010c3e054c6f281d10abe02cc03342ab831637c40a98de503a20d246fc855f0166043405c83230c8a109c85882ab07160e3c6f492e11be9109e0198089011637bc3108dfa8557062c6f883230c8a054c6f281d1069237e42af80b3021a20b40b594cd055634e20c5c18b2b8d101630f8066831757340a98de503a20d246fc855f016600cc033861f1c02062c044808b1bde37ec152c3290c41062e0a98de5016607446f983491bf2157c08680b9105a42c40b5838b071e1fbc6f44067a48a52fc248405d83160174700955d1bda054c6f281c9010e0d246fc80b3021a009c01680b90646191415280df00ce04140848d391bd237f40b584e3280a41dc4908dfe854b017470081531bca072404383491bf2018405984df0a02141c27d878b1bf637fc6fe88330549062e02e8e0102a637940e48087069237e403080b31be25734202878b1066062c280850709f637ec6ff8dfd054b11442af907b0911062e6f895cd02a637940e480b3010e0184202878b10d255746f682a51be60e3c6fa838b0316017470087351bfe0d246fc81531bca157c02e8e01039200d405c872b0b8e16442cc8dfb0992199420b84270e4d10160a98de52aba37b4152838f1bea017470083490f7e37e2152cdf1031655746f683491bf2054c6f28027005a02e41528df5080a137c2718fdd01be4b1c69c88951bd110166f882a51bea573402e8e0102a637940e48087069237e4059810d2b3e42c2152c18b2b9a0174700955d1bda054c6f281c9010e0d246fc8061016600cc05c82a521be22d4202883f0ab2157c6f78dff0b060b4c32d866f1bf6114439684b6854b0d246fc81531bca009c01680b909be138c06f8dfd02064b1c69c8e7b1bd1062eae6805d1c0255746f681531bca07241a48df90166043401a80dd065e0ca46fa8def071e0f841528405031613a42c88dfb0d6a132202ed55d1bda054c6f281c9069237e4059861f09e201743c18df12b9a22ac1c789d71be91e0e02e80dd069237e4aae8ded0c3e054c6f281c9021a02e418e83211bde37d411295a507c20e3c4508559115a37fc3e487a90e5a062a02ec3491bf255746f6861f02a6379405c88a500ba57343fb8df1053f0e3cac88df480bb0d246fc84f12aba37b430f81531bca0724043806101661e243c59053106622ac14f8df10f06017469c8019000e12440a1889e853f054c6f2955d1bda37cc1a48df909e20724059808700c21e24829861f053e4e346f548ab869237e427881531bca072405980872aba37b430f9078914b0d246fc84f12aba37b430f81531bca072404380b3071641e43fbc3491bf2054c6f2810d004e00b405c80e1239a037c6fe84f909ea37fc4558dfa8fdb13e42eb47bf89de5672202c1531bca021c0e4810d016641dc0b280610f12111486f87a9238a0f848ae819b080a106410b8de886931efc1a486371bd90d260a98de5006a0d240e88dff0a06466a1a4c1531bca0d241c78df501661efc30d893d13ae0e2c05c8df30fda477c6f847ed82a637941a48df3071e37d4aa88d390f7e186c059810d006a57343f685050fee10b46f4816b28be402445247f78f7e02cc49e861b02a637941a4838f1bea275c1c580b9082d1fb605995cd127a1efc30d8d531bde054c6f28349071e37d44eb838b0fee55943f68087083255ba3fbc7bf0c6a38041a4838b006a00cc05c86bf1bfa468c2a784172b2653b23f6d5cd2aca0cfc00887f70fd9275e19083271be237bcae68d52927b571c1a4838b02a6379401980b9127a05acae98df31bd238044eb8ded071e1fbe3f78df4927b02d405e84df0f7e186c0a98de50166043401a84970ab20524804945f1bda190cae98e0092430e3c464c7351be9229645281489087054c6f28027005a02e442148bda0121dbc03d4843a38604246fa9113071e37b23dfc0350f7e12623f7c42d22d11efe1a4838b02a63794059810d004200cc06e80cb09be140c27e84f7051637fc6fd8dfd1bda074404591cd071e37d46f987ef105a059404087bf1a7205ac6f447ef806a156424d434982a63794059810d006a0d2426f850309fa13dc6ff8dfb1bfa074404591cd2162156424d83490a0637fc0a98de509be074427b8dfd239a02cc27e8dfb011601843c490530c3618dc13e8dec8693571c1a48df10fde37f401a84970a9e156424c81531bca04342b88dff03a2053c804884302d637a4963852e9087573430d81531bca02cca2f8ded0c7a190c0918e011bce13cc49043498fde37f401a8497004e00b405c834902122324ad147ef806a125cad091cd006a126430d84970a9e15640a98de5016604340e884e52162021c9da8de71bda048c31e479d8f3a01e23ead48f0f3b001c13c434982a63794086803506920c7c190831d1bda37d46f784970932156430d936506b31e7436b434982a63794059810d006a009c01680b901be019c07081051a7237a40b581c320ee021c6f38123024a401a161d5c31bd90a963d587cb044a05d61c7827882a737cc0bd817502a638041948def01920c8c6f8832f1bea37cc08e8de707c2573405c82a71bd61f5420c841b043637a20a9c17502a637c418e831f1bde37b415287c90586186c4d042c3854a1f240ba81531be20c7c6f6831d1bde0894aa9817502a637c408e8321023e1a2c06e8035093e406c92342a5823a) (q (ReplayFast.packedGroup 6 0x15bc2bd839a8563088418595cd004e02e413d906b0ed243bc0b2816b2b2e37941cf815d1bea15640e280668533009caa08dff00ba47dc6f24293a5ea379a0c5c10703031b3427d853482a7115c229414f804e02e42ac80bf82ee057205ac681060901ae0e392fc80bb37a469c816b00ba232405a80bd00d602ce73e8dec80bb02cc05c805d064644c2059c027005e007c01880931bf613a46fc8631270501766f48d391be2017426f80b901be02cc6f68735080e37d420d8d3902d602d405f95631bd618cca758fbb26b902ce73d88c880bb0cb41978ded1cf637d2013c035069237e402e8de7004e137c27784e9063e37fa013c05d1bce054c6f280b3021a009c01680b9031637fc14c814f03023804213850701be0a4c6fe92c7227e040c6f48df11a7205ac3c74293829e062c6ff81811c02109c1ac8299069237e40a98de5016604341498de90386393c41682b11a710a4e0a781811c02109c0c58dff06b20a641498ded069237e40a98de500c202cc013802d2aa25134abd8d391be2443c19288311066414c3b987d5027e01f2192c3491bf255ec0c08e01031637fc14c850700ba379c01a949b063f171c6fd4181829e062c6ff802700ba379c0c08df1227e37f41a48df9052637b430f83590532054c6f280b300ce070c6f49551112106061a48df9052637b430f818b1bfe053c1ac829902a637940598027005a019c0e18de92aa248cc69c95671bf9053e14c82931bda0d246fc81531bca02cc18f814f064a380430f827f1bea0c841938df11bde40544d08dfd0fa220cc982954f1bf63f6c6fb414f81ba0a641498ded031637fc1a48df902a6379408680b1239a57346fe8df110860c8c18e814f1c0237bc3cf861f03010c9614c82931bda054c6f280b3021a0cbc1948df51bde073c1c7911e863f0a641498ded031637fc02e8de702a63794059810d0b3e37ec045831f064a38041978df5039e4422192c31f00ba379c0c58dff0b3e37ec2c88299052637b41a48df902a63794059861f04fe44546fa865d064e37ba18fc0dd0532062c6ff81531bca043405891cd2b9a37f46f8884306460c740a78e011bde1e6441f84b685330a4c6f6818b1bfe0d246fc80b90ab20a648e695cd06b237f46f880dd10860c8c18e85d71c0237bc30f86d71d5a12da14cc3491bf2054c6f28559052637b40c58dff00ba379c0868027005a0a640e181cf028a37a46fa95510e6a34e43968e011bf6187c228831f246637f4ab388931be220bc977842f20124f64adb8df2863f032406e8ff5081e063c6d14299852637b41a48df9053237d418f8321064e0cbc6f88def1c020224112917a863f0c94213831f1c010c960a98de5064a050c1c582991bea0d246fc80610166425c3b683ad052637b402e8de702a6379403080b30066354c84e8def044221bc9498deb25d20b5420c90491be10eb6241807d2b8d0c9614c8df5031637fc192959885330d246fc81531bca0a4c6f6806101660e3c14c83251c02109c84b876d0f960eb4241855d0f3a46ec6f543ad81660a4c83c8dec864b0a4c6f683491bf202cc30f9079063f0d246fc82931bda187c345818b1bfe01746f380350112022c4e18def1bf613fc2cf84c90ce2376214cc2931bda062c6ff805d1bce0d246fc803501ba0a64044808b1bde37ec194859f09923804338861f1bb2270a14cc2931bda054c6f280610166425c3e582991c020ca488b8dee85330d246fc80b30c3e09f2149c18b1bfe0a4c1928def065a380404480b3063e37c4ae681531bca01841958df5039e1e2c42384b7212e41f406e810d01720eb46f48583105a225ca6682991a71160e2ac85d6896f01746f383491bf216442cf88bf1bf50eb614983251bde0224059831f1be257340a98de500c20cac6fa81cf0f16211c1968e0101ba062c6ff805d1bce0d246fc83ad0ab21cb47fa8dfb0b2222fa1d6c293063e37c4ae681531bca0cac6fa81cf064a37bc044832d01ba03240c58dff00ba379c059810d017220b40b285bf031e086c46c85d68527062c6ff805d1bce049409181531bca02cc086803306b20a4c1d68e010c76109c145838b2162073c46443ad896e0a7469c834921f637e2149c4b7069237e414986411c010a4e0a98de5075a050425b8509031637fc1ac805d1bce049409183491bf201840598027005a00cc05c863b084e141c145883d01be1da439a870b288a0ecc6f58293053244bc08543adab9e0d246fc81531bca12dc0c58dff06b202cc08680330c8a160c0e181cf1bd237d439a83ad0196062c6ff805d1bce0494091803301721ccc378862d05162384ada821a875b0d246fc87351c02009c01683ac8e5b13fc9e44645831637fc02e8de7006a022c6fd862189fe171e2cf84c08b07018483b878b21d60e2c41980090516186c44944b7831637fc1ac805d1bce054c6f280b3006a009c01680b91bfa48cc27c8de901be070c0818d3902d612dc2ac85d70b3e37ec04590eb008601046fb8d911bd512de0c58dff00ba379c1a48df902a63794059810d105a1e1404584a31bf637dc2cf8fda86b3009c01680b901c2473406f84f91bf90aae949874526ad062e0c5829faaba37b20c5c18b1be20d246fc82ab1c02187c1ac81531bca02e425b87f707160a7a1acc3491bf2054c6f2810d063a0c846f78df5071e0d648ca44b78692) (ReplayFast.packedGroup 6 0xb0c3b48007001204146f481091bfa05042ac80e12aa234e42bc85751bf237fc25284e3038e01f40338165062e37cc1c68df4801305041db8df1069237b418581410ab200243b4882920d6053c0f9840504f6006424641f38282156400487691052053c6f883491bda0c2caa8800720d6009c6fe810b09c6122400c82790716454c6f9414f80121da46f883491bda0c2c0a085592aa234e42528dfd080a15d40a78dfe8013009c05c80092aae056a004cdf1069237b40a08559071600242ba8dfe80130c2caa88d39000e13bc03381c71bd24b1cabd83ad0faa002490487d080cf001c07095511a72017c03384051bfa12940f94349804e02e4aab888f02b507ce88780030759053e2778829000e0384aa88d3900be123c24884a500264b1c1a4883c8283009c05c814e800f05046fc8359000e140c2138dfe800f05046fc95ad2aba37b41ac80071bca073c6fa80b90392379c047806d03a237fc8e08e01096e37f435f92b31bde0c2cae685830ee21fc48808df3054e37aa003c57b096e37f40f981411bf201b4ad6955d1bda0c2caa88d39004e02e40b1838b0b061da4835911704f209f46f780070c360244a60918d01be37ec6fb8329074238022c1c57b096e37f40a08df92aa234e4298923f1bed15ee1ac81411bf215ec6f281d12b4115ee0a083b78af237e21acc4b71bfa07cc0a08df92b5a55746f6830b2aa234e4ae683591bee010c25390ff20be022c30d927d1bf50d660a08df908ae15ec6f78091096e37f40a08df900da56b405c835909324acc06f84971bea0ca41db4359896e37f40f981411bf256b4aae8ded2b9a141427e8e011bf61afc04585830936186c1ac95651be9160ead6955d1bda0c2cae695511a72017c0f981411bf213f46fd808b0f1621ac25b8dfd0a0a380435f904705aa03742bd8def0d32196c2b6857728ad15ee25b8dfd03e605046fc95ad2aba37b418595511a72573402f80891aa64c2484b861b10c61db42988df708ae49f49c08dfb1c02197435f86988a63010c253957e896f05048ce8df888c7070c6f4435983e656b4aae8ded0616554469c95cd00be009c05c909d20f2001c1c5838f113e0d646f241f389be05046fc806d0172574c70081f31bfe13942758dfd1bf6420493e86a90a6907ceae98e01028237e42b8817b8c624baa0a0c0270172050405e84b703e615640a7d55702b9050601380b90b0605041c5814f1bca058c0ad857502ee0d246ff414f8b0605042318df50172070c6f48df302fe258209fc38b004e02e40b2813f2b2905062c1814f1bfa554469c95ad2b9a55746f6830b080a05ec700874f094637dc13e87d110d6171c0a090931bf613d482785310cb647720a0c165004e02e42ac81410af5171eaae8ded029e37f420295511a7256b4185827d20d61da43e8886b1066160cae6817b1c021d3c2518df7004e02e48fa80751bd60024aaa84911bd2156405f8de503a237fc8ad86bd0d35160eaae8ded029e37f420295ad0616554469c95cd004e02e425b81f30ab2058c0ae838b02ca55b2202c61f0b0507ce20284ef03e637fa202c14f1bfa56b4aae8ded06165734202858283e7053c0f944b7829e37f425b858382f6380225bc4b70c36554469c95ad2aba37b46f2814f1bfa0c2cae680b9121613c420280291aa6157c6f78dff09f23fb49598804896f3794ad6955d1bda0c2caa88d392b9a017c25b8e010c3e13c420289c3213a41e441e80070286396a25bc14f02f637f20a7c47b2b5a55746f6830b2aa234e4ae680b92ace053c25284e31c0212dc6f780910652037c0348de50b06232c2dec05f107a425c87f910f0ed21f2c003807d028609e22c1c1cf0b7a37d225bd55d1bda554469c95ad2ace380423d814f004e12dc6fa832f0b0616f46f291eb011e379c0e681c11bfe4b446f445bd83a256722c1d55d1bda089404484e32aa234e425295ad0616573402f8027017220f484b910f0ed21f2c2ac807d04f205940a1857a896f55746f682250112138caa88d39094a56b418595cd00be009c05c84b7107a425c88787690f96156403e827902ca0e3c2bdc15d1bc912de27195511a721294ad6955d1bda0c2cae680270172073c6f2846304f21f448358769291e01f4004816502ba15649044463839e37941c5955e884f37cc7f381d11bc9101e02184a723050eb6252957e874314242538eb123061134abf868d0ed2208425a439bab2e37a21acc16502b508a6187909682e7138c2509174829f37e46f6814f1bd605cc70095672b8d053e1858065239a137c01380b92ad6380428085071bf637fc045845120f6053c3c4883d212e414c3b49095091241541c5879d2375053e01380b9038e07446f48de52aa2053c69c949b106220cc829877300fa1e740b2822882e70c2c19885011bf6141c6ff907b0116473426f80dd017205cc69c80410b7a43fc1a4c1c71bd10ac60b583a0853336346ff42298716056a0c0c5ef0c3105eead58df11be6060414d8ded054e040c69c8deb00820c2c064818b1bd2573436684fb004e02e438f8299063e37e415882290c3601e435d86590ed2196c2f790b902f64a8c6f28def20e25614192c08b1bf50c7e3188fdf08a61aec32c84630cfe1862114c71f0616573401380b90562186c24186bb0cb217bc0bd8de502d641c4877800f045105ee0bd815d02b6)))) (q (q (ReplayFast.packedGroup 6 0xde61f58367294e0eec864843e86b32bdc2da8cdc86a3024c27f92ec86933bbc74d81691b910c9653d85b114cd0b0e2d88a7485630784958429f83c240aa14cc6e70dde0eca149c29708790a3e15c84831f0109fe2fa85ef0cb109ee042830905b2411a13cc5e31ce108ce33e89cd08ba19ca114c363048e21b415c88e903460de20bad14b06e9053634686c082831a2ca4a413f87e60e1a085c46b28a10316340881705fa1a2c99e40bda752060a05cc269070d02de48c89a4816713940e9883c80fb0cbc978407181e208a2033c1a7220d01761f78442804f1664896401983be50ba007c0f323d900261f594a8800f0164a0a4005853e37cc002830b055a37c2002c007001e009c6fc8005258e551427295a0800b003caa8805d000e042c00c8dfb1bd2009c6fc80091bca34e40388ded000a1da43cb906b1ffe49f42ac861b2b16225a00cc0091bca554427684eb003100166f480711bda00246f295511a7205ac02e80070216019c00780271bf2038403a827f000a37dc7f0850b0c361564a2f9009112d01c6ac780091bca554469c816b00ba37c4033800701c2032405c90ef0ee21fc40388def0f5e459c6fa407180ce003c0138df90c6e3eea02ec00f017a00246f2800701c20324aa88d390172042408288111bfa37a470084e500ba05ac6ff8ded0e6a39f46fa4067801e0e2c0338ded00e213946ff80271bf215c4aa240718012379400395511a7237f496381091bd222546f840678716009c6fc80bd0012379400380e12aa234e4ab18deb00ba37f49638de902d643bc3b48797029a156488c405d804e37e427284e71bfe3804321929a804f00246f280072aa2138c27884ef1bfa4b1c00cce0100ba37fa007c0711bda00640048de5000e0324aa88d390172003c0b58df31bd20e7446d400f8012379403e846300fa00246f281d11bfe00640388ded001e019c01383a3016637e400392c72aa234e4ab09598816700246f281d11bfe07246f3929b246a18f2013c00700fa00246f281c91bce00640388ded001e019c6f880e10192554469c8027017202cc6f791672b1d02ce97a820f252501f600c80711bda003c00380e12aa2570469c400f8012379400380e10192554469c80270172022404380b70006003c6f78de700ea08cc97a876910de369c3cb8681028e4d84a4b918880e300640048de52aa234e401381411bd602cc3b787b71be601c420c842d1bd2070c70490710336021c1494071aaa234e405c81411bd6088400380e101920064059876920d609e41c580c500e237c48b38def04f600246f2807d25264f040e48de6818b00246f281411bd60884059876920d609e46f98019000e0384aa88d3900be05ac09f8de9107a10b406240b3828237ac11095511a72010400c80091bca001c07080cb00ea01e40b58df31bd24b1c0828531075a37c46fb8df9016648fc7ef85590c364e5c95f93b482830a9c6f940c58112021c0088def1bce1e5413c40b3800e00246f281c31bd24b1c0e88dff2aa234e425388ed1bed01f60048de5000e0384aa88d390112021c05b8def1bce1e548314071803200246f2800701c2554469c81051bd2070c8318df3071610ac0338089010e55c2033c0091bca001c0828de9038604246fe80e10196554469c805f107a227c3b48005008601f44168df7094a0d4200cc0091bca001c07095511a7237d40e780191be204146f4816b016656c400cc00701c2554469c805f001237946fa81cf018a425c3e5907d107a1ec43b48019019609fc6fb80671bda0e3c73e90790faa05d40a0861b00e200541d693651bf215648c64067aaa234e4add8019001237946fa81cf2aa234e402f800701c2031441e876904fe37dc01380b9113e565c6f48df3051e019c6f5427faaa234e40218298818b00646fa80091bca001c06280270112022c00180111bde37ec13f8deb045a52946fb82990ed241ac0ba95631bd90a6600380e12aa234e401380b90a6201d4963839a84ff022c6fd800f001237946fa800704fe37a4aae8ded071e15743e6906b20121da49b2912f0ab255d213fd5511a72021c6f380030012379401380b902d6562486d401980320a7a033c0070196019a0a7c14720c243ba0a0c0091bca073c00395511a72009c05c8dfd258e04246f48df121ea106c6f395891c11019e897949d1bf100660048de51bea073c00380e12aa234e473e838b001237946fa81cf000e038406595511a7205ac6f492c7020a37c400c80671bee48fc6fc84a50b7a000c00891f3291d019e0218531094e43fc3b4801120d609e200cd5511a72001c0048de502d637a41398df5039e038401380b90ab21c4445a827f0772379c30d86ef205600642b8934c8033554469c8007258e00246f280e11bf249cc25285bd0b3e0c92004c00701c2554469c805f004e02e40a08559001204240828dfd1bd20064414814f00ce565c1588df31bda0e7c2bc8df51bf2071418b84a511a5053e003959b0011019e0a78ded003241ac033838b222e37bc4328007001204146f481091bfa05042ac80e12aa234e49748deb23ea1574acd80bb063237d470087351bfe07ce2ed85c4829f223c033c009058605041db80191052001c00481051bd204246fe81410ab20384aa88d39004e12942718d4b2936123c7008dfb0c361b3c6f783110f0a071c14c40198012) (q (ReplayFast.packedGroup 6 0xe24117929703363a6c1b980291e92444c6e4803f01d605b403a876b20b204c408781111dde3cc40348e5b253a36342ac8faf244a4a7ca528fa71f4213bc25190f48053444c1f9838306d60e240cd8e9b06e6372402f803f218a3bbc1a4810f02621e343c9876f00ea01ec10e80af01c600a47c68e4125d20a340468f831ee644549b350c5a52e43140bb9418a18b0fcc1c1836b252e3a6c86281652211431694b8e6f00d23a6c7988111010e00fc02f83f307060dac1c4822f03360dcc098878d218a038c0768e411f1a015c14692e900723dcc7c1911588924c5a862ce9b06e600fc0cd8f3102224314098511387e644461548388a21f043c073804502621e343c887970ef2026416c8f8312ea53b47b9921f1f3544260b6910182b6075c7a450fd81120c2484b50fb821214d287ad1bd008644723d7ce5f081a0eec3d750ef877a4a5a86dc6ef0a8e15249b3813ea19b08fc86350c98bc64d2a861c2c70bfa50ea838c501098541863c18646a08714ec2dd939c847b17f411e48919122107a75cceb92085201e1fc88071af93ae675c9071132a4182840c5b32101418e2d790629d733ae41fa83f1154142f6357922ca1630764a8950719d720fc41fa90711541424e9f680390bfa4d52838c58920e141e6a43841ea0e341c483c8eb907ea42062d585b115cd41ee2d88aeca0f316cc838ceb907ea41c453885af142d41c61fa8eb9025a2bdc831c5ad15d1418675c83f5157d417e8da949520ab1404260504f84a2097c01c433981e20ce4a7e8202957754a455d5049aa5231042d98abaa087161c1fa8f409d730fd47f04b078b6216d45834d7d87f2538244acf191e0a3c5475c88951af940ce37686469fc3152c3918fe0a05f172c2f587090e76077c34d5027a9a6155a18bd4d329bd0c4e18b83131ec9287650e8c93160a07bc53b4a4f94f2293c0fa8a1ea0373eec145832d2929405e184910aa02b077c9105003a69a3ff62ba922325013f9e2a58fe18b9645cc2f5870924ba488c2c2934d0d5e399a7eec6a122e53f3e37486ef28cd3ece08f95bc832f048c0cb4f8f8b5616b4652406d8b12125c2818fcf0dd201b439f4ee580b2155a1c6c51d071901b62c48fff092e140c92e80db0196037424d8fcf0dd21bbc0368de126ae1c8c2ab8f8f08ee3b927c7c0db01ba03449f684169dcb11e402a8059082e50c41cc83a5037608640c14d998382366249ec5f512793b5e1f790329d8f0224a8347dd89ce1f72351c67d0d45390e0198e429b2b072c6ca493389d224ca761c4cb2b651b4e08486d29d67138caeb469987521a62246c743091902e61f880b88f03075c3c040bf83ae02fa758c3d52a610e061e18380846308c4a6b4ead81c6539a1a9c35322913a8e01e95049cfb0674a4c4e7b8cfa524a718c6851c6129263848a489ce30214a6c4e5b83ba066272cc74b260d17262a585c89c9f0dbc9fb46a58cfa1a921a1c685068536d637b8ee48e071c0c6da4e438042400a718c3ed28212ef61b68bbc9c13115caa44d4f9a9e504a702c0f92475380607c8ea28563167c1584d9981ca36626ffc1c929f137f6104843c9bf70b64a7d4df987ea507a6fbc05908b211e24fec3290cde494218cc31913f937d60e9902695af4f4c7d34a4d935e1d3c4024a1d943a07c40fc8ad6943b28745264df386661a4c3614df1a5f63ee26f7c6851fad37b61fc8da29bd7458c35d4de98786225a6f3c3ef06aa083c22348978e8a225a6f2c6a711c1369e2e791fa97971c7c7a4474787ea1d1a5d8cbb11795368e1b28eb69b134b3c38b4d67851238c26afd4711aa722147de496588b225926a5c68707da0d2c72c4d418dde0db40c8943c9a431bd469080d29a7314747d94d2188d64104a3b88ae97bf091c9df4bc39f0a390c16c8f8e8da713ec3694acd8246448a53dc7c90eee542c8a14a67a1fa056a4fec4f10c3e43324ebc5cf0d6637824e3c5c9097a037c4b0c5cd280124f6357922d0cf61a044ba49218e1650222fcc5f50bf20b4a48cc11f06e1242e04490bc8f2b1e547028e0691b7041410d48d3aa66482a0b7c14302dd232e5a585b1168923268718e24916b3cdc768816b1b4122b615988ab86560a2a452c22529a90f061f983c0914344d40c148978f5e1cea448d02f072520461088810830319fc0c0488f86ca229a435c24710ea1fd49e18606908f50d40da48438aea5072408c355088d1fde2718e4e8fdf070c0ff46d18da21b2c39347d58aea53723e8c363138d1f36082949e8f7f512caa392588f5f1d14220843f289a1ce23cfc06d27f11e760c8819703c216823cac0951c0a3b1c16e8ed68f0b025416c8f5a8f07482c24b474f86564722367c0c91d851aa635088e08d3745dc39d469983c60cac20b467189d64b0a322c3ad09c64f2a321c1d92ab20862066c0c3019a0862320c2b9229905561e482850816055231ec66126320f8a31dc36727764dc2135c3f104d64fa20b7c12d02de4adc81446378d42171e38487430e71171633c850126f916f65f185b117bd160e6dc8f8d094e3e222bdc3d528c912de0f38804891f1464360448d8d421ce2231c3f903de4b2a22ec3f127d110ae1f59274877f0d9c1df8384884f1bdc68186f51a2a192c68986dd0e3622c443a8605080b11ac46843b787ea06da1d0c367077e410a1cdc3f104ba54221c6c51719b9) (ReplayFast.packedGroup 6 0x21d4443935109a24d02188c22506220b023f5ce7d287201ea34cc6810bfa0b1c33a464383a251ba2c0d5391b8115fe1f893308a1f25d482683b0857f2c1c57885b319dd0a362809488843b154c09341879d6648e490c413b810e44ca09bc0ed00be0c3c278889e8157031c06d8534814b3c0c38a4069a08249348a640638bf612fc33d40299cee001200ece9b06e600a400e92231e620444034872307e20fac031838b24d602947208045034604dc098878d0f4e41ac09d89b70d3202ac7c1413b834604447cd91c51f064b9c1949376826f488c79881a302ca04dc7a4816d0552372209bd2231e62075c7fd86cf0426372497380e1020a3e0c7c68d951bf63e6c3bc86990f9602ae88b8f7280c701a41f583f10e4600a400e92231e620dcc74d80ab006600d408f8385014a39040318165026e078ca5d87d522f104de0b292231e62068c022811102761eac3c881368277488c7988f9b238a3e0c97383290e7a1ce42c094dc80c7068c022811102621e343d380631f1a4ba409d8f8303c647147cd40638346044402281310f221e343d380e7043a0b647c1897525ce21bc1948f731f363ec403181cb1b0a13cc27693791f5e3eb42c894ac815701a41f58029003a488c7988e9b015606740d18f491c82075c07c8218815701a41f58723003a00a40c381650156018c48088fd11f63dcc1fc86991f35061e0ad815f03c6544a055c06907d60fc474d8029003a488c798811106e602ac1c280a51c82011415f8131043a1e343c887a7051a03640df81e325ce061c7cd83e11f050a360b1813b1f1a0b647c1822d25ce21bc1948f9b1f62072c6c284f309e23ebc2bf8fa682774ba47c191c525763e6a055c06907d60fc474d8029003a488c798811106e60dfc1b48f5d009604c43c687930f4e1dbc0558e4120ea3724a918f8d283e3e0c8e28f9b03c64aea055ce9b06e600a400e92231e6204447ae804b02621e443bc806907e20afc09d821c80d33a6c014801d24463cc4034837320720e241c18e6f06d602ac7c690a725d20a347208f831ee601140d1822500c6143c22493668a1f044404387530eaa1eac3c991c502623e6c0b2838f83c6056a15fc0e501c63d248698dc881570e2412e80aa843b04440d191b2815740e41c1836b003a02ac7cd81e302b6059437486ef07123a6c01492231e6204441b980a529da39047c180450346039c16c91b281570e0c1b5838920723a6c014801d24463cc4088808706e60c340e59331014a390402281a301ce36547c1897525ce3dcc06c832900c6056c7d8816502621e343d3883d248606242788fad0b223f8c7d3401d843a00741c4825d0149007600e8f8d043a02ac777802907e20fac8b788d520ea3d7493580211b920d248918f31057e190c7cd42bfaa461da485c80ed0a1e3dcc4ba8f8304460b5c15f401d843a02340558029214e0e241c2926b0e460fc41f588d50dd2007497282eb8e72513439d421d815600a474d8e41043a3d741c4838524d60fc41f5836b06d2448c79881a305d63e34a0f8f8305b62a0c5428a8707f24b947cd42eb9d3639040558029043a0e141b591231e62068c37486ef07120fac1f8926b1eba3bbc1b982dd221e2a0c5428a870fd60fe40ec8f9a843b097474d80ab1dde08747c692e9051a3e0c7b982eb071e36047cd438f83b210bc1909479082d0bae1508348843b3a6c7208045010a02ac777802906e6039c10e822d12ea4b9c43783291ee6032406c83071f363ec40e7838f05d63cc40d18a4502ca0852522c10f232e41b2175c0ab1d363bbc0878029244206541c183eb0fd641dc27684f3215108767208e9b015600a41b98f8305d6068c798912303aa048c1c183eb0fd608747c182d91d36039c3bc837301560bac0d18f310052448c09181d5032a049401a80211dde01845228fa7217e417487e81d11f5e167c7d6922b1f42184423c505d87060fac39280351dde1bc4385905ca17f13bc27490a99f5e167c7d6505d9f06018482e8f9b039e560c27884ef1f621cbc7d7505d882e0cbc39980dd0cea130c2d04a458246049401a8a45242e140c8034a459ffe49f473385f5216508763b68a45043a3722522c1d501fe05f410947eb82ca42fc1a442eb85b2039c74d80451dde043c04c87790f2204c40b2951b069102ae74d8eef021e0dcc7a48167038602ac1758e4082773d741c2914305b60da47c6941f1f0502ae52283eb07e23d24014837320ea37240528f5d070a49ac1b480ab0192031c07d82cb082e3e347c18f9b08361faa055ca4507e200a405540a58052015c09d80a4948b3a6c7778f4900520dcc1c48a451c82015c09d825d014929160e18167021e0bae02281a701ca04c43c887790f6a46b209dc02901f23d2474d80f71b9205b401f80fb1f1a03841b9813b1dde488c7988111033a0704098905d0f26106420d876f1f3642a434c8f728277032406380e101f63e3407c8f491d3603dc6e4803f02da43141f5813b03060bac5078a4503ea294a862c1c31d36043c1b9903907064884798819d20ba106420d84171f350bae07c80f71e923a6c0878dc902da00fc07d8f8d01c2032c06380c906e60bac7c1808906124314798819d02621e4c3b7821ca18b017c0c88035218a1da403d50c583861e5c41e94630ab2120424b8fa680f700fc075816d00e900a61f9838306d6))) (q (ReplayFast.packedGroup 6 0x11ac94fd29f11972e749cc88caa54b32bc2d88cc4973b2e8c2d88b9ca49b0fd42ab9199248237dc0de93d90436255408280b49973150c3858ce70aae11ac3b392850d5e17d49f3924c996f339c3b3c0d3197e16ac65b432ba54a32f20bfc72b0ece05fc2a28ba10656339c9cc93b086571cac0bf85450ece19642a3854906560fd49f280a31f860a0e1fa93e501461b9c827828327264bdc16382f1197206dc44c8dbf82fa0aca65cd4170e7e1a2c673871b116e36fc65c52a986c64efa0bfc72b065619640bf85570e0e533c8cc84790042016402d805506e24a0437886290c5a081439f82b306422a120bfc5570e0e05fa94fcc3b174e449c3e852858e3622c443a93511971449e8938ba697e3155c1fa8bf127ad05fea67817f25022fc602c84788ecf30d46648cc718de2fc43b38ba4a5033dfc34d80190e750cae19592598a86163a926c73f0e6e505c3918269219d0cae39583df0aae163c38494cf24ea0cac39187370d361cec0f1924c8657163c384855724b24a04134841701920cac19080d505654a060a9873ea4eb016c23c5259a37216142c7472ba1de1caa7f2d41d29911cae86d872b24b2155c902836906d649d47f2527b818e48527f2c3f30af6098c9208fe524ba031c83993e4a4eb1cac758925987e6436c2ab858f0e12491c8dc924d82a616128dcd41929913f961f991fb205a4974815472b87e609a47f290db21de155c34d84170e56032406e91b90b1248142bd923f0dda41da8dcc55707e6163c867821b28323dfc2c280591c121e7c80350618dd61bbc8304925a7322492893c24716a109a60ef912684af54ec1348257250a26625a6c0db0d752926a41841f169a10722e3ca490b8d44a61aa9128936f46e46524999933226da6c0c9991b0142ae4cc90aa91fb266447e45539332154a849c9992125436e4cc90da85d72664175504f9332413a6a0c9991a81271e4cc89c6912f266444b4ebd93323af2135c99904d511764cc845c86a326641a84537933214da31dc9990c75171e4cc85c6800f2664003524593324aa2920c999294901f64cc807ca47326649fe45f3933217ca894c999225148d64cc94fea46726649c2522b9332536a90fc999289541fe4cc907ea42f26649ff520d93324962904c9992899378e4cc8de28b9326642e451fb933250528fbc99926a547d64cc9406a3e726649f951ef93324fc28f6c99927d147ae4cc93ec9cb3266472c51e393324d9a8f0c9992691477e4cc92eea3bb266492051cd933248ca8e0c99923813f664cc8fd881bf266406f4039933200e27e1c9991f8547164438880a3870a8c36d51bb8bf648328dcc5ad196946ce38f8eeca35b0c9c24651a39ffe191a8d0c74324fd400e3849002a3370fcc93f5197830a17aa8cac2b90c7937a63858de8a31f0d946be83f90eca40c420f8117034206243d385b68ecf0fe437c87670ebe4b2c5a6c185066a07a41db8b4ca31b1ba43768369091a21bc73d4de5997e37945f7518b85a654041938738a3131d0c3f351838bea51228bdc3f9234137a64cc840d1bd145e611f857aa2ef0ae47db516f864e08ec8b794eca26347648988e7aa2eb0fac3d7c9990e161eba8b7c6e72816166c8f051698bea459e35782891bb145762d88cb4a2a717d4357867aa1171c1c357908b2179453623b8556a2974cfc2ab5149815a4cfc02b8180a28f508407d835c95bf26642a994ab00712a7654e824715bd44fe31f86f0a26716c4654463f933218fa400c99927150e4e400861f072544c62fd94ac82830ad40a0512f8d5e4d5a896c40d01ad447e3408726a23b1c043a094010d3544662fa86af0cea1c849ab5115a86606f20a7c0ed029d3fe67fc871497a72f4c0ae4db78bd236da773d291037916062c08ee6a227112c238510f886e0e1a884cd8f1b96176c6e445619aae35fc6a38dc31b8e15846e550f98cfe1c9a87ac1851af9434e34691caa1a3138c24450c5898216440c450bf847e11ac854c437027d3f1e3438fd68b2b133493d401b8b2a006a4f4c3f9285a3ef2058c0b100ed26960e381fe92d30fcc487c5570dde0e0a3f3c68528a910ae2fa86af1bb108a6439887d215e1f9c3fd8228816f15147e3402b87b20fac4f4842b120e40e4377836b047e16342c4802b26ce52144d280b712d21c5471c890e92d31bdc37c89689c7322c443a8f430c19243e2d9890e80570f642bf842b04c638e42c6802b1e81386e2e7855a805710ac13183d90afe38e42c483eb207200ac37b86f9155900ae215826307b215fc71c802b047e241c70d90a8a157512c44b481187b22042854cf0b0e2a51744db50778522545282ec6730cf20ca4a794ffb864e3f3a73bce771862146461c4e778a2a14746244e6f8b6230c271cc3eb07a240e42c4916b041a06f4450d29d1141389e1e8857e9c370da44f447bf8faa52ec712468f8d1e144436045c78f7e512c2e34dfb899e222a6d6c1e726ad36566ca81a3033e39ca6cac005033a389a6c0c08f1b5928062738a0099df1afc07a90aa960f2c1c72080f51c712c1e07380e91f192a1e27e950f1ffd2a166f0841684ef43e40098276950702140458e1a8b37166c27f940a813b1384267852521a20272522c089010a022c71a49b79f86155a480cee708363b8247ec6f10aa7154c2a8803891f7139c35f852a91ab0414217835c913f) (q (ReplayFast.packedGroup 6 0x16494846238ba6037a17cce0b1d960b6c76c42798e8a10bc17540c5818a095e12b84cf099638ea12bcf9f09b238fa062ce411f5a134c7d0402786123d92005c257018a0fbc13c85450a92002c0db85df282e3892005c0c504ae16341f782790a92151424293870aaa151c375852d26461d142c387270832083c10380bf28664ad4207842d085e487c8b18f4f0692009c80c873500161a24839867b00460b2a005c19b05aa028c17c82f10072087c31186251b9a37146bf8dc71b6636e422881c90015189607786251d323a1c7468e9f0cba1f4a311ceed1dc23bcc7658cef1db1009e062858d270e14b48b184df07de4c8c3a285870e4e10640cd8eb50a0a1acc6b9868905aa028c17c82f10072087c31180270ece03b40778f8c8ecf189474c8e791d0e3a747468e9b01161f4c15d8642804f37246e58dc51b8e370c26580271afd1896087803f00f205a48aa46239ae63b847788eef1d963aec76c80f5039a532a13cc70107de1d14393855704f206f402c84792522116c02e8447081a0f4ca9942798aae534c8cc83ef2646161c1078623037609e438087452866173c6c0921f215651644c183c707a61ad4a678371242109e638087451d6a48d48b186b30d6e09e480f87a48c47081c107870107de1d143938df700b244ac0d685a708f24ad422d840d085a0e24a99427984f21cea304c40d2a6a487a242d1150375095e06283ef0e8a1c9c12b84850d11148e1f78de8890b0fbc3a287270a46163c10681bd090a1b9c3728557233201646fb92152522032402e82cb0e6219ea242c3ef041a06dc3a286090a8a1524242460987de08340de87450aae204490a45238e4e150c2ab94e323d2110c243d4a30cca45ca242d4170bbe1cea221d4172a2640aa12bc0c507de1d1439382570dce1c242ab858f041a0edc0de80a305ea37dc23c8443006a1ccc13cd25d282d095e12b80c507de1d143938681090a15142ab82790b1e08340de80a305ea11e4221840d299d121606283ef0e8a1c9c242820d076e06f417a8443088e1044a0b9435006a2fc2242cd5b018a0fbc9918485037606f4a699432890b095c06283ef014611e46f494ce84af03141f787450e4e1a0471383c126d6095a1e0c58f04f3528c8b9850112a9095e06283ef04f206ec0de81d528664aac12b952e84f303141f787450e4e0be492741f78b5a31aa0f5c46b0253408c77a40c5818a1634094894882e316c46354129891e0314195892502e20d8c09481eb0b6229445a281f9048e4a346c941eb9696091c9df8651197d05c61e08b9c8253031432883c1065603143a08587173a3f5c34083f50c1224941c5871f0ece15140b88f4f06c604a40fc85b1133632a46558ca1132e0d8c9df824904861bec34685e30aae4f44235818504f238b482b90790a26148c15d853d0a7e0ff483341719d6a36946f5925c8253268c4d38cb1197e329466086fb0bc64efc346889f047e090c12487a31032220444d81f70c4a188c3618df304e63aa4243848506621f243e582b30ea2425c037812903d605c23b3c9b70b6216ac6514609818a1944062858707820cac49289a90e021d0430489ad0a8a447452485451fae1a043b381852966169c3789533238d1d9e4658766935b0f0419580c5124a26a430489ad149329245a549ad818a0f04380874107ea3f5c34089ad27a2177c2ab93d1299e11e40f0802120552d1e5f785b117d118261b1860894932c7c5a38283144126b638087411d6a36945a6869a93532e8c5c18a2f0506161c5cf49259cde30ca304c335048e45ec9df8bf2878303141e0858707e6163430493d1124a252663585b118d924960c287671cde232e2d88be914a207e440347679866294c5f78cb107f235f47848da28c131c043a08e2504d21a6a141c3f903f24e546d140c5818a26b44d493232a7625241fa8924818b1824062832b0ece29242a285df28861514465854505060fd41db8c7303d2495c1fb889902ee0a62465c71b115e16245f588cb174211ac9c8860328ee50a2524c55711da4a942ab846b1196155c235871b116221d49a880d30c0a178452485b11956459c6544a498e1632fc66082891d1d232e38d88b110ea4d44306823f0e3622ec40f88b11012232c1fa8ba50b622fa46558c31149231aa5d2cc3318da2fbc6608a498d0223c23b3c32b0c1203143b385452886177c2a2828307ea4f423b3c609018a0cac2ab846b0b1e172ca21858f0b961c241418767250a0fd42fa8a490de1182686d80c506561824952855708d61c6c458887522f21832304c55708d60fcc2c78a490b96394409f85e1047e182443c88b70e36510a524d3d10b1e0784395c5cb2555123e65685b1198505fe0c283f720f103160bf870b0e5632e4062848e85071c6c4588ba110d64ec2062c0c50a8a0a0c4658ce68507151c2a4854507ea4f940518fc305061962062c55708d64a7c2ab919908d60fd452485a10ab64f149208185254a1c6c06988b1116e2e7443a88090ec24d445d28c350b6232b465580c5186130d66198cc31982031692982b501892e968998cbe9493155c2358cb714924a146734a4987ea1c2c34085f5217a1bc46fb836f27c9123e61a8cc9198e31bc65e8ba50e3622c445b88bb10121d8440f8a4907ee1cfc345848f194d32e6395832b0b1e150c0bf8cb9280248949e28557249a) (ReplayFast.packedGroup 6 0x4cbc8e545f78df21c5445b876118763efc28e8c58843b162410e8707079e241c1f587130a8634dc376836b06fa124c672907707110df68f18388843b150c383871314ee0fcc2ab91b906fa0a9c10e9343004a124c22c916b08872d44a5185d520550df62a185572a760fcc3838ca5071200d401285f70926116483b916b16a2528c3948442843b150c2ab846b07e646e4a9d871b116221d4404821d26a2183411f91ed00b23dec0de94a327b2255210ec557043a2ff41af85572a760fcc8f991db1bca2e9a10ed53b027e116c8f1837d043a06146078deb06ca326a6f5cc590b56315255bcab7182d29de2a18a770aad37960c28c9b87d235f464d4d37879e49a2698c3eb1a6120061e783eb0dde15242a388009a631a24690c7450e4d33f62358aab1e161be477c8f6294ef11ac231c71b116221d45558f0b15964d447bc8f6914ee118c62e48d991b2174c90f4cef982a16c45ff4a739a362b42507ca0f14e52b0e56185b318b102f61f783d9041a02f2672c89708221cd47c94ccd8e421c8c17e4b0f9a6216c467e4afd9952306256cd0a90aae09bc57e42f385e64a3a563cab9161e2a5c56c8e6d158d18ee31d85b52655332e2d58ae899931bdc37c8c0a998f306464a918f18bd307637c86f518392f668638ea117b11fae2cc87ea9987174492e46cb8e861044103934700ba07843658812998325842e5869a98131bd46044cbf99d616cc5764cbda02a0e0a65dcbd70b622f52652d46504c6329265cc9610a964f147c94ca587e6485a555cca515552ac62798df495572aac2d88ab0996f0d948ca4cb58b6a3d52604c6f70df23022659c5ad0b62345255acab50b66305257ec25b1f8522861ec88a095e332cc57885ad15f932ce2da85af19c932b669b8c1f16fa319c61d8c9c995709942bd4ca98b62300a450c3ef0b1208340de88a1036d329e3448fd497f316d42d78bf8994b16cc65245cd8a8616842d38b470b9a4882652c5b517f5326e5a08c9b057230b2559cab30b66304a637d2ad1a492e9e5d38c5897fb304c2d88bfc961734942d98b0a98770ae47114c37973216c45ca45658a76159261ac7130b1d184630895369863172c9a646ad88261ab4a394b3988ea2ce257accd70b6a2bd25fac5b314e92fce2a3854917492fc62a985a0974b099c12a8038967317b423b8b3883eb17bc9f341ef95aa07bc0fa8a7497432e845d24bed8b6a31e25f5d01f27cd2e9e2d88c42974b2c0c2da8cea974316cc83d4b8387de3bda5a8c5430b0925862a58960847708ec33b4b4fa4ee53942ad4b4980b206f25a3c5450de12ce67e192389657104c06f43a78dde0e9c2c24af99d720c0a575c367073e0e0a572cde303052b8e4d68c8e944315145104ae1a6ea2f1a54ec1e701bd2a2672f850711c10eee1dd9296878b0f148964a5fa28a2f3252ac3c306aa10f231dcaf90b5a2baa0a8c70f05120f240a883bf0c7505461b78150843b063c10e4a4d8b6233d2517c6b90d6e037a510cefd2309283e2d88a5e935b16c463b49a39c9e50221dfc263077d26862a6853692cb028c23c487782ce416a3e5c7cb134121c625f86728da354ec86d46a7830a156a305c3cf0afd181e8d1922c89634c2c16843c1a416401a1bcc7430d4219f45c1848c865726bc4d1880482ff174471281df0ab5002e005865702fd08a62eb869a82ff08a40bf89ad15c905fe114832b16a230ec664817f00161d0c1f78fd524fe32bc66686a7174e449c1bc86d117e90de615c837923520fdc4028ccb06ca0fa40c286fd078232ec2a28e1b0b4e25942ab43c18572179470884b111123d8443b43798bca202c40688710fca220c30588e909a6198a195c17f2922002a114c32b02fe002c3a183c107161c2c354840d07020de43688a0f0b6630cc5a58de5174633042f182470452181a507c00b0e8605fc3858381081a0de440286a915c62a245708a9d13531bd496c43c1801605fc7c7832b078252445a38925132e1d0c1f7927f13522e742d88ebf168926a61b28cb5174615147a18a20878305fc005802b0782265a368c00b11c210343a183ef0da2432a31bc6a10e12150c31b8de129da44c2353c02b078105fe952832b02fe1a9c00589a9124a2e744a485890c9e283a510cb4b26f63302507cb4f1966091c7818fc89353002c3a18def132d25262f18d2082ff1a9c0bf800b129228843a18def141e16d45284949945e4e6452a46a793522524195817f16562ce44cb858900161d0c9a783f317d61c9c38c88b110122d242a2855708d640b4069818517421c1c35389af149a48144769032974330dc6be8bf2969350a45f68d7d1c5206140f49346967346240054b2b80160f04507417f932e059400583c1065605fc9524b1385724bca0bfcb9f0e8637bc0bf9399173905fe3848b3916262d2c59581f90b5605fc5a44b9f82ca163a0bfc5cb0bd605fc39d43c18e860fcc8cd87e70782163c2a1855729a6110c8f44b83a2de44c2005c00b132d05be0f8816e8f5f0fac72f8d9b0f5d2d361ec898095bb477417d4a49aa061ce24dbc5430a6d26b62d98cc4932f265c4d4c5b50b6632924d1c1e7210a105a4cbcadd0b622b6a465c5cb20050df61be826304a63f0c4cc812724890d361a0834d01bd220657285af19751f4e38386af0e7d1e960eb81608f47032c06d82128ecf0e8c1594625837a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c60b2942b02e231cc72a8e2d0d2231ee7ec8ad88d2350ac93b846b1736061437c8715116220243fa88b7186e16c47508c250d2221b459d4b9b8a8a500c2ad46918ec220e416a8aad18fa147425686c10d8e1a4470549ad8df21c544588875135a31b464793ab18e926b64d686f925b23be485f8e4c969f17b4a1585451c5a49dc5a3847700da00e411a8ddc95a3281c2da8a228217042ca324ac592d254ec23a8de4955b0fd43414a4b86c24b7a00dc01b1556006c61a811b143b42ec7e049dd861a51ba00dc01b13ba292c50e8e2907192a862258644949730d400d811b1ef528c680f8e5093bb006c467cc93080b16c463d438d958a16cc62e404f98ba16c4623401b80361be40278715116e1d841c680b9080a28c4266c2bf132e2e8446790d3029a13342c9c51d16ad006e00d8687071a277461a8eb904ca292c23b847523d90e36202801b186a013c32586f90e2a22dc3b08a0f15420d8415f8997174205344678ddf0b260e32518cacb080b006c683801b0c9610122fbcb9118762c62202c4050df21c5445d881f116220243fa819b186a1564507942915460d941fc8d7d1c523a848148765083a03c402590e70b5621da231c51d0299101661a8c7302371c2471689612946172c0ad8b4e809f194c00dcc35080a02e42fb84631e161be477c92d9009e3f1445888872492179443a85590016283c2368abf1f8a22bc3fe88b110121be41b28d7d1c460af444783970236006a231c5f71f8a22c4404887508c602e461a8e4308d64d445568a0f1bd630ec1fc936316e1283e3848c31283217aa231ca0f1e1609741f88c35027e1ba42314a0f8df21c54458887526a211ac12e8a4a8bef1be45718715116221d49a8846b1c862b2a202ca0f186a28c437c87151176207c4588809080a002c2fb8aad945239b452045f7955a2ccc6f585f7195a1d0c8174aad98760fe481a8b7095273d0c9a84a318df21c544588809080a2e6c5a08c8f0b5630b4644919710d9101637c8715116221d42029350941f283c78586f90e2a22c443a935102523bfa507ca931462283c61a8a9314622ab40fc85b11c52310a556c54315a238b45564bf98a3a33a2518c6f90e2a22c443a93510252002c9d58a31175607e47148b8c8c4717543114a938df21c540058a93172a332463b4a93916221d49d58a928d9f1b3c8ee4aaf97f22aba72cc68d268213343604e4d999230da66ad277154528ce51985b114612dee66a85b11a092b4e5698b7a9c871b442ab4a11942e16c45084df597ea286a683c26515b129863a18dee85870b0c5304cd799ae16c46834ccb989236dc61e4ae799962b9a5f6d023111d07be56a81ef17d909ae1308a4b08ea11dc1354a4b87e2443a094ce5308d6180c0944a19943239345258c8e890f1c8424343a78dd20e9a47dc0f511f507ce27281f2884313fc21044678dd6119a64dc0f31be91fde07587f680570fac0154ad999362356a9d8ad886430c8446a4e3b8e863f72716c0351c852a0e0438a829c4f0e947d94119823252f22e2c5c50ce938461f78e589a830dbc6a0427b81ce09ea18fc505063d271e0e58e609367152c4e34645894a1912135c9b304d51e1637c944e8c730cc43c2446581e2561a007c1c7001d07ce0e381f288431194210446788ce18e2705c0ed29d537d60e3950c9b6f1bec6db4de5a3ea519269bc6f728ed301e5fb85b1180d2b4e4f48c648bcf2c547368b8c88db11b42f3860494332b4c50c81f9160134c628b8fbe99931c6c458887503d717940f5935080570f3c937802a998f057c1b59268993754ec8f743418dce418210ec28706820aca05cc21d01722b1e1ea857e8173087430580b8936b1c343768d3123e514de182830306820b4a05cc21d0c960e6c12e8c3507e24d0c38683f108c602e44db85371369118e38d88b110ea10dc235846323722b1c2e594a3169f399c5a84ac79ef64d445394ab781b62d3a556c961249a528a10ec64b0439245e37785490a8e2ab210ec64f043915ee2da8a58843b326c015857b193608749a78ab7019a245a2bdcc9b0056326c10e8d3719920f546568715116222ec43a8809103e331c563857b0217042c4b44cc78b6616bc2da8cc69a6f162464dcc9b06ce1c3c1de828907620ed410e8aeb07e60afa698c4930c8d14de98a854b0a6d303e1b3870f077a0a241da815726b2478a559c5e11e86181210ec21d156630d46d48ab7877a49ac12983bf1f860542559c21d06ce4d641de82890e0e0ed40ab8da9155b478c1c2421d9a62087253bc2630711087664d821d14ee0f543838713181e395493b846b155a0fcc902857b194a1bb41b4836b2482382492e86890e4e1ca483b4aad95662adca958aac981f303c55583d50af625a411f846b25ae42ec8484a7780161c1c30d86f907aa34dc93b846b14ee2b2c2bd823f25ae2b8a549c5b1191d29de93b846b0a8a1be438a88b110120f5453b92050af60da41b5823f24824b5c2d390f5174d29de37c871515262c2c96b823f07121c8c53b8b750b662a52549c6f90e2a22c44048ef9158617dc7148d7d03422a4a69bcc730df21c54458880919ca0fcc4b491e921ea50a2672c6f90e2a22ec40f88af0ffa22dc3b088b110122afc57d8e231c520fe46be94710d1e022415d82bd083a070419b909c9937087461a4a779176207c45b8761066a) (ReplayFast.packedGroup 6 0x3e141f18a8d05722af21f1c3e30b6631321f1c2b90b662d8a0b5c701112e413420786510e920f8c30881430c7a1aec39a900d09f6111c1578f4b0ae6157c0b58dc48c7b3eac7c2848317b60ae459346119dd63aec77984830d761cd48b18e1b09f63bc48d98eef0b32147468a43e38ca21a341f1814315690f8e3458701112e1d2476c865d1dda458c3d5921f06aa1842196c3eb0e020f4c3d78907112e0fdc32889130056182c32a828f0c820cb42f283e30d22282c50382b90c7a0d94504469187d61c041e98907112e103c01586510e921bf435d900d0d22111a37ecfab09062fd21f1c68d1be90e4e3768382851f00ac1e987af198e1c041f586510caa182c483889707ee41344478913051e302c6288d0f1a222d941b285e50dfa0ae431e83e31f020e4c405428f851e050c76c8eeb0906233a147cbdd18420a3c5944913a5324bac75a48cfa11a2e02447ca6f1472290c5158a8106ca0ae42f484830c7a3e0434592991d6919065368a25146a28f42f4868d196d0cb61968a2914fa29048e28640910b195400547cb8a2a34023d5d0fb1ba6111a3afcf9d0942370a348c389197a429c71046119de63bbc35f8ee08bdb17cc8f593548bcf11dc93b45b7996633842d58cea8a731f04231cae7080b16cc2d78cdc872f118c6db8cd2872b0e542da8a8e872b2a2c2d78b54871b3954489432d94fe36dc53e42bb8a8a2e6c22c85a682e316dc41084b2809f0aec48e401b8036013c600804f003616c460b4145847e0b8a094c32d0e71046611f93908037013c00d8119155628746d485891c5a50ac5cd818518f6301c37b8715116220243fa8aab028a2fec5c38bef17ae494c43690c7056a2c9411f8a610d0e0fd460c82fd0a2e04a20a2c5b1170a2fa45ea925310da431c15a8b21047e298434383f519520bf428e81298662231a08cc04f0036162460386f7143a49dc2358ef917f9013e0b88f63009e1a4408c404f82e22ec408c8601119e013c37c871711621fd475088bb103e20244f4814482331014094817102322c2c37c87171176207c45787fd1162202457d8591071a0d941fc8d7d1f7a51c420f83952062068408b8a95031227a43d58ee30f95046608c86f9080a1c5c45d881f116220240b883f3072e14e4632439782320e5c00d453987f235f47cb841e872f1be438b88b110ea0f540854119803605940b88129080a2ec472986f90e2e22ec40f88b110122b4c37c87171162202445787fd06c240fc729804b072e4e641218937166a0fe46be8fbd28e21d7c1ca903106120b0444287d70bc60464a3d41458df21c5c45d881f116220247298361207e012c1fc8fbd202e1072094c12902e23d8a094c01b0b1210140b881290d0e1be438b88bb103e22c440483f504d62ec4729823f11e2013a094c01b1d621be438b88b110ea05c45d8814519e63dec0948e2d24ee034c302919906e233e42f08707168d051637c84050e2e22c43fa8171176240a4729804b06c2298400d88af0ffa22dc41c8165161e3dec2d892771a1227bc235800b028a3fe428b8e5d1956231a202c171192605c420244cd81220234181426f84164d8212dc709198105c600d85890bce14e46d4817104b609bc30a899882e305c400d86f90e2e179c29c888f1b5209ac3088997285622dc3b089ad08ee47cc32984cd057e186c2f68707168e33924d6c72528d5184600d81710df21c5c2f38539111e09ac45b876128561a0c26687071b52235412d826f133247cc30848d5a856443c23b91ec911f1be438b88b1101254ec56288d515b20fcc44c84751fb206140c78d7d285114e60b885e7003626b429c8ac7158630ec8128b708a731be438b88b10bca3be423592770aae2afc29c888e935b1be40b885e7135a2ab400d8eb10bcd26b677c90bf25b11f062da85ad0b622bda2fbc0ef00ed179e3e089ad02e2006c2f38eff0df21c5c45b876110fe22c4404942b15462e7472a8b9b030a35f45258b4f1719179e3e08eff0f821be40b887171162202453085e70b6217da3e0c171135a006c0b28c870df21c5c45888bb103e20243e085b30b6a16bc8c78c408f8318043e08aba990f05c44d68601003605940cd87c1190e292c0b886f90e2e006c0b2860103361f0445b876110fe32b4a1489251caa2d3c664cc4118922cb473b8fbe995b1be438b81650c02066c3e088b70ec221fca1483f5264624945a78ccb0c9631125a7c5b118be36dc70b8c5b0d161c1c5a74c878ca626b2525cc3d0b6231323e0ce530df21c5c45887f52052012c1b088af0ffa202461d83f91afa388c1ca8117044609343e08132935b26b457081710036292c4d68c86995704dc2564145880205141ca4c879ca61be438b88b10fea40a40258361116e1d8441c880902ca29cc93b800b08d6321c6938ce913ca385c28b88c7095212b409b8c59206235f2643c6f90e2e22c43fa902924ee11ac729804b116e1d8441c85b119ea26fc28e88c709521b042568c43026e07b47144a4b990e1be438b88b119fa3c2c77f85e51495321e0b88a61135a2ab65d38c3b16b126b637c8cc91df21ecc5514991a85611dc8f9417182e22b2a348ccab003505c600d89ad0df21c540b88c6d18ea2644a1588b70ec222c440485ad190e38b493b8b9b08ee061401c8c2b06ca0fa415a82b9167e0fd43438aad04b20bf464a83312a2d)) (q (ReplayFast.packedGroup 6 0x1c4c0d083eb045619621f5c5eb0b963f844658cbd0fa508ae2a284431caa00ac38385f5168e0da41b5837d29be478c1f541a180560ef400d81a10e260de4537802b0cfa1d0c3508a790dca0ab436d86a3246e14bc2eb80c90456204a537c3d51c76163a0d0c3bd0056006c1ea871303420fcc72186d114de1c1c2fa82a70de24d0c2c7919914a2172c88c886f0fa529be0d083f31c8647a401583d5077a46e438987ad29a61214536c05913411eb62c782c98e1230c20d0c3bd0056006c38983d50592068438385f5168e163c2f585cb072b40543e941a18036232c5658c090e32164432d88bb103e22bc3fe88b110120afc55583951c5235f40d087ac872b54a453642c980360e5438386af0bea0a6c3238fe3217a422c8a987211b5a105c164886e872b29bc1ca8ace94df1bd42db4395872a2bc455f8a6f155d0de63a186a10e1238ec1bc4a798e861a841bcc3790e6d1d961b283f90ec929be1fc917e94cb300c5328ded19b11eb637c8e2906ca388c1fc8d7d28e21d948bf81c1022e06243d6831094db2cb462091b1147508ce7ed823294d749f48c0867294af1a04a8e4a5387e202d23cac79502d234fa528c3f313a6016424243178c660c5a525d2450709290ea10835c948329ac2418a7c947350643ea855a945310dc1c246b1922e155a319cf9522da2adc4aa43eb9ffe1c948c186b10aae163c8fd80550c663fac1f581630305282e6648c24933b267462549a193421212503d41f0565280612e89d386d612148b589a1a0e6031c815499d98fe30145b08e6d19fd24ee69785b119f5243e89a943e8c8b156432248018c8e1ba494a47e784ca06023d7d13502fa06f22c1c5fb0b051a96352815b24f606f2234c4bf08d11eae6a1893e8d933ed43d744b98886537c25c895486fb3954221837c87a3036406383d08d4b075c40046418b66337231bc5871e81126624c938124fa037411d45838cfa1a943394443806a0f3a1f5c0d9018e0d721e8c35d1da90f3e25f94de87770d14514433f80c61cd456f42f38bf619ea09ac43b29e900ae1e7802a815b0bec182868128cd00ae520802b015a0a841f583d1067d02b605683bb02690316049808d018a2672056c0ad026a0f3ca9840ad826a0f3c56283eb079e0e0c1798135079e0fac056820d067d02b61b586e9120e04d41e780ad07d625a4321813d23d250642214407a94640aa179c907080e04d41e780ad07d625a41c18a7708f211641a2835506d60bcc2e48484880f0f3ca328134871f46fc3204135801204d42c380ac865b124c1c9893b06d60df209ac135079e02b44e9832d0cb10cfe3a28446865b0fac1c48263120e0a441f583830dd200ac44b91f306d60e3c196413586ae04d209eca770f3d04d601583eb0e960f3c21f844703b20854061917507d61d2c1e7843f088e076410a80c3201a441440591dd015a156420c8801067e29dc99687e724fe492c1c4838312aa002c9738cbd0f3e193c6b9813d0d92101c3af858306e600744d68a071472129409a81c91e59160e00e8561894a3baa203ca83080e373400e8d7f140236e2203cd4d1ada35d469d8d651af635aa19fc0ad0a860fac3a583cf087e1c2419f82350c9e22aa19fc0ad079e0fac3a5843f197a111c0ec880b0bd61c244008543201a44148ee86bd0832194c159800b04ba18dc3d586110ae2158419f84071ee10cfe3af801d0b063a54185939b067d15862b0801c9003514c0ad47ab9c3200d426346918c5642ca320c5f50c1736f44d08038826b043c09a941287a717d449d432d8dd226d4249873516a102b61f580ad079e0cb434883d1055e1eaa1e8d51b071102b6056832d0e920f4c1e883eb2a7625a4a328ac50706534c8cc871d0dda190c9368801041e44ac242860b0546190421f89d7141520063a483eb07a649b453b8ee70f551ebe6678caf0a3233121e8c0ad0e960f4431ec6570b1d0f4610683d0815b0f3c056416b94ae294428c8a52815b00ac1f580ad0c7a0d5407f87ab0b1d02b61f5816b291602b2321ca770126116490b40ad815a0cb2319c633056502b61f5838907d6243c53b865529a627fc400919923f619449cf87490056106412e829105461ebc05687ab087e331c3214a0183922802321cd7303b2534c38e852d10164034a79879d29be39c42eb800b003a26b452184a51b9636e46a38d6f1b6635c43214a439f163ea47758f811c7a0c2c3214a25944a29e428b8a5c94830fac1c44a3d9ffe4bac4e649ad935a368251cc4a5140e05a4775490f87d6243a203cf6d1ee6101c6d0464385b2190a51ac611001505ae015858f0cae00ac2c7816b1ec528a6405843c944b145428e8a64941721bc33c867b0e4201f42234a079d2e3a34ab38e9e935b3dbc2528f7292973ffc31889cc923b0ca416548cf8cea19dc049863e8f570fac1e98749088d0f461e883eb0f561102456cf591c560b6c7b2433f81da0cfc8798074911f3e2c7c484a31b711a461e886908f0718d43c1480b8192036410a47ab8706389c0c1475f807e00f400246fd915a10fa348c3eb222119064e986888c7b4b6c1c4461195ae1d7c4a58dc887c7088453d91f0865b00ac2c7416b82d62212147c689250505ae147802b07a61ebc66383eb0e921c04328860b120e244c44b840f197a4134196816b15ea1a341f186bb201a111c15793b687c7) (q (ReplayFast.packedGroup 6 0x4f412e83f1070e4d0c1c6953b1c8646e424280a1014605443cf86b906d1054612e83f1070e018c14d89b4827b0a9c05c8aff07e6390c9a1848514da47a200ec0630ca204f42c7801d00c6151472a8150827b00740d080630a8a39541be858f0afe49dc11483f3240a51941e7839314ee243c8cc94d3027a49040b185a10306173c6f182870d722002114c01d034215fc1be8229003a0684031864f045500762c780b9003a4d3c57f401d8b1e06842bf801d07e648147218a7706d62684816401d83420df400580b90056018c1958af10a5a3ed400e437f80b214da1bec64b00c50da63118b5084d7152c728410b89063baa03ac7430fce46b4135406380ea0efca98806300ea0fcc08586550cae1d0493842659b4a1aea0b8c0c30101042e03a90ef021605c4131826500ea0fcc1df89690b1216bc8f486a50f5a2682085c17104ca01d41df858f252a0dac374835f00c6098c01580b907e625a4a9d91e90c86243c0c2929d1342330c0c1820b0cb21d0c906873907ee0bcc0858873215e26741f285b118c10bce67b85b11a51018e031825d02e301d41df946480c7018c03a83f3077e4a5c4b48d070b1216bc2c381710d4a1eb20b8c3f307060e2413189d280c701d41f983bf00564a5ca3289692a761b44683825304ba098c1c1864329a6057c00584790aa6243c52886e9089214b42c8905d0e42199c0948063067e1a2c179858d252e0fcc4b491e9253a06141c1835f08d6519411f819b06d2042c43988750ffa42bc44d817106fa16c462f8c95284630621becc7d14ca31220b8ce170d82144428e81711f322fea1b4c36906fa160453f437d86d2319c60f83f919390da618b83490e5e1b0218bc51717f10bce467807580ea02e431b426b8e861a84135848c85b73eec50342298a8a0c5c93b419788d200e203ac0750b1a18ea0afc6eb0bf625ba09cc6790ce61ad49734075827201d431d865524ee05fca7282ba82730efc0af836700ea49ac132813882bf0efc2bf802b00ea163c32a86570e821c044898689001614b4114815f04a60aa430894d313fe49141bf872682bf1c043a086570afe00ac1c28369025228a406a82b307a2483c95a41398522160a093d05f08b246d203ac12706d60d9c0af83690dda1ba437783bf00560dcc0cb837d0886395410b87250e460fc41bf8a29007204a48c6846b267e264401d8055001614b49db83d1056628940c88331283e290c438867501c21a2c362889d0e5e20dc56884ad00ea1dac82c8139000a0b6c7454139827238741ea4229818e032c114419780560efc46a8217024e0da41b386e90caa002c32b852d1226065c1b5815f0dda1bbc2bf86a30d6208fc1318ea706fe0aa49db8a250c2211ac321847905e61a2c39786c110e3085c52783d5143d1cbe44d889d10ea20dc3068a4109511ac61c4872520ba19d451486b326f9049e093854524ee110c1df8d9107090e3605c8afe824f049c1df838504ca0a44490802d29a61ac2093c3bf070a0a4415483830e4600ac10b88d50e021efc1f593b7024e54d446e88d71c06237a093c3830e4a0e141318253250e245c093838c8b5f150c813454f8a9e28c222ed3a1276504a614588ab02510f5e397925c87ab365478743bf88ba0ef43a18653077e0f540d0870910e20dac2d78c3107ae235605c8ce68b5f47942d748718a861c2472888178aae17fe8cc845b0bfd1f9e7e8904d0e7111761eb88cf0fcd0efe1eb82ad054e205c05c83f1070e1bbc3f38a57058a457c52980a10d021bb4051845d077e037c1e78ce6902f0a9c40b8387231a0f5c43886588d470b2c43780d901ba1ad435148cf9a0e1962351c5d70e7d199e33386a290e3205c153952711a9205e1f987e787ae18ee05c8f408b5f430439d44bba9ba1cea1f5c19503be078439d41a187aa0f5c2c740b9817215fc05c802b0736006c34081a10d5e205c155d0bd0bea1c1c357829b0c0e37647f18a870b961f4c15585a2879f1744a0043bf89760eb6359867284d7472439b41a181724624389865904d602e20b5ca2502d502e605c826503420ef4935404180820eb20d0c0b90056006c2f787e72a4e06844c890ec834306841ea8c34846700a473a41a181720994015801b0fce549c4c88384817302e432781a1079e0efc119929711960fac11f863b1ec626a42db43bf879e06841b38233077e160c14883ea877f0f3c0d0823306ce49ac3858253077e36a42d745838e16248480f89a28aa711e4a6991fb0b0511a62a984688eb7233c048863f10e200e2119c23301710fae0d0926b079f02e4015801b0467475c33e87430d42068448b918d252a0e1413191c30aae08cc13191d729a6094c2a983cf23c50e3631f80391d2219cc33c86b5059502e61f5836703420e3438780b90bea1bc481c89170e4a46fa36dc09b0eb61dfa2d7c91713321bc480f8a4a871b280436d823f07d6068494b8a6f071a3b8c48a85af13bd29be1f58a010db608fc131825303424a5c38583671f861bc42f092d30c75280636d823f07d61c2c0d0929706ce2d1c2f092d31e151b6e1f581a124d50fae0d083eb0db60fcca32838314ee280236dc53907d7151472a802b00361c4c0d083eb07e63294721838314ee00dc01a85fb097e47a4374890f15be528c82e929d0b9e163c39081831bc61ad403186a3a9da1ce21f5c02b0036) (ReplayFast.packedGroup 6 0x119e28084668b0b007c5724583803a46122c0c31b156115fe0798f7c8aa71aac708454b95d652ea29dc90915bd14468cc8370892b084421e4469a17a199c8a944639d063782131c67d04c625d434f444993de16c44e24443a64e23d221ac30f0eb1103ea998e908737192c03f40c58c220312195d1fb17e10afe2e9834c80ff01fc15f832b07ea4c8ca36839788ee11d48f5870b0aaa0e5a195c2bf081e007403f871b11622024443832b24ee50a42db8f7b15460d8c8118dde86571c2c23b839b285216dc7bd8aa307ae0ae443685e9235219840c283f70d160cac8b5439b88ea11dc72a91eb1c5a17cc5a343978c1e1bc204ec0e901390afe329871b116e1d8443f88b1110e103c202839b1ec60afc1cb8996881f01fc3859527030217bc23b847523d654da202c8cb08c6232c3e043f3aa4e06040fa836487373d8c1cd82be872f0e5c5d043bb8a7651ea1d7c20d088d0d9623b84750bd90bf6010848485b7182c01c86ef0926161216bd3d5244e0eba12dc40d11c20eeca8141a19c0a111a093c40d0e16225a03fc1a100364f1c0938a1d003a049c0d0807f05fa179c00d83ef19761c6c458880922d6061412d85b1180221b4590425b982e21b459241a180fe049c00e87130302194c12d81a11439096e57e8cbb05fa1c6c33f83f103361c4c45888b705ae16f43fa88090ec21c8c50e859104b6163c0b28365056a525434586c123960b6a16bc8b1116e1fd44048761218e47a40c29253056a525434586c30d820b5c16d4365932a431c92991a9009604440e5890285fb2e142d88b8685b72c8428b8b1e824f049c16d93c700350b6e0c0807f024e549c2f783f50d0e0bf41c285c5056a36bc23a80390df21c5c45888090e260b6c3258a6b20360fcc2c7942906ca0fa40c281bb036e22641748dbe87e7162438490ed23722d4409193d085fb049c03f8713034315140c083f50d0e17bca93864b079e29ac20281a105fa52520d0c54508ea17bc6d786871fae549c16282c70072163c9e2818f0342082c1a885a685b74f1c093c07f024e006c16d83ef003a1be455183610e2e22c47bd942910120f5c436818523d2192c8118ddf0b6d0f5e9b98fca85b701fc09382da8713046c2c742db8bce006c1f78713121e0b6c2c4811a85b702f42c74127803a060423583f30ca6103c09382b508ea0b6c32583890df21c5c1eb8e2318e50e2637c87171176207c45b8839116220243fa8bb3071210d4750440f8ca60fcc0c0846b0bde19fc03f801d0c9629ac20286f90e2e22ec40f88b7107222c440487f5081e3a8422183d7089216c423489e918d631c469c8c7888d32d145ad8d3916a511262248c7513d22d5a224c44913d231b464193e3192111265a58b6327c62dca1ebc8b70ec220e450583d70b622cc46988c3288871be438b88b10fea3a8445d881f116e20e44048389086b10d42d88b5f13d231f221acb7713d23252207c6f90e2e22ec40f8a5f081e30dc1fc841d066a2c642d88b14881f22dc3b08a0b0b622e42202c5cb0e12162465c43f38cfe01fc1f8c3ef1a410f5e6128c23184e4f8c61741a187ea0edc7bf9361031e063405182290d3206821eac10106090efe3509494877b1bd437c8c1487272a442da8b56871f145c8b28ba280ff0e4c9e38653057e0ef438d839300fe22dc43f8761077e2bbc573864b15da0e3c1cb8ada877f22dc3b0887f072601fc202864b071e3d8c2d98997072e33aa1dec39300fe1f04325838f18121c5445888b70ec2221c7b1839b9cb232d21c6cbb115de30049928a6280ff01fc1c68393071f1d147f3438d80fe060423a82db8bde0e3c876407f8a720e4c389807e841308241de407f8e8a19fc393838d097a060432583bf292a3eec2c783d907aa01fc16d803307350f5621a83d1a2b20aca1dfc7450cfe1c9c1c684bd0a8a17bc1df83d10b1e01fc0c1839b2446047c496855a80ff0abc03f860908790f461ec858e877f19fc2199497086a163c6fe83bd84220daa1d0ca23025a2c5219cc30d08360ce21cdc183244636342ad438d8a8a17bc661838d0b4e48845a343938c96194c00e8601057e1c6c45d881f116e1d8445888090036196c8248eff15562b2c5d087631ca6388c6f9804b13d2442a1c7c6ef0dd217bc33f905d20be130406e94f2871b0f5c4e643899892317c6288c691f7230e21c3c1d11a9d0e1616385c485fb08a417e80fb06050e0e35182d081b31c2c06c841514910df6357949486d7549c1144369882a2caa196c0c721b10cae3919376855742941884287a4fa4e0433b42638d421c1c12ec5f50c0d094e800921084574464a7687d283431a040d0872684531ad435980de83432b7c394875a82a303ec0da413da616462a05cc745081e5162031c6a10cfa476433986e500e9007600e85870056018c00e813d06ce0ef41448ecd02b20e841cd80b9252e40e4935872504a6098c607838f0186246c49f89851406084c735413d827a162400e413d803a04f40a881a11fc2172c98a80630e1a0cb451c8b508343172c98a80630e1a32942498cb882a304f41be857f003a02e457f83f31c8616bc53b89a123d104f600e813d0b96152c031870d0056497451c8585092a054412d872112aa0aac88c4151803a018c386813d0b96152c51c8585092a49742f58fe1054e0e1c1ca8954827b018c00e870d0056)))) (q (q (ReplayFast.packedGroup 6 0x244c30386570016155c0a7846b02fe14b4a6985730972537c0c8815d1b224edc1598331050237dc710428194322b5450f8a0d0bc6486c302414f8b1e1d0401d86070aae053c02c952522960bdc159414f8076163c30385570e161d041f585ed042e244c32b800b1c4214b4a6985731242286456a835f0bc6053c9db83a51191053e50a8a172086284a01dc63d0075036694c92eb0e6d00ee14482850bda163c382803b0e82002c489829d052e0a44296861129a615543d6814f27b2085c1fa911f015a03648ee41cf839e43fa01dc289050a0a042f6829d052e0a4432c800b122614b430894d30aaa358c3d6814f27b2085c0cd82cb007605fc8ee83a306921e542c9c5930a2a145c5bb45938b262d7a1d1c52d02d637247c68e410c7209d201dc7ad0e0a3fd4a198eb51c4a09948f4807d074606cc070913f00761eac2f98a2316a62d545ab85bb2745053e2968d63071615cc9db816b1b923e347ae8eef021e070c0a747ad875223223b1cb4125422dc2301c70b081a0b5c72f45ed874219542c743e18dce180a1d9c12b1e810e861e1870b081a397c16b829707861c2c1c0840d1cbe0b5c4ba82850bda2a2424e846d0016049c20c843d1fea076c8e691dd2a322c1c30894ef0ec60ecc5668d4100760f843d5858f0cae0e823d5c38b1a7e3d6c17c8795224a3c421d0c5f307422a2a2f9c7ab16ca2ddc5c085f316f91eae28b85b10692289a3cfc50722711e167b784ef1ee91d8ea69815c8eb303542ab43e19d263a1c73183e11cf11cbe3d58a0284cb099475a47239b2a3c3c6ca8e1d1cd11b960ea88da8da3413c17d42998e220a62364c2a90c31096e3a2825b024f0fbc09346c5885644648a98493295d11a6144838d0d5e10ac39093570a0611a235cc60f04891ac6382858708da181c355d4b70aad1a962d991868d470fb4093469f800a00a416e8e848d0f15bc8db4677953204b4516429986de511a0acc15903b60a64939464391c210343218a550451199e5e9901f02b90a4e72f8a89081a23847fa82930bad190e2e88e5e84a30db41284641a3b6155a31dd3db22e118de8348d3285270a4c9f0423d86da0a04800930b0479182e8418d348c0f1c14301c6eb0dde268a234c2890e160e3421586af0d023ffc1a084688be711bc6f890c88b8b145c96045bd8d9234d43e58cce84a3094486144958b9e037a0aac155081a2a243a295132252125406f45b5858e0f9229dc091011a0c02243c0a305f911b6019836d0502502203ac6e70dd601d2227c80908d9111e86b8ea2825f007409743e5a78a14ea1d7c74b1bdd0e267e1913e83d750d42ab412f888e1d1408c83e5069604bc1b083f10d02046438d88b10e260ebc37c844f03d61f7c1c48f9083d71c6c458887503d6311a227cc410fbe33b21d7c87518024d443d98a1c86c30fbc1ec83ae825f0f94223811907e21a0438d88b10fea20241a5874507de121c37c83610b62113c4a490c70fbe08fc7bd8d2b0a8a49dc38380b9057602b40c281ad025d113e45888750c02113c62e448790ea16c450e9277275e305a236d30129050f961f2871b1162111c43581190c020fc445086890e260f5c243858e888f1c6c458887502320fc42238681176217949a8846d170a1be423588b117da2e32236c71b116221d408c83f1088e1a045d88601089f4eac005444787ca04641f888a10c021a2455183f1090e30d2208c5b117510f96300811907de2984a45935b0e26002c1c4864f143a1be438a88b110ea2a8c43583e527562d6c4a48b2c87cb2dfc8648b5c80eb01d473d43bd9d7246821cac5e31b69046600e81191dfd0e4e8cc94b682330464095c39b02563c2a12ec743034b19f4732412b803a069409583930b5e3d8c12e86410b790e4e77f83930d0241244a48cbf0bea1abc14490bd071a37641ca8fe2871b1c2c1c64393a73252d41c943959196172c2f5839507a50e4e3038a9e834b00740d287c11ec6097638d88b110ea0d4a0d2c12b034a1a0477f870b2092252465a87c10bea1abc85e8289168e10ac1b7825d10b217ac97a873e871b1abc144825c834b3bfc9cc85b10b6a2a42095caab0df204ac565801d1dfe0e3400d865b27224e6438b88b1115e20240d287fd01a6357c824438d8256006c00e8eff0b6216d45558acb0df2196c9cc8717116222bc40487fd158251c44a48d52834b11ac30194772046229c1b08bd482570e6c0958f0a825f367c1f2412b87260d2c1f687450256069405c812f07b220445a684470822171435b93570b9e4202097c39302560e0400e812f0e3622c443a87f50b6616f498e838d06a74ebc93b41a582560e4c1c085f30e3622bc09785b315562bb42f180d3089e3b6a097c5b102570e4c1c0874507360d4c30d85f3077a2ba45fd86f90ec61e1438a812f0256069445888af169a21d440487fd00160fdc236917d188222948d443bd87260e042da8aab0f821be498e8b051ebe49da1a9c39b0e260d4c32c4377a4ee314a1a9c5f307260e041de834b07360d4c7188fbb211e0acc9e7800b07b21c5445888750fea0ddc30590c914ba04b4574460b960604b40d243938be6182c2f9871b116221ac1c9460b8b62182c9cc8b568c1716cc303d399151517ce00e8efe8bdb0f0c1448d6727aa489a2f3c05524ed17168f08adc8b7b1f0457345af8b56418a210c6eb0841) (q (ReplayFast.packedGroup 6 0x3cdc2798775217218a43bf885709c603842ed81c70a521af4023462980f63dcc06584cf1ee2167622c828d098611e47b2865b0c2a4a8c7ac44f380aa04242678f7108b213cc73f41099ad20aa47ac404780f63dcc2718065008e04247b844f388f20e4430a8f58821303dc715808501fe3cdc0808f6705523d6416e81090eea34f473f410988b2038441e830901fb0a347b2404781ee38ac04280ff1e6e04047b3807b1ee6138c03280e101960324267845105523d640238d6905ba1dd485b882108ca0c2425a8f6b1eca196c35d8ffb0aaa18a203dc0fd020638ac6d0810923a6042403d8f77020e3cdc07e8e2b01c213cc73f876f0f6e1dac3bb81a7235624d2279c1c7038a3dd4278c7351ed5042608181070b6901ee0818da101fa38ac01e81071e6e038403d869d267604242c2807682131a747b784f109e63dd40848f67061e040c6d0805f01fa38ac04281071e6e03843b4859d107a070478b469d89e63dd403d8f6d02123d9c18781031b42017c07e8e2b007a041c79b85710d3a3ffc7b884ed09a63abc78b859d23a513ce03d81091ece0c3c0818da100be03f4715803d010a041c79b80e109e6071c6c2876d0f564cec875869d8206041c06580c702ca1a7445a47ab9b423cdc2cfc5851d5916763b587770ed201ec7b681091ece0c3c0818da100be03f4715803d010a041c79b80e10b3a119441e8f6b03863b4408e869f09a63dc42cf8e5a8d3f026c0cd92f48b3b13c42768f6f26d23dc203dc69f1ede13c40848f670206368402f80fd1c56041c79b87ab00f6041c79b80fd0212040c06381c7038a07040e18f751ed63c5c76887ed253a210c2ce91b7244650949b0823105651eae0838f370f56071c0e18f750aea3b423d5c69f1ede13c40848f670206368402f80fd1c56041c79b807b9b0a1db403d8e7e8d9724d473f469f82123d9c18781031b4203f4715803d010a041c79b80e10a1623b42bc8f75116a13cc0e390ea8c8736847b989ad094e3f7c7b645b59e6e36842c2c16d1cfd153612392a88883083404043f3918e177440d43d98656086a1e2c68107ea0c1417f80a30b690d1601a94d324ee130218cd1eb21d10a8639083f50142376c9b042978d96154a14ac0eb23250a4e0d18111010e0194278830f0f0e41bc8624233889a134c3389333013506de5cc8bcd066a2c620c1cbb50b622f3a09ac69f0465035e04491d0817b0d2c05e83ef0f5d02f606b83d906ae0d5405e81350c220d2c90a8b82826b13e487d40bd86aa0d5c7f680bd030608341ec82af1b1d02f60c183d9017a0abc6e280d7a62204d205ec1b703060f640b2819b0832035c13e94e9017a20bc41887b720a60a4c82881c5055e370213ec2af1b9a187c14b8da0817b0f640db80d708a2060c0b2819b083253a441788310f6e414c13e829320a2070c15780bd1add0a4e6e48fb1052a0a847b9938d1eb909f60b2838b04fa41446e48fb1052a0c647b9427d871602ec0e1827d055e35bc1d48da081af1cd406b4135841a0f641f7834b06aa0d142818135225102f62ba80bc836f060c0db83d923f9060e0c1806f0aea0f1405e418380de08341ec8182826b079c0f081e5088216148398134836f08341f7809309fe44a40f081b682ab0e0433f85ef2a4e00740aa85ed0e2207d414983f3174a15343d5905c8527549c00e81550bda09541f9415582aa549c1e188e1052608243214155aa4e0f0c0aa47abaa4e00742f683f32482155a1e3c7091bc1049e1e381268f2b1b4c729475f84c20e6a372cca10b6232c2369c23f07351ac6300800a8c7b3f8c9164171803e05c2136c26d04b200e231cc75f00ed181e0ae91f702b517ce11789188b27019404584e9212d0dfe02d837e8ae704bc00d42a39b8e372c2cc8d7e834b08b443781a506524b9a0d2d41b045a0a8c3418743102637e40d2857327d50a8e11680a9004a016c02982cb01ba0a8c153896b146915ce06492e6815308b400e827080af015c05480fd1aba47fc299417389b23fa40b945618192031c20b44ef81ce43f21f5c8fd26f90ed627084cb210d03d607a9137208d0e8e41084aa86bb1e5c414855f09de4084039433f808601dc6d580eb1e750cae0ec81db1c490c865238a6885f30b1418142f7837a1b940dd42ef9d22130216bd3d91ba50a8e06491ce850b39cc6cb81691d890a06704849a82a335fc79884a51e59053e71e8d47094a3902014c0290ca2163a01dc6d3246500a6385846d001600ec2f6838b0b1e195c303891305021054209814f0336155c0a89387055e0aa4a63875900aa44ec0da81bd01964d84a0e954d28fa0ed472791eb255647ec19f85910d760a140b58593115a0be45e18f5b222e00a43e48167107e3d1445f8f46850b0e2c7b98f8d1d363d747208f8300961f3a0a8c03b0b1e181c0a785570502104c20a89130e821c2c236800b0bda534c0ae8151282e0a1402c81b1035a0cac39385cf2522037c15993610d610a1632b852d1ac626b40cd838b050a1ac415182d51fae0bbc16b8d471b7250dc6d942d78a5a358c16b81690ac20d2216bc52d02d609d472042858a5a0e2c15988db037a4edc1fa954d02d60d746e48f5d1f060384aa141518cae433c1fa86b105660d741908150829f00ec2c78281082a053c29c927700aa534c6a0892085031c2c16b8e24829f00ec2f682170b1e) (ReplayFast.packedGroup 6 0xf404e807b1ee613940f98d9d008304147b380ff1b420214032807b1ee613940f980e10196031c06184d904ae4d7c7b68f6508b24df418484c30cb605cc3eb90a30fb61db486f936d1d5a01040e68ed102ca016c78b811d0c0d05ce16c830900ca0b04951821f1eb249040a984ef039a074478b811d1da1003e04e808500ca01ec7b984e503e6038406581c702e6003c84b90df109a15fc85185251b42133c26c81011ee23db47b380550b3905ce04e807b1ee613940f980fd1b4204047b383091eca05cc428884f212a20fc3bb84f31ee21144267949b0ce212cc2af8f170b22396c76844f380f63dcc12b8d691eb208b4152425789b20a3422c8f6c82e707cc03d8f7301c2149429584cf0d7a13cc7b840fd80f63dcc27281f301c215fc42884db0a49027603d8f7309ca07cc0708f77013a3d9c08281011e6e368407e8f71099e14942bf885081fb3ddc04e8f67020236840828f3700ca07cc03d8f7301fa05cc461825710a105ce04e8f67020a3cdc0e381011b4201ec7b984e503e60384065869302e63db42bf88670b8616449be457f83e6095e3b6859e81fb368479b808500f63dcc0f9800f0ed2167a04ec08500ca01ec7b984e503e6038406580c7061e1afc47d857f10a2213c4268f370eda1ddc41e80b3027603fc02081d11ed63c5c6d0800d1da200f47568f71023a1a7c0b284d902b650747b683ab2a1e4004920406b80f23dbc0328f7503e601ec7b980fb01f23d9c79b809d1ee2022c0358f77061e1afc2bf406b9ee203dc6d0807b1ee63dd40f980fd00d63db207ec4e500864e92035cf71011603e479b81c701f63d9c07b8da100ca01ec7b981f3019603240358f6506121d742bf861b0d7a1aec8da800a80d701647b880f91e6e03ec7b380f71b4201ec7b9806b00820bb4054c615015101066d080411eb101ae228808b038e019403d8f7309ca07cc07080cb018e03243b4876f0ee620a403584650f6e215c88184891ed614ac30d85590abe1af419986bb1da2080c398866d02ca2f4a04ec0f91e6e071c07d8f6700ca01ec7b984e503e6038404e852b11f61af47bb84f31eca0c2487e8257212a03f2279c28d0f3618bc748425781f63d9c03280e10196004c22590df1eda428c02c859c81fb07cc03d8f7301f63d9c47d8f7709ca03849af852b0d7a03e479b81c701ee368406580c70912224c2ac855f0c363b443cd8f651d8e21842e185912816130437880350e16058a04ec0f91e6e03dc6d0806500f63dcc27281f301c221444269095013a003c12b813b0026059445a8f1709121564a0e409d81f63d9c065830f06123ddc7b2866f098600dc15240799eea13cc04e8f7108be01e471580fb01f901e67ba84f3013a3dc422f80791b42040407ecf67061e0c2407e8f7680f302747b880bb03e6038403c8f67020a3cdc73f816d034e46bc756407983e601e442881538eda3a8a04ec07b1ee6139404e8851109e1db43bb81531ece03ec0828e2b1e6e133c365415383e601ec7b9830f02a638ac2678ea31b42160607f86cb1e6d054e07b8da11eee01ec7b981530a623db204ec1f300f63dcc0708525099e132c7158f6d01f63d9c187809c89e701ec7b98f7503e6000471580f701f603e46d08f6709e623ec03c8f771ee2054c1da8f6c89e7368402f8f3700f63dcc27281f301c2213412b813b02ca22d478b85792839095e02f8851109a1db4007800300ed01e67f181f300f63dcc47d8f770c624d7c13594c0800301ec7b98f7509ca07cc07080cb010a0004768806103a220f43c5884d10d2149426c84cf1eda3dc47f185910b82156491f400180f63dcc7ba84e503e6038406580c90186000479b80ff227a36847b3803d00f236743b984d910ae3db447d809d82a63dda006cda1007a01ec7b984e503e63552000c08500f63dcc7ba84e503e6032412b855909e62084007805f000200346d081011ece3ffc7b884cf013a12d416a82dd05b2196c7ac92511ec913ce0f9807b1ee60384065884d0a4a136491f8f6c84af3dd40e3808500f63dcc27281f301c213cc41e9303109a164429284cf04ad13ce0f98579133d09ee0308ed084af3f8c7b841f38f5a01ec7b980cb04f6054c0bd86310ab215c4321927d1eea040407b80ff04ae3d9c7158f3702121dd443281f284f71eb403d8f7301c2032c7bb87af1eea1ecc7b68fdf08ae48fc30d86910c6a15642bc8ed100c20744279827b1ece03ec0828e2b1e6e22d42ed8e7f034e4194a31427b818e0324061827b1c5601648f58a85248d09ee03d8f731eee1afc1878f7503a2018427380e1010a4db42c088631ed61a5c32d8ffb04f63d92279c07b1ee6139c070810101ee03fc7b38e2b1e6e0c3c042909909e51ece3d78f7500f63dcc27380e1094e368408080f701fe3d9c7158f370d7e136408485db27111ebe03d8f7309ce1eb407080cb018e23b442c85711eda3dc424b84a70116132c01a80251b423fc408080f7271e3cdc7b38e2b1da204241878061038642623d6c07b1ee603844d68f6f020203dc07f806509c612847b38e2b1e6e3db404284f30eea1ddc0238f77061e437c00781c103863dd43d5cf171da205e4421404782023d9c032807b1ee6138c07f8f3701ee38ac04284f30eea11947b580470e6a3dd234ec6bd1fe518a60bc8ed0808f04047b380f71c56015403d8f7301fe))) (q (ReplayFast.packedGroup 6 0x1f747bb87351ed610f420d8c6a82e705cc78b819b01523db4007802700f23cdc0d581f300f63dcc6d0849d067e010c5028769216a38ac3d381fd81f63d9c20d832d1ed616447138189022e3b420b9c19b01523db4007802700f23cdc0d586e90dde07cc03d8f7301c203240b98da1093a017c19f8a050eda38ac07d830901423d9ca7993691eca3dc427090fc82e7066c0b1c0a91eda003c01380791e6e06ac37686e903e601ec7b980e1018e040407b8f671c56012426c8d4908e61dec3be877f0f6e1fc442b87dd1eee1cd47b5841b061a08040fe833d02ca144c5e9827b216d02a6007802700f23cdc0d581f300f63dcc07081631b42040407b8f671c5602144768f6f00ca138c0b98e7f008a11cc04c8775078220f40548f6a84ef11647b841ab838a070c7b58e271da105ce0d38e7e82c701e479b81631da2070c037849d00be003c03d8f7301c223b47b784e3035603ec7b382770eda43f47b2823902e6022c0438f711e2e048c003417380de01e479b88ed1ede06ac07d8f6700be058c76881c300f63dcc271849d04ee1db40b9806f00f23cdc4768f6f035603ec7b3807b1ee6138c24e805f08ca1da4223416380de127402f80791e6e009c00781f300f63dcc07080c71c4e047c0b18f6b06da39fc01f88ed00ee3dbc3b484e3035603ec0038f671ee2022c232449d80f2009c00786ed0dd2031c0b28bd3116901e6013800f0dda1ba406380ff1b4201e40b28bd3039e3b4203cc0791eda030c06580c923be3d9c06391dd1c5603fc6d081f300f63dcc24e84cf1ee211643108f1708e622a40d18e7e893b07cc756876b0eee003c06493131ad20b5424e4079818e032406591dd1c5603fc6d080c323be3d9c007807909df0b5416e849d85b23d647b2822f059501e603d8f7309b201e2035c59100d511ce00786e90dde032416a82d908e501ae2558f70804f127401385711edd009e0358f6d01ee38ac03d8f7309b21564759882b0eee009a24ec55900d63db403d8f731b4215c47b78043154101ae03d8f7300d6138c4768f6e88e753cc7b244479b4209de0f990f080d71564007807b1ee6031c03585710aea3dbc768844704ee36846c390091bfe1cac78b4277888e3dbc0f980e1020203fc7b38f37038609dc054c30f0151111e14980ff04ae3cda149cda1039f05a473f41099b4200f404281f301c243fa035cf6b0186032c064806b1e6e477c7b3830d021238ac07f8da1007a02140f980e10aea073c768406b9ed615640f980e1038a01ac6d081011ece0c342b885751ede3b4413b825782ce39fa035c07b00d63dca084c07b1ee603dc07c8da11e6e01ae2b884ef1edd009e07b85811c55003e007806b1ede111c715849d004e3db403d8f7309b204047b381f304ae3ddc3ee884f0eee042212bc06500f63dcc27184d909e203fc79b81011ece021423287750211011e3588472804f127407f8f3702023d9c2238e2b010a01ec7b9806b1ede138c032800f01c2032c02384cf1ee21164a7886210b223c5c0e08e7f1cfa0a4c8378f770f0e095c0134047893a04047b384471c5601ec7b9806b1ede07cc2798f591ad21dfc42b87dd008e3dda279c1f30c2a002a24ec4471c5601ac7b78da1093a01ec7b984e303e603842798ea28a57156475944f3807a1dac3b9877710ae026c2d98524893b111c6d08e2b03e6054c00784471c5601ec7b984cf1ee213647b6916d0186032c064806b1ede06ac79b91df1ece07cc428849d0a320974247449d888e38ac03d8f73001e133c7b8859b03e623ec7bb935f125906ae7158da100f63dcc27181f301c207a42bf85b50f6a21440d58f6d093a14946cc84cf08ab3c5c22a8f70893b01ec2ee8f72835706ac502444783e603dc07c8da11e6e16d4878807b1ee6003c0358f6f01ee03e42da83091eda138c0f980e10ed21dc43b987f110ae111c24e852a89df15642ba87f71da1127607c8f3701f63d9c03d8f7309c601940f980e1091e0f047b587351eee12747b886531bed12761878065248607b46c14447801e01ac07c8f3701f63d9c03d8f731ede138c03281f30d7e3ddc27883c187ee106c232843d130d0c2607c8f3701f63d9c07b8da100f63dcc7b784e300ca07cc07080cb0192010c91480770c361da43b9876d1042215c18486bd0d7e3ddc39a86bb1ed6196c0e295831d863d943378f70861301ec7b988291d66156407c8f3701f63d9c271806503e60384a5c8f7105623c5c04381c108ca05ce0388f6b01531cd47bb406b801e032c2b887832531003e065800f00823dbc035817b093a0d04802406b8aee15b41e04041818e0324065807b1ee63dd42ed8f3723ba38ac07f8da1007a04147b381f300d63dc40b9851900823ddc18793bd1ee613647b68f6705aa0b7416c8f591eca016c054417380d63dc406380c9019601ec7b985db1e6e477471580ff1b4204147b384e502e60b5416e82d91eb23d944fe92511eee196c18786bf1af2464442a4173818e0324065807b1ee6176c79b91dd1c5603fc6d0807983e6111c445406b80f63dcc2ed8f37020a3d9c06380c90196477471580ff1b4213940f98451099e01ac6fd87790eea4254410949b0b7612ca035c07b1ee6133c0f980c905aa0b7416c8f591eca494432d84b502a62102007cf7500f23dbc0358e2b001e3cdc07f809d001a3dc204ec0ff1b42) (q (ReplayFast.packedGroup 6 0x410a908f00d6010479b400d804e00347b78065001e01ac79b81650002085410b81bf03aa076c0ec84191e2e3dd47b5808700a641d48ea82d513ba3d9a029c06b1e6e00040b28027042a01060eb82931da1009e0068f6f09c60194007850900d63cdc0b28001033606b473f8f170222009c6d089ad01de05a401f8ed103ae086c020803d1eda112c0298f7500f63dac04c84890ab205841f085568133021c41590950f52425c6ac8189060e3ddc2cc91dd0a023dc203dc1d7007e06cc322808d02ca05842a585ec80a715d430187d4808301ac79b81650002075c10d81cd03963dd47b5840d0fa900f620c8da101de021c01e949724023dac7b3830d259100f602c800122563d6490a929105e23d9ca658f64804f003c0b29386801b003c0b293871cfe36840138f6d00d63cdc0b281691da2075c2bc800d017e00d40b083e1094e126c8d2800a804f01ac0208f36801f00040b2800f1eda009c76880d50525009e01e806b1e6e0594013858f03ae05846bb863a804f15e4715806b1e6e075c0b280531cfe0114a0c8f17034600f40ad802d00f600842ac80e90a1200047b78065004e3dc482280811359009e0358f3703ae059473f804528323c5c0d1815b021a00cc6bb8f6b0396362c7b2831d004d014e715800f1eda00f4029819b1cfe01142ac80e9010a14240358f3702ca000406a8da100be15e42b785751ede26b47ba8785208a3dc40498459013235dc7b5831903a60c4c02d883d115a435204cc19b1c5639fc022871100d63cdc0b2831d261635dc7b581d3004d014e73f8299071601ac79b81d702ca00041098419085e3dac533912306da3c5c0d190e11eca0c74169941f0d021f3201ec00f1eda01ac79b915900790126074953f013500f60078f6d0566185402d8da1009238ac0358f3702ca000473f81691da2075c01e84cf04ee11e201ec03d2afe1dac3bb80e90136066c10a40498a1201ac79b8165000203546d089ad0083115c2aa8e7f02d23b44006857900a5003e71580e902ca000426c800f0942129c7b78da1055202041578f59004a3d9c16e8d6908a61df47bb87f1061e0cea007ce2b09b201240208099001e02a40498f71089a11c2054cda109b201240358f3700f614c46ce876b0eee16cc6a4400f808236847158827001d02660208da11ece38ac0a984d90ef22104428888b1ad21f7416a82d91eb23ddc7b2822d13fa0ca41668f710cb656ca029d005093501067158041004a014c04c8f58813b02fc768409989b201241578f671ad21de43bf882510ae1f747bb845322263dba020c165008101ee27384e51eee48247ba406b80d6095c768406b8b0a36840b2806b00f63dcc00080d51eda50742ac89f105520abc7b793871eb23d9c71582dd030d01ee035808f0b0a36840b2800105524e1c1578f591cfe38ac7b3808501ca069c88391431ed61dd44f8884322ae3dbc7ba87851eee01940e3842280d716146d0816500870004a6190e31eea39fc00080d51eda013478b819d25b64e1c7ac8e2b01ca08cc7b882af1ece441c8a18f6b0eea078c0ad815d271e1a1c7b7878508ce019409d830f1eed01060008080804f021416582a505aa3ddc04c831b2131003e3b98ea2800301040218e2b01ee16d40218e2b01ee368402f80fb1ece009c7ba80411e6e071c03d8f730bb60004272800f03e6038406390f10ed21dbc3b987b710ae4aac10188c31e2e0ccc09d40439cfe01ec7b980271eea010479b85db09ca07cc0708045034e03f47b68043268a026a021c00100f63dcc06584cf0085010600780cb018e03248ee81051c563d9c27780410ef2031c06480cb23ba38ac07f8da1000201ec7b992191bf63db4021d37d1ee1010673f80c70192032c8ee8e2b01fe36840138f75001e07cc84a876d1d5a05a4768811f017e00342ac8f6f0082526c04e4001804e003c37785910b4600040cd800f018e4882000c027001e010c715806b1e6e00040208f6f001a3b440828f6701fe36840f98473039e22a2006c11f0af202fa000c06b1e6e03fc0218e2b004e3dd405480bb000200347b7809d813a3dc2054c0e100f63dcc0f980271eea13940218e2b00d63cdc07f8da1020a3d9c05480fd1eda003c2e0855902023b447138f6b061a0422054c15310cd01ae0218e2b00f63dcc0138f7509ca003c0f980e1018e176c0e380a91ed601ac76880fd1eda04042e0886720fa518c73f4101804e3dd406585590abe48fc7b740fd89b24d146a440a9804e3dd403d8f730bb6010c71580a91936106c7b3810101fa3682054c0271eea071c03d8f730bb613943d8807990ca170a021c07b1ee6009c7ba84e5001e038406380f701f603e46d08f671e6e017c2ed804300d63dac21e841b061a326c3d8898f016501ae08f81c71c4e0e942ac815b0b82059443487b903fd010e03d8f73004e3dd407c8f370bb603dc0708ed1116a1fbc3da876d088d009e00781f300f63dcc01380791e6e06ac0548f6d02c6368424e833f00861da43b587a70eee01ac78b81731a9242d40fe8e2a82e701e479b806b1e2e067473f406b81523db40f9807b00f2058c24e8da1067e1da44108173001e3dcc063812303261f0c035416382e601e479b800f018e03dc7158163033e488478b417381523db403c8f3703e601ec7b9819b02e6040407b8f671c5613646a4877f10ae) (ReplayFast.packedGroup 6 0x15642b885751ede3b4427184a1237a02fe8059462816703a40598da1226a423c04e801505620eda059c1631ee6005479b85dd001a058c7b9800f1eda36ac3b787b709c6019404e80151e6e03cc0498e7f0002040406f830701660ac478b40b3810e07040ce8294813b005479b81631ee603cc73f800d1eea071c2ed81a900bf1ec40e780e90f62073c02f800d001e3db43da876d1b56368484a8f75002a3cdc759813b020a0d74021c0431da1017e0078f6d094203a200ac1871ee6074c074800d001e3db40cc8da11b561db4077805f03a602cc7158001013a3b4405f8177002a075c0b080211e2e021c08681cd03963dd47b5841306a1043627180930002425c18380df0a023ddc06b830f1eca4bdc7b3409d89c6074c04e800d001e3db40cc8da11b561da43cb876d01de017c00080731eea0ac41a88f17060e021c0e49096813b39fc086810f0139014600080511cfe3db4026800d014e38040cd92031e2d074e0078f6d001a073c3b48dab1b4206660be8198839f15640078f6d10521e5c7598f6f0ae201ac7ba419981664e1c71540b3801e23440078e7f01663c5c0d18049033201060be80410b1d02ce0428e7f001a0054768810f0e5a3dd40e880b320fe0c1c7ff8f6f0f0a157c41680e301ce36840cfc2af1ecd02ce00a8ed10e5a3dd473f810f001e3db40068f73016603a67ff8f6e81671284271801780e6157c3d088332379003e73f800d001e38ac00b8fff1ede058c7b9804901d2069c0d18f371e2e45646d089ad0c721da400a8ed106ba1cb47ba4015823a02fa007c001001e3dcc27a852e801f000490a8059014e11646fb86011cfe02cc6d0803f0336003c7ff8f6f05aa024c00684a501de01dc3b590590f7a04cc086801504da09347ac40b380b20004053921507ea03546fb858d0c961a0c130816300fe16f47b9407b833648ea024cf7301d239fc022800d0092368403d8f7125724b1203dc0491b4202cc7b98e7f008a003400b8fff135a01ea024c0b31ee603a473f800d0002456406a8f3702f23b440cf8f6f09c6073c7b881d3002e01220e9c04510ed012604980491ee603a42ed8f7509fe0ac478b81d30a2a146424741d380c239fc022800d0002026c75789c7060e2a747b541cf8386133c2ee847c833f02cc8ac8f37000203540bc8ed103863dcc73f800d11da073c7ba8fff0bb63dc4267847c81673dcc73f8045001a3db45028d491b421de484a8791026639fc08781111da23c5c0bc89f1283a14ac7b740498d7a3dcc0748e7f008a0004059819f0ab2073c7b780491eda456406a80171e6e05e47b88ed1099e518c918809a8093138c02441cf9cfe011400685710af23dd476888c500d5067e05986bd1ee603a473f8045033e3dbc7ff8f71099e138404d87750efe208442b8529039e45644768f370bb63dd20e7cfff1ee23dcc0068f6d095616440e78f750bb616ec79b817d14b1073e94d8503096e175a0cfc6bd1ee639fc02284e3033e3db4024c4d9094201220cfcf73016639fc006800122b2035479b81791da2043c0cf8f71099e0f720cfc0b300aa11646eb40b39ee639fc022800d1b4202cc03dc4db00f502ce7b9800d1b4228147b680e9135a067c4768f711eea4b143bc907d00d64e7c31a862b0c9a01b622b858f0aaa01b4378406b9cfe00342ac857928823b42007c001242a3ae40068df70b121a0c2a0800e802f156473f800d0002005c0cf88590af23dd476881d1282640243b78ead00d5005e00b81631ee5005e000801700d7073c6d0401781d2074c7b784e31cfe011422c8559001a361c03b87930ed220a4244801703e63b442ba8f7500d63cdc05989e31e2d01ae73f81a70bb601aa059c55908b23dbc0e980e9001a39fc022807709c61da44148489002e07cc76881dd0aea3dd42b78065010a024c0008177283207f428080df00fa0c1c0598f6a83fb3dbc0068e7f008a03a403b876900ca02147bb81fd1ed60c6c05941fda36e183c00541f3801a361c8048dff00e63c5c3108f7483a7142400089ad039f162406a419f90b23dd40cf84fd1ffe00047f18591039e14bc7b941cf8ab239fc006800109ca15e476883870a3e176c28a81cf1e6e38ac0d6923a839f021473f800d0002043c0e8882d28260c1c3cc8d810eee24d479b419f9d923ffa0ccce7f1e2e068c6d0800d1eda28147b9818789ea44120b9c001233a4faca3f41699cfe518c3cc877709aa24d20b1c4f5000214ba0a9c00d06460cbc7b38f6b01e2448209dc5590abe0414a0e8ed082133b44087807280cf39fc006800100ce0ce471582d5242904162af8628820339fc00681e503b607847688f371e2e06743f740fd8336423a05dcdab21ee0ed2035c0e3001a3ab4035876f1eea1edc4d240a9839200343cb87a7107a41b495e830708060e2c20b8f6a81333ddc1878f6680f73ab407191e680e3141c06f406b81e60034756876b0ede1ddc3db92c51b321152029c00100e20c347bb91c11ed5003e0b58f72801b01ac79b800102ca00347b9800f246e0852007c06b1e6e00347b980531b4239fc0b48ed10f0244141f7806b1e6e014c6d08e7f02d23b440eb800f001a3dcc0b280d109f213d403d9225033206ea03dc01d0bda0582029c00d1ee6059489d8d5b0083195c296400f80d63cdc00781b3001a3dcc013c6d50a59003e0358f3702ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5479b808b00861e6441f8777126612d42c8865b008e3dd42cc8f1700aa066c0d68e2b008a026c073809f0ea23d9c16a821f056e42847b24055802a3cdc0ea95810325011e7b7800f1ee23b4400b80430f3220fc499803d05523d6402385971e2d011e032800f1ee2022c73f810f08a2012c3a880151e6e076c41f89330b22000402382191cfe012c82c8777002a3cdc006819b035a04c47158241013d011ea19819500421102021c00f1ee23dbc768801708a213a401e8e7f021e019400a8f37011600340009413029601cc6ff8e81037e0e2c7ba8f171ed60aa47ac804b008612d44208753043e088c7b285df25264784193886f085e10a421885cf0e66065405682f110b5010e000808f2382005479b800f0cb64ce42ef929308621ccc09e403d9da23dbc0078f711cfe00346d0803f007a010c02a949a808700f473f8da1007e005c768810f001e3dc47b7845109d2019400a8f37011600344d6818b1eee01e47ba81d100e6467c3cc87a1043e20fc41984b50922196c99c8695105a03b40718f671c560ba4850403d9b42005c768800f1ee23dbc27480151e6e15642af8f75007a26b4241915b1fee1af42c8818b00a624cc7bb95a7108900f600a8f3703b639fc01f800f1ee23dbc22884e9001a01e47b980ef00ee1da43b988291042215ca748933096a149c3468591245e3dda00bce7f1da2043c0078f711ede13a400a8f37001a000401e8f7300863db42698e2b011a011c99d80171eea13e48e6853300ae0d1a02ac82f106640243b980b12825011e00a8fef1e6d010e768803d1ee63dbc00a8f37008e38ac02180e31cfe043c0078f7109d2022c00680010a5a4fac0b98f7503a2014c41640479da200f47b980151e6e48f40d98026807b003c7b880151e6e000426784cb1c563db402c8e05242a38040cd8f17007a03bc021d1591b4100f60e48e7f021e3dbc00a8f37001e3dc401e879920fa1ea42c98189060e16647ba81db23ba141c7bb830f062a3d9c1748f64807b07242848e7f021e003c7b88f6f09d2019400a8f37011600340398f7503b645646d089ad007e01dc01e80a90ed1005673f800d000200540e380471ee6027407985db1c5601547b6923b033607fc3da907d00be3dbc021810880bf00540e380471ee6176c00680f3013a38ac02a8f6d000248ec0cd81ff0f6a41f402c90730b7207a40078e7f08ae11e492e83b71cb63b44a3185590c964e7a021c047013a38ac7b78043135a05e49c34043801e3dc4228876d212a011c7b980f31cfe0034868804327f6368202ac047013a38ac00a8f730bb603cc0078f7109d6071c0458e7f001a132c05d8da1270e01542508f6f02f20abc1548ed11ece018408784351eee05ec2ac806b0b1620b43d0830710ae1a7418f405581e6149442987b701fa07fa023ce7f008e3db40268015001e3dc4006805f1e2e04440ce859900aa04ca02fd237008e07aa02ac8b91cf9010e00a813b0abe041402140538db21b3404c404780a63b4400a804700aa003c7b8800102d238ac9d3852d0a5e0d3c27d809880ab00540298ed1008e39fc087800f1ee213ac0e3808b001a20b43c780e51ece38ac9d3834f0a59011e2ac855f008d014eabc8da100a63c5c0ee808f01d639fc01f800f1ee2005427581c70116003400090eb060e037c27d8f770a5a0c3c36c8f6680a7368473f800f1ee21fac00a40478a163dba00acf75001e3dc40458e7f001a00547b7806509d2011c0298f73013a26b407984a11c56029c7b69387055e0aa40bc8f671eb23b4408780551ed6158c7bb830f0d7e1e3c241921280ab003c7b8808b00ce147446084650fd1014e03c8f74808f3dd400093eb001a39fc7ba80551b4200fc07580770ed21e9c3cb876d008e003c7b880151ede13a4032808b013a38ac02c805f1da2043c0e18147107a014c0f081e71e2e3dac201914e80bf3dd4023809d1c560164046805f0dca00547b7800f1ee213a4228800d1cfe01546d0803f01d601dc3b4882909161bec3b68065011600040f28053038206ac0e28f171ed6047494e91c107563ddc22d861d0072087c3a68113022a1b8c2b34053811a003c7b884e900ca022c000883d060e014c06f8f670a0e3ddc06b92f71ec90156023800100f20274715807b00f202747158f73008e029c02f800f1ee200547b784e900ca07a404580551e2e078403785071eee067c18786bf01e901be04680f300de003c7b8845109d20194045800d0002175c06f8591060e437c3c58787232620fc41987b70966122c0a9851904fa03d47b34055800201540c2923b076e41ca04ece7f034e012203cc00127d5011e00093eb001e3dc400a8f6f09d211447b68047109e1dac03c848b00ca07a4045800d1ee60cfc07984cb2972368404e90df014f07040e187aa813b1af430d8e7f009a003c7b883070d263ddc28386bb0cb6002c3008f0680f3003c7b880151ede114441580479cfe01340078f710002011c9f58f72808f208c265804680bf00547b7800f1ee239fc2ac8575293602fc76840158ae2140c24b846111da155a007ce7f002a3cdc0078e2b034e058c024400f802a3cdc0078f6d1cfe003400081631ee603cc04e80db09be13fc7ba805f038e176c0ff819b033a423c0538f171b4200846d581930ed2164403c409d82c63dcc00a8f37001e3db473f809d0166) (q (ReplayFast.packedGroup 6 0x9e0b086ed003a05a4a93802682d305841b6836f00721bb40b48173016702cc29c41738d023ae42a18557037647ec176867882d305841b7836d0a86023c01c816903c24f7422b855682d305841b6836f032240ac2e583e482c305849aa85430aae016c05f4161a6aa17ec2f7816102c711e44684161a6aa150c2ab8eb90d02161c02c8305069e09fa0afcfcf060104160828709246a003435a862282b7081c02e407183b601c20acc0c921c9054e2218ea482a3047c6de414f8caa34120a5d01300d9051e15381808283151493b8df70b4d04ee195908882633bbc16b952c823b0caca634115822a13847a841159ea613a47ab4113a18e01b2086c5b1012904269868bb0820b032c06886b30019017e02f81ad0f4504061fa911e81fb458c26140f5803a0f7a029c05300d901be1e5801d00dd03be23785c480bf075402f40ed8d020be2074c1d902b1039e1fa84868167151405940e5839253da071c1df2555036e38682da81af1a041c240bf8bde057a059c035097102c677e847881531b4c86340a78b6201b204ec3c3130102660548651179102560548bc9012a2ec40588bcd0132029a04aceff01522f2405380690d023f5c04a874117562e8c23780b1179a0e3c03483f5179e027446386dd0662528496b409597562e8c23780b1179a0e3c034868101522f2404a80b3179e42f438d84af1162212426e40b380d21a043a08fd6816302a43278bc8815302c40548657179902c65e786f501522f340348a610ca62f1c2f19521025502a60598bc7016202a2059cba300d2178c5d590c9266e21e43468eff116e2ec41fa911f0e8241045e740b18ebe01a65d180bf016201a45e7895901660f2c32a8028816701a45e7874101661c0406c8bc91772120c5198b870f7e050c38f8eea817f01a42c68bce816701a43288bce816301a42c38bce815319545e740699dfe02a45e48069178e41044588875016101a60548bc90dea2c64034867f07360fc411f8b9901662f3405dc717116222dc3f08761016f3edc0a091ca816706941df406981522f2458c8bb100da0ae40348653179902c65d190c9175502a632780a9178e02c40978b99175615cc32d8b870df22c6430d895312ae2f340db917f259a36241ff84010a1a146ca2d40b18166193c05840b385122564215846909261b14059886f004600cc84940b3851210ac3e98859211502c65e680a9178e02645d840a9815219fc17082b50c922f3458c8eff07360fc411f80b0815319245e68b1912b22ec40548eff00da0ae41cd823f0a4602c65cc8fb711661f8a054ceff163201b400d83ef0ae62f1c5d882b901522f240348683179902a62b980a78c962f1a04fc29707e102665d580990d1a2f2432885e517562f3c04ecba3263e4d2a04cc5e5266e2e8a026c2470bca0d8c15c90c7046e49e43fc87f3009a1f9444190af11d20b7c33086632352039c0d184d3063613b40e5909a80f71c244758079aa6646ea03bc351127a1e7a039c71f1d3501b60368c6100ce01cc5eb801d0f2a2e42039c0670c96019c62d80730ca6317a039c06d18c21bd40338c3318820e6c28b8ff904c24b343458b3111c20cd4615406d8caa019e0368c61003a25ec03383cb0b1a01be2c3802880cf01b40338c6080db30cc62c801d00da41246208b9118b211bc9cc80d31662316c38d88b114c221d462f934b2756145c36e8c5d1cba11ec8b440678b1a00745c885870e3e019a036cc330c0215cc620846f01a616b462d942906ee01ae38385f5168e534c2884067947e01ac6268bd702ca050c71294dd00ce260a035d3cf147e2f5c626814307ee52ec75b880310be01ac6268eb500cf30cc0bd80671dd501ae5eb8c4d0dfe16e42b48c3300cf120c3288c5a80bf06b436740578b9e140492e405587da447a029c5b11475014679e8e33034e3a1a024c5f10c31011e0a781510346358a021d4bb0975010600e8b8a805f1d1435780b9225e1c1c017403d82b6047c2a7402f8cfe0df48c1951112ea53cc2be8340804f00bc048801f012609c43408678802f00dc0128270802b1a041d6400fa832537490e85a2801b23641e34001802a368400b800f1ee2022c73f800d0002009c7b6803d0ab201047ba84eb0086129c7b9857909ee3b4429a810f03a2014c36c882d01da3d9a021c0411eea00f473f80151b4200fc00b800d117a01aa020c03d0ae2005a01ec017007a125c23080270aad00f60138f6d002a368400b800f1ee2003427b85031ee63dd42538dab01761b943b485bb0745009e73f80151b4200fc00b800d004e3dcc077803d11da3dd48a0806a807b005c9cf86350c5619440364027802e00048ce4015804e005479b8e7f000205f49c38e2b0092066c0d18f1703aa02dc3ac4027802a3cdc8ac88d10081005e00a8f37007a005c0eb817700024eb4013403d807a3dbc0078f711cfe00347b98047293620cc3b980431b4200fc2fb40438086066c0248e2b002a3cdc023800f1ee200f47b7949b105641648ac8050808f010c00a8f370336012471581b3035a26b43e38ff08087005479b801703ae00040bb8214807b156400a8f37002e075c0bb8161002a3cdc00086030435005e7b780151e6e0004768803d002e15642af8f7502fa16fc0cd9387002a3cdc71580410091005e01e80171cfe3b44087800f1ee23dbc22884e900ca) (ReplayFast.packedGroup 6 0x4c8c01b85572332534c34091fb0c7e19cc33c868b056a01c41ca8091013e31147118bfe813f15cc34090bc81231abc63c407198e230f47118bf6806f15242a28547006e039c01c4051878a0b1405085d10929011e9cc8051003a1c6c45b88bb0ec2207c2d88047084a297c327910d175e15147a180d2808f011c00e8c36808f1c6c0979399003a024452f88e10d16011c45888b710ea221c3b086c3013e547c0388ee312ba148c5534071847e04bc470801d0d164e644588875110e024452f88b70ec21b0c04f86b50662103472f87450256017476b8da900e1027e5d8930f02110246097939911c21a2c206801d008e1aa45d8871b1162221c5898a9b128a027a028c01d27320252023c19b023100f601e80470cae3d0201ec047007a195c02881550e9601545cf87110a8608f4355812a80a303340b2803d0cae194c1ab80510c9e1d2c02a80910aae032406d40cd82ca195c48385c70b1d02460b2925880a3014492c875880a3040c12e4047a91a00f632b86530c9e0144048803d07de3b4c1ab8165075e2e7c6ad83930ece033201ec09102ca195c028803d173e150c2ab86530c9e2fac891880b00b20b3c80683571fbe03a410a91dd020e0e4c15d812b1102011c06b40dba3320e4c76a409182ca036c01e880b0cae0144327865306ae163c2a1809107da155c09a82b323320a2a09ac5430aae1aac118822f21d902462c78543201a194c005864f06ae1d2c88287090122048c00b839312d61842091c2b3046a1bf206dc1650cae0144327865306ae1d2c1f78d5b075e46641c986fc807b0144327865306ae1d2c944843d02ca4edc0f1803d07520e941d582b30cce005c2b78252807b078c01e94ba80a3195c1ab816505524e1c718812324c210f41f783f7209a04ac06b80511c42036ca068185166e19dc932412382ca03fc06a86571ab5036e7ad8135025a2e4a06bcb11153236c456440bf82960252059ca4d1a4d01ee22e828480bf016475c80db0d0201e402f858907e2035c03d941905ee02cc17480bf05c20b240bc407b9d72017c06d868107e201642c48709003a01ea06bceb900be162406d868107e20164384801d01ae01ee8dc90cf27a209a43e9807b0e7d035e2a185571d72017c2c480db0d020fc486e805900f21c2400e80b3017e5344876812306e209b416382fe80bf036c06b83d302be016403c8eb900be457c2fa86af0d3200e40a881230bd6055c340863c82af1a04357922d295a358206bc8cb1d72036c02f915f02be01641de80790b0e1a0413f90ed01ae00e408f88d114d61c9c6b085d30e52130433940d781b6035c468405f80b2036c1de8587003a23440ab88cb01ae09fc8768371005a036c34090ed14d6047c02f8d6081af17f406b41578662057c0ab805901b601e42c386811d721abc170937f07a617d434c82b505ce0ba401c81510246162407a821702d24edc7108053141a40dc504415f81b6016400e802300420dc41e9840482af4c7406d4079803a01e208dc589141d036e2c3809180b2036c00d874501223f9c29c809180b2036c00d85890236024206dc0591e82162408d8ce6813b45641a44091a78e1c2400e80590a86039ca68855680bf175415f4037806e1a042fe805e811b02440bc405f858e05e202dc01d06e10166046805904be150c02d92a700be25ba02cc589011a017c02d87111d72150c95380db0e42155c23c805902ae0d2c04e840b0159055e2a1855700b60234953805f08f2016475c85870e220ecc0de81bb1b76075446d80ac81b7023402d8543254e017c2c380db15f20ecc4b2855681b73ae4266808d00b64d543168543177a009c06d89b702ae503c38882ad0761055e75c85431dca0c1206dc71102ae503c1dc40cd8e2217fc9aa408d80be016c01387110a86205c9aa405f80b64d54307826128d9016e468838100b60db41b791fb0dda1c44066805b06da0dbc06d808d0072115c2c48eb90a86017c4b093dd053e4f4202fc05b06da0dbc8fd840700be0eda06dceb900b6017c0de836d06de47ec3768711019b173429c405b80be0dbc1b686ed004e3ae42a18daf00b601641a185870a5a06f4319812b0f3a16f43918f3880bf0db401387111d72017c00f858911a2016c02c837f0e42462c85882fb05d610bc46d405f82be16246dd805f02be058434280cd0b124f64013854302c60dbc1b686ed0e221cdc39d86bb236e036a0b1c15f0b12085c75c93d906de076c8ee85cb090905860af805f1fae162410b415f819a0f0c35140cd9d7202440668d4b0062058a02fc7211d72017c8f5853b0876033202fc7212022162410b805f0e42009c75c85431c1205dc0748e010436236c064815e80bf1c841b7836d004e3ae42a18439019a00e42c482a7042e14dc02f8e0902ed033699180cc804f05841b7836d0dda1a043888027004a02cc0b9817b0b9a49dc77e80070ae22be42ad92f5051a1cfa0bdc027016614e20bcc67520aa19e20b9c027016614e401380b30e223ff4a4040b3803e1a0475c8fd701460bf477e82a101da26ca013c16106de0db437686811d72150c01384cd007223448fd84570ce619e42c482c502d202cc7eb82a10b9212141748173076e05dc0388439074e0aca0bbd3d127ba433a0b9c36f053e4f7481540b382c20db41b78eb90d02009c26680b3007105a69c383d50101))) (q (ReplayFast.packedGroup 6 0xe0438089101200241f38d7d07d21b7c3708033128200140078fcd10ea181402f89510d020b5445b887f00260044001838d0496270c3dd87c520d6209c2ae8627090604342384071806620243f0800f0012021c0428089003a247c4a189eb1afa0f9c4af894107ee1c2c2464033901200ca007c449001e001492488b31111003e00789c300e222c44438809003a022c04480af0bd2198a007c0711162221c40487e1003a001400484190036020c0488649001e46941cd85490a8e08fc13680cd00fa24e2066c0050012022c042808913d6247c49b8e471ba1003e00280711162202400e808701120d7c048839b047e37441f489428013001438d800f0012001409780cd13ca16c44df40cd800a1d7c06689290b6224ba066c0d7003a033206bc8b10fc2022404282e3047e202447b8005025e0e6c4be40cd800a04bc45887e1010a02244ad814507360012004c00f11622024004803391ee00ca004c00911c502be5d888f712fd01f60028085011201f204fc01d012325344ad400f801e01c203ec6d305c5003e4588809003a003a038c71b0009003e4a388f712e5001600285b311e60016002809112190016038800f000900ce03685b112ed00160198083010e022400e87010e82027c8b18005015e389475a8da508ce035c79280cd0ac2103c03e8f0501b6093c2a284c881b739c404380890cca1a842a091471e463c642ed898f125e0cd44f940cd882a033206bc66f0fcd033604180df0716021c0448e711e36477407b80fb073e0e7444a40af800a027c01987410e02021c04480af019a260c07180d701b5038e04480871e3a39c4332848d0cd6216c2a091471e0a3c8c78c841b0bba263a06dc01d081e471a06bc3cb1e35033604f80cd01ae172c84f40d7800a00cc04f80af019a1cd40f391630e0200742eb94b30842021c04486f101ae0e6478d40d78112021c79395330e9e3c5438189c32982187c78f40cd813e00cc00280af0e6a108404480871e4e079c73891630e02020c2c385d7097e033433a86f10e4a190483991eb0ac1033604380890bea270ca608f1f0c3e3c5414d8f1a815f1d0438087e70cde260c2cd94ec800b027c3a08701006600143f3866f1d6a260c2ef94ec800b035c04f80cd0e821c040cd80af000602140448727035e00142c38e1f0562389471b92810bb2036c43b8e33044e381a06bc09f019a035c2c382b081af1c0404280891c4a3ad46d281df0cca105c71983991d2203f2066d1630e8206c439389550b0e19941588eb4813f1c04019819b015e000c0458089013e035c07181b1035a077c2c394350b1a155c7f294ed274e3b7474480cd1e7d038e04580870e3e3cba06bc033013e1d04380801d010e022c044898301ae3c8479987e7123a3f4c4c6848d045a216c8a38f131e1a3ca420d8923128e091c32a899281af260c7128033013e1d040cd80af0006022c04481b1035a177c3938fd31d123cfc2c3858d0aae3f949d38edd019b3e1c2ee8876813f1d04380808b010a022471a8a830fce027c71289830bbe3f4c4c6905c813f021404580891c6a2a0c06b92928067022c0428089013e033407480ed1c6a2a0c7128eb51b4a505c0718033024a4abc16940eda2c603a4066809f01da39c43808e2501c60bba076c0e9019a375475a40e9813e0fd407481e103b606e2074c0cd0e02027c0438085011203a427f84c5295a175c01a8e9100f20a7c7098e151baa0e644c140e98e022a0c95585df0de23514042808b011238d406e85070a0617e44e18e491c5e0a6c71f40db810a02241e68e3281af0f2c71f40cd813e0fd42c38545010a0224380874102fe447c09e8e71148a0ac407e873b0d363a441cc8e32813f0fd4043808b0112027c3a08727223e0bc4790916312a9027e3a081ad07ea04043a38fc70e4e0bc404f8df70aae49dc2a384c6813f14b404580891e7e3e1c2ee89b913e6145c4d340999afa2502007c099001e25c204cc00f13b216b44dc40918b6616c44824071812227e2007c00f00e202462d889ce80e300744718071012216cc47f8085011223dc40687e511d2195448840918e8a020c1f781270e4e16c447285870b1a28e404580850112259c4e488e71362266c296851d02863c0470786691dbd01c603885b10b662414048888d101e23dc4bb40918e8a24a47e38681137e49244e240718e8a3f542d9900f11f1003e4fc89270e02007404c874501060fbc093872712da161c2a2858d13aa003c47789a7028601c449780910cfe522c4f28a2113e614b44dc82470a2e3b3a048c08909620f6c76c4071934e022c3408fc70e8e14b44dc89e513e6145c2378f011dd2116407e405b80e216c409785730122046402f83f5264600dc2ab846b01a61a04848806d0e2e22c445d88751012207c306823f00b632444788c1480b701c430085730122046402f83f5264600dc2ab919929a6002c8488717116221d49a585e10e0e016c378409180e2011c09785730cb618040488b3f164a2d2c37c846f0e2e034c45888af10121ff46af8066812316c4038c047025e15cc32d807116422d5c37c8717116222bc40487fd0df22cec5968e2328e235f471487650622070408b87d920de1a92038c601001604642b983f526461c4c02f80710146039c77e80ed037a163c6f184bd0b9e4972038c119025e180402f857307ea) (q (ReplayFast.packedGroup 6 0x1fd48638c54806b08fc065801d172e00cc5df8ce71752004c077846f066a4b5c58b86f700be2eda019c01d0196339c3af8033191a2e5c59e80d9047e00d47298be08067339c1cd8ce700661c6c45887f5003a2f1411f80b7a18e315a019c0bb19ce17bc02895270ebe02dc06c823f04aa3f0c0198b230e361c2c458901d0de100ce6738335006503661cd8ce6816f1d7c00e8b170e3622c445b87e10ec21b4c05b40bb99ce1d7c00e86f9073608fc06c80bb1ca62c5a06ccce70f2a2f12067c0cb172e431c61440cda5f22d9a065c00919cd032628b800a818f42041ac407f962e011c5df40798b0e397c6cd80e280ef04ac11f8f0b27223bfa02bc12b047e007408c8e531549015600e85ec8017221400592a50e3622c43fa8055073643344924055803a2e72028c2670735009604a91a900d9008e5998c67066a30b2010c3f505fe014405a40178012006a006c58d07b600941a583ed0042003438086510cae008c94d852d065601fc00b4025801a1c04328865707b619543a289070d120094a4b8a48804b0cac38080c901ba4eb485540239512238412d80cf0d75008675a8e25085a062c72f92e308521944006865704ca141400b8651001a195c13280cb01a21c0432a8e251cbe4b8c214874502fa02049c38023004200948c586d1051d005e380865500161d1400e86112332533c93a86fc801b0034328800d00aa084400480170649015638387450d5e1ce4216842926fe44bc2fa80b900ee42aa00bc00d001201540b286af26fe005a006c00d07b6015c3a2948d086643e432c4057801a0f6c02b4055841e3d02006c00d00aa007403c8009064a00f432c40558b0e1c043a280d9001a002c195865700f20074296807f0c2246644ff83a104f201540948393056501fe9c380ff010254649d685e705f901e62c6820d00af00247a0400d8012549c32981550caa24ec02b8209042214b42de9495139a00347d88fbb2982000430f8fa680af19540aa86530bde19fc0048745064a015c06480c706aa03fc10780f9020e16f42c789bb00f2126403f81810c2204e44408103296101fe30a82b3146e0d2202bc6552a4e005e082858e8013002429c8017073609541338057081a54d41f88fc301f5015e00b839b00fe1c4c3a2873b00ae0fc430b8d5a817b19fc36440b18cfe412a03fc7070dce005c004874500fe155c30b8fd50a71005e00b812f001229ca02ec73b0a0e1ce200bc71b116e1d84470868b002e10341f780090e8a0e041e18de91da610fc06683310d8616ac4f040178a72002600480fd002e0e0402e4017803a002407e812b002e02c493b405d825e3c2a004c05d00121c4c2e5858e80bb00243a28057817a0d82004c01d1cbe04bc07e80090212015c07b820f018e24241f78745225e3074894805d07ee2e9c2ad81850e3222c4404844f022503de02b89090e8a487c91a873d0dce0f3c1144057897a496c4eb40098d4e049c08580fd1cbe04bc02b86e70de61c1c38a88b1110e20243a285a1292212bc07b948307ee00244aa40578216397c09780fd0e8a1cec6f08f0b00ae242490f820f26c1049e72f812f01fa049600e8ae0821703f43a28109194e042407e8e5f025e00742a285a1120e042c0c689af183a04949af85010aa6130c3989533168d049607e8e5f0216061400e812f0e8a1cf41fb8715174e22c44049483022753845c4410b8b46118c2d2855120e1042672f812f01fa3c2a081c709003a103c28084c326be0a3433f86af04d60a1c2f9948081fb0e6c30a927681f7185c2ab40f798ce318c9a08c6481e71fd48638efe81db044c04a40e985561b5a071c3cb0051036e1ed803c809311d402440d78a8e4542048c1c509ce03cc204844501210336498804713cd00d611f80cd113a1f8c16a80b701ae08b438585ef2a4e099c01a8ba523d607d447e8382806b1c2ca9380350712055438585ef0cfe1bbc82e84bf18e5035e11f80cd113a525434586c10a12472c8da837d0e1614042f7952704aa099c0aa80d724fa0a9c14882a91c9e18440cb81f70025035e920836f07d503361ad92dc8007000c09b40c1800643aa057c0030181027e00187548133000c41e409180061e22045c0030ead02260018752810f39dc036408580b2163a041c1df03c23892007c6570b1a003c53885b114b5003e0b2801300e21c7c2c3800f010e02243df8651122602140418c8117c23d3464540859a0630347a68d14810701c4009871f0b0e003c043808902ca1efc32889130a3a07e4098808b01060212045cfa705ae3d12044c1650c020074014408782ca004c06180d11316276c1ec853503f23912007c1650c02003c72f8d9b00dd003e38f858700e202140b285870f7e004c0078c0d0ca2050c489810b1a29003e0b285870f7e003c0a190ba801f004c28e800e810b40f468140838286120c608407d978a2dbc9cc8d1e80e340ec68c404d82ea3eda019c0bb07e6109a013c01d08220252009d15d1945004668985b119bd003e2968eee8013173ca30873c800b0134001c0051b9e00744048009010e003c00180991285000e00780031012001447b8fc512c5003e03880031012001438b86f7001e23dc02f8978801f003c01389508007007403880331012003c00480050106021c04489431afa0fa44a0835f0e16000c04f85ef073636bc37882591f85) (ReplayFast.packedGroup 6 0x1a44e080170ebe16b4004871b11621fd400e8989139624ac4a788cd015200da034c05300d20e6c13382551f86005c035870b0de101ae00b8011086d01a61cd875f003a08c41224067801200145714061800a049202dc00516b20014004871b1176207c45b876100b616c42128c7680b71c6c45887f5003a1c4c0344053800a29ca01bc38b0e3622dc45d8761103e472c7df8d93215a0c6c048402381e64122002c023000a151403040078a8a151c3758681011a00da002c05b00120074011810d001601ac38d88b110ea008c9a585e1000a0944029812b0d0220241fa86010b5a16c4007855729a6019c03a818524a60ad418180070cf101d60a081ba80d71c6c4588875000a014c09583f5004601ac05181bd0aae002c0f4915926964eac86485b10dba1c4c0428c931a560f24706870f043a0cc4056406b8aae0014029812b0e3622c443a806b00461804235935101a618142f0807504de466423c94d31c1247ec2d88f7b1a564f7c3878289145e191a03ac0050e260212035c0231caa0182029c23f1c721c6a011c11900b61c6c458887500fa1bbc1b3807500d6008c0298a931761014e38d88b1101221d41c5800505aa1c4c4a4855700a611ac0c2935124a633e4074828900020f24042406b9526311a011c07500fa0d9c002805f001e16ac007871b115e3dec035806d0046334a03ac07d06ce001402f8075001e16ac035806d129211a46754075800a0fd4991807d06ce1bb4377871b11621fd443a805f079e01fc234834d004208fc945807480ff12f400a407d8e3622c443a800507ea01f4991807f006e1c2c55986f080ff33b438585ab001e15145598b4680fb1c6c4588875000a017c2f2930d26a208fc09f871b08d601fc66a88af1a6e01f203fc46b24ee50a203eccd30b5601de93b800e80eb31148638bae80d716ac04a40478b42003a002c0470009017619983fa8047179437b83ba800b017438d88b110ea00142d88075001e008c1a98b5c8047151402d80050b621c2c00e8b15129201ac01140758b56001602d871b11621fd43008713003a025405f894916e60f5c3858545000a01ae23485cb045501a600280be80bb011ca13400580d201b4002871b24ee22c423588750fea2024863805d16e23494031c86d030a014a02ec24726a22dd2002c06d00d227d46998b79000a0bca029c2bb24ed013e02c8b7b0cb61af4385801d00b20b540318bad19ee33a44de8c430e36002437b899506c622c463b80a500ee346c1f98809009e08fc025927706620cdc15d818524a6520c15a82bd07ee0ff420d8ccd05f6093402e81ad01421eec2998955247e014a031c65b003a16c403680951a520d8c38d80090dee40fc45888b7191e0294539880910721d84027804b24ee11ac15d81852906002c2c783fd062e1a3c4638165095a0cdc06040618b5a003a02bcfa31f3e16647954053822a0262013cc710b62320a00dc36325a9005e00d80270c2a006c00b9527004e2fcc2ab4035929628f2013c39b0037016c00d402396b64e645d7401b8012006c389801d0046323c01a8c850b12356c013806b023500d6004802317ca1be40058c8f003a1c6445b8839003616ac007927708d601ac64c8fb918ed008e5fe80090e26006c32d800b00ae1be40cd8023174e0fe401a87191c461d9471488b1115e22ec03081c310121ff440f94e128e2107408b830b044a0c4407887d70fb2242c83e906f01ca163c0b28149015e12042b2403580be16243b192ca80471be400480570036002c16a80350b121c6445888b7101220e4011826300c601d42ab846b1bee014c627806d18c63ee4621405387f238a48d394e080471be4004801d0e3222ec40f88b110121fd401183f913d245fc5ec8a5e80470b540438023118e319a01ac6f9003a1c6445888bb1012207c01a8a331ca627a402940358df2002438c801b001600d461a40718d4215aa01ac2d506f222dc3b0803519d234c469340359176207c2d891b119e900ce77d8582804f16ac00740138c22002a008c47508ee47aa007c013001e004432a8013804e194c539801319ce00cc37a801d0e2e22c443a90c9175200cc0098ce70dea1c5c45888752192031c0138a6127322d52019c0c7004e339c530801d0066193c5b59399178100ce063802719ce2984329801d01962efc6448b691a3a1c6c40288b111760fdc3fa8809103e10749908c54804f339c019875f006a339c013871b116221d400e801317622efc9d58ba8806b009c01a8ce30b62345a01aca7319ce00cc02f80130e3622c443a88af0bca4d449d5846b19a21bdca3b8c3e8067009c019803500e201f45b68ce70e3622c443a8b690bca004c9a58b5480fb339c065871b1176207c45b8761273232242128d1280e300d41b9803319ce1c6c45887f500e2004c03f807d218e2cba03fc0c719ce1c6c45887f5218e22dc3b0819b0d8e498c28b8521165e1fd43f082e506f6011436d407d866a033a038c6d319cd00d66738035047e0e6c673801d00fd00d60198ce70196009c38d88b10fc200745cb8bb1162e45dc5c74033806600745e2403399ce0dcc03e86d319ce1c6c45887f5016d009e038802719ce00cc9cc80c7006a03341fa8681099a017c073805b0e3609441c688b11f8621d42ab846b265216da019c03314e500d611f803519ce00cc9c8871b1162)))) (q (q (ReplayFast.packedGroup 6 0xf486380ad0ff2001c43c88390aae11ac00480b3002a001403f4015a18e1fd440c87f3215e0fe48bd8d7d083e0cd40c281e9076e01f2002c46b177a183459c8004801303bc00540038006013c0294003800600249e38015002e0024001801d012a029c00283ed011a37a400d80b90e0e02b41a583630e8a001c010813d01ba036c06f802505f608fc99a4025814202a200dc015002e001403480350165000e008808700d20294053801d012a0d8c042800905aa005400b804f003600140179335049202bc067935110e621ec43a90af1076212c44d86c70b1e002c07e8165000609d41fe84dd0cba0092017c015002e01a40278011010e006c00285e5005e1b0432f889b09a24ee201ac68d113e226c0a6802f89ae165200dc64b015e02cc34685e90df603bc40a814c8013006c004864b0165002605680150036005c0538061003a02541b1868d0bd24c6c0c280072856002200dc0a7003a005400b8005012a006c0304015805e023405680a9002200d42f780390b1e005402c4035800a004404380ad000e0294053801d012a0d8c01a8085012200bc16a865b0aae11ac02480b30bc64ca437d93bf20ae21cc43e82430a7a14fc857881f00ba092404a8363013e022c83787db058200941f483fd0311012600380110d02007438386af0bea42f423486f10d3200541a28370806b4c74017c0a7003a01243a2804d06c60184017800517be091c05990c70e0e1abc2fa93572a3e1fcc39c80510ffa42bc1fb8025056a19ec170840f296213fc39280870c12368c40880ba805f012403080690e8a013c33f802f016602b407f8fd52292018c04b8011006a021c24f852d015e03bc72540498092013600e80b68093029c1b18061010a0cd40248005048e2f7c026917b01660ad402882890d8a11a2024c061066a016c05681810cfe17bc0308049011a029c02780af24be0fe40288477000e042202dc67f0bde023403480a7047e04e48bd85ad00a2001c072914d021100e61fa8038802b03a400a4059841608146f1836b13ed00e61db9361037a02f4073836b0146273434c80e5007100d600880e5006a032a01bc0f31355008e08182a301e6003e7d48f2d0b323e92004c00f238e0022008c01d00be161c01180050022150c2ab846b006e16c404a80d300c100de03f807502a601f2011c587009e02bc29680110a86155c2c486150c1e02ec01180f500be00dc9c39159055e041c7a4806103f2016a011c5870b1202ec2a185570c26183c23b804f015e14b4008802300be0fbc8f4890f283200dc03d84391fa900de74d83491b924fbc0b6811f2201008e2c380a88023161c2c4802311a2031c05d80110e2201641e18037016a14b40578f8301620d9430793e6818f00440aa8022816b143c11c82d08023008c2c480a9279a150c2ab80110e221ae4378403d809e02d201bc3c30079008e2c38059000a150c2ab801d08d6042c0118061006e1f442d880c68217007405b8005048e00142a1855708d61f4405341098e1647ac378410382063eb2036c01d08d6025412387d100d9041e7208f8d05ba3d72082ceef02ce3d22081cfaf0b323cc2080c04f0a59011e003804680431c1c6f080470d6e008207fc6b301d2036c8fc400b8952002a07ec4ad001503ee23f800a81f3120400540f78946002a079c4a5001503c628e800a81df120c005400f8b4e003a076c5a9001d03a625e800e81cf063400740e5897e003a06ec5d1001d036e2e7800e81b3053c04340d7803a036a065c47501ad00f600e803c809f195c0658653000a007432780b301b2013c03a854d00f903660658653000a007432780b300160434864887d0b621fec030824701d9034e0a98050819f11bc00540cd8e3e3d12053c0a7009d032e3a18def0151031e03a824700f902fe28a800a815b164405640198032056a05ec18f001d001600282f28177001419240b7800a060a05ac0050c1502ce002893a8163001439740af800a16f2056c00519cd02a60028f40814b001479a4099800a2742048c00513e9023600289fa810f00146864085800a325a03fc005180901f60028b6080eb00145da4071800a336a035c00518fd01a60028cf080cf00145794063800a2c22030c00516f1016e0028b4280a7001469a4051800a306a027c005189500de0028b368047001458e4021881e130a00bc637000b0014095823f0e3622c400e80228013168c00740078a8a003a002c0170e3622c43fa800b0012007401b870b000a1d7c1cd95270bde19fc0288653047e09547e186f102720d7c00891eb06ea02f405884bf08be297c0a3800f0b5a223c58a8335172900160028a73006e013c003855729a60fd4991801704a2040434083cf00a649742e78729069a1d6c12f802080a737dc25e9241069a02d2027c04f002e1c2c01b80530cfa123453c91d70d421ab40388da7082a151411d8ebd0aae37dc158926704b9014e00b804f006e11a4002871b116e20e400580530a8a155c235805b19d2349c69193e31a09016e002871b1176207c45b87610166019c2128b58809f00dc00b870b0a86017c389837900a6172c1158658806f013c01b80690e3622c4404800514c22e9c637806100c62d62027c069006e005c002871318de02cc027805a80d300dc3af8e5507360954716801d245649da01bc0370ca6014a01bc00f000a) (q (ReplayFast.packedGroup 5 0x41474d401b8006161c001816502e2531432a806e8033000c00581650239005e2c68002801b000c48980ef0199002e00183db002e002c006933f0006003400b800b0e920fb494182f50341003600187490032003494440198202000c005802b0b1a006400d801f0cae00945158b1b025a2a5a00fc0030b1a007c0278a2a803f000c005802b0022035c5948b6516ee2c6c0b78a96803700640108003001616345688003002e002c015858d00221d2400d8701008602545b18b25003e2a4200dc00301e201cc00d87a50faa53145e5816d221100660108018804b000c00880170ca24e7c2c68e9b1d2e015407981711aad008600186550056163403c401980061954001801901ae00ac00880170ca24e7c235800b0b1a0084012802f155201045e88bbb03e203bc0a18f450f4a3baa017c02f183e2c340b78d0e805f054c6a8812d1571009604a8c1902a6349a010c00300321c740158011002e002c2c687490086006c078809500da03646098b01003f050c72b401b800601cc04e81048033000c00680030b1a002c00880170ca24e7c32b816b1422006416180ef0af500667558e4b034e3d4a00bc077001616ba00ac6550005003e01d80028017000c3a4871f07de16346f3800b270e1d641578081003250d43e3400b8006195c296800a8013002402b400b8006003c008800b0e3e194438e802b0026234c24d400f80061c7438f86570ca2002c2c6801100aa11b400f802d00620344a9e93831ba60312005c00307de4a0c001865100221c7438f83ef264615542c687491bce015406a800f001609e4312400f800600442c683ef26460154309871d0aaa00ac019825f29a1002e00187490245002615180f7001d001e3288002800b043c8b0400380061d1400280a907de0fc41068b83015a01dc5a4929106c10016008858e8007000c2d8803d00060074053804f00ea16cc00280ad000e155c005807f0012002c03f806b014e0fe402780af007a107440e87610d8d0026033806b002201c414180bb0dfe0fe4235823f015e0d8c198833500fa0fd400a81e90bb20edc22781850ffe20d442e926528e200242b3804b24aa481c099401587ea0fe44038891030a09cc1db889907a1002e001804f015e01ac2d98067015a001c2ab8005047e14b404c803d00160cd403e83310022001c2ab804f0b1e0f2413780151e9245641598289072e196200ac5d908363ebc7cd80db06d1002e0028003002201c402780af003a01ac03a803d014e11ac363911b1136227445181f903f607b43fa8837103e404c07e800b00ba012c07c80c0800b000c02780af00d6007403a80a7002201c42d980670132) (ReplayFast.packedGroup 4 0xe07180028017002c09d8002805b002c08e800280571efc00140279b36000a012c00b192100860058026803f002c20b401b8016327a00cc00b17cd004e38f8002800b002c5f140018006163400580031d360064008800700363e9c0008013270e04747208f49034e007c2ab81b50106211a000c0030016001c00d8fa700223a6c00c871d0002372401f800527b2085c6dd819b005603bc53a80211e620444099878d0f261e9c3b780251dde072435240258016085c9e68dbb27b2006400e80248057002c10b93cd033636ec9ec8e9b007e004400e801914d20084798811102661e343c987970ede37fc777802583ae44f47f28bd31f1a0fd411895231eb900860cd8011003250740d68d811dde3904070810f02661e442d8877901350016005800700363e9c00880191e9200140cd832101de07ba002c0011b923d240758e9b007e00640028f3102224582002c01900223d240008dc901d63a6c01f941d000a3bba00fc00b064203bc50d40018006001c00d8fa700ca004474d8171270e0aa415791591c82195414e8f5d1f1a3d24022806f00020e44a62822107c61de477780fb021e022200dc0030022244a00cc0190692000c2c3800300363d240eb816502ba1e94016812106de1c1437886b900dd006e00c8dc902da3a6a00cc0190036))) (q (ReplayFast.packedGroup 3 0x5c402384970011002e000801d002a00a2003c001003a05c401440018022005c0004005804603b2000c02b009e00040198011000a03c401740058022013c68580bf19b1000600c80070ab20a0400280ef1dd6000400681671d2d00060b2802d0016371401b8000800b0064002800719de004466b8281009e050c775801b1d8207e469689ed004200040558159001e007c4804021819233aa00dc165005a002c6b780f3000100160028011004100160028019809e0092002c01b000a013c00c80f10065006e2ac80070286013c1408eeb01de006c019c52d000100be0648cd2804b005c296816b0001006e00d80f10049) (q (ReplayFast.packedGroup 1 0x400e8011002e000a002c009009e023c01880930186034429a80150aaa004400b8027000e125c0024009802e00440058011011e00c404980d1004e) (ReplayFast.packedGroup 0 0x98015000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38494 : (runProg 6 (evenMask 217) (s38494,get4 s38494 0) p38494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h74 h84 h93 h100 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z782,Z4714,Z782,Z782⟩,⟨Z1559,(R Z5460 u102 102),Z1559,Z1559⟩,⟨Z2560,(R Z6900 u74 74),Z2560,Z2560⟩⟩,⟨⟨(R Z189 u100 100),Z3786,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z945 84),Z4895,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,Z5617,Z1770,Z1770⟩,⟨(R u126 Z2807 126),(R Z7100 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4069,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1126,(R Z5036 u112 112),Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R Z5750 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7278,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4412 u93 93),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1336 u122 122),Z5304,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2234,Z6771,Z2234,Z2234⟩,⟨Z3382,(R Z7645 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4772 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5500,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2633,(R Z6936 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z287,Z3830,Z287,Z287⟩,⟨(R u84 Z1008 84),Z4944,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,(R (R Z5654 u100 100) u102 102),Z1819,Z1819⟩,⟨(R u127 Z2853 127),(R Z7138 u74 74),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4198 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),(R Z5211 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2049,Z5833,Z2049,Z2049⟩,⟨(R u126 Z3201 126),Z7337,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4478 u100 100),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1375,(R Z5355 u100 100),Z1375,Z1375⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6808 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3430,(R Z7743 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,(R Z4820 u93 93),Z869,Z869⟩,⟨Z1655,(R (R (R Z5535 u93 93) u102 102) u112 112),Z1655,Z1655⟩,⟨Z2657,(R Z6996 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),Z3875,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R (R Z4972 u93 93) u112 112),Z1046,Z1046⟩,⟨(R Z1919 u102 102),(R (R Z5689 u100 100) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7192 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z500,Z4255,Z500,Z500⟩,⟨(R u84 Z1209 84),Z5241,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2105 u42 42),Z6718,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7434 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4532 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1424,Z5392,Z1424,Z1424⟩,⟨Z2423,(R Z6839 u28 28),Z2423,Z2423⟩,Z3493⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3742,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),(R Z4854 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1700 65),(R (R Z5570 u93 93) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7056 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z3998,Z334,Z334⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4997 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5727 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z7238 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z544,Z4306,Z544,Z544⟩,⟨(R u57 Z1239 57),(R Z5266 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2208,(R Z6745 u74 74),Z2208,Z2208⟩,⟨Z3335,Z7547,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z746 71),Z4640,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1461,Z5435,Z1461,Z1461⟩,⟨Z2507,Z6869,Z2507,Z2507⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z790,Z4736,Z790,Z790⟩,⟨(R Z1579 u63 63),Z5476,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6906,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R Z4925 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,Z5626,Z1787,Z1787⟩,⟨(R Z2821 u102 102),(R Z7112 u74 74),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z370 71),Z4092,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R Z5040 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5798 u112 112),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7298,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z621,(R Z4428 u102 102),Z621,Z621⟩,⟨(R (R Z1340 u74 74) u122 122),Z5321,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6780,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3388,(R Z7689 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z4778,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1635,(R Z5513 u93 93),Z1635,Z1635⟩,⟨(R u116 Z2640 116),Z6954,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R Z296 u102 102),Z3837,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4949,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5658 u100 100) u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2858,(R Z7152 u74 74),Z2858,Z2858⟩⟩,⟨⟨Z443,(R Z4211 u102 102),Z443,Z443⟩,⟨(R u71 Z1171 71),Z5219,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2054,(R Z5841 u112 112),Z2054,Z2054⟩,⟨(R u127 Z3245 127),Z7347,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4492 u100 100),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1384,(R Z5365 u102 102),Z1384,Z1384⟩,⟨(R Z2347 u125 125),Z6812,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,(R Z7751 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z884,(R Z4831 u112 112),Z884,Z884⟩,⟨Z1659,(R (R Z5539 u93 93) u102 102),Z1659,Z1659⟩,⟨(R u116 Z2693 116),Z7016,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3923,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1062,(R Z4977 u93 93),Z1062,Z1062⟩,⟨Z1923,(R Z5696 u100 100),Z1923,Z1923⟩,⟨(R u116 Z2905 116),Z7204,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z515,(R Z4268 u100 100),Z515,Z515⟩,⟨Z1217,(R Z5250 u100 100),Z1217,Z1217⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6724,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3303 126),(R Z7448 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4543 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1428 84),(R Z5398 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2438,(R Z6843 u28 28),Z2438,Z2438⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,(R Z4869 u112 112),Z907,Z907⟩,⟨Z1706,(R Z5578 u93 93),Z1706,Z1706⟩,⟨Z2755,(R Z7063 u74 74),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z338 7),Z4014,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R (R Z5005 u102 102) u112 112),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R (R Z5732 u102 102) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z7249 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z548,Z4334,Z548,Z548⟩,⟨(R u121 Z1270 121),Z5286,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u44 44),Z6750,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3351,Z7581,Z3351,Z3351⟩⟩,⟨⟨Z758,(R Z4654 u112 112),Z758,Z758⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5443 u100 100) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6886 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z801,(R Z4740 u102 102),Z801,Z801⟩,⟨(R u127 Z1589 127),Z5483,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2596,Z6919,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3822,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4930 u112 112),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1791,(R Z5633 u112 112),Z1791,Z1791⟩,⟨Z2829,(R Z7123 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z392 1),Z4099,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),Z5052,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,Z5808,Z2036,Z2036⟩,⟨(R u121 Z3060 121),(R Z7310 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4444 u112 112),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1361,(R (R Z5333 u93 93) u112 112),Z1361,Z1361⟩,⟨Z2295,Z6785,Z2295,Z2295⟩,⟨Z3415,Z7698,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z4788 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1642,(R (R (R Z5521 u93 93) u100 100) u102 102),Z1642,Z1642⟩,⟨(R u116 Z2645 116),Z6966,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3859,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4959 u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1879,(R (R Z5673 u100 100) u112 112),Z1879,Z1879⟩,⟨Z2864,(R Z7158 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z461,(R Z4228 u112 112),Z461,Z461⟩,⟨Z1182,(R (R Z5228 u93 93) u112 112),Z1182,Z1182⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5847 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3255 127),(R Z7357 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z686,(R Z4519 u102 102),Z686,Z686⟩,⟨Z1389,(R Z5369 u102 102),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6818,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3469,(R Z7762 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R (R Z4838 u100 100) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1672 1),(R Z5556 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7028,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3939,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1074 u93 93),(R Z4984 u112 112),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u46 Z1929 46),(R Z5717 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2913,(R Z7217 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z522,Z4279,Z522,Z522⟩,⟨Z1222,(R Z5256 u100 100),Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z6734 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z7468,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R Z4548 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1432,Z5409,Z1432,Z1432⟩,⟨(R u127 Z2443 127),Z6849,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3506⟩⟩,⟨⟨⟨Z156,Z3763,Z156,Z156⟩,⟨Z915,(R Z4876 u112 112),Z915,Z915⟩,⟨(R Z1734 u42 42),(R Z5599 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2764,(R Z7075 u74 74),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),(R Z4024 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1112,(R Z5009 u102 102),Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R (R Z5736 u102 102) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7254 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4358,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1282 u93 93),(R Z5292 u112 112),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2220 108),Z6756,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3357,(R Z7591 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z771,(R Z4662 u112 112),Z771,Z771⟩,⟨(R u126 Z1544 126),(R Z5448 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),(R Z6890 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z808 u112 112),Z4745,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1606,(R Z5491 u112 112),Z1606,Z1606⟩,⟨(R Z2611 u122 122),Z6925,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z268,Z3826,Z268,Z268⟩,⟨(R u84 Z1004 84),Z4935,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1814 u100 100),Z5638,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2849 u63 63),(R (R Z7131 u28 28) u74 74),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z402 1),Z4114,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1148 7),(R Z5201 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R Z5820 u112 112),Z2044,Z2044⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7332,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4470 u100 100) u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1368,(R Z5345 u112 112),Z1368,Z1368⟩,⟨Z2310,Z6794,Z2310,Z2310⟩,⟨Z3424,(R Z7735 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z4810,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1651,(R (R Z5529 u93 93) u100 100),Z1651,Z1651⟩,⟨Z2651,(R Z6982 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z309 7),Z3863,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1032,Z4963,Z1032,Z1032⟩,⟨Z1908,(R Z5683 u100 100),Z1908,Z1908⟩,⟨(R u127 Z2869 127),Z7176,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z466 u42 42),Z4243,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1203 u20 20),(R Z5235 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,(R Z6713 u74 74),Z2083,Z2083⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7416,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4527 u102 102) u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1393,(R Z5383 u112 112),Z1393,Z1393⟩,⟨Z2401,(R Z6829 u28 28),Z2401,Z2401⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,(R Z4850 u102 102),Z897,Z897⟩,⟨(R u65 Z1692 65),(R (R Z5566 u93 93) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7046 u74 74),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3986,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,Z4988,Z1079,Z1079⟩,⟨Z1937,(R Z5722 u102 102),Z1937,Z1937⟩,⟨(R u116 Z2923 116),(R Z7228 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z538,(R Z4288 u112 112),Z538,Z538⟩,⟨(R u84 Z1227 84),(R Z5262 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2189,(R Z6739 u74 74),Z2189,Z2189⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R Z4623 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1437 84),(R Z5425 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u46 Z2458 46),Z6863,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3522⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3780,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R Z4886 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5603 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2770 u125 125),(R (R Z7085 u28 28) u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4055,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,Z5030,Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R Z5743 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z7267,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4387 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5296 u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2224 108),Z6763,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩,⟨⟨Z777,(R Z4667 u112 112),Z777,Z777⟩,⟨Z1554,(R Z5456 u102 102),Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R Z6894 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z783,Z4716,Z783,Z783⟩,⟨Z1564,(R Z5461 u102 102),Z1564,Z1564⟩,⟨Z2570,Z6901,Z2570,Z2570⟩⟩,⟨⟨Z194,Z3789,Z194,Z194⟩,⟨(R u84 Z947 84),Z4922,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,(R Z5618 u112 112),Z1773,Z1773⟩,⟨(R u126 Z2809 126),(R Z7102 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4078 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1127,(R Z5037 u112 112),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R Z5789 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z7294,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z593 u74 74),(R Z4414 u93 93),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5315 u100 100),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2235,Z6772,Z2235,Z2235⟩,⟨Z3384,(R Z7647 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z4773 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5509 u93 93) u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2634 u52 52),Z6937,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z290,Z3832,Z290,Z290⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4945 u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1822,(R (R Z5655 u100 100) u102 102),Z1822,Z1822⟩,⟨Z2854,(R Z7140 u74 74),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z430 65),Z4203,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),Z5214,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2050,(R Z5838 u112 112),Z2050,Z2050⟩,⟨(R u126 Z3203 126),Z7338,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z657,(R (R Z4485 u100 100) u112 112),Z657,Z657⟩,⟨Z1378,(R (R Z5356 u100 100) u112 112),Z1378,Z1378⟩,⟨(R (R Z2344 u110 110) u125 125),Z6809,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3433,(R Z7745 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,(R Z4823 u93 93),Z873,Z873⟩,⟨Z1656,(R (R Z5536 u93 93) u102 102),Z1656,Z1656⟩,⟨Z2658,(R Z7000 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1049,(R Z4973 u93 93),Z1049,Z1049⟩,⟨(R Z1920 u102 102),(R (R Z5690 u100 100) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7195,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z503,(R Z4259 u93 93),Z503,Z503⟩,⟨Z1212,Z5245,Z1212,Z1212⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6719,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7437,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4535 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1425 84),Z5393,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2425 u63 63),(R Z6840 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3749,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R Z4855 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1701 65),(R Z5572 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7058 u28 28) u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4002 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4998 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5728 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7241,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z545,(R Z4315 u93 93),Z545,Z545⟩,⟨(R u57 Z1242 57),(R Z5278 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,(R Z6747 u74 74),Z2209,Z2209⟩,⟨Z3337,Z7549,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),(R Z4650 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5436 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6875,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z795,(R Z4737 u93 93),Z795,Z795⟩,⟨Z1584,Z5478,Z1584,Z1584⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6907 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R Z4926 u102 102),Z969,Z969⟩,⟨Z1788,Z5627,Z1788,Z1788⟩,⟨Z2825,(R Z7113 u74 74),Z2825,Z2825⟩⟩,⟨⟨Z386,(R Z4094 u112 112),Z386,Z386⟩,⟨(R u7 Z1135 7),Z5043,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2031,(R Z5799 u112 112),Z2031,Z2031⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7300,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z625,Z4440,Z625,Z625⟩,⟨Z1341,Z5324,Z1341,Z1341⟩,⟨(R u108 Z2278 108),Z6781,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3390,(R Z7690 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4781,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,(R (R Z5514 u93 93) u112 112),Z1637,Z1637⟩,⟨(R u116 Z2642 116),(R Z6961 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R Z297 u102 102),Z3840,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1013 84),(R Z4955 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5659 u100 100) u102 102),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u127 Z2859 127),(R Z7153 u74 74),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z446,(R Z4212 u102 102),Z446,Z446⟩,⟨(R u71 Z1172 71),(R (R Z5223 u93 93) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2055,(R Z5843 u112 112),Z2055,Z2055⟩,⟨(R u127 Z3246 127),(R Z7354 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4502 u100 100),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1386,(R (R Z5366 u102 102) u112 112),Z1386,Z1386⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6813,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3445,(R Z7753 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z4832,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),(R (R Z5540 u93 93) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7017,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3927 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u93 93),(R Z4980 u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1925,(R Z5700 u100 100),Z1925,Z1925⟩,⟨Z2908,(R Z7205 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z517,(R Z4270 u102 102),Z517,Z517⟩,⟨(R u84 Z1219 84),(R (R Z5251 u100 100) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2121 121),Z6726,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3305 126),(R Z7450 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4544 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1429 84),(R Z5399 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 Z2439 127),(R Z6845 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,Z4870,Z908,Z908⟩,⟨Z1712,(R (R Z5587 u100 100) u102 102),Z1712,Z1712⟩,⟨Z2757,(R Z7070 u74 74),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z339 7),(R Z4021 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1107,(R Z5006 u102 102),Z1107,Z1107⟩,⟨(R u7 Z1992 7),(R (R Z5733 u102 102) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z7250 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,(R Z4342 u112 112),Z551,Z551⟩,⟨(R u121 Z1271 121),Z5287,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2216 108),Z6752,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3352,(R Z7588 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z764,(R Z4655 u112 112),Z764,Z764⟩,⟨(R u126 Z1539 126),(R Z5445 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2521 57),(R Z6887 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z805,Z4742,Z805,Z805⟩,⟨(R u127 Z1597 127),(R Z5488 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u116 Z2598 116),Z6920,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1001 84),Z4931,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1805,(R Z5634 u112 112),Z1805,Z1805⟩,⟨Z2832,(R (R Z7128 u28 28) u74 74),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z395 1),Z4100,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1143 7),(R Z5196 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,(R Z5817 u112 112),Z2038,Z2038⟩,⟨Z3071,Z7314,Z3071,Z3071⟩⟩,⟨⟨Z647,Z4447,Z647,Z647⟩,⟨(R Z1363 u28 28),(R Z5338 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2300 46),Z6786,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3417,Z7713,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4792 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1644,(R (R (R Z5525 u93 93) u100 100) u112 112),Z1644,Z1644⟩,⟨(R u116 Z2646 116),(R Z6972 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3860,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1017 84),Z4960,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,(R Z5675 u100 100),Z1893,Z1893⟩,⟨(R u127 Z2865 127),(R Z7164 u74 74),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z462 u42 42),Z4230,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1191,(R Z5229 u93 93),Z1191,Z1191⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5848 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3256 127),Z7364,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,(R Z4523 u102 102),Z692,Z692⟩,⟨Z1390,(R Z5370 u102 102),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6819 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3692,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R (R Z4842 u100 100) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1674 1),(R (R Z5559 u93 93) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7030,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3947 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1075 u93 93),Z4985,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1931,(R (R Z5718 u102 102) u112 112),Z1931,Z1931⟩,⟨Z2914,Z7220,Z2914,Z2914⟩⟩,⟨⟨Z523,(R Z4285 u112 112),Z523,Z523⟩,⟨Z1223,(R Z5259 u102 102),Z1223,Z1223⟩,⟨(R u121 Z2128 121),(R Z6735 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z7469,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R Z4594 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1433,Z5413,Z1433,Z1433⟩,⟨(R u127 Z2444 127),Z6851,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3517⟩⟩,⟨⟨⟨Z159,Z3775,Z159,Z159⟩,⟨Z917,(R Z4883 u112 112),Z917,Z917⟩,⟨Z1735,(R Z5600 u102 102),Z1735,Z1735⟩,⟨(R Z2766 u125 125),(R Z7077 u74 74),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4030,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R Z5010 u102 102),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5739 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7256 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z577,(R Z4371 u93 93),Z577,Z577⟩,⟨Z1288,(R Z5293 u112 112),Z1288,Z1288⟩,⟨(R u108 Z2221 108),Z6757,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3359,(R Z7592 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z773,(R Z4663 u112 112),Z773,Z773⟩,⟨(R u126 Z1545 126),(R Z5449 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2542 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z809 u112 112),Z4746,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1614,(R Z5492 u112 112),Z1614,Z1614⟩,⟨Z2613,Z6926,Z2613,Z2613⟩⟩,⟨⟨Z269,Z3827,Z269,Z269⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4938 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1815 u100 100),Z5639,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2850 u63 63),(R (R Z7132 u28 28) u74 74),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4116,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1149 7),Z5205,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2046,(R Z5821 u112 112),Z2046,Z2046⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7333 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4471 u100 100) u102 102),Z652,Z652⟩,⟨Z1370,Z5346,Z1370,Z1370⟩,⟨Z2332,Z6795,Z2332,Z2332⟩,⟨Z3425,(R Z7736 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3658,Z35,Z35⟩,⟨(R u65 Z856 65),(R (R Z4815 u93 93) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1652,(R (R Z5530 u93 93) u100 100),Z1652,Z1652⟩,⟨Z2652,(R Z6993 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),Z3864,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1038,(R (R Z4968 u93 93) u102 102),Z1038,Z1038⟩,⟨Z1909,(R Z5685 u100 100),Z1909,Z1909⟩,⟨Z2874,(R Z7178 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z493,Z4244,Z493,Z493⟩,⟨(R Z1205 u20 20),(R Z5236 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),Z6714,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7418,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R (R Z4528 u102 102) u112 112),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨Z1421,Z5387,Z1421,Z1421⟩,⟨Z2402,Z6831,Z2402,Z2402⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,(R Z4851 u102 102),Z899,Z899⟩,⟨(R u65 Z1694 65),(R (R Z5567 u93 93) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2719,(R Z7048 u74 74),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),Z3990,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R (R Z4991 u100 100) u102 102),Z1082,Z1082⟩,⟨(R u46 Z1939 46),(R Z5723 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2928,Z7231,Z2928,Z2928⟩⟩,⟨⟨Z540,Z4291,Z540,Z540⟩,⟨Z1228,(R Z5263 u102 102),Z1228,Z1228⟩,⟨Z2202,(R Z6740 u74 74),Z2202,Z2202⟩,⟨Z3327,(R Z7502 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z740 71),(R Z4624 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1438 84),(R Z5426 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2463,Z6864,Z2463,Z2463⟩,Z3524⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3782,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),(R Z4887 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,(R Z5604 u102 102),Z1765,Z1765⟩,⟨(R Z2771 u125 125),(R Z7088 u74 74),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4061,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1123,Z5032,Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R Z5745 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z7272,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4396 u93 93) u112 112),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5299,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2225 108),Z6766,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3376,Z7613,Z3376,Z3376⟩⟩,⟨⟨Z778,(R Z4668 u112 112),Z778,Z778⟩,⟨Z1555,(R (R Z5457 u102 102) u112 112),Z1555,Z1555⟩,⟨(R u121 Z2550 121),(R Z6895 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z785,Z4722,Z785,Z785⟩,⟨Z1574,(R Z5462 u102 102),Z1574,Z1574⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6903,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z4923 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1779,Z5619,Z1779,Z1779⟩,⟨(R u126 Z2813 126),(R Z7107 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4079 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1128,(R Z5038 u112 112),Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R Z5796 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z7295,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,(R Z4416 u93 93),Z599,Z599⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5316 u102 102),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2241,Z6774,Z2241,Z2241⟩,⟨Z3385,(R Z7651 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4775,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5510 u93 93) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6939,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z294,Z3833,Z294,Z294⟩,⟨(R u84 Z1010 84),Z4946,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,(R (R (R Z5656 u100 100) u102 102) u112 112),Z1825,Z1825⟩,⟨Z2855,(R Z7145 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z431 65),(R Z4208 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),(R Z5215 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R Z5839 u112 112),Z2052,Z2052⟩,⟨(R u126 Z3208 126),Z7340,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4486 u100 100) u112 112),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1379,(R Z5357 u100 100),Z1379,Z1379⟩,⟨(R (R Z2345 u110 110) u125 125),Z6810,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3437,(R Z7748 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z881,(R Z4826 u100 100),Z881,Z881⟩,⟨Z1657,(R (R Z5537 u93 93) u102 102),Z1657,Z1657⟩,⟨Z2659,Z7002,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),Z3895,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1053,(R Z4975 u93 93),Z1053,Z1053⟩,⟨(R Z1921 u102 102),(R (R Z5691 u100 100) u112 112),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7197,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z512,(R Z4260 u93 93),Z512,Z512⟩,⟨(R u84 Z1213 84),(R (R Z5247 u100 100) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6720,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7446 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4539 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1426,Z5394,Z1426,Z1426⟩,⟨(R Z2426 u63 63),(R Z6841 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3496⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),(R Z4856 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),(R Z5573 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2748,(R Z7059 u74 74),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z336 7),(R Z4006 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5000 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5729 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7243,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z546,(R Z4322 u100 100),Z546,Z546⟩,⟨(R u57 Z1248 57),Z5282,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),Z6748,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3339,(R Z7568 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z749 71),(R Z4651 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5437,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z6884 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z796,Z4738,Z796,Z796⟩,⟨(R u127 Z1586 127),(R Z5481 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6910,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3809,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),Z4928,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1789,Z5629,Z1789,Z1789⟩,⟨Z2826,(R (R Z7118 u28 28) u74 74),Z2826,Z2826⟩⟩,⟨⟨Z387,(R Z4095 u112 112),Z387,Z387⟩,⟨(R u7 Z1137 7),Z5044,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2033,(R Z5800 u112 112),Z2033,Z2033⟩,⟨(R u121 Z3058 121),Z7301,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z629,(R Z4442 u112 112),Z629,Z629⟩,⟨Z1355,(R (R Z5329 u93 93) u102 102),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6782,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3412,(R Z7692 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z4782,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1638,(R Z5515 u93 93),Z1638,Z1638⟩,⟨(R u116 Z2643 116),Z6964,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z298 u102 102),Z3854,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4957,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5660 u100 100) u102 102),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u127 Z2860 127),(R Z7155 u74 74),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z452,(R Z4226 u112 112),Z452,Z452⟩,⟨(R u71 Z1174 71),(R (R Z5224 u93 93) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5844 u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3247 127),(R Z7355 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z680,(R Z4508 u100 100),Z680,Z680⟩,⟨Z1387,(R Z5367 u102 102),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6815,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3446,(R Z7754 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z4834,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),(R (R Z5552 u93 93) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2697 116),Z7019,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3930 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1072,Z4982,Z1072,Z1072⟩,⟨(R u46 Z1926 46),(R Z5703 u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u116 Z2910 116),Z7208,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z518,(R Z4271 u102 102),Z518,Z518⟩,⟨(R u84 Z1220 84),(R Z5252 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2123 121),(R Z6731 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z7461,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R Z4546 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1430,(R Z5400 u112 112),Z1430,Z1430⟩,⟨Z2440,(R Z6847 u28 28),Z2440,Z2440⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z4871,Z909,Z909⟩,⟨Z1715,(R (R Z5591 u100 100) u112 112),Z1715,Z1715⟩,⟨Z2758,(R (R Z7072 u28 28) u74 74),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z340 7),(R Z4022 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R Z5007 u102 102),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R (R Z5734 u102 102) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z7251 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,(R Z4343 u112 112),Z557,Z557⟩,⟨(R u121 Z1276 121),Z5288,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2217 108),Z6753,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3353,(R Z7589 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z768,(R Z4656 u112 112),Z768,Z768⟩,⟨(R u126 Z1541 126),(R Z5446 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),(R Z6888 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u112 112),Z4743,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u127 Z1598 127),(R Z5489 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u116 Z2602 116),(R Z6922 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u84 Z1002 84),Z4933,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1808,(R Z5635 u112 112),Z1808,Z1808⟩,⟨Z2838,(R (R Z7129 u28 28) u74 74),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z396 1),Z4104,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R Z5197 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z5818 u112 112),Z2041,Z2041⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7320,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),Z4458,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1364 u28 28),(R Z5341 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2302 46),Z6787,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3418,Z7715,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z4804,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1646,(R (R Z5526 u93 93) u100 100),Z1646,Z1646⟩,⟨(R u116 Z2647 116),Z6976,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3861,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,Z4961,Z1023,Z1023⟩,⟨Z1894,(R (R Z5680 u100 100) u112 112),Z1894,Z1894⟩,⟨(R u127 Z2866 127),(R Z7166 u74 74),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z464 u42 42),Z4234,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1197,(R Z5231 u93 93),Z1197,Z1197⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5850 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3257 127),Z7406,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z4524 u102 102),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1391,(R Z5371 u102 102),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6821,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R Z4843 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1675 1),(R Z5560 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7037 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3974,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,Z4986,Z1076,Z1076⟩,⟨(R u46 Z1933 46),(R Z5719 u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u116 Z2916 116),Z7222,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z529,(R Z4286 u112 112),Z529,Z529⟩,⟨(R u84 Z1225 84),(R Z5260 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6737 u74 74),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3323,Z7471,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z733 71),(R Z4595 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1434 84),(R (R Z5420 u93 93) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u127 Z2446 127),Z6860,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3519⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3776,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z928,(R Z4884 u112 112),Z928,Z928⟩,⟨(R u106 Z1746 106),(R (R Z5601 u102 102) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2767 u125 125),(R Z7083 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4038,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1118,Z5024,Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R Z5740 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z7258,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z578,(R (R Z4378 u93 93) u102 102),Z578,Z578⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5294 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2222 108),Z6758,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3372,(R Z7594 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z774,(R Z4665 u112 112),Z774,Z774⟩,⟨(R u126 Z1546 126),(R Z5452 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2544 121),(R Z6892 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z810 u112 112),Z4747,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2625,Z6927,Z2625,Z2625⟩⟩,⟨⟨Z270,Z3828,Z270,Z270⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4940 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1816 u100 100),Z5640,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2851 u63 63),(R (R Z7134 u28 28) u74 74),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4190,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),Z5206,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,Z5823,Z2047,Z2047⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7334,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z653,(R (R Z4472 u100 100) u102 102),Z653,Z653⟩,⟨Z1372,(R (R Z5352 u100 100) u102 102),Z1372,Z1372⟩,⟨Z2334,(R Z6796 u28 28),Z2334,Z2334⟩,⟨Z3427,(R Z7741 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R Z4817 u93 93),Z859,Z859⟩,⟨Z1653,(R (R Z5533 u93 93) u102 102),Z1653,Z1653⟩,⟨Z2655,(R Z6994 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z3866,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1041,(R Z4970 u93 93),Z1041,Z1041⟩,⟨Z1911,(R (R Z5687 u100 100) u112 112),Z1911,Z1911⟩,⟨Z2878,Z7181,Z2878,Z2878⟩⟩,⟨⟨Z496,Z4246,Z496,Z496⟩,⟨Z1206,Z5239,Z1206,Z1206⟩,⟨(R u57 Z2097 57),Z6716,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7424 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R Z4529 u102 102),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨(R u84 Z1422 84),(R Z5390 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2408,Z6832,Z2408,Z2408⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3718,Z88,Z88⟩,⟨(R u84 Z901 84),(R (R Z4852 u102 102) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),(R (R Z5568 u93 93) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z7050 u74 74),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),Z3992,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R (R Z4995 u100 100) u112 112),Z1088,Z1088⟩,⟨(R Z1947 u54 54),(R (R Z5725 u102 102) u112 112),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2939 57),Z7232,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z541,Z4296,Z541,Z541⟩,⟨Z1232,(R Z5264 u102 102),Z1232,Z1232⟩,⟨Z2204,(R Z6741 u74 74),Z2204,Z2204⟩,⟨Z3328,(R Z7526 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z742 71),Z4628,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1440 84),(R Z5428 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u46 Z2469 46),Z6866,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3525⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3783,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),Z4889,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1767,(R Z5605 u102 102),Z1767,Z1767⟩,⟨(R u126 Z2800 126),(R Z7090 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4065 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1124,Z5033,Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R Z5747 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),Z7273,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4399 u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1316,Z5300,Z1316,Z1316⟩,⟨Z2226,Z6767,Z2226,Z2226⟩,⟨Z3378,Z7615,Z3378,Z3378⟩⟩,⟨⟨Z779,Z4686,Z779,Z779⟩,⟨Z1556,(R Z5458 u102 102),Z1556,Z1556⟩,⟨(R u121 Z2551 121),(R Z6896 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,Z4734,Z787,Z787⟩,⟨(R Z1578 u63 63),(R Z5474 u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6905,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),Z4924,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1782,(R Z5625 u112 112),Z1782,Z1782⟩,⟨(R u126 Z2816 126),(R (R Z7108 u28 28) u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4080 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R Z5039 u112 112),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z5797 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7297 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z620,(R Z4423 u100 100),Z620,Z620⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5320 u112 112),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6779,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3386,Z7673,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R Z4777 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1633,(R Z5512 u93 93),Z1633,Z1633⟩,⟨(R Z2637 u52 52),Z6941,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3835,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4947,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1831,(R (R Z5657 u100 100) u102 102),Z1831,Z1831⟩,⟨(R u127 Z2856 127),(R Z7147 u74 74),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4210 u102 102),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u71 Z1169 71),Z5217,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,(R Z5840 u112 112),Z2053,Z2053⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7342,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z663,(R (R Z4487 u100 100) u112 112),Z663,Z663⟩,⟨Z1381,(R Z5361 u100 100),Z1381,Z1381⟩,⟨(R (R Z2346 u110 110) u125 125),Z6811,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,(R Z7749 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,Z4829,Z882,Z882⟩,⟨Z1658,(R (R Z5538 u93 93) u102 102),Z1658,Z1658⟩,⟨Z2665,Z7004,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),Z3915,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,(R Z4976 u93 93),Z1056,Z1056⟩,⟨(R Z1922 u102 102),(R Z5695 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7203,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z514,Z4263,Z514,Z514⟩,⟨(R u84 Z1215 84),(R Z5249 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6721 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3301 126),(R Z7447 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4542 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1427,(R Z5397 u112 112),Z1427,Z1427⟩,⟨(R Z2427 u63 63),(R Z6842 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),(R Z4857 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),(R Z5574 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2749,(R Z7061 u74 74),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z337 7),(R Z4007 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R Z5004 u102 102),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z5730 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z7248 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z547,(R Z4327 u102 102),Z547,Z547⟩,⟨(R u121 Z1265 121),(R Z5285 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2212 u44 44),Z6749,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3341,(R Z7578 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),(R Z4652 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5440,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),(R Z6885 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z798,(R Z4739 u100 100),Z798,Z798⟩,⟨(R u127 Z1588 127),Z5482,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u116 Z2589 116),Z6912,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3821,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z998 84),Z4929,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1790,(R Z5632 u112 112),Z1790,Z1790⟩,⟨Z2828,(R Z7121 u74 74),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z389 1),Z4098,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5051,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,Z5804,Z2035,Z2035⟩,⟨(R u121 Z3059 121),Z7302,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z632,(R Z4443 u112 112),Z632,Z632⟩,⟨Z1358,(R Z5332 u93 93),Z1358,Z1358⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6783 u28 28),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3413,(R Z7696 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4787 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,(R Z5516 u93 93),Z1640,Z1640⟩,⟨(R u116 Z2644 116),Z6965,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3858,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4958,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,(R (R Z5661 u100 100) u102 102),Z1871,Z1871⟩,⟨(R u127 Z2862 127),(R Z7157 u74 74),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z457,(R Z4227 u112 112),Z457,Z457⟩,⟨(R u71 Z1175 71),(R Z5227 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5845 u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3254 127),(R Z7356 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z681,(R Z4518 u102 102),Z681,Z681⟩,⟨Z1388,(R Z5368 u102 102),Z1388,Z1388⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6817,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3447,(R Z7760 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z888 u20 20),Z4835,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1668 1),(R Z5553 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7026,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3931 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1073 u93 93),Z4983,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1928,(R Z5705 u100 100),Z1928,Z1928⟩,⟨(R u116 Z2911 116),Z7210,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z519,(R Z4272 u102 102),Z519,Z519⟩,⟨(R u84 Z1221 84),(R Z5253 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2125 121),(R Z6733 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z7463,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R Z4547 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1431 84),(R Z5401 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u127 Z2441 127),Z6848,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z910,Z4873,Z910,Z910⟩,⟨Z1724,(R Z5592 u100 100),Z1724,Z1724⟩,⟨Z2761,(R Z7073 u74 74),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z341 7),(R Z4023 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1109,(R Z5008 u102 102),Z1109,Z1109⟩,⟨(R u7 Z1995 7),(R (R Z5735 u102 102) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z7252 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4350,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u121 Z1277 121),Z5289,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2219 108),(R Z6754 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3355,(R Z7590 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z770,(R Z4659 u112 112),Z770,Z770⟩,⟨(R u126 Z1542 126),(R (R Z5447 u100 100) u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2538 121),(R Z6889 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z807 u112 112),(R Z4744 u112 112),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R Z1600 u93 93),(R Z5490 u112 112),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2605,Z6923,Z2605,Z2605⟩⟩,⟨⟨Z267,Z3825,Z267,Z267⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4934,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1813 u100 100),(R Z5636 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2848,(R (R Z7130 u28 28) u74 74),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z398 1),Z4112,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z5200,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R Z5819 u112 112),Z2042,Z2042⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7322 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4469 u100 100) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1365 u28 28),Z5344,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2304 46),Z6788,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3422,(R Z7734 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3654,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z4806 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1649,(R (R Z5527 u93 93) u100 100),Z1649,Z1649⟩,⟨(R u116 Z2649 116),Z6979,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3862,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1030,Z4962,Z1030,Z1030⟩,⟨Z1897,(R Z5682 u100 100),Z1897,Z1897⟩,⟨(R u127 Z2868 127),Z7173,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z465 u42 42),Z4239,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1202,(R Z5233 u93 93),Z1202,Z1202⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5857,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7413 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R (R Z4526 u102 102) u112 112),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨Z1392,Z5382,Z1392,Z1392⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6822,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z895,(R Z4846 u100 100),Z895,Z895⟩,⟨(R u65 Z1689 65),(R Z5563 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7043 u28 28) u74 74),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3976,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,Z4987,Z1077,Z1077⟩,⟨(R u46 Z1935 46),(R Z5720 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u116 Z2921 116),Z7227,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z535,(R Z4287 u112 112),Z535,Z535⟩,⟨(R u84 Z1226 84),(R (R Z5261 u102 102) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R Z6738 u28 28) u74 74),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨Z3325,Z7474,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z736 71),Z4610,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1435 84),(R (R Z5424 u93 93) u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2449 u112 112),Z6862,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3521⟩⟩,⟨⟨⟨Z163,Z3778,Z163,Z163⟩,⟨Z935,(R Z4885 u112 112),Z935,Z935⟩,⟨(R u106 Z1758 106),(R Z5602 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2769 u125 125),(R Z7084 u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4042,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,(R Z5029 u112 112),Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R Z5741 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z7265,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4379 u93 93) u102 102),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5295 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z6759,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z775,(R Z4666 u112 112),Z775,Z775⟩,⟨Z1553,(R Z5455 u102 102),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z6893 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,Z4748,Z811,Z811⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5496,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6934,Z2632,Z2632⟩⟩,⟨⟨Z272,Z3829,Z272,Z272⟩,⟨(R u84 Z1007 84),(R Z4941 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1817,Z5644,Z1817,Z1817⟩,⟨Z2852,(R (R Z7136 u28 28) u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z427 65),Z4191,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),(R Z5210 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2048,Z5825,Z2048,Z2048⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7336,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z654,(R Z4477 u100 100),Z654,Z654⟩,⟨Z1373,(R Z5354 u100 100),Z1373,Z1373⟩,⟨Z2336,Z6807,Z2336,Z2336⟩,⟨Z3428,(R Z7742 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R (R Z4819 u93 93) u112 112),Z864,Z864⟩,⟨Z1654,(R (R Z5534 u93 93) u102 102),Z1654,Z1654⟩,⟨Z2656,(R Z6995 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),Z3868,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,(R Z4971 u93 93),Z1044,Z1044⟩,⟨Z1914,(R (R Z5688 u100 100) u112 112),Z1914,Z1914⟩,⟨Z2888,Z7183,Z2888,Z2888⟩⟩,⟨⟨Z499,Z4248,Z499,Z499⟩,⟨(R Z1207 u20 20),(R Z5240 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2099 57),Z6717,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7428,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z705,(R Z4531 u102 102),Z705,Z705⟩,⟨Z1423,Z5391,Z1423,Z1423⟩,⟨Z2412,Z6834,Z2412,Z2412⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R Z4853 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),(R (R Z5569 u93 93) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7055 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3996 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4996 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,(R Z5726 u102 102),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z7233,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z543,Z4303,Z543,Z543⟩,⟨Z1235,(R Z5265 u102 102),Z1235,Z1235⟩,⟨Z2207,(R Z6743 u74 74),Z2207,Z2207⟩,⟨Z3333,Z7532,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),Z4632,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1443,(R Z5432 u102 102),Z1443,Z1443⟩,⟨(R (R Z2479 u44 44) u64 64),Z6868,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3527⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3784,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z943,Z4891,Z943,Z943⟩,⟨Z1768,(R Z5606 u102 102),Z1768,Z1768⟩,⟨(R u126 Z2803 126),(R (R Z7097 u28 28) u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4067 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1125,Z5034,Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R Z5748 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z7275,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4407 u93 93),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1319,Z5303,Z1319,Z1319⟩,⟨Z2233,(R Z6769 u28 28),Z2233,Z2233⟩,⟨Z3380,(R Z7633 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z780,Z4712,Z780,Z780⟩,⟨Z1558,(R Z5459 u102 102),Z1558,Z1558⟩,⟨Z2556,(R Z6898 u74 74),Z2556,Z2556⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38494 ok38494)
