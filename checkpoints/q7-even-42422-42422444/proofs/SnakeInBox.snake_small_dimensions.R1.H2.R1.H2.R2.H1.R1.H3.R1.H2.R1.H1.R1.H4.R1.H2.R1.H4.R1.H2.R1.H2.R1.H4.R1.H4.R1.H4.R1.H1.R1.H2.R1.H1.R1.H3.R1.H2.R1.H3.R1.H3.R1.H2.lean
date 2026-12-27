import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s35842 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837764098891923500) (lf 90117) (lf 90117)) (node (lf 3288719399) (lf 139653413142630) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 1144039662160740410) (lf 14698602707) (lf 14698602707)) (node (lf 62129856716849) (lf 5903651739295679725588) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 1053959970750283862) (lf 2214731785) (lf 2214731785)) (node (lf 94905178124558541550665770) (lf 8634040091381441675308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 8412697194487219961932) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310388927) (lf 8781623039076013375510) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407194837147) (lf 1035927980323160092) (lf 120407194837147) (lf 120407194837147)) (node (lf 125358554316997) (lf 1035944474608189524) (lf 125358554316997) (lf 125358554316997)) (node (lf 123709622460577) (lf 8634085152666482901082) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244351) (lf 8560262121186212380714) (lf 3244351) (lf 3244351))) (node (node (lf 12148121769) (lf 1008900885806055468) (lf 12148121769) (lf 12148121769)) (node (lf 100344827939109294114947084) (lf 1053958873251922004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404841) (lf 7674737322161552801800) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457387) (lf 8781650092559614853200) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 123157383151712) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 837769597792239660) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 981901273039798344) (lf 48934106488855) (lf 48934106488855)) (node (lf 16174948529) (lf 8560081965106489327636) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252833928) (lf 139653413011558) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094009373) (lf 8855473077860397006892) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 8855491109851092566092) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 6494019613846566944800) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 981870486714122268) (lf 88521223397517) (lf 88521223397517)) (node (lf 40136939708425) (lf 139652607934554) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603340847951945826) (lf 1144042963245809760) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3408201) (lf 7969903263730184568880) (lf 3408201) (lf 3408201))) (node (node (lf 127005875314855) (lf 17047126184) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449747535) (lf 1053965470321688672) (lf 7449747535) (lf 7449747535)) (node (lf 131407411765419) (lf 7231790286609372577804) (lf 131407411765419) (lf 131407411765419)) (lf 3449251))) (node (node (node (lf 614411) (lf 102264782520378) (lf 614411) (lf 614411)) (node (lf 1080961229026328744) (lf 8486340038001930223660) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976533143) (lf 1035947767908483144) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 8781370837496880168982) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 819749700650762268) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516157) (lf 102266661568570) (lf 516157) (lf 516157)) (node (lf 123710025195727) (lf 8412724220483030745172) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 7969876233336327274528) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745161) (lf 102266795786298) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726957799) (lf 882793496149786656) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473749) (lf 7674737355146901635140) (lf 3473749) (lf 3473749))) (node (node (lf 128104984289417) (lf 117659019165768) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040845519) (lf 981886979388538938) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 7453178237092054122508) (lf 7315497005) (lf 7315497005)) (lf 112155286896647))) (node (node (node (lf 385055) (lf 963882480644571212) (lf 385055) (lf 385055)) (node (lf 100617327796375) (lf 8265060173910305767468) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 1080992560946430024) (lf 6510288981) (lf 6510288981)) (node (lf 206716105719896) (lf 7453367393773962166294) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 88520954912905) (lf 963869286773473308) (lf 88520954912905) (lf 88520954912905)) (node (lf 1859783) (lf 128654940913736) (lf 1859783) (lf 1859783)) (node (lf 9371954918370892693662) (lf 1144034166481567830) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211559) (lf 8781623044573571514400) (lf 3211559) (lf 3211559))) (node (node (lf 6509830161) (lf 8634085118581622439964) (lf 6509830161) (lf 6509830161)) (node (lf 129207314784459) (lf 131953610063944) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870068535266164902) (lf 1044949471014486096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 8560199086184591867974) (lf 3408225) (lf 3408225))) (node (node (lf 128655344107691) (lf 1053958872312397908) (lf 128655344107691) (lf 128655344107691)) (node (lf 123709085556881) (lf 8412670162993851039802) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192058031) (lf 7969786150348663422988) (lf 132507192058031) (lf 132507192058031)) (lf 954848893110747164)))) (node (node (node (node (lf 286731) (lf 1008900884732313644) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 837768498280611884) (lf 4228243499) (lf 4228243499)) (node (lf 12544200349672429731908) (lf 8855491099955487916090) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13577312605488510795824) (lf 7231844334202947633172) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 1026940572009267290) (lf 5436088337) (lf 5436088337)) (node (lf 105015911276715) (lf 8412697176895033917484) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 1144034165810479180) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089201) (lf 6494019610548032061466) (lf 2089201) (lf 2089201))) (node (node (lf 119857371906203) (lf 837755297430192156) (lf 119857371906203) (lf 119857371906203)) (node (lf 12027736546106405347334) (lf 981902378591273046) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6913040483) (lf 8855464095949909688410) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 7969849220534656024624) (lf 3440961) (lf 3440961))) (node (node (lf 12081004712) (lf 12215287976) (lf 12081004712) (lf 12081004712)) (node (lf 114912724082829) (lf 1026938374999277654) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110461608) (lf 7969930263337716285448) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 131953476173936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 963870387358842924) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1053958868151468104) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 7674737328758622568468) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 774711505353801756) (lf 1220629) (lf 1220629)) (node (lf 105015911309487) (lf 102266796671034) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241820749) (lf 8265105231896812109908) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 7231916398394055458848) (lf 3293449) (lf 3293449))) (node (node (lf 87971467575444) (lf 1053928081825792028) (lf 87971467575444) (lf 87971467575444)) (node (lf 57730333745223) (lf 1080987067951743072) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 1144040764490956900) (lf 15638241477) (lf 15638241477)) (node (lf 3244363) (lf 8560262124484747264048) (lf 3244363) (lf 3244363))) (node (node (lf 126456052383911) (lf 116560447733844) (lf 126456052383911) (lf 126456052383911)) (node (lf 6375989319) (lf 1053967669344944228) (lf 6375989319) (lf 6375989319)) (node (lf 130857655943338) (lf 7969660049559096819724) (lf 130857655943338) (lf 130857655943338)) (lf 3219847))) (node (node (node (lf 81000833945388945089052676) (lf 1026922979823222842) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080961228892078224) (lf 918828887084433452) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8191327264458147414166) (lf 1026943867054456904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974951) (lf 7010555464011580047382) (lf 974951) (lf 974951))) (node (node (lf 118208171548823) (lf 7822194192156302082076) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228259873) (lf 1026922981702271034) (lf 4228259873) (lf 4228259873)) (node (lf 123710025162911) (lf 1144037464882282580) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277079) (lf 7674737335355692335136) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 8855392004271011168284) (lf 10805829783) (lf 10805829783)) (node (lf 50033081294923) (lf 1008908583326974010) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608413863) (lf 972881981371777086) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 7969903274725300846660) (lf 3359067) (lf 3359067))) (node (node (lf 58827831877675) (lf 128654135607368) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843418185) (lf 1053944574500208698) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929839) (lf 7305631306099873546252) (lf 62129856929839) (lf 62129856929839)) (lf 123151745351687))) (node (node (node (lf 1302673) (lf 963886878691082324) (lf 1302673) (lf 1302673)) (node (lf 135801968320663) (lf 1144026467081486380) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764505) (lf 8043735291414593568844) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007725) (lf 7453376400973216923670) (lf 1007725) (lf 1007725))) (node (node (lf 720660063086346376) (lf 1035926880811532316) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 963882482523619404) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 8855446079352376918102) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 7010555475006696325162) (lf 3326247) (lf 3326247))) (node (node (lf 123705863954585) (lf 8855464061865049227292) (lf 123705863954585) (lf 123705863954585)) (node (lf 1053962173398221003) (lf 981896881167351884) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7047274597) (lf 5460866824533992112136) (lf 7047274597) (lf 7047274597)) (node (lf 3375461) (lf 8781587036667273412678) (lf 3375461) (lf 3375461))) (node (node (lf 26941055131661) (lf 1008923975550238806) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322190992) (lf 8265105217603160948794) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773485263) (lf 7969876222341210996748) (lf 140203773485263) (lf 140203773485263)) (lf 1053928084913078300)))) (node (node (node (node (lf 1409359877) (lf 139649520697388) (lf 1409359877) (lf 1409359877)) (node (lf 7449600047) (lf 963869287847215148) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708356) (lf 981896874993221704) (lf 118761551708356) (lf 118761551708356)) (node (lf 132507192074449) (lf 8781370836397368541204) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456909) (lf 1053965468308422752) (lf 11879456909) (lf 11879456909)) (node (lf 104466155454618) (lf 8412724198492798189612) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060489244874) (lf 1144037464345411660) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162371) (lf 7969876230037792391194) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 8264979100320919928860) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430101703) (lf 1053959972629332054) (lf 14430101703) (lf 14430101703)) (node (lf 15504023779) (lf 8855491117547673960538) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 7674728336952530599984) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 116560313516116) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 139652339515478) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1925227) (lf 8781695088973470040072) (lf 1925227) (lf 1925227)) (lf 3457393))) (node (node (node (lf 92369178460297) (lf 117659959230550) (lf 92369178460297) (lf 92369178460297)) (node (lf 11216124826914795126800) (lf 1053942379906416684) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748167) (lf 1008923970718318664) (lf 119311441748167) (lf 119311441748167)) (node (lf 811091) (lf 8560262109091584475156) (lf 811091) (lf 811091))) (node (node (lf 117110136316053) (lf 918826693429919772) (lf 117110136316053) (lf 117110136316053)) (node (lf 140200551866527) (lf 117659959459926) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690034775) (lf 8855401042256591503444) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 7231979448788838760480) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 8265060165114212745244) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 1080989266974998628) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 1144046262183395430) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 7969876249829001691198) (lf 3211601) (lf 3211601))) (node (node (lf 11342766217) (lf 125356540756068) (lf 11342766217) (lf 11342766217)) (node (lf 14027448519) (lf 1080990366620844134) (lf 14027448519) (lf 14027448519)) (node (lf 7315742821) (lf 5903633720499123699724) (lf 7315742821) (lf 7315742821)) (lf 3441021))) (node (node (node (lf 112711552868493) (lf 117657945423944) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 1008900880974020652) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 139653009899592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 7969786155846221561878) (lf 17114783959) (lf 17114783959))) (node (node (lf 117658348617879) (lf 8633850931400998748188) (lf 117658348617879) (lf 117658348617879)) (node (lf 401441) (lf 139650460450874) (lf 401441) (lf 401441)) (node (lf 140202699612367) (lf 8634112170965712289876) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391773) (lf 8781541979780278698016) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 8265123215508996046876) (lf 12819095707) (lf 12819095707)) (node (lf 12175328513094859710474) (lf 112162400469064) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 135805726941383) (lf 1044942873944719428) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 8781587035567761784900) (lf 3490139) (lf 3490139))) (node (node (lf 90068884532267569981440010) (lf 963882481718313036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192721) (lf 8043699252721969889338) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143398363182) (lf 8560009903114404757516) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 131948912115719))) (node (node (node (lf 1695903) (lf 1035944472729141332) (lf 1695903) (lf 1695903)) (node (lf 1107986125593821334) (lf 8412670155297269645356) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008925627905638552) (lf 8634031101774372962380) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 892989) (lf 7674755344256643710998) (lf 892989) (lf 892989))) (node (node (lf 972865490711134344) (lf 837769596718497820) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 55531042086981) (lf 1035940076561678412) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517664) (lf 8855464093750886432854) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 7969786166841337839658) (lf 3440941) (lf 3440941))) (node (node (lf 123705863905425) (lf 8855491083462813499420) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388921869) (lf 1053954475205410892) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047274569) (lf 7231916385199915925512) (lf 7047274569) (lf 7047274569)) (node (lf 3506533) (lf 8781650087062056714310) (lf 3506533) (lf 3506533))) (node (node (lf 11068532865973856059404) (lf 1080983768611553370) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 8412697184591615311930) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 8781541968785162420236) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 11275534408)))) (node (node (node (node (lf 4630683653) (lf 112162266873932) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 1035926881885274156) (lf 16040468655) (lf 16040468655)) (node (lf 118761551593620) (lf 1053954470104891464) (lf 118761551593620) (lf 118761551593620)) (node (lf 132507191877809) (lf 7010555462912068419604) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940553) (lf 1053967667331678308) (lf 14026940553) (lf 14026940553)) (node (lf 4094124077) (lf 8486529189186280128556) (lf 4094124077) (lf 4094124077)) (node (lf 999919527894007962) (lf 1144039663368699980) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260675) (lf 7674737332057157451802) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280084) (lf 1144016570402947100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 126458200178887) (lf 1026940573888315482) (lf 126458200178887) (lf 126458200178887)) (node (lf 1892579) (lf 8855464099248444571744) (lf 1892579) (lf 1892579)) (node (lf 3227975) (lf 7674737344151785357360) (lf 3227975) (lf 3227975))) (node (node (lf 1324114368627269638) (lf 125356406538340) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1695823) (lf 1080983769551077466) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261609002) (lf 6124985642184786214924) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3252619))) (node (node (node (lf 92369178460297) (lf 126456052252774) (lf 92369178460297) (lf 92369178460297)) (node (lf 97318390276241) (lf 7527109346167288709164) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804250415303) (lf 1080981565829988424) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 7305631311597431685142) (lf 2023651) (lf 2023651))) (node (node (lf 116560313385109) (lf 1008898685977493532) (lf 116560313385109) (lf 116560313385109)) (node (lf 1144019321196298398) (lf 126456052482150) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 12913153249393756454942) (lf 8486484175180238897236) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244303) (lf 8560145022098342395936) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 8855355975473992138780) (lf 6375612447) (lf 6375612447)) (node (lf 57729259970569) (lf 139653413240934) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798886) (lf 936825696562053132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 7969930293024530235454) (lf 3342673) (lf 3342673))) (node (node (lf 128104447402121) (lf 17047142568) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972619) (lf 139654084345968) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 7453160222693544607756) (lf 7584194637) (lf 7584194637)) (lf 3383707))) (node (node (node (lf 112161729937549) (lf 128653061865544) (lf 112161729937549) (lf 112161729937549)) (node (lf 12148170901) (lf 1080958476085690412) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348809) (lf 139653278367816) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 7305766419586253045782) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280507029) (lf 837768497206870044) (lf 119307280507029) (lf 119307280507029)) (node (lf 1728709) (lf 119858847760456) (lf 1728709) (lf 1728709)) (node (lf 9371954918371161194702) (lf 1144042962440503380) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178785) (lf 8560226086891635212320) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 8855419025868775440412) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 123157516910664) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266394310) (lf 936859781422514250) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277151) (lf 8560289157077627813956) (lf 3277151) (lf 3277151))) (node (node (lf 129205167055019) (lf 963886879764824148) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901350691461298454544) (lf 1144026468021010490) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192090831) (lf 7010555458514021908492) (lf 132507192090831) (lf 132507192090831)) (lf 774704908015599644))) (node (node (node (lf 1140957193) (lf 981902376712224854) (lf 1140957193) (lf 1140957193)) (node (lf 34638710399003) (lf 1144030865128063020) (lf 34638710399003) (lf 34638710399003)) (node (lf 123159866671256) (lf 8412679180088710447180) (lf 123159866671256) (lf 123159866671256)) (node (lf 17114783967) (lf 8560226081394077073430) (lf 17114783967) (lf 17114783967))) (node (node (lf 50031738740763) (lf 963870386285101084) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295867589) (lf 963886880570130516) (lf 14295867589) (lf 14295867589)) (node (lf 15101321433) (lf 8855491115348650704982) (lf 15101321433) (lf 15101321433)) (node (lf 3309873) (lf 7969885246033140170794) (lf 3309873) (lf 3309873))) (node (node (lf 1008894837687255184) (lf 918828893258481708) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 59928551710733) (lf 981901279213862996) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584161865) (lf 7305793433487435923464) (lf 7584161865) (lf 7584161865)) (node (lf 3309929) (lf 8191327260602071187536) (lf 3309929) (lf 3309929))) (node (node (lf 11611234445) (lf 1035953269895905380) (lf 11611234445) (lf 11611234445)) (node (lf 6107619411) (lf 8855446063959214129210) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762097385646) (lf 8781587004781436207116) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 125355601100900))))) (node (node (node (node (node (lf 155653) (lf 94568201125932) (lf 155653) (lf 155653)) (node (lf 4228259887) (lf 139653681578090) (lf 4228259887) (lf 4228259887)) (node (lf 1761491) (lf 8634112156672061128762) (lf 1761491) (lf 1761491)) (node (lf 62129454063665) (lf 6493947549655459119124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473609) (lf 1080981568514555990) (lf 3288473609) (lf 3288473609)) (node (lf 94905178124558541550665754) (lf 8855401020266358947884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 8486484170782192386124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310257855) (lf 7231844337501482516506) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120409073885339) (lf 1053942378832674844) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 1053958873117704276) (lf 1630279) (lf 1630279)) (node (lf 15101206689) (lf 8855446081551400173658) (lf 15101206689) (lf 15101206689)) (node (lf 3277119) (lf 8781623050071129653290) (lf 3277119) (lf 3277119))) (node (node (lf 15369347241) (lf 1053936882079842348) (lf 15369347241) (lf 15369347241)) (node (lf 100344827939107644646129676) (lf 1080980471016194132) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388457) (lf 7969885227341442498568) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506539) (lf 8560289168072744091736) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122313) (lf 125356406407268) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 100067101442092) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 1008922871206674504) (lf 52232641470535) (lf 52232641470535)) (node (lf 1085498367650955440) (lf 8781442893991406600212) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 1080992563630833770) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1144040760732860460) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1144042961903632460) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 8560054950105794822176) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 1008892084880998428) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852103) (lf 1026943872423198816) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603338648727339076) (lf 1144046261780742240) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457353) (lf 7969930285327948841008) (lf 3457353) (lf 3457353))) (node (node (lf 127005875364007) (lf 102266796572730) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 1080987068085960800) (lf 5302214727) (lf 5302214727)) (node (lf 129207851638955) (lf 7305577262904345001996) (lf 129207851638955) (lf 129207851638955)) (lf 3473785))) (node (node (node (lf 1155085) (lf 954865385785163834) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 8633913990591875072044) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653068439) (lf 1053962166686400584) (lf 135804653068439) (lf 135804653068439)) (node (lf 1728691) (lf 6494019608349008805910) (lf 1728691) (lf 1728691))) (node (node (lf 1252047977422446598) (lf 6862963500321660567580) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 4228358193) (lf 954865387664212026) (lf 4228358193) (lf 4228358193)) (node (lf 140202833862875) (lf 8486511196778003169364) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 8191237162221244547104) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 8412670146501176623132) (lf 6375596055) (lf 6375596055)) (node (lf 99135754527527676485877828) (lf 918836590779400250) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407277777095) (lf 972865488697360416) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490133) (lf 7969885260326791331908) (lf 3490133) (lf 3490133))) (node (node (lf 1044931881915957384) (lf 119858042454088) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1712209) (lf 1008908577555415098) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8781343810401557757964) (lf 1957999) (lf 1957999)) (lf 112155286896651))) (node (node (node (lf 647199) (lf 1008918476918358092) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 8412634126500250615852) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 139653681070152) (lf 5973385289) (lf 5973385289)) (node (lf 1007723) (lf 7674728322658879438870) (lf 1007723) (lf 1007723))) (node (node (lf 119307817394325) (lf 981883685282988060) (lf 119307817394325) (lf 119307817394325)) (node (lf 1728715) (lf 131953475846216) (lf 1728715) (lf 1728715)) (node (lf 9371950412022486253726) (lf 8412724221582542372950) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227943) (lf 8560289137286418513952) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884652048) (lf 8855446047466539712540) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15772278987) (lf 17047142472) (lf 15772278987) (lf 15772278987)) (node (lf 9076870067985174806694) (lf 999917872787210328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440993) (lf 7969930297422576746566) (lf 3440993) (lf 3440993))) (node (node (lf 128655344124075) (lf 1080980470076670036) (lf 128655344124075) (lf 128655344124075)) (node (lf 132505178579089) (lf 8486457139288823463994) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485287) (lf 8560081960708442816524) (lf 140203773485287) (lf 140203773485287)) (lf 963856092365504540)))) (node (node (node (node (lf 286739) (lf 1026915283241828396) (lf 286739) (lf 286739)) (node (lf 7449468971) (lf 98967589814316) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429731860) (lf 1144042960695672890) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13577312605488242360368) (lf 7305631310497920057364) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5436219409) (lf 1080983767537811546) (lf 5436219409) (lf 5436219409)) (node (lf 105015911211163) (lf 8634058105779951190060) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 8412724216084984234060) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089185) (lf 7305676349792728727578) (lf 2089185) (lf 2089185))) (node (node (lf 119859250954395) (lf 7527109337371195686940) (lf 119859250954395) (lf 119859250954395)) (node (lf 12027736550504451858438) (lf 1008923976355545174) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7181475939) (lf 1144039664308224090) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 8560145030894435418160) (lf 3522881) (lf 3522881))) (node (node (lf 15302230184) (lf 102266662355002) (lf 15302230184) (lf 15302230184)) (node (lf 112713566560397) (lf 1035945574254035030) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108541542568) (lf 8560226073697495678984) (lf 128108541542568) (lf 128108541542568)) (lf 3309935))) (node (node (node (lf 1188989884648439812) (lf 17047126168) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7583703087) (lf 981884785868357676) (lf 7583703087) (lf 7583703087)) (node (lf 103367511432038939215151126) (lf 1080980466318344264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 8781541973183208931348) (lf 974899) (lf 974899))) (node (node (lf 1243008891726479364) (lf 98967322066972) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015911309471) (lf 12215287880) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820701) (lf 8412679184486756958292) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 7305703374689027883040) (lf 3326217) (lf 3326217))) (node (node (lf 87971467575436) (lf 1080949679992668188) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933166964745) (lf 139653010587744) (lf 48933166964745) (lf 48933166964745)) (node (lf 127558718603460) (lf 8855491123045232099428) (lf 127558718603460) (lf 127558718603460)) (node (lf 3457357) (lf 8781623053369664536624) (lf 3457357) (lf 3457357))) (node (node (lf 1035927981531660455) (lf 117659959361622) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7449731143) (lf 1080989267109216356) (lf 7449731143) (lf 7449731143)) (node (lf 129207784521898) (lf 8191020978444014092300) (lf 129207784521898) (lf 129207784521898)) (lf 3375485))) (node (node (node (lf 81000834017446539126980612) (lf 1053944577587494970) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 954857684640268332) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1035951066443415624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974935) (lf 7231916392896497319958) (lf 974935) (lf 974935))) (node (node (lf 118209782161559) (lf 8043555121041219354652) (lf 118209782161559) (lf 118209782161559)) (node (lf 499761) (lf 1035930180957028410) (lf 499761) (lf 499761)) (node (lf 122610245099727) (lf 8634103163766457532500) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293463) (lf 7969885240535582031904) (lf 3293463) (lf 3293463))) (node (node (lf 12819112095) (lf 1144030864054321180) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 1026922981836488762) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 891820486613844036) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 8560199085085080240196) (lf 3391835) (lf 3391835))) (node (node (lf 58827831894059) (lf 131952670539848) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 1080966172667084858) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897103) (lf 7674566187574735667212) (lf 62129856897103) (lf 62129856897103)) (lf 125351037042695))) (node (node (node (lf 1433745) (lf 981901277200597076) (lf 1433745) (lf 1433745)) (node (lf 855784546461073558) (lf 7896161321232462676012) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509721) (lf 8265096220299510841420) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007709) (lf 7674737329858134196246) (lf 1007709) (lf 1007709))) (node (node (lf 7969714099905612644488) (lf 1053941279321047068) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 981896881033134156) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 1144037465016500310) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7231916403891613597738) (lf 3195179) (lf 3195179))) (node (node (lf 88521223381137) (lf 1144039660147474460) (lf 88521223381137) (lf 88521223381137)) (node (lf 1679437) (lf 1008918478931624012) (lf 1679437) (lf 1679437)) (node (lf 57731273498697) (lf 7969714090555602108424) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391845) (lf 8191327255104513048646) (lf 3391845) (lf 3391845))) (node (node (lf 59926672416781) (lf 139652339400790) (lf 59926672416781) (lf 59926672416781)) (node (lf 1080978823360118928) (lf 8412679170193105797178) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203773485231) (lf 8560172032700990390284) (lf 140203773485231) (lf 140203773485231)) (lf 139648446955548)))) (node (node (node (node (lf 4630585349) (lf 12215287960) (lf 4630585349) (lf 4630585349)) (node (lf 11879702699) (lf 981883686356729900) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708308) (lf 1008918473160097864) (lf 118761551708308) (lf 118761551708308)) (node (lf 132507192074417) (lf 6494019607249497178132) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 1080987066072694880) (lf 14026940557) (lf 14026940557)) (node (lf 104466155389082) (lf 8634085127377715462188) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060489244826) (lf 8486529206778466173004) (lf 122060489244826) (lf 122060489244826)) (node (lf 3187075) (lf 8560172040397571784730) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 8412553052910864777244) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503843527) (lf 1080981570393604182) (lf 15503843527) (lf 15503843527)) (node (lf 15772459235) (lf 1144042962843156570) (lf 15772459235) (lf 15772459235)) (node (lf 3293509) (lf 7969876242132420296752) (lf 3293509) (lf 3293509))) (node (node (lf 1324083581831888902) (lf 117659825143894) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 114362968260748) (lf 1008926175513018458) (lf 114362968260748) (lf 114362968260748)) (node (lf 61030211084331) (lf 5534689831825006821388) (lf 61030211084331) (lf 61030211084331)) (lf 3482023))) (node (node (node (lf 10201727113) (lf 119858982486106) (lf 10201727113) (lf 10201727113)) (node (lf 97318524526761) (lf 1080963977670688812) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881991) (lf 1026938369496236104) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 7674539171474529533974) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 954855490448949276) (lf 117110136348821) (lf 117110136348821)) (node (lf 140200551833775) (lf 119858982715482) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690034767) (lf 1144031967324061780) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326221) (lf 7305766425083811184672) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 8412634117704157593628) (lf 2214846491) (lf 2214846491)) (node (lf 44535120437257) (lf 139653279023204) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273252903) (lf 1044909888595886088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 8560172060188781084734) (lf 3244369) (lf 3244369))) (node (node (lf 15637749927) (lf 126456052383846) (lf 15637749927) (lf 15637749927)) (node (lf 14966989007) (lf 139653413257318) (lf 14966989007) (lf 14966989007)) (node (lf 7315742797) (lf 6493929530858903093260) (lf 7315742797) (lf 7315742797)) (lf 3473789))) (node (node (node (lf 112711552966797) (lf 119856968712264) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550840499) (lf 1026915279751938092) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1035953265466703944) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 8560081966206000955414) (lf 17114783927) (lf 17114783927))) (node (node (lf 117659959279767) (lf 8855211860285916020764) (lf 117659959279767) (lf 117659959279767)) (node (lf 1441185969645944864) (lf 112162266251336) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 140202699612319) (lf 8855473099850629562452) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440925) (lf 8560199065293870940192) (lf 3440925) (lf 3440925))) (node (node (lf 14966579355) (lf 8412697168098940895260) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385855918090) (lf 116560447045704) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941351) (lf 936857582399258694) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539291) (lf 8191327254005001420868) (lf 3539291) (lf 3539291))) (node (node (lf 102816082665643) (lf 1008918477992099916) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553310987325458780586000) (lf 8412634134196832010298) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503516619794991923246) (lf 8781370831999322030092) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1080976068271767563))) (node (node (node (lf 1695919) (lf 1053958871238656084) (lf 1695919) (lf 1695919)) (node (lf 1107989974220062870) (lf 8486457131592242069548) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1008925627905638552) (lf 8855392030659290234956) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 761917) (lf 8781559988681230073878) (lf 761917) (lf 761917))) (node (node (lf 972865490711117960) (lf 100066027700252) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 55530505150469) (lf 1053954475071193164) (lf 55530505150469) (lf 55530505150469)) (node (lf 12986944728738600452128) (lf 1144039664039788630) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 7969876238833885413418) (lf 3457325) (lf 3457325))) (node (node (lf 1008894837821505688) (lf 1144042958682406940) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 51132458688581) (lf 1080976072969683020) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584161893) (lf 7674638242969750470664) (lf 7584161893) (lf 7584161893)) (node (lf 3539301) (lf 8781695123058330501190) (lf 3539301) (lf 3539301))) (node (node (lf 11068532865974057410572) (lf 139652607836250) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5839167571) (lf 8634058113476532584506) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 8191264172823892541452) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 116559508078676)))) (node (node (node (node (lf 73735) (lf 116560313385044) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 1053941280394788908) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1080976068271767624) (lf 1761367) (lf 1761367)) (node (lf 16175145169) (lf 7231916391796985692180) (lf 16175145169) (lf 16175145169))) (node (node (lf 11879587985) (lf 1080989265095950436) (lf 11879587985) (lf 11879587985)) (node (lf 4094124061) (lf 8634103141776224976940) (lf 4094124061) (lf 4094124061)) (node (lf 6510321755) (lf 8634112166567665778764) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 8781541976481743814682) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 918820090991411228) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453701) (lf 1035947773143072858) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925347) (lf 1144039664710877280) (lf 1925347) (lf 1925347)) (node (lf 3260743) (lf 7969885249331675054128) (lf 3260743) (lf 3260743))) (node (node (lf 10847144907794593103878) (lf 126455918166118) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 139652607950938) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176133265261412394) (lf 6272559594774731063308) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375481))) (node (node (node (lf 106507) (lf 128655075508330) (lf 106507) (lf 106507)) (node (lf 132503030833321) (lf 7822257251347178405932) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441649815) (lf 139652338729032) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 7674566193072293806102) (lf 2023635) (lf 2023635))) (node (node (lf 116560313417877) (lf 1080956280015552540) (lf 116560313417877) (lf 116560313417877)) (node (lf 1144019321196232862) (lf 128655075737706) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913153249393488019486) (lf 8634058127770183745620) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260687) (lf 8781505950983259668512) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1144026466007744540) (lf 2080595991) (lf 2080595991)) (node (lf 57730333810761) (lf 1080992565509881962) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214755541699262988326) (lf 1044912087619141644) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 8560226103384309628990) (lf 3375445) (lf 3375445))) (node (node (lf 11879653513) (lf 102265856262202) (lf 11879653513) (lf 11879653513)) (node (lf 16040714443) (lf 918836583665827898) (lf 16040714443) (lf 16040714443)) (node (lf 7584194605) (lf 7674521151578461880332) (lf 7584194605) (lf 7584194605)) (lf 131952670539787))) (node (node (node (lf 112161730035853) (lf 131951596798024) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148162708) (lf 139649520042028) (lf 12148162708) (lf 12148162708)) (node (lf 6510288983) (lf 1053968763756265544) (lf 6510288983) (lf 6510288983)) (node (lf 1144050110474928310) (lf 7674701301061115166742) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88520954929289) (lf 98966516072476) (lf 88520954929289) (lf 88520954929289)) (node (lf 1859781) (lf 123157382692936) (lf 1859781) (lf 1859781)) (node (lf 8265145767599913156766) (lf 1144046260975435860) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211553) (lf 8781587015776552484896) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 1144034162589253660) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 125356540198984) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266394278) (lf 972888578441543754) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 8781695121958818873412) (lf 3318163) (lf 3318163))) (node (node (lf 102266259734699) (lf 981901278274338900) (lf 102266259734699) (lf 102266259734699)) (node (lf 123709085573325) (lf 7896161328929044070458) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090799) (lf 7231916387398939181068) (lf 132507192090799) (lf 132507192090799)) (lf 98966516727836))) (node (node (node (lf 2214731789) (lf 1008923974476496982) (lf 2214731789) (lf 2214731789)) (node (lf 33539064422427) (lf 8043744281021662281772) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 8855401037858544992332) (lf 1794139) (lf 1794139)) (node (lf 17114718431) (lf 8781587010278994346006) (lf 17114718431) (lf 17114718431))) (node (node (lf 50031738707987) (lf 981884784794615836) (lf 50031738707987) (lf 50031738707987)) (node (lf 15369609413) (lf 981901279079645268) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179297) (lf 1144042962574721110) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 8560181056392919564330) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 954857690277511212) (lf 2886000675) (lf 2886000675)) (node (lf 51132727140421) (lf 1008922876978135124) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282160193960349040712) (lf 7674728314962298044424) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359083) (lf 8560262142076933308496) (lf 3359083) (lf 3359083))) (node (node (lf 11879686285) (lf 1080989266169692260) (lf 11879686285) (lf 11879686285)) (node (lf 14430150867) (lf 8486529196882861523002) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 8191327223218675843084) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 17047027864))))) (node (node (node (node (node (lf 286725) (lf 954857689203769388) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 139654084231280) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 8855473085556978401338) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510992464) (lf 7010456383720266088468) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957257) (lf 139652339269718) (lf 5435957257) (lf 5435957257)) (node (lf 94905178124558541550600218) (lf 1144031964639707180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 8634058123372137234508) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140203773386943) (lf 7305631313796454940698) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073901723) (lf 1080963976596946972) (lf 120409073901723) (lf 120409073901723)) (node (lf 56630687899719) (lf 1080980470881976404) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976446263456) (lf 1144037465284935770) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 7305766433879904206896) (lf 3350935) (lf 3350935))) (node (node (lf 15369412777) (lf 1080958479844114476) (lf 15369412777) (lf 15369412777)) (node (lf 100344827939109294114897932) (lf 139652205297748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957033582820) (lf 8560181037701221892104) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162479) (lf 8781650096957661364312) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1188959098322862084) (lf 126455918035046) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040583343) (lf 918834391085056044) (lf 16040583343) (lf 16040583343)) (node (lf 65427317907527) (lf 1026937269984591944) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007735) (lf 7305793440084505690132) (lf 1007735) (lf 1007735))) (node (node (lf 1812111379) (lf 139653681447018) (lf 1812111379) (lf 1812111379)) (node (lf 4228341807) (lf 8855491092258906521644) (lf 4228341807) (lf 4228341807)) (node (lf 6510321741) (lf 1144046260438564940) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 8781415878990712094752) (lf 3227913) (lf 3227913))) (node (node (lf 88521223348365) (lf 1026906483658915868) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874311) (lf 1035951071677956192) (lf 57729796874311) (lf 57729796874311)) (node (lf 1603340847750594628) (lf 8634112179761805312100) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3162443) (lf 8781587024572645507120) (lf 3162443) (lf 3162443))) (node (node (lf 100067236446375) (lf 12215189576) (lf 100067236446375) (lf 100067236446375)) (node (lf 6375989323) (lf 139653010604128) (lf 6375989323) (lf 6375989323)) (node (lf 130857656139978) (lf 7453151215494289850380) (lf 130857656139978) (lf 130857656139978)) (lf 3506553))) (node (node (node (lf 42334217805837) (lf 963872585039921210) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961229026328720) (lf 8855274919476792344620) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804116066455) (lf 1080983764853276744) (lf 135804116066455) (lf 135804116066455)) (node (lf 135255098540210) (lf 7969759134248457289750) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10256777031044682629126) (lf 774704902646890524) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516145) (lf 981886985428484154) (lf 516145) (lf 516145)) (node (lf 123710025162959) (lf 8634085149367948017748) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 8560172043696106668064) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 8486457122796149047324) (lf 6375858207) (lf 6375858207)) (node (lf 99135754527527676485861384) (lf 954865387798429754) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131407277777063) (lf 1044931878828441648) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539285) (lf 8560181070686570725444) (lf 3539285) (lf 3539285))) (node (node (lf 1400875) (lf 125355600674888) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 1026922976333332538) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929895) (lf 6493974566855176880140) (lf 62129856929895) (lf 62129856929895)) (lf 116553870278663))) (node (node (node (lf 647215) (lf 1026932875427872844) (lf 647215) (lf 647215)) (node (lf 135802505322663) (lf 8633995055385167888428) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 139654083772488) (lf 6510288969) (lf 6510288969)) (node (lf 1007707) (lf 8560172038198548529174) (lf 1007707) (lf 1007707))) (node (node (lf 119307280490633) (lf 1008905283047260188) (lf 119307280490633) (lf 119307280490633)) (node (lf 1859787) (lf 17047126088) (lf 1859787) (lf 1859787)) (node (lf 1843297) (lf 8486511197877514797142) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 8191327237512327004198) (lf 3260711) (lf 3260711))) (node (node (lf 88521357631641) (lf 1144037461124186140) (lf 88521357631641) (lf 88521357631641)) (node (lf 129207314800843) (lf 954875283403079756) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 1044953869060997208) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 8191291226307494019142) (lf 3490145) (lf 3490145))) (node (node (lf 1417261) (lf 139652205183060) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 8634031091878768312378) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411994831) (lf 8781442889593360089100) (lf 131407411994831) (lf 131407411994831)) (lf 1008892088639291420)))) (node (node (node (node (lf 9518673074317735018500) (lf 1053936881006100524) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 4228243495) (lf 918833291573428268) (lf 4228243495) (lf 4228243495)) (node (lf 12544200348022960848916) (lf 954875276826345544) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13577312604388730732592) (lf 7674566191972782178324) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731940489) (lf 139652607705178) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 8855419034664868462636) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 8486511192379956658252) (lf 122610245001371) (lf 122610245001371)) (node (lf 1974497) (lf 7305703371390492999706) (lf 1974497) (lf 1974497))) (node (node (lf 119859250970779) (lf 7822257242551085383708) (lf 119859250970779) (lf 119859250970779)) (node (lf 98531217821735768226848774) (lf 1026938374865059926) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181492323) (lf 8634112174264247173210) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 8781505959779352690736) (lf 3547567) (lf 3547567))) (node (node (lf 15302295720) (lf 12080971848) (lf 15302295720) (lf 15302295720)) (node (lf 114362968260804) (lf 1053959972763549782) (lf 114362968260804) (lf 114362968260804)) (node (lf 131957033582760) (lf 8191327221019652587528) (lf 131957033582760) (lf 131957033582760)) (lf 3342703))) (node (node (node (lf 1188989885118226438) (lf 12215058504) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7583703085) (lf 1008906383632629804) (lf 7583703085) (lf 7583703085)) (node (lf 103367511405016791359471638) (lf 139652204494920) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007715) (lf 7674755343157132083220) (lf 1007715) (lf 1007715))) (node (node (lf 99516339658901) (lf 100066833694748) (lf 99516339658901) (lf 99516339658901)) (node (lf 140200551866551) (lf 112162401321036) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241755165) (lf 8486466160781729382484) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 7969786161343779700768) (lf 3178765) (lf 3178765))) (node (node (lf 86321998758028) (lf 139648446300188) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259986953) (lf 1035953270701211748) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1144042963514245220) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 8560289146082511536176) (lf 3490125) (lf 3490125))) (node (node (lf 126456052433063) (lf 119858982617178) (lf 126456052433063) (lf 126456052433063)) (node (lf 7449862223) (lf 139653279039588) (lf 7449862223) (lf 7449862223)) (node (lf 1071985919098699946) (lf 8559955859918876213260) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 112160387203144) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959840803) (lf 963864884029227052) (lf 3959840803) (lf 3959840803)) (node (lf 9076770979996205891734) (lf 1053965465221333064) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 7305703369191469744150) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782210711) (lf 8412490002516081475612) (lf 118209782210711) (lf 118209782210711)) (node (lf 499745) (lf 1053944579466543162) (lf 499745) (lf 499745)) (node (lf 140202699612375) (lf 8855464092651374805076) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326231) (lf 8191246169420499304480) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 8265105201110486532124) (lf 14966595743) (lf 14966595743)) (node (lf 58829979639883) (lf 1053944579600760890) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526567) (lf 972885279906660420) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 7969930296323065118788) (lf 3440987) (lf 3440987))) (node (node (lf 58827831861283) (lf 17047027784) (lf 58827831861283) (lf 58827831861283)) (node (lf 62127843418129) (lf 139650459566138) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856897071) (lf 7969714092754625363980) (lf 62129856897071) (lf 62129856897071)) (lf 125351037042699))) (node (node (node (lf 1695889) (lf 1008922874964869204) (lf 1695889) (lf 1695889)) (node (lf 1107989974220161190) (lf 8043735273822407524396) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622493337) (lf 8412670172889455689804) (lf 123709622493337) (lf 123709622493337)) (node (lf 1007677) (lf 7969885235038023893014) (lf 1007677) (lf 1007677))) (node (node (lf 972865490711134356) (lf 1080962877085319196) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 55530505183301) (lf 1008918478797406284) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 8486529212276024311894) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 7305703380186586021930) (lf 3309867) (lf 3309867))) (node (node (lf 123705863938201) (lf 8855473069064303984668) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921925) (lf 1026932877441138764) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161895) (lf 7969759126551875895304) (lf 7584161895) (lf 7584161895)) (node (lf 3424613) (lf 8560262136579375169606) (lf 3424613) (lf 3424613))) (node (node (lf 11068532865974057410602) (lf 1008926174573494362) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1080987069898670224) (lf 8855401027962940342330) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203773452495) (lf 8781532961585907662860) (lf 140203773452495) (lf 140203773452495)) (lf 12080971928)))) (node (node (node (node (lf 1409392645) (lf 102266662223930) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 1008905284121002028) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 1026932871938015304) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16175194321) (lf 7305676346494193844244) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805715081) (lf 139653010358368) (lf 10805715081) (lf 10805715081)) (node (lf 102816283967642) (lf 8855446056262632734764) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060489179290) (lf 8634103159368411021388) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195139) (lf 8781532969282489057306) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 8633913981795782049820) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503909063) (lf 139652339499094) (lf 15503909063) (lf 15503909063)) (node (lf 1876195) (lf 1144046261378089050) (lf 1876195) (lf 1876195)) (node (lf 3162439) (lf 8560172052492199690288) (lf 3162439) (lf 3162439))) (node (node (lf 10847144907794593103878) (lf 119858848399450) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713499443340) (lf 1026940574022533210) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 11275468937) (lf 123157517369440) (lf 11275468937) (lf 11275468937)) (node (lf 132503030849709) (lf 139650191949868) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653084887) (lf 1035945568885194824) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 6493974572352735019030) (lf 679987) (lf 679987))) (node (node (lf 98966516727957) (lf 963862689703706652) (lf 98966516727957) (lf 98966516727957)) (node (lf 140200551833759) (lf 123157517598816) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690001999) (lf 8265123246295321624660) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162383) (lf 7674701306558673305632) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 8486421093999130017820) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745221) (lf 1053968768722354278) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 666609718919331852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 7674737351848366751806) (lf 3260753) (lf 3260753))) (node (node (lf 97318121824393) (lf 128655075639402) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040730831) (lf 1080992565644099690) (lf 16040730831) (lf 16040730831)) (node (lf 7315742765) (lf 7231799293808627335180) (lf 7315742765) (lf 7315742765)) (lf 3506557))) (node (node (node (lf 94568470151309) (lf 123155503644744) (lf 94568470151309) (lf 94568470151309)) (node (lf 12550856883) (lf 1035922479140896812) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 1053967664244621384) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 8781442895090918227990) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954929301) (lf 1144008873821437980) (lf 88520954929301) (lf 88520954929301)) (node (lf 1630405) (lf 116560312827976) (lf 1630405) (lf 1630405)) (node (lf 140202699579599) (lf 1144040763417215060) (lf 140202699579599) (lf 140202699579599)) (node (lf 3490077) (lf 7969930276531855818784) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 8486484144393913319452) (lf 12819095703) (lf 12819095703)) (node (lf 12175328519692063694858) (lf 117659958689864) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407143297191) (lf 972886379418288198) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162463) (lf 8560262135479863541828) (lf 3162463) (lf 3162463))) (node (node (lf 129204361732267) (lf 1026932876501614668) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901283135817486237712) (lf 8633995063081749282874) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192090855) (lf 6494019602851450667020) (lf 132507192090855) (lf 132507192090855)) (lf 1008923970718318603))) (node (node (node (lf 113261375897744) (lf 1080980469002928212) (lf 113261375897744) (lf 113261375897744)) (node (lf 9076653868811560468630) (lf 8634031084182186917932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374647448) (lf 1144030867275546700) (lf 119311374647448) (lf 119311374647448)) (node (lf 1711434935858593852) (lf 7969930271034297679894) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1269787) (lf 918834390011314204) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 1080976072835465292) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944727638820388896) (lf 8634112172065223917654) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 8560172049193664806954) (lf 3522861) (lf 3522861))) (node (node (lf 1008894837821505680) (lf 98967590600748) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 59928551710789) (lf 139651668426828) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129454227529) (lf 7969786148149640167432) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359079) (lf 8191291228506517274698) (lf 3359079) (lf 3359079))) (node (node (lf 11879686315) (lf 1053965469382164576) (lf 11879686315) (lf 11879686315)) (node (lf 6107603027) (lf 1144034164602519610) (lf 6107603027) (lf 6107603027)) (node (lf 8855513644349823500462) (lf 8191291194421656813580) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 119858042962010)))) (node (node (node (node (lf 188423) (lf 117659825012822) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 1080962878159061036) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 139651667558472) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175145137) (lf 7305703368091958116372) (lf 16175145137) (lf 16175145137))) (node (node (lf 14027071633) (lf 139653278793828) (lf 14027071633) (lf 14027071633)) (node (lf 499757) (lf 8855464070661142249516) (lf 499757) (lf 499757)) (node (lf 6241869909) (lf 8855473095452583051340) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 8191327230915257237530) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 954848888547246108) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166964805) (lf 1053962171652587610) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 1144040764222521440) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 8191246178216592326704) (lf 3293511) (lf 3293511))) (node (node (lf 100617059377319) (lf 128654941421674) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465223) (lf 1026943872557416544) (lf 5436465223) (lf 5436465223)) (node (lf 109412288167125515646877738) (lf 6493920523659648335884) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249))) (node (node (node (lf 221195) (lf 131953610391664) (lf 221195) (lf 221195)) (node (lf 132503030800529) (lf 8264979109117012951084) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976631495) (lf 1008926169741606984) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 7969714098252183502870) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 139649252294684) (lf 1237015) (lf 1237015)) (node (lf 1144019320927797406) (lf 131953610621040) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12913148743045081579550) (lf 8855419056655101018196) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293455) (lf 7305793446681575456800) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 7896161312436369653788) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 139653681676394) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777123) (lf 972859991139221526) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 8560262132181328658494) (lf 3391829) (lf 3391829))) (node (node (lf 15637815465) (lf 112161460944968) (lf 15637815465) (lf 15637815465)) (node (lf 14966972615) (lf 954865381221662778) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 8781325796003048243212) (lf 7315693645) (lf 7315693645)) (lf 128654940913671))) (node (node (node (lf 647185) (lf 17046896712) (lf 647185) (lf 647185)) (node (lf 105015642841255) (lf 7822338316140471222316) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 1080990361923141704) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 8781505945485701529622) (lf 7986815065) (lf 7986815065))) (node (node (lf 119307817394327) (lf 918833290499686428) (lf 119307817394327) (lf 119307817394327)) (node (lf 1663175) (lf 125356405981256) (lf 1663175) (lf 1663175)) (node (lf 9371954918371161194654) (lf 8265123247394833252438) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277089) (lf 8191327234213792120864) (lf 3277089) (lf 3277089))) (node (node (lf 6509830175) (lf 8412724189696705167388) (lf 6509830175) (lf 6509830175)) (node (lf 14698520779) (lf 126456051843144) (lf 14698520779) (lf 14698520779)) (node (lf 8781695141208057757862) (lf 972891876976427088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342687) (lf 7674755370644922777670) (lf 3342687) (lf 3342687))) (node (node (lf 128654538801323) (lf 1008922876038611028) (lf 128654538801323) (lf 128654538801323)) (node (lf 132505178595533) (lf 8043735281518988918842) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 7305703363693911605260) (lf 140203907735783) (lf 140203907735783)) (lf 100066028355612))) (node (node (node (lf 3288473613) (lf 1026938372986011734) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 8265105209906579554348) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 1144031966787190860) (lf 51133398212635) (lf 51133398212635)) (node (lf 17114718399) (lf 8191327228716233981974) (lf 17114718399) (lf 17114718399))) (node (node (lf 85232590957989897410068490) (lf 1008906382558887964) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369674949) (lf 1008922876843917396) (lf 15369674949) (lf 15369674949)) (node (lf 123710025113761) (lf 1144046261109653590) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 8781541985277836836906) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 963864889532268588) (lf 3422871587) (lf 3422871587)) (node (lf 44535388872717) (lf 1026937275487649876) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404901) (lf 7969876220142187741192) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391851) (lf 8781623070961850581072) (lf 3391851) (lf 3391851))) (node (node (lf 96768634470540) (lf 139653278924900) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698586323) (lf 8634103149472806371386) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 8560262104693537964044) (lf 1974385) (lf 1974385)) (lf 98967590469676))))) (node (node (node (node (node (lf 155659) (lf 963864888458526764) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 100067639132204) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076869) (lf 1144040761672384570) (lf 51133264076869) (lf 51133264076869)) (node (lf 13577312605488510992432) (lf 7305604288900155785236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 1008926173499752538) (lf 3288604689) (lf 3288604689)) (node (lf 94905178115550791936065562) (lf 8265123224305089069100) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 8855419052257054507084) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148553160883421374) (lf 7674566195271317061658) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 102265185861787) (lf 139650191818780) (lf 102265185861787) (lf 102265185861787)) (node (lf 12027664488512367419398) (lf 139652205281364) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1859683) (lf 8486529214475047567450) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7674701315354766327856) (lf 3408193) (lf 3408193))) (node (node (lf 15369412781) (lf 139649520828460) (lf 15369412781) (lf 15369412781)) (node (lf 114912724082885) (lf 1008923976489762902) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461608) (lf 8560199052099731406856) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244399))) (node (node (node (lf 9740205138888510980100) (lf 128654941290602) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715651750) (lf 954863188104085548) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 1035944469373550664) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 8781532965983954173972) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 139654084100208) (lf 1812127763) (lf 1812127763)) (node (lf 1432179320012783646) (lf 1144042959756148780) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6510321693) (lf 8043744303011894837332) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 7010555469509138186272) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 1035913683047874588) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120453641) (lf 1053965470187470944) (lf 44535120453641) (lf 44535120453641)) (node (lf 1603340847951945796) (lf 8855473108646722584676) (lf 1603340847951945796) (lf 1603340847951945796)) (node (lf 3195211) (lf 8191327243009885143088) (lf 3195211) (lf 3195211))) (node (node (lf 126455515512999) (lf 112162401222732) (lf 126455515512999) (lf 126455515512999)) (node (lf 7449731147) (lf 1035953270835429476) (lf 7449731147) (lf 7449731147)) (node (lf 130857656139946) (lf 7674512144379207122956) (lf 130857656139946) (lf 130857656139946)) (lf 3187075))) (node (node (node (lf 80999653353768227677749252) (lf 1008908581313708090) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080961229026295952) (lf 1144016571476688940) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061571270) (lf 139652607197256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 8781415873493153955862) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 7527046286976412385308) (lf 100615985504407) (lf 100615985504407)) (node (lf 516129) (lf 1008908583192756282) (lf 516129) (lf 516129)) (node (lf 140202833862871) (lf 8855446078252865290324) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227927) (lf 8781532972581023940640) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 8634031075386093895708) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 981886985562701882) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 936853184352747582) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359063) (lf 8781541999571487998020) (lf 3359063) (lf 3359063))) (node (node (lf 32438747504683) (lf 126455112319048) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750395977) (lf 1035930175722291258) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929871) (lf 7231844329804901122060) (lf 62129856929871) (lf 62129856929871)) (lf 116553870278667))) (node (node (node (lf 81605370723245044590002182) (lf 1053954473192144972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322647) (lf 8855355984270085161004) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509781) (lf 7896161338824648720460) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007675) (lf 8781532967083465801750) (lf 1007675) (lf 1007675))) (node (node (lf 119307817394313) (lf 1026919681556774940) (lf 119307817394313) (lf 119307817394313)) (node (lf 1017928978064261316) (lf 954875283268862028) (lf 1017928978064261316) (lf 1017928978064261316)) (node (lf 53332690018385) (lf 8634085150467459645526) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 8560262118987189125158) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954589) (lf 8486529180390187106332) (lf 123705863954589) (lf 123705863954589)) (node (lf 15772377291) (lf 963882482657837132) (lf 15772377291) (lf 15772377291)) (node (lf 62129454243941) (lf 1071975466825269336) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 8560226107782356140102) (lf 3514795) (lf 3514795))) (node (node (lf 33538393350187) (lf 981902377785966678) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080987069898670284) (lf 8855392020763685584954) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131407411994799) (lf 7305793435686459179020) (lf 131407411994799) (lf 131407411994799)) (lf 1026906487148806172)))) (node (node (node (node (lf 872488965) (lf 1080958478770372652) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 954862088592457772) (lf 7449468967) (lf 7449468967)) (node (lf 12544200349672429617172) (lf 963882476215304264) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16175194345) (lf 8560009907512451268628) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 1026943870544150624) (lf 10805715085) (lf 10805715085)) (node (lf 104466155454634) (lf 1144034163662995500) (lf 104466155454634) (lf 104466155454634)) (node (lf 120410684874907) (lf 8634085144969901506636) (lf 120410684874907) (lf 120410684874907)) (node (lf 17047617760) (lf 7969786158045244817434) (lf 17047617760) (lf 17047617760))) (node (node (lf 1286173) (lf 8043618171436002656284) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511622) (lf 1035945574119817302) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6913024035) (lf 1144040763819868250) (lf 6913024035) (lf 6913024035)) (node (lf 3178821) (lf 7305793455477668479024) (lf 3178821) (lf 3178821))) (node (node (lf 15302295724) (lf 112162267005004) (lf 15302295724) (lf 15302295724)) (node (lf 936861435992506508) (lf 1080981570527821910) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957033566376) (lf 8560262102494514708488) (lf 131957033566376) (lf 131957033566376)) (lf 3408241))) (node (node (node (lf 92919001391241) (lf 116560447602772) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703057) (lf 1026920782142144556) (lf 7583703057) (lf 7583703057)) (node (lf 122610110882003) (lf 981902372551442504) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007699) (lf 8781587009179482718228) (lf 1007699) (lf 1007699))) (node (node (lf 117108525703317) (lf 837761900137103388) (lf 117108525703317) (lf 117108525703317)) (node (lf 140200551866543) (lf 116560447832148) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826911) (lf 8634040113371674230868) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 8781442900588476366880) (lf 3195149) (lf 3195149))) (node (node (lf 87971467526284) (lf 7822338307344378200092) (lf 87971467526284) (lf 87971467526284)) (node (lf 48933703852101) (lf 1053967669210726500) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 1144046262049177700) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 7305793463174249873470) (lf 3178833) (lf 3178833))) (node (node (lf 11879653543) (lf 123157517500512) (lf 11879653543) (lf 11879653543)) (node (lf 14027448523) (lf 1053968768856572006) (lf 14027448523) (lf 14027448523)) (node (lf 7584194667) (lf 8781316788803793485836) (lf 7584194667) (lf 7584194667)) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 116558433779784) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959840787) (lf 981879282807144492) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061472918) (lf 1080987063388209224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7674638250666331865110) (lf 17114783975) (lf 17114783975))) (node (node (lf 100066162573463) (lf 8486276978811053899804) (lf 100066162573463) (lf 100066162573463)) (node (lf 4094042145) (lf 1080966177230815290) (lf 4094042145) (lf 4094042145)) (node (lf 122610245099679) (lf 1144039663905570900) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244315) (lf 8560181050895361425440) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 8855401011470265925660) (lf 10671579287) (lf 10671579287)) (node (lf 12175256455500821782538) (lf 139650460467258) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 127008828350631) (lf 999906877670932548) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 8560226106682844512324) (lf 3473755) (lf 3473755))) (node (node (lf 90068884478223274941366282) (lf 954875282463555660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 7822338323837052616762) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 8191075021639542636556) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 128649974579211))) (node (node (node (lf 1433759) (lf 1026937273474383956) (lf 1433759) (lf 1433759)) (node (lf 1107989974220161174) (lf 8265096202707324796972) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123159866687700) (lf 8486457149184428113996) (lf 123159866687700) (lf 123159866687700)) (node (lf 893021) (lf 8781541974282720559126) (lf 893021) (lf 893021))) (node (node (lf 972861642219094152) (lf 139650057601052) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55531042054213) (lf 1026932877306921036) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 8634103164865969160278) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 7674638261661448142890) (lf 3391789) (lf 3391789))) (node (node (lf 123705863938193) (lf 1144040759659118620) (lf 123705863938193) (lf 123705863938193)) (node (lf 51132727140427) (lf 1035940076695896140) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129454243913) (lf 8560054936911655288840) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457381) (lf 8781623065464292442182) (lf 3457381) (lf 3457381))) (node (node (lf 90673421238059478307651596) (lf 1053962170847281242) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080987069898653840) (lf 8265123232001670463546) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203773452463) (lf 7674737324360576057356) (lf 140203773452463) (lf 140203773452463)) (lf 12215189656)))) (node (node (node (node (lf 4630618117) (lf 12080840776) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 1026919682630516780) (lf 12819243183) (lf 12819243183)) (node (lf 117112082825364) (lf 1035940071326974024) (lf 117112082825364) (lf 117112082825364)) (node (lf 16175194289) (lf 8781415872393642328084) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456905) (lf 1035953268822163556) (lf 11879456905) (lf 11879456905)) (node (lf 499771) (lf 1144037462197927980) (lf 499771) (lf 499771)) (node (lf 120410617757850) (lf 8855464088253328293964) (lf 120410617757850) (lf 120410617757850)) (node (lf 3252619) (lf 7453376403172240179226) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 8855274910680699322396) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 1008926175378800730) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772475619) (lf 8486529217773582450784) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 7453376415266868084784) (lf 3211591) (lf 3211591))) (node (node (lf 1324114368157466630) (lf 123157383282784) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114362968211596) (lf 1053962171786805338) (lf 114362968211596) (lf 114362968211596)) (node (lf 109412288176133265261609034) (lf 5903624713299868942348) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391859))) (node (node (node (lf 11275534473) (lf 125356540624996) (lf 11275534473) (lf 11275534473)) (node (lf 132503030849705) (lf 837764093523214380) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110881943) (lf 1053959967663112264) (lf 122610110881943) (lf 122610110881943)) (node (lf 13651140118577370775602) (lf 7231844335302459260950) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 116558702772373) (lf 981877088213221404) (lf 116558702772373) (lf 116558702772373)) (node (lf 1144019321196298414) (lf 125356540854372) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 52232909938719) (lf 8412697198885266473044) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211535) (lf 7969849211738563002400) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 8633995046589074866204) (lf 4228128799) (lf 4228128799)) (node (lf 48933166948361) (lf 1080990366486626406) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798918) (lf 882782501033508876) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293521) (lf 7969885257028256448574) (lf 3293521) (lf 3293521))) (node (node (lf 128104984289447) (lf 131953610522736) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893198023) (lf 139653681692778) (lf 13893198023) (lf 13893198023)) (node (lf 7584194661) (lf 7305586270103599759372) (lf 7584194661) (lf 7584194661)) (lf 3539325))) (node (node (node (lf 112160656195725) (lf 125354526933064) (lf 112160656195725) (lf 112160656195725)) (node (lf 102266796671155) (lf 1053936877918814252) (lf 102266796671155) (lf 102266796671155)) (node (lf 5973401685) (lf 1080989262411497544) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 7231979443291280621590) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 100067639001116) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663173) (lf 117659824472136) (lf 1663173) (lf 1663173)) (node (lf 140202699579551) (lf 8855491114249139077204) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522845) (lf 8191291205416773091360) (lf 3522845) (lf 3522845))) (node (node (lf 14966579351) (lf 8634058096983858167836) (lf 14966579351) (lf 14966579351)) (node (lf 13893214411) (lf 119858981978184) (lf 13893214411) (lf 13893214411)) (node (lf 135805189808295) (lf 1044943973456347206) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244383) (lf 8781623064364780814404) (lf 3244383) (lf 3244383))) (node (node (lf 129205167038635) (lf 1080976072030158924) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553901350691461298487312) (lf 8855355991966666555450) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203907735787) (lf 8781415867995595816972) (lf 140203907735787) (lf 140203907735787)) (lf 92369446961180))) (node (node (node (lf 1187857) (lf 139652205051988) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 8855392013067104190508) (lf 1531963) (lf 1531963)) (node (lf 123159866687640) (lf 8043744298613848326220) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114783983) (lf 8191291199919214952470) (lf 17114783983) (lf 17114783983))) (node (node (lf 50031738724379) (lf 954863187030343708) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940561512800755716) (lf 139651668410444) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123710025179345) (lf 1144040763551432790) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 7674737340853250474026) (lf 3211569) (lf 3211569))) (node (node (lf 1008894837821472912) (lf 100067102228524) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 963886880704348244) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047258185) (lf 7969849198544423469064) (lf 7047258185) (lf 7047258185)) (node (lf 3457383) (lf 8560262138778398425162) (lf 3457383) (lf 3457383))) (node (node (lf 97318390292621) (lf 1080987067146436704) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933395) (lf 8412724206189379584058) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762365821102) (lf 8560226075896518934540) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 123156577845344)))) (node (node (node (node (lf 319495) (lf 119858848268378) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 139650057732140) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 963886874261880904) (lf 52232775720983) (lf 52232775720983)) (node (lf 132506789224625) (lf 7674638249566820237332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 1053968766843306086) (lf 14027202705) (lf 14027202705)) (node (lf 499741) (lf 1144039661221216300) (lf 499741) (lf 499741)) (node (lf 6241869901) (lf 1144040762880344140) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 8560036935707285307424) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397525) (lf 963856087936204828) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729259987013) (lf 1080983769416859738) (lf 57729259987013) (lf 57729259987013)) (node (lf 13134568226422340206660) (lf 8855491120846208843872) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3342663) (lf 8781541988576371720240) (lf 3342663) (lf 3342663))) (node (node (lf 127005338443943) (lf 131953476305008) (lf 127005338443943) (lf 127005338443943)) (node (lf 6376005711) (lf 1035951071812173920) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962027) (lf 7010429357724455305228) (lf 131407411962027) (lf 131407411962027)) (lf 3424633))) (node (node (node (lf 352267) (lf 17047142552) (lf 352267) (lf 352267)) (node (lf 797232803100295312) (lf 8412553061706957799468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211661586583) (lf 1026940568519524424) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 8560009908611962896406) (lf 1859795) (lf 1859795))) (node (node (lf 1252017190627065862) (lf 810742501396021276) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9371806279240076607646) (lf 17047142580) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025195735) (lf 1144034166347350100) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326223) (lf 7674728328156437577760) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 8043735265026314502172) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874249) (lf 139654084329584) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608643239) (lf 972862190162477082) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 8781623061066245931070) (lf 3424597) (lf 3424597))) (node (node (lf 15637749897) (lf 116559507521608) (lf 15637749897) (lf 15637749897)) (node (lf 16040714439) (lf 963872580610621498) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 7305604284502109274124) (lf 7315693613) (lf 7315693613)) (lf 128654940913675))) (node (node (node (lf 253963) (lf 954875281389813836) (lf 253963) (lf 253963)) (node (lf 105015642841239) (lf 8043699245025388494892) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 139653412601928) (lf 53332287332425) (lf 53332287332425)) (node (lf 860249) (lf 7305793441184017317910) (lf 860249) (lf 860249))) (node (node (lf 119307280507017) (lf 954862087518715932) (lf 119307280507017) (lf 119307280507017)) (node (lf 1728711) (lf 126455917625416) (lf 1728711) (lf 1728711)) (node (lf 9371954918371161129118) (lf 8412697199984778100822) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162407) (lf 8560262115688654241824) (lf 3162407) (lf 3162407))) (node (node (lf 6509830173) (lf 8486511165991677591580) (lf 6509830173) (lf 6509830173)) (node (lf 15772262603) (lf 128655075131464) (lf 15772262603) (lf 15772262603)) (node (lf 9076843046387410583718) (lf 999913474740699216) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375457) (lf 8191264204709729747014) (lf 3375457) (lf 3375457))) (node (node (lf 1053944579064430763) (lf 1026937274548125780) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 132506252353741) (lf 8265096210403906191418) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058063) (lf 7674638245168773726220) (lf 132507192058063) (lf 132507192058063)) (lf 85772108103708))) (node (node (node (lf 5435957261) (lf 1035945572240769110) (lf 5435957261) (lf 5435957261)) (node (lf 32439015923739) (lf 8412679162496524402732) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 8265123241897275113548) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114587327) (lf 8560262110191096102934) (lf 17114587327) (lf 17114587327))) (node (node (lf 102815008792731) (lf 1026920781068402716) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377247941) (lf 1026937275353432148) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272273) (lf 8486511200076538052698) (lf 15101272273) (lf 15101272273)) (node (lf 3522875) (lf 8191327239711350259754) (lf 3522875) (lf 3522875))) (node (node (lf 6644097059) (lf 981879288041783340) (lf 6644097059) (lf 6644097059)) (node (lf 100344827939109294114947140) (lf 1035944474742407252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608659625) (lf 8560172030501967134728) (lf 128108608659625) (lf 128108608659625)) (node (lf 3441003) (lf 8560289163674697580624) (lf 3441003) (lf 3441003))) (node (node (lf 3288719403) (lf 1080990365681320038) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 8855464078357723643962) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 6493929535256949604372) (lf 62129856913489) (lf 62129856913489)) (lf 100067102097452))))))
set_option maxRecDepth 524288 in
private def p35842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a1a8c04106a10c1e0108306861f0084187430d80420c320cbc01f032d066600f81988183007406040c3803a030a05fc01d017d0d3e020834e86a701041a94049807601223c9c3cb1f1d074601f81d086ab01041aa42818cce0a02243c665090d120e33284828f1b19947ce42878cce0a1a142c66705090a0e33382828f170a7c7cc4789853a3e1a3b6c7a10ed91e163d787ac8ddf1ebc37746d18f5e1b42360c7990d811d9e3d390168d231e9c34847258f4e1e12386c7a70e491c2e386870a8dff1c3437f46f58e1a1bd236bc70d0dad1d963b387648ea31d9c3a847438ece1d0a396c7670e591b563b386d48f031e4c3c047778f261dda395c7930e551c8e3c987228edf1e4c3b746378f7218da3bdc7b90ef51dd63dc87748e0b1c143c6475d8e0a1d7239cc7050e711d6e3ad878a8ef31d6c3bc47598f121d6236ec7890db919d63db86748f631ed433a47ad8f5a19d23d5c7ab0ce91e563d986748d331ec433a46378f2a18da006c69900191a46348800ca0f7007c83d5027814e00748135093811a00c282dc66520b53ee604e8fb8a1231a2427046f38f261bca847c5130b55417609e801f20b9405604e83ea8e03020c37346e3841a04f413e9015054e1b8c3cc8700a11b028c05f508b829201d20cdc01f03351aee04a803280cf1aec0335089813e421e1d88074a10b027c841c3b300e942062138c76a07f40fc025507f8c020f5283ec7150d4540a68148066a0f7081c80a47a9813e1ad2393c7170e331ea439346b5842601d2014c01b00ce1ad43d386a3005200140ca46b980ce1ae43cc8719060d41e610a8074a0ef04f401e9075814e0312839c5c518c541c61cd801b064e0c22836d06d00cd41be39783d4a0db1ae435280288d7f1afc033506b80360302834c01b2075405e35a8066832b405c0ca47978f5e1e5c31b50678102080437350658036004c19c8026a06713ac1ec502380d201bc2e885fd048d1b9e00d90330eb61b9c0c9800b000a408a819c01b0d521b2c8195029a0520662381c7890e051b3e30f8242847f079411f46b7a05a1b3a34ac00d00ce1adc34a46ed8eb61bb2831c157086e0342388c7990e211c7e382871ea0c3184c123503fa07e019a82fc6a50d61417605380bea0b7126c1fc84b1090541662588d1a8dfb1ebc37e5057812207ec02a469d8d3a1ce282ac6750f3a1ebc3d6505380d200c2350c6a10e85414610a81a48e971ebc3a5479f8f421e7a35ec6bd00cd1cf63d7873ca09f0674136504d82aa09c2092c08f0249412e1da8074a0930f0426f504780d20152815c7990dc51a963cc86a4818b0074033902b01891bee3dc86faa08b027428081768def0b5c1cb46eb8dd61bdc11846af8f521aba7d7c6370cea3ebc3ca501d8c6e40743b450438dc241063d486eaa05340a43715037803e40da81fc6b50f4e1ab234ec0670d3a1afa34dc6e70d361c74184503d8d72019a81dc06706121ae481cc7990e3140de0bd8194a06b109c18746c7814e407a34bc01d01061a4e03386b50d721a4c34b86a30d8e40ce0128003017d1bde3d486f6a0630ebc03a502fa056019a80fd01f00cd40b63cc86c6a0571b1c814c7990d71407e35d8fc3017d1be634d86f8824b049402a46c38f4e1b0a809c02500ce404c35146dfa03e1b7a813c13b017d40963d386de8e2b1e9c38a46b78f521ada364c6c90f121b92811c0bf004a4086361901f8f4e1a8a80ec7b90f29406e34d86e6a0330b74228477d8f5e1df280bc6e700ce1a6c35e41df843a077a80ac17b0325404e3d386b4a02308840d2500f8442069a3c8c6070d3f1a7c3c8500d900e117440142b987860e3215bc2b900de0ada805c465079e15e47ec46a18d421e92804c0cb04e1401e0278396a00b0ba41cb50038c9215c4330500181ee04627ffc0ad1fe13ff604e81749fe3094412d44f38cea13cc7f887ac9ff71cfc2054ff9815a3fd27fbc0b308253fd6129825a9fe713bc39e8ff18f5e1d827f7c16b015e04a27f6c3fb08d23fae05784129fd3094c058825a8e7f1e8439f4fe78e761d263dc87488e8f1ee43a34fe583ba0a4a7f1c21f03b93f8610e81da9fbf086c0ee4fdd85fe0e327edc36107193f6633084ef07df1e7c3d0876287cf0f9c03683ee9faf11547eac3f308113f4e14882951fa308740ee4fcf9f9e15cc2b48c9c9f9f325c2b68c929f9b3f3476583251da93f3619d83291d913f2e7e58d89064a360a7e5cfc91b160ca46c04fc986760c8c6c24fc7812a03840194fc58e363f0e3c486c89f8316dc7dfc5271f7b19d43b687a10f613eee1e080748eab0b6416d80bb04b21912073c09501ce00ca0bcc7a70ea905ce0bc806902e53ee627e8fb787660fb27dac06f02e9137604b81bb0069113e0df80348893113c31d844889b3137403884d89f67026401a4fb1890219d43a48faf8f721eaa7d6c79d0ed71ebc3b54fab8cca127c2e08fa983da3e9e33a86f30f261eca7d2c6430c7606841384fa38c8618ec0a7815104dd3e86332849f0696121a7cfc5551f253e7624d848299d33e74663845719d13e7622d84611961245e14b829f122d3e6e14e8a769f330a744694f978306061c4cf4f958b7608b43064f93843606b27c8c49b0cca12c41fc84809f1f16e4252837e9f1b3e2c5aa8465170d3e2e22d845d16b13e264d7845b13553e1e11685bb03d9) (ReplayFast.packedGroup 6 0x142428f4561841a1b9a2aec5610c72157208acd97026a364a088c1111d0a04546e44111822e04446df52078d8602fa902c3610b49480e0298396a0eb04ec83a5201894613c286ac00521a947fe2db91b0a3fb040c09451fb8a22157a8fcd1c1221147de38d8327060d06561008194a3eb1a6c0cd51f383c647c612a8290a3df0c7418351ed841e066a84bd0970e6547ae3888728a3d3152439351e7891604328f2c14504220a9a8f1c141014602fa8f0c40323bf0b9432251dd81aa03428edc35909954766086812aa3af1e543c08596a3ab1e043a751d38f3a1dac28f51d18c9219828e7c3fb239b196432251c58b7a47128e5c2ef2393142c28f51c78196196480cc401203212428e2c2ed0aee147a8e1c14b22ad47062db84a308be15d48dfc2ef224d0e161508384a37b0d841ca51bb85ae14aa1c2c5c1008a1e5439583848f271964223472d894a1cb43c951b98b8a14342cb51b780a607f239dc46d225510ae39d8747085546d61e486049b6b46d46dd836d1b6946d61b883771cc546ce1e58fcaa363456427851af8ca2112a8d6c743081146ae07b8282a353119c88a51a78a1614828d2c3f50815468e1fe8496a343003c012453d8a7a19128cfc7950d3e18123c8c7910f2946763ca876f0a3d466e3c08598a30b199c14c91848c131e5434f8608a33310042668498a32f1d0c20551958d42102a7fdcffb0d31464e8978408a32319843ce918f8ed61e143168520a31b086c0d3518ba04202fa8c4c215035e069a4efc9df139e0bb44df518781960fec20882d5089946162da81c90f561bec14051839f22116c258874b0ec213c2393c1b3034d0d56393835489f713ec27051818a6a0c328bfc041074a1d9a8bec20d028a40f28bdc4e7097545e68bc84e709da3b0a8bccf5309d63b028bbc1510516041a8bac09b029601d28b9c09b029a01d28b8c3bf063145be30f83b107d545b610981f503b545ae8a983ff016d45a62bb857318b9459e2db9144a2cb15b42b8856918ad458e2009102a2c3119c7fbc3fb1fed457e2858524a2bb0dc41b68da0a2b71a7c3d150d3a1a60c1a82fc09d011e369a023d05f008d45663b287b0a2af087403a51558146029c6ca51538a32454632b8644a29f0eac2978308a29b053c069514b886645261de8318a05f04d481780c28493024402c4241849201ac120514780a604ba486c29f121945162848520a2871dd43b45141815a096a89fc401092544f63688760a2770ba42045139843a0af289bc3fd082144d63b6877ea2671e5434f860ca263024c02c512f8e861ec2896c49b09e144ae1fe8412a2530d8486351278e7a1dac28f8631081144961fe84168b371eac3bd859aa247032c890c65908a1447e1289110a23b1964137441587f6105288dc79522331e042ce51178c7e0b64295511587f6104a889c361092d444632c80cb04dd443e0eb8294a21b144c2d2510b86c21242884c76109dd441e1748410a20b196406584690895440e081849287030f2c2dc8380a2030ba428f50ff88c2102c20480a905d204bc1cb815b078613d287ec3fd092143be24e90eea1f7075c2d350f9a0aa198287bc253051d43d63cf877ea1e70a7c08dc15f02350f961d983e500e943c6285859ca1df0fd424350ed8ca21a1a875c01f0e3a40e480d903d0012066a874c08f00e91bde37b8368a16302748584dd98d5e1c5a21ec205042237620b7c3bd028e10f4866848b02de136a873c14d013a420a872c01d084e1ecc7e280c0a1c3005400e807b21c21eb4871c6c30d59438608b8046a1bf004c0418339004d437628b85a4a1b701f41bb80170095436603e8377002e3e3a86bc0130642435618490d3a0fa009a265c4cb21a3100424850cf829e041a866c48b02111b3e0de86ce8db7011c36d8162a17b025c85e50cb8a2a063a864c141017d431e20084bf0921431606780d3086e03ca7bac07f002e0df40254f5f9ebe0e7c1d48f5c9ebf3dd41ce8f5e8a97152c2a88644a187085c12250c185c2417616f86448d9341743648192a17f0fec20850bd838200d285dc6ab0e720f6285cc157019d42de289852aa16b126c34c50b3829a05d2858c4fd02e942be15e825505293eee0ac8fbaa15b176403a50ab82c6012436dc6af0db5429e1e090a6a153099c12f86449f7708947dd50a78d0a426a2c4c5fd0b1142961be8048a14713b40b150a187620fa284fc33d0059427621380c0a0df1d9c837509b844a17e284cc27f1f5d425e3528026a12b1a1415d508d82aa033a83bc70b0ce941ae1df80748dd707fc37581cea0cf089433e82baa07f1a1411282bca06b023401a5033814e04cc358902d017d40a616d82d90c89408e0129021204d405e112867d057900c604a80e100613f2e3d8876509dd3f2604e83e88e5b1cb43d8427381a21964136426b84d618f41394f9d8d3606627ccc3ad20453e3e01d903e832b007c0ca4f87803e40a234dc0210d351b8e00f86e28f730e7c81947b7875a12f23dac20d20ed1ece1d290348f5f15947e547ad826a42323d3c13520d51e8609a90668f330cf47e4402580360092015c01b0055009e00d8026805b006c016459b8cc6166a2cec6630b39166633185988b2f198c2cb44858cca1212240c6650901064e00f8192809700ec02541cf807e073a07ec03d01f90c2e010830a8613008418440478076)) (q (ReplayFast.packedGroup 6 0x11840af8abd156616bc1fa81f920094c4e0e283470b8616842cd85110b5e0b8c322825515794c2e330864f26154c3e32785590ac61a1c2bf82ad03494be6345834725f22c9a96ec25515754afe37b835d038a0d1c95f92dd16794c362b98606a61715942ac52cd88a6115c2238b10a57f1a2c0e28347257e4a3c976930b261a4c3c96688e708c2142c2b9859d0efe1e7c33086472623235c1568686a59b0a7c331859b22361e14313879d08c2057c966530fa5924a64598530d868e170c33b859b05c60b94322825525894c2e1a392bf25f32aec47582550ca6057c8f092f8a6130f3c61453078a12159c2db919ca60b0f3c8ac53038efa4c063c78604a5ff143488d52fd879e2b8297dc2ab04dd4b7696192b88def0d5c37b4c1f88b6119460f47998b62142c96e91ca82ff05fc3cc52f187ea43bc7f38408a4534abc94c8adca43f2c8447792f1162947ce17791270f391bde16b82e50dee14ac3a7c1f925e91bde1ae874f0ded470e97e81d300ea470c0a4921f05211bde0fc82d725fa1bdc16b91f324514bce31e8290a3e71a240e98075068e47cc15592f2a3e7074c0e291f325f548a65818b1d11d62c9c59783f502be11841cb83c309ea2b843b082ef24514bf61f18396a5e7235c0e292f2a5f72adc9629298a5f32c74593918316214bde045906e8e9f0d740fc874ea5eb186c1cb475f8e921d7a3a7c0f505ae0b940e2834722320e5c344874f0c3614aa979c29f25714bc60af9182a5df03a43f652eda5524a9a37bc3df0ded44663448b3c8e9f4b1c33892a9053e238c47390ef0a1644643a752eb88c2103a974c0d301e14b9e1f69202a0ef41dc16952e595860a5c95352e380de05da970c3ef09e94b7e14b8ad0a5bb44d42ce52db8b8a335296cc1c5068e170c2cd52d7860a14da96ac5c50b354b4e95e8b3ea5a319843258b14a59f16bc95052cda2b217fc33052cb85de3f5a802c7b122b21d0c1e1900508114b2614f88eca58f4ae459e52c5853e235a961c29f11dd4b062d7867522361bfc319828715a14afe59188e5164e4a3c285829f223540be00e902ea237198c88d52bd8b5e1e543c091b916714aee0af9158a5734a6459952978cea1e5437f8781252d4ade3128784a56b44d429052b38ae624aa958c2cf09e94abe14f88daa55b1e7433052ab843e188a954c29f11bd4a9e57f929916054a9614f88eaa547057c08c52a1879e44ca94fc21b03c54a760e9810500e94a6e57f88df15862c0c94a85b10a160a6c88d52998cc616c4285911aa52f1674319850b050e2b2294ac6670cc62b32949c29f052e23622cdc6630b354a463318b3ca51f4a3459785af16614a362db85b116754a2e0a38174870b12b41c246db80f61b6a862c157218942ae03d90aaa2fb007c8be517b873e45ea8c3c469230d43960a190e48d930834364470184021c02944c0990065494e2d8925290d7192c435524b8786492a800c29b20011a76196869ca433485c90c51cb8b62472a8c0c3ab230145a62b49168a14b01fc852516f813e45ba8bac21722e913ee0a684fa8d9f027c36747b981121ee23dbc1450f6d1ece01087b2a50f06c40c4434f87360d3a35bc1530d6d48ae0a9922aa41b005490651dd829247728afc5b122bd46e62d791b8a2cf159c8b3503f82b240fa858c14d21611eb600e87aca3cf054c8f350cd82a64332942c59f1fc54a0e10d81daa4e749cc02c528186d20ff493fc2d7082d49f629a91f4a4f718c424352798206125293bc10324eb124c3218294a4e701ac0ee5271878249be10f8074a4db040c91d526b9f4e07ba934c25504d9499e32586608d731ae400090d2a4cb16dc28f50d5a1aa065a931c6410abd49860cc86df0049497e3218270a4bb094c1485051835e41422d0c3bb043e16842fa51f5a1aa47d292dc3c102b21a1426f52598ca210042668446a4af133489f490d852e243292ac5730ada2fea929c2f122bd494692892530b7216dc64a5253a4a234ac2de8ca0a4a316bc2d985b1192d493e53a85bb19ad21ae22b83f308591f8643584a10fc1493686086590cae4522925c327244941ce8398c5ea493195c28885588f5f15b44e3417f82fe1eba90ac097048d1e660bf8d8b0f32363a0bfd21502fd491e2bc89c4a48b0bc417789bca487317c1768c9ea483326c1768c5aa47f45946294047801e011a91ec1bd03ea14a40c5523b87fa124a91cc153020d40062509000a46f128c2309190869f0db41a75235841a3e1a023c079008e0092919c08100491ade1dc848d09bd17ce28d835f0b4917c62f880730be503f635b80fca46316f428f51ed8a6a47b2917c3f1081148b624e83f5081142ae00a90aaa2b3456427a522b891a0422914c73d0811489e0a1909ca44b489419983391ecd48967a0833f1e89483608b807b009142ae08b90aa8d3b0c9490643d78d3a0f5a911c6a10cc14886366875d0975487e31e8450a43b1a8420440c5810608043b380c50d46000c012521b86520cd46bc5219a4323d0c1a08f44a4330cdc19c8f6ca42f0c84196832b1ea948561958327065a3dea81bc207206d461e32c9186a427361418e8d7ea3e3040c8f84637893a46920bfc17f067a0cfc7b6417f9ec60d047b3417d82fe05f431b52118c6e1e6a907c71b20723f0c81e80070181483618f8d7aa417142c2d88520a41318fc31c844c9b7f) (q (ReplayFast.packedGroup 6 0xa5412a933b202e1a2415e82350c46159459e8b3325864ce299ec35d0211487e90f8b2aa6770e2431081fca673198c28585b1266b3ef429051d78cc6142c2d891d6a6630e1c98ec3ff08214b963288644a5bf15c44fc52d987fe44228e1c05307fe074c16e82d724060ebc1f1807501fe470c09550f5a37243d499352d58cc6446c34c85070c4e1e7c29585650cc14b4e2b9857715c54b362b9857712554af605a927ea573057c3f4518389e20fbe1f78660a23312c4805510985ae104287fc14702113f9e14b8ac099cf119422e8ce68eff0324224428586ba0b741428053259a44647f3810d025a04ac0ad80b902da038c06a84490efe0d1c57e8afb23062be27f3c06f03c52b160a882ba8f071d2c884477f838a0d1c94a8ac50d162b2c59083f50efe1e0c59f92df0b5e4af43c28699223614443ce873f0c4e4c74683c46315c91e0e94792d88eff014c1a387830efe1d4403790ef23b203d40b680b902592b2e3458b3c958b1a3c683929b0aca1d3c94f805305ba07141a38ad11fce2b141fa8acb16522b1c96a8b249597118495f866123a2189c5658b37052e16bc88d4ac5958a0a5c9984fe796762c745938b3507ea11849694d0780a607141a3928f1a0e4ae459e4d07a51e1d3c94f82dd038a0d1c7f38d0721fe194c3439005843a078a683cac5052e341a7f3d28f252a014c5668b1d164e0fd42308fe702b60a5c80252d58b5e0a5c96a5119a59a44640e2834725ca4a6c2c18990a2330d7414292cd00a61a3488c868916420fd40e2834725be2cac94c8461257e2ccc94d857d0aca4c3e8e88b38a59b0a141ae86f69fcf0fd40299147025602a407a840b1fce43ba878c5b121e14a9e07a90ee8def074c0e286f70ce24b3497a92a7167a2c845838053068e0fd43bf859d0c4e2cfc57284630af24cd433052a7a59a4bd40e982dd254e0bec172930f0a56060c2c652cd8dee19c40e981c5068e4b3459e8b0716421dfc96cc59d0a162cca3bfc3f500a60d1c3bf87830e7e1d4487780f5025a02a420682e924060ebc99b52cda5b21bdc33881c5068e4b3499c927b15661a2c55790ff80a60fd455b850b0b3a1dfc3c1873f0eca43fc55a533983a6014c1dd85a10c9e0b8c17282d724064cdc1468644a66f04b409580b9013a4cce0b28074a59b4b6437b8671165e2c0c59d8573259a49ec55d52cd963a0fd459d805305ba0d1c2e185a10c9e0b8c16b92cd24060f0c30293330f1d4b6637b8671038a1a2459e92d9160d4c863468afca5b31a34029834725732c841fa8b331656142c2ce877f0f061cfc95c46f7838a0d1c37b92d925224bd459e9321160d4cd63ce93338e7a1d2c20590ef015203d409653118c4e198297ac2fb00a64bd4172852aa5b31bdc0e9805305ba07141a38689254e4b649998b050b5e166c988911aa66749ec34486630d164ccc1fa8abd0b5e1e1434c859b22361d8439f85c50a0e43fc9878b24a4f70ab493d53338cc62c5c58f85af0f0a1a6488d87610e7e18c487f52d98d121a2c02982dd163a2c0c5938b3b07ea1184172930f166a4b4e99392bf8f3a1e9439e92b98eca43fa953c6890d16014c1dd86770b42144417182d70c8a480c14683ed013a04aa37bc1c5068e4a9c95f92b9068e071495f92990dee0fd433280530d124a3c3c286990ec21cfc87f868b16454afe95f8b3ca5830ba490152bf868e071437b83f50cca014c344928f0f0a1a643b0873f21fe1a2c59346f7963a4a6458c42858dee4a4c14252978caa111a683d2991a1216bc2cd911b0b8a141c98c8d06a4f7194c3434ad18c9e14442b14acf881a23a63a187708e9f087c0f142858dee0d740e28347252a4a5c3a7828515862bec46f8b03160a03dc2d787538f56446c3a4927a850b0d7437b92970e9e4a6c94a929f05ba07141a3828511de2cf459092d30a2215fc0f1821f0ac6195c4db92c101ee2b42142d2970e9e4a6c2b29295253e0b740e28347257e4cc414288ed0b5e166c88d92d90b8a141c98c88e8850b0fd40e282850b5e1e1434c87ab22361e7439f87490a0e189c877931d01ee11843458ac6850b2b3c07b90ef0ea61bfc14282870546092c55e865304d94cc60e28347163e16bc2cd911b25b217142838b1b2633193c2b152bf959a2c7447592bf01ee1d343a9868b0f3e1bfc593828708c218ac330474fa5360b5c3a7529b85ca46ea94bc1c5068e4a6c94b928f0d124b1a97cc65704d94a5e94a87ab0e924afc94c929715922c6407b88e6a57f2b3458e88eb01ee43ba37bc35d0dee4afc97c92c326314cbe14f88e8a65b11ac223532b88c2118c628532988c2118c62653278ada4742992c46108c6313a991c63f0c72111a98cc35d0dee4afc97c8b07068e071437b835d257e4be4948931926432cfc2d7878522361e743138ae508c64c7e2bc8660a63b1984204856526370ba42955319a5f22cf298bc5110afe156298ac26f2627053c084530b813a0fb297cd2f903a60b740e2834726162c1495485af0b36446c2e193118b8a141c9878b00a6174c2c14f93110ca6235a988d3110b421444171864504aa235a985c6630d160b740e28347262623b447285af08c2166c3c2911b0b8617143ce85070c4e4c2c4745313868e071434593130ca2194c3278ab502be4c542d7859b0b8a2ae298acb1f23062c4a989c68b26261a1c1568ab50cc6) (ReplayFast.packedGroup 6 0x1a24595829f254602a493f53938b661a2457b53918caa19129c5d26d271a129c9c5538f834248ba9c6c68911dd4e2e344868d16554e269c484a5094e24ca9c4cc8b095a25724b2d389192212b44b25389894a129c49d53879a36129464c5349a6922bb425688e4a693129425388dca6874d24331834715ee4b0c4778b33165612b494c8675038a4d149a153859972127c6375383997e127c63a538196f2126c5bd537f94da126c537494187f229aa49fc93f093612844a0493f996a129c49f537d8a2215f49bdc2fb0a5508d63448b070d1208d29bcc5bf0f094dc624e9370a6ef0bbc9bad1ad2391472e17791cb235b46b43b85373853e0a7445f4951895625429b8c2f125e14d7e24e84a919014bd624e84a915d54b8617882ef1831487624e84a31a0108d611a8b3c9fa3117c177840892a312742518950846b1a3411a46f7893a12a464442358dee08d450f829d1fa108d611a86f6850b0fd48c94235850a4b8411a82dd11de2c8459583f508c24bd41b48af7075e0eec9248b3915ca0bac90e9002a67b0bc489352a783424cf237bc6f7050a0d1c9708663143e4d7c5998b21053a4a6455f87ab038a09543a492a6a6df0a743d8536d893a128c58b4c7f893a12a42518c7ea5c312742518d048def08d414288ef16662c84595849d07ea11849708af70dee46dc11d89a0a5c30bc420492e10e8108d611a8b3ca6d711845ce5369811e01529b3c255052a4cfc08452a7a54e0a5211ac663095608d42d8829f25ab1a643b6935115c942be08490ae846b12ac087828525aa08d4599868d053e3f4296ac10f06d201c408484ab25860b7457b8b33157e0d1c12a8295038a1a3496a50afa15e0a4a963d2c70ee14d967ef826c850b1a241425363894623f23bac7750f354d863d187770a6d4d7e2d885b5142d0a161428b068e17119456a4285850a4d7438588eea6bb040c24986431fa53f4659584a31fa14d6e3208fd28e171a34385522f84aa446e32b82709fa34a4450f8b2b167a2b942da84610f621a6455f87430f3e09548018b390a2215f432b852b0c8a0ba4917470b9fa21c2c59e479388021e4a385c70b050a16d494884ab053e1a643cf8b2b157e118412a8ae520062ce428886571fa6123c3224fd1850a287a0f9c04303e51c2e59e870b050a0d1c7e88ab70d1a142c2d88a07053a446c93bc4a31569446e88d81c524ee235a7e8d35b143e0a74346929104aa4d742518fd111c94d7628585b10f2a446c3b781c526a249dc46d535b84aa239c7e8c10324ee3f44148470b850a1c2a9acc40126af1964065844a8e172cf43858abea6ab08f411b8074a6a73f7c93453518aee472a385d291053e12ac1a38b330b624a6433a81c50e161b5c93a80f504aa071414782a3053e1a342558a1f1656057c08d81e905a5477e17191dea49315f42ae862324924142990c5b126414d3e2da85b314194cf632b9268992b32542df85bd14c9325654d85c119294c862da85b314c53e9e7d381f092630b9416b852b0b060622497cafd094e237a142c35d0509166e2cd8931125e12944a04931894e12b4635459b8952128c2558930850b4cf414282c18582237c2568ae6858312a425588dc850b166c581933d0b36237c142933d0b360b04954866315ce16cc33a932126864d3612a8aae8b371a242cd534b8ad247422cdc68d0b354d262d985b115dd166e9a4859b0306265a9a4c4e50b364bfc99e84e50b364d240c188aaa6930b04142846102be0a7c3318af70b6619d48ac83c72686095455553438dae1c2c0af829f052a0a3c07a82a302360b4c021822903f9166e142933d0b362c9c472829f0cc62c8c57685b12685166e2cd8b3ca6871e54970c2f10ede457a2cdc2c1050a4cf493a848f0b354b1e3a1840ea277111c9a184508b370b944778abf04aa191432c84610cc60a7c57b8b33258e2c52160c689050a0b042cd868d038a4cf489d934918e2251c6628cd102be30a423283c725c2400a9a4d2a9068e2b9c9778b008b370b042cd92fea68f44843c99343819611e297fc183133944ee288857d2375166e160828505ba4cf40e981c5068e1a3457b92c30b664bbc2cd92d52276170c2be855d0306069296ac5b325de166c2e1913b0afa492289dc6630f621d0c88d8631164a118489d92d485831a2416052ef8b664bfa976c45708c630da897d12f081d0b0634682c0a58f0fcc94ec2f10b7a464a160c347267a071416e82c108024b1c14f88d722461f6a914c25522a5485e144864485830d1c0e2933d25da0b749779343268e0ebc16b929d013211bc9148463058235dc79b861b242d4d1e1a381c5268e0b0616092c6a68f4bbc16e8347050a4cf40e292ed08de0c0491484631e723cdc18d8f30a687124c9a0c64305214bbe14592eea45348a4570533d82064bbe1718492850b0a1493b8235846a0a149a1933d00d24d040aa80bb030600d4977533d8d120a1499e8295268b095455f5343846a0a1499d835d0526042487f80bb029e0b5c1cb8183206a4bba857c109215d08d63468689046a2c1a9a0c14702960a4a66fc3f507e6337a99fc25505560a3a11ac35d046a0b8c344828505ba0d1c99f815102aa0a5431e8451243d4cfe344929105ae0d1c147829304aa03d499d8b3d072e010c5958ab70b624b0c33a87b10dae1d44877811b11c508d6142933d0526)))) (q (q (ReplayFast.packedGroup 6 0x31a265acc6b093e32d29e3c629232545462889150a77b30342528c22a767198c9de535b98fe3144682921108c60a12642cc850b6616d452f4a61a6b616cc2da8a60a6b7323c2e08a92a42332441758c50846b13348b14125a76604942b2935a824b0bec11a81252766495c9dd86891fba4f1c7e9824b24214f1e9e3857f03114d6e9ad937aa7670bec9d9542f88c2118c42a524fa49e16bc2da8a76997719943318cbaa767040c11a8689024a3f740c4851508064b9412582550a5615942bf9211955e503c385936d157a4ecc2d78ab90c92484487c83f5282d4846324850d24224c9a9d9ca1b27664ffca16c5bb21f150ae3248b7ea85333242328c2c846b1a3c17d8234a84b192466a470ba84a1184385542595b6118c57e50cb96f6118c5ac4235846a4f1c30d8931071908d67ee810301fe08d426f86b707660e3211ac235071a186c865852a824b0494081935d284a19fc1488643284f0d7424b5425824a4d7408193c309c20bec1d98359071950861dc84e0983f08b489942af855e118460f52eb89464baa978c49d25e1500e7bd8edf09d63e0a654d3ed055f0abc65453378946126c65f5119825245340764ca9995211746115007998e33142d7860c855f115c2318c30824b0bec7ee846f28421a24092851527d214ac2b293f9055e20a440f881d1036205ca06849d22313f9604e9006855f503c57e8b0b164e4ea49b6864b278a43e2092c6891fba4edc28a852b031206fc1578fe501de03c4092816b284a500c1cb4fe5a29a034c0378fe4855f0abc15880d301de03c408f8125072a0e5c1ab9336a84b0e541c6812107da01cc7f254238c922ecaa10c4d90d1e3f7411a838d0c36507e28a852a9fbb0bf47ee541d87960f3c5694fef815e3fbc02c812ca7bb11949d2c45b15ad1d7e1a583c70ebd3f76a048fdd274a0ff493684cd26894e967ee93dd274a506e7f68812a5634ac43065419853a2832a0bc29d1425505614e8a10a82714342e28598a82303d47e9540f8cca198c58e540d8c962ac2a05c29d14151d7e24d84ef0ebe12129d2c3ff268b10449d284169fbb3f741fe8103082e02cc9a28fd2a813094ca03c0b304b5501659084b116293f767ee83fb1fda105c059882aa8070d5c1f65401853a287a9ffc29d14354ff614e8974a7f34fe441053fb853a28729fcc45b10394fde4cf857913194fc62bc8adea61f2cec857c57915c13f7634784d91fba4e348578477082210641f8863f0c8602cc2958fd30aca03d459593ed261d42be26c8fdd271a02bc20c841708a60fc431f86430a563f4c2b280f5215e3fa4987d3ef25224c3c3ce874b27e64fc49a793f58b822bca9f9c74b0f0a0a749f8ca1b141a3e8450953ef894a126c57550af9fd22caa7eecfdd215e02cc1718416a7db116c2328850a7d7215422e887aa7d34eec95e80ff01a14f9e7f2829300d649cc0bb812aa7cb0f3c7ca53e3825204b40478176a7c3129424d8b68a7bb095415693bb051e03fc0ee82ad04aa0a3c95e8073043e49ec9ee84db086e10429eec3fb27b94f7e3258b86a57b09541568653257a09d29eec6431fa60a3c0a981dd00e6136a9edc25524f60ab432993d9851e4a1432253d58c8649ec156828f043e4f529ebc7ab0e923e829eac64303ba0a3a9e9c6430c764f46156826ea36712948d953cfa79e16cc2da8a68a79f2a9c2e08ca2a79b12c43c18f9094cb29942d985b50b5e299a363c01d0d8d4f2e9e58d110b6a2a329e5c5af0b762a2a9e4c5b50b5e28ca9d3c657034214442bf855a990b2a2c2e08c849fbb3f741ca861b0a5618fc32093a71fa54f1e9ad852aa78b16bc2da8a94a78701bc0ac8fe4a7832e4c24f8b6aa77f03d4243527f84aa49fa9dec6651a254eee12a82ad05214ee612a82ad051d0a163328284a76f09549dac2ad0ca649fa9d9c649175d4ec66508a75197631c46688665045a0f2c2b691329943128c24d8cba94cb299465085c115494ebe25384a5126d29962dc85bb14c94eb69d685730af231529d6cd2b0aee318254dd3ad0b7616dc54d53ad9a5616fc55253a3823e04229a9c5650a554d0e0678450a663129c24d8956a5df114c89552a3894e4a8a857c689215e2cf293fd353051d492615e8fe4a15f1a2485751c395da127c58b50af8d1a0b5c1718235274649fc16e91c306d20ebc1dd9331273601c403990af038a0d1c9a18af7258649249778b38a66349fc8e182d705c60da4039823503ba4cc49d1c417267702bc415533180e201cc85751c38d12470a96ccf8d21f14af67ef828ea43f2c547f6882aa38708d4346933107fe487c02992d905ae0e5c20b933b015e470c23b521f846a49fc1ff868d068e0b5c208921f25794cc611a868d27464cc455f53ab853a28629d4c29d14294cc612a93311fa60ffc16b8397274f048c20b533185ae4cc417182e5082e473c9d2c0af08ed4e8e9d18abea43f11a49d0921ea7470d1c9b9927f0d1a4e844988b33253207149b353a1a74223942508b16a743126c25388e2a7374e6c24d84a519114e7e5ce849b17294e763248d28a737324424f8d04a7330f1c27753978aee119429093959f5a1982194c33b066a0ca47a053938c820a3a9c5c3fd2211046e022811aa4ff08d49c5835d24fd4e36288857d0a5549fe93f823524da4e3293fc23507fa124c34680f52726198c14f87b10daa) (ReplayFast.packedGroup 6 0x2e409449f5844606924c0d43f10a91d7e03684e0824b04943af897f8206510a3fac6630b6a4dba3afcfdd13ea1fd4344897f0ebe32ec662924f14ea335c6508c89053a08b42b2930922651d7e4bf89f50fea1d7c1298689243a260468093cb15163444644829d045a11842b2905d0c4a18bc3308b1b257e1bc40f9498192fe27d434486651302347c54985bb1f352606230866512fe27d43fa875f04a61a2464485151fa603d49ad93f519f22a042dd8c7e92ff1d7c7ee897f154a26040c289da954b25fc3af8fdd030a27724c0c97f13ea1fd43af8fdd1302116c4bf89f50ebe3f741298515030a4fd44ec4981930206144bd498199121594129851509361a249278663053a43e4323864b0c8a100c8a0886892ff27d43fa875f130225fc552875e92ff4d940c2897ea6cb1a249e5866304a632242b2829d08c2417625187b10e8643e431494489303198c4fa875f0d1241749e28f9b030a260282ec9f50ebe094c82e85af0b6a14547e9868908c2094c07a935b27ea2a0a82ec46120ba27d43af82530a2a3f4c07a825326b606149fa897ca6b712741fa874d20b541763318f9b8fea322463fc49d0fea1d7c14e87ab0e92094c7e9852901ea43bc1a383950246096a635c07107d11fd64fa86890fe9260e1828f6c8feb04943fa825327e61fd4a188a651fba31a44c18a6f053a1e143c78c6a93071fd44c18aa5830a27b24c1c7f5130606144e94983830a3f7463487f514ca2604a188253053a1eac3a4941128691fd61298a651fba31a44fa87f5154a260c65d8a7518e214541e5829d045a18249d891330b86193c2b289efa0ba15624c1c983030a27ba4c1cc7f030a260a63fc3f50cca11841298fdd18d24c6a552cfdd13ea344466b8aa5053a31fc5da47f59f3606143fa8fff13593e6e7cd8a651fba31a49ad9365030a273a9b2cfdd030a25ec11683cb0cc60a748998579137d4d6e7cd8fdd18d227d4a26935b030a25e29adc34b08c20f2c9e682532282094c403851527e93e6e12989f51f362e647ff93b9055a4fa432c93649f37198c1298a651fba31a44fa935b18e63e6c1a585150f561d247c893f519614d6e4fa935b14ce0a7463f8b72a6b711847ee8c6907ea094c7e980f526b551367ee8c6914ca11841fa866304a64c6aa12c2a3038a43da9fac40325c90ae61a382b8a7e74504448535ba86a1d3658d874ca6370a7464252f18e865122304c22d053a18223c1c49b0f0612021b4c3b906d1344e8a0889494c3100c32249f59fba298434792f113ea32242c189dc93eb4bc4530868f1a2632242c189f49a274bc4530868f2766344c644858313d9344e347849d152e314464485b508c6344a978cfdd25e233649788a6127663f7465f868f1fba126c53c8c2d191216d4232829d0aca15f4a1290f8a5e32984978868f1912160c50152f194c21a3c9d992f10b6a32242c18986a5e3128c2308c891a2715942be8583130e0a7487c86491401322628a937a990b1a6458dc73f289129867ee8b1b19922c6c5308a97053a4d6a58dcfdd0ebe512c7ee8c6927662c6c68983f5279e328c63192f127e611fc7f94b1ba63615947ee8c6927662c6c6428c89188e2a3c1758465053a4f1c87c4b1ba63615947ee8c690ebe094c9d993cf1636117c9fa8a69053a145487c86470c9619142018c7c96374f3c12993b328222c6a98dcfdd0ebe4c6ca25c8771ffe2e12a24d41508154c6e3af931b288f2e6c7ff888ca6373f743af82531fa603d463493b3279e2c6c22f92f114d20a7428a931b05092c6ea1e8b1b18391e461168790a88b02a47f8544384a63f4aa20c749090550fe22a887aa87b0a7452d4b1b96361eac3a49434a5e30fd41b582eb08be10249788743279e0d2c3d8943b853a2a9aa0bc29d151d5056054825a9fe70bac1e3845f1fe648b258dcb1b18c54d761759192a2730a5489c8290a4e708b430351c384260a3a092cfdd0ebe040c092941714ca470ca1d9257277649d4557846126ba12bc55d8663157a2ab41e5927309de50543b083f30e7a102c0549436a4eb12942518ae6a3871d7c08191c3165549ce3c2876102064564277815b095e04ac9399274a8771d7c347941782063f4c3218931092d4fbe32592231fad401e1758fd698d7308c5378c6b198e0f242bc822d200d4f563d187770a71470e9dd8ab4a0ab032c95e46918d221c3c17b4c7f8cca3f7463493bb01ea1a2453287b10ea250e425793d527b531a663f8c688ebf04947ee875f23861c2ca0b8ab327de4d3c5568aab07ea0bac82a828506964ffaa0bcfdd0ebe2aba8e1d34f0e162bb48e18adb15fa50f458b4cb5996a10229fac3f506964fce22f905585d60f1c2048fe386fe32d639587409637117c17582848ebf04949a78fdd0e16503c12a8cb527764ee407a86891fc612bc3af92f5287e4fcca0b905516354fce97a934f281e0fd4a1c93f30ea21d843d884ef283a4fea3afcae715aa2bec581875f15f932d67ee870b024a50eca0092f5269e503c12a87b10f0a1d443ce8b1b2822510258dd2f515d62b641759003232632d458d534fa69e4fd450d5441a1de2bdc1a58b3ca87f4bd45768adb162e2984a1ec2eb27520a12a1dcfdd160d50e61fa878c9fc73f8c93d5437825204b40478058a86b0fd47d0543385d64bc2a18c6650cc6340265ac3f122a131a665a84a50936)) (q (ReplayFast.packedGroup 6 0x1d27d0c68b024918268ea8fa0824b4b1c30481f3024a2ccc7ff889ca5ab16d454f52c7824a07cc5d686098c1204940f9825504a62ada304d3b503e6049455b94070c110e2e9ec90ec83e707cc129838b04aa2ad21c5c38b03e6417612992dc87170e2c0f992c71fda09541298812871707cc12a8253140e0e2c0f9825504a62acc9ee905ca58f18240f9825512ff094c55f438b83e6190c9bb81f304a625fc32181032206134424b838b015e134ca13867f27cd4af602c812a8717105c096838b250149ae331849f27ad494e32a90558a321912689c0cb271d33ae22b8cea8ce3040c14841f383e619c468994071656469c82a8ab4a34f2c2c22e8ada9a2719c43048d13165507ce33891a7164e3484a0381f2a34f469c338940716564edc55a524985f2105a8d3c5b1234e199423d86710c1250d46648b2b152e0fd498d51a78ce2469c9849407162d469e33886092612341268fc655205134462bb8aaa8ce3347c2328d110ce24f747f688169a3f347c24d86651a22469c50d93ff0b7e1ec43a88abb2492494c82a8b3ca4a72aec588905b01ea4eec59e52498c122cf28d3d1a70ce23fb4688941b20aa20aa8d3cd1f1a22469c9db85b10936199458a94010c9643e48ffc57715c9469e68f8d11140e417655f940d0b62126c3329456a0ab0fec32c92bd27b610dc7eed0290821347e68f8d1126124edc5904d1f9a224c245594d11a80e19c2515c5b1190919c6304930927664cdc515867128022cf42d892d48ce328ac99b8d111ffe19c44528fff08c24ecc2d886990e7e3f744464671a87628aca0b933707ea19c423091a70aee50f2688cbb708c24ecc2d88d1120ba15dc5b14d11853a28d2515d44b160d25fe08186090c8618f412a93772206125c267924900d62a4c1ae82dd286e016409580e3276120ce32c90088feb0bc496392528e9b100c8a9460983e604943048b2304a604948a0888e8c1307cc3048125276e28ba304c12503e618243a693b7156d1d36092874d276e2ea23a6c461094604949db86630b6a0a7434c825312fe517c5ca4609a76e2df20f9c1f30e9a28540f9874d28a620cc11a94310ca21fd4593936d0a1616fc58b83f50c122ad23fac1f30e9a0ab455a474d83e620cc328874d289e28b23a6d453106608d40f994310ca216fc515925d01ea0a743a68d01243a0fd43d887850ea21e3c24184af0d0e1a242e18d1f0ae649ca3a6d0f7038a16fc3a6849d0d121fd4681474d8a1643dc0e285bf0d122a2c68183f50e992a2e2df87f494570ab411a8ba1055a28ac3448ba294570a742b9942526711fd62b993c30f1118269dd860927711d3692e90f70c1303d40e2829d0fea1eac3a8877b090651642cc41f39066514c3a681f30c12194493f8a068c130ab450341f3a8a620cc3a68a2b046a1944a078a8b24fe1184251829d15761a2455e857303e6079c8ff85c30c112a2e93f8ab29457514c419874d046a0ab455984610b7e128c14e828505de2aaa0f9c22d0b7e128c14e87950de61a6439f83f503e5182625790ec83e7056c0f9815b09461fd43a883f509d213b4a1c84810c1203d42ca926b025507ce2df840b015207cc097474d846a4bc46888a2b0e9a1a245464a2b846a19443a68a8b24fe15cc2db8a2a9a234bc487b81c524ba03d411a945b20aa1d343448d10a0ab0a742df84a30cc61fd43d587510ef64f142e190ed095e1a24a1c8b9920aa222a3a6d25d01ea43dc230825309460fd40ee821f0e9a43b2978d45d25e20ab43448a32a5e30ab411a85b70ae628c4515c46104a6128c51583f5234f469c9788770a8bb0ab4a2d945d28c31a245da545da8b616fc156846104a6128c11a8663053a1a64a2e945f87ea2c6aa2ec68917311d36257874ca8b716fc23082530ae60a7482e8625246d079e2df81e72671514e419945328b5079e0f394430f1d516ea2d865124fe2abaa2dc2ad155d514e4198651289e514aa2cc4af0b861a1aa29c253228220baa27c2ad24fd20ce9db8833156a0494a298833289e4edc503940d28b2503c23084a328ad516608193bb08c2128c55d81032776198c503810327765034a2bc29d21f215cca2ac6891579514e3448a9aa8a316fc2d88a74a89f20cc9db8aaea6b707140f64c858cc23eb48d348338d12094c8a0825312fe20cc9ad812515364fa46429425893a2e4a642c98128622e4c1fa94251909510e3b591a6a6b720cc129914110d920ce1299141289e25fc12993e9288603d4230883326b620c2a27c25322824fa4417544d85e20bbc60d544988a61d0c916543f85e250faa13c10307fa509aa1fc2ef18253e960658fa526ad50d6682849d19912a4e0bb8a92a84b0a7440451f988be47e2a10c29d142d4ad61e5915883cf142c30381e7256a4f12935c04324d52a6e54d85af0b6a16c454e438f80860ba41a3838ea8231dac8af53f3845a0b4ca128788a797128c9bf53c58a1616629e1d365234d4ec606a844ca6ef040c8818497278650829b7c6631f7a47229b2c6f50ee549ae14e822d24d54c86251849b15f547e61e791f8871f0f0c1c75301a3824c028cdc7950a16466a984c1031fa5493e26883590929468e14e8a888f1b47542cb474d8e9a1e327eec3f528913e6e08191a29e93117c9bb4c95a642325265dc2f126e931fe225844d077a137a552c2eb1e9a3d241b88de89527) (q (ReplayFast.packedGroup 6 0x537c32c9347089a529406580cd152509a62fd94cf0b06144ca48852b237644342d585d90bb652bca238255205220ac999913b01e209a40e154479f26070c409913b805e01641f494da8bf7533c2c1941f2276533c2c1944729d211e4092846f08a6445c16a8abf224617ec257816b005e02841e1940119224f3c6058ae50f0a1d843ce84ef20063472a23d13b024a533c2c18237288e413455f5447a99e08dc89d81250b06445c16a81af29c62afa89dc46f08f2533c2c18513292246ec88685ab0bb2176ca57913b29ae3e4a89dd333038644ec0178059295201d2142c49d0509413629581af20994b8e320863904dd02e697180b900d6511aa74c059226252faa73c5530c8944ee07281c28bf744eca3b86231f760f04a2f819d0bf54b8e05c92e3288d524628991bb292153962c1851103420b54a6e54e388f211bca2d945f29c3056415d54df8922125c265815300e94ef69de84a30952304aa6ec6570abd536e999812b01fe01d401780a0a9b353640fe504d8c8218e482654d98baa17840f146218c420e4aa3ac147021902e605c812ea88f511c7e49474a9af095453054d5a2da078c0358073043e0fa431154d388060b9aa68c2551065298632c8a60a707192c9c154cf934226e47ff87faa2a709448a941ed839207b2a66c2971411532e57d849f15cd532659c857115c9302e333866318154f3624d93cc97eb19943338bf4a98f0bf4a62c3ff082d530e2ea85a6a9834a0ca5954bf952e188aa34c40509213246a348cc909523242a5ec4df0d6e52ee0ac8290a973445c4988490a96f0ecc27054b5815a05daa59c2dd0ab928062b88a00a39b10048e654b1842608642d354af8a26187430b91bb221952b60e4828098d701a463554ab829e0342a54c0ff024d291e14b8a46a14b005c85254a7829e033aa40d4811786118c5ef548188c25202a52c1530219528e03981daa943028c0604f5f874a3d7aa4fc595039d5276059949b882e5266321825aa7db09c4136815501a1432e865846527d9525e201948aa5e301a4978511d819620cc807911ca92b109c83a549388a6112415754918a2651ec886548f86ba0e32a46c3672219522e12891cc84e709cc13554898b6a280aa43c31f1b05133e26794858202124aa41c5d522194fb65a9846116b14fae9f693eaa90311945de547f80d601a415d547d960e2cac5728b1509463f5aa3dc5ab0bb6076aa3cca5108c2292a54bc06b00da17ea547ca97151e12c4542513b8cb20b5489d547787660fa2a3ac5fb0c4551ce11181a6a8e3213c2308854a8df136424b810128db13841e083b30c450486090812301e5031600f80c4a8d71294a355407a80e4f8aa35c3c709e951a625184a518e9519e0808165025150a6097812d02ca0432995d32b285151962019356a8c7014c1c9545f819609aaa2ec64304d9516e23c912308dd51660b68504a8af508c3305453858a0b1c7564885911a12c444246b980421ae2a25c65b0c8944860669120a88f01b40388176a66705ac999544182960aeaa03c14d02514f169e28b20a09b09b482682baa5db0f1c97653c598d22cac5728af7160e50147f953c38b7243e29c1c64919ed4cfe0c1818713114bb6175845f1e99487e1af85aa9a0f144c0eb85a70b560eec16b82e30a56060c0c3898903ae09549dc933f22a60a3c154909b00ea184c02681fc8def1bdc9c14881824a1a344bf92ed11023e8490f8255280d22064bf92ed1102341c9e1846315c14f0e7ff88589a0f4f0c5814881a5da25fc4408d071f42118c52d4d07941e3ffc40248819f42220468384631f424ec47ff885b278a127444648819f422c1c7ff8fa110ed21ce439845711014ec612a9308a5db25fc9769409024a114c9d88812a43f2b9422e921ea5db4bb44bf8fa11a0e2abaa1ec80508c6200a976c25312fe3e848a092ec90b321cc2318858a5db21dc231885c995f32bc976886988c621a2976c851195f115c22e8c2c900f201422b8806994f4bb4614845d195d30be653846308ae30ba653cca708ba3082a1dc2ef26dd4cde1fa849d266d50e632a855aa86b077487b50b9889a42e4223497f824a1a344bf54278a1647129f4c64b19f94ec67f680af02da509c99dd14d025125fe9f48a9b276225fc7d08b3d25a6142c99d911508324b4417491d2a7d304944bf93b108ce11b4a1a93e9105550d64bf812508da4ec440954318206125a0b3c167023e44e2a13c0af01d9506e03580690579505e2858596a7b700cc0e153b1a81225fa5ccc5770ae6272a4bfcb9904a6095455d81250d1a25fa9a6c49d09522da24bfd34d17320954129897f1f42287c9ed849d156525fe5cc8643024a09549d8897ea7b716c49ed8abca69b2e64129934c97332e649ffc68d02492e665cc8fa1167e4c247d08b9915362c1c59e8a1f27b64f9e24e8b20a7b70a742b9936f05de2b929ebc64b21f14ed63318cd897332a6c98493b51f422e6424e944697334f5c5cc8a331ffe203a5ccd3d727660a7434c8b991ffe517c4454b99a8be2e629ebd3db27ae3ffc45253dba78a28d47ff8810a78b15cc9e253d7a28220ea9e2c29d26714f0e7ff8872a76b3e84a2553b18986440a96bc5c525ad4dde25f9162a66f51043d5531b85de15d49ba52f180da138a963c2f1258d4b763b79166a58f0bbc608494187ea25028eac3e107b6) (ReplayFast.packedGroup 6 0x16cc935500182be4002ab8c4a5256955be1e584f4aadb0fcc22b840aa0ef0a5c83b478d869616cc3c68480a44b18f432085589c0f159419692248223044470352bb894e4aea931c63d24c555ae0898162aa9b193c28b954caad3100424c55678a2215642b1857f043555962bb864b2ac1558e2029238aac34e548e4555f8aee54e2488c4a70946250a487c91117de129c48749118942126c488555d85f20d741ca533186b213042484d01a66225842508d00aab70a842538784aab3158c16e85a4aaaf40d4074530d8b6e4c327d6cfad0a450d6e1ad85a4aaa7158c2c2554996260f3c56b55479f5a459a80ed01d0a3d513e35180248e1f1c5438754398b6e4676284919ca6df16c49b7536588c64d929eccc4908c230929b2c46519814a2e11b819d0385499e94582909383118c4e04885910a2252866c58f2871260628b85a69123075c0c54863851a43349ec48478ac6404412e86448fcb072490593650f1111f615a80d083e7193c0f988910a2e178c86e8821106a0944203c2e30c890dce136827102aa473c06841f3904207cc40481810fed07ce2c89547111e07941b982a105321f940f9884686e7551c4478689112615cc99c89812a8e223c2858689112615ccaa49267108e072420383730c56192c43d847d0ed2148223ec6fb0ef611f2203c2e908a6101c98e886c86e70ba4aa3888f0a161a2444985732a9219843ce87a30efa1a7c2ce834706e6218c1c683c31f29499e0f285910c9e513c41a4981aa8e223c2858689112615ccaa491c92a4e1da43b786fb0ef61e8c4c084530cc218ac32587f7106a21ec23e8847110f0ab4953447d83920a1c2ce80f508fa495c4434981aa8e223c34488930ae647243b787a30ed21dec28585912a92193caa98847039216741a395570fca260443695592052499c20c55598c86104c933c0b310412606aa3888f0d12224c2b9849d110e434443d898124cd555e08784a10956221c436955587fa48e624b92390921554e0f29547111e07cc3f284ad094212ac431888710da0be489b41ed853207b2aa8d1272559553e2e1919eaa9b178c2ac554b8b86182aaa4d547111e16dc3448892aa8f1fdc0c28820aa8b0ccc789554385fe10428b9c3c122e552ee0a994baaa83193c2f1855aa5af15bc96b553f8ae6259aa9ec659019611327ecc64b09623f62a9dc46d083147ae1a891eb05ed44161fd9104aa734d442319394aa6f032c077522b83ae0a4c1478641245616aaa61c517298554d630985a0aa67175486e547d843e51f2a2ec63b28b954c632a9500aa5f06c41319010a4fb0eac93e552d87620c62a95c2ed246154a62558784aa4f15cc9b74e079b46382c0898e0693f3549c4fd856d13f1549e2b4857313fd549611285f69c630cac1968e30aa471a1498c5521813e0faaa8fc3a3061154762dd85b714a5546e3258b54aa3301a403883eaaa2f0e841d58deeaa2b14ac0c650a38112428a10dc21b0349544e10a8246aa234f8c0a48128aa1f43ac184550d82be1f8aa85c89502be1faaa84c3ad074213ba29dc5690a7506ae11181aaaa0f032c078512d896244b2a7cd4f9141954161cd83d4aa07129c8d854f992f20614a7c55018a320c542af54ff84a24472a7ec5730b6e53ee8c886270c4a4cd2a7cca630aee2922a7bc0b31fe153d6321863d089553ce2b982ef08c6149c7d6931ea9e3145c2ad54ef86ce1242a76c29b0f094c0e9818596a1a3133486841d383b2074c092507f811641fa836c01b20d93f860c48ff51fc152860a1841f294147be1ce842123dd53ae04c8159210548361d18306a1c7483487187aca9d3144c2d35301879e16dc98047118e220bdaa71c51721f51cb62dc872ca683040c9a0400f80f2003c81154df868e169282dc0f720b5536e2c885f4a9af0c847a754cf8c8218e413854b9a28a3eb48e8548785d2521a8cad1950cc152be2aa9472a9533fc40c652a3853e4a8a7afc4af1ebd24c62c08930a82f014c1ca49518b62505a49fc951127d47262d891c89f3308447cc501f803a407a907c01d241d47b629a869b23d947de1998013004d434e8fb83271f861e9c00190d2a0eb00f483a54a5893e1a62a43c76b0a4d401e2549006a8fb0274825546f88da104aa29c29d045a0b4a9e1c56d2785511e1ac8490a2e708648b953cf82be129c27853c5a65230a42328cc4a3b301ac03685f69d6f01bc03885f69a3f169c94185628173533c0c280b8952748646be94871b1d02e6a678583283e0bec05c4931846e178431145fb85fe14aa05cd4cf0306533c2c1826901710236046805884d3145417e852a8203039c09740b9a99e160c88b80b9271a1444a7291bb29061a3416a812504ae347c134849709220404a3784e1035e177c2ae426988de1c2c4098125056e09a42fd85df0bc24ccc0b245fb88de204c311855d078631ac94380d301e2056c9d98c690e162ad4a0093cf22b109a623781bb035e157430c817f15c90596a298f0905a23ada05cc68d299e160c2fd8269152653a405c8abf02ca24c488b94b928de1964065844d22771454826c2d50a55059655f94cf0b0609a454994e9024a02e42fd911702ca4f1263fc06902d647620b2c65926ae032ca528c7f02ca04aa549d4cf0b06445c2fd8269024a08f411b8abf209a0b5c16a8a9305d2500464893cf18161a6439f947c9527))))) (q (q (q (ReplayFast.packedGroup 6 0x419683295ceac03010401c8d990d461a94361917d2bce367aaffc05d2bf2572e6d583a9074a572aafec6a3005957e601c8d990262055c0ac95eb9b2615846cf559380e201a41f64087810e020c86fcd9701ce35a284ec13102aa05440ac8d9322aa42746d540398072564c6b481af036636746d680832bd61a8c86f95f9005957ae01c81af2bd63672afdc02b067257e61968da12be30b546d155ad8292051cad655eb8d865674af3c15502a256b6ad68d92ab930c646d155938072039cac98d96807300e40a48d97012f05540cb4039812e00e27ccc549034d00e66c98d692b92365c0a58d9f029a36ac0a38d9500de069c01c852d1b5e409c1d682110d9657ac3ad80831f315726ae480391b5d57266b4808102625724af880010006407c102820b032e3674af38d9aabe3020409895f12bef0094003918aabe3006c09880812046404c6ca821102a2367aa57c6cd0e3e0c3201cc06f034e15146d694af1b4601a4af880391ad20cb43f855f59f8a030aaf8c06f034a031c6c995f1084e57ce6d58159029a065c6cb55f180de06940638d931b5a069c296813101861b3438f80971ad20cb4185409781ce025cade4f999f323672af7c427061957b61648d9e848707d412155eb814e00f4af4c131203d579e82882ab22d9579610783990ba1578e29681ac836b0cb429990d4812f025c0da8034abc3365c1318196abbf364caeec2632b39576e1309028abb3039ca385593836a564aae6d5c501cf57346d680e72ba9575e26e8d9cabab197c6d4506184324182ae9c0950069574619c95cf85aa3682ae6c095089d568e30095a30d7d4bde30092f6ab930eac1d395caab830c5422655bf9b26098c6cf547d84c6034a919c09f2ba145fe20d84272b7d1ee638a86c30f72098c0618d928f733e7c7c98da30a5a15141868607865a36b2212c32721aa108e29685330bf2184c6d64197858e367a0bec3270656369c27b8da882f345fc6d58179083a36a406e8d970272108c212902501b6006c03b82c71b3e098c6cc802d0d4e1aac36e873902fa1d9c004819282fb04e403b806d00d234d410087a9041e369c27587b902c60f4c16685b9095a1e143d5878f02fa181c2998196a2ff36ac0bc841d1b5203746cb83272b9105e66d580db003601dc0bc947d064e369c82f809f1b2e57346ce81391b4a01048bf9233040257046cf41799b5605e427281711b2e04e425d55cda8fa0c84a75c2d71b4151f606580db0e2a51f46cb94eb2b93369c04f9592a9d713ac618547da0be03741938da9083a0c1a1a7c09f1b4e026c6cb807700da01a46d0915d23ee0ccc35186ab0e1a1ce41a783d308f6139427584db1b5548ce09b82030ecd06566ce815b00460284079807700d648cc00286830a5206546cc81b32952069283ec32d06121b7e83e802c841300fc104903c81b7031c1cc80db1ad2574c6d495cf0dbe368c1d595c91b5e366411180748dbf032c1cc831901b6574c07995cd1b4e36a46b4805d018e1b7c6d783a7075a36946d594eb21ce068c6cc46df8a5a51f42aa85431b3636646d6903706821b7aae9d5d101b635a402e80650732032c06392611b460ea41d58dab1b5e13dc33d84e0a4c30b54a968da10a5a195c860801304c249846cc54ebaba636acad883c3018e53ac6cf95c520c6417cae48da8aba70ea4ad847a98402081c6ce87a91b3553ae06580c707320ea41d58dab1b5e1a147dd84e109ee573a06dc0db2b8a367c12f82672182368c1d594eb044a36baae7d5cf01e60264ae8d5cd1b4d573e82f95cd873a0e6cae5d5a11b45572602e806507320cac1d58daf00ea087c6cd817b2b8f064c36fc6df005957161638d96a0c7037483155c3804a004c8148da0ab83098c6cc50bdab6a365c19290bcab7f034c6c955bdab26365aaddc1b1034d53ae1d494eb1b5556e60428026ab6f022c30183d8ab6b0c9c1918d6901ce36a2acbc3272b2d56ce063826eab630b746d155afa53e0a2cad6d0271b291a0e0988139026e04d40998dab1b3e364c6ca83b309ee10dc270914d0d06097c814544f83323e1c8128001289d56ae2978dad2b5235a4227809528e156a6045820f2b4f0c9c93e54eb873a53ac6d355a5870e368239bc75b0e6d568e38285d0ab430b746d2402980820e6c01447018e02364aacfc2252b3b0b146cf559b8dce364a297c52f064a565e1028601073a0c24acb871cab3306c40c555959b3a0814300839d064e56546d695990e3a453aaccc52f2b2f1d6c2e85595840a022c193927d0366366285ecdad217a564e1688d9ca8e30b446cb50bb8d1620aa2a0c3a1010a180485d802c8a7b150429e404d809a04baa17d42f1afa0c9c7a6542f86360c846c44bf38cc62fca436d471285e11944365591816e3fc2ac7c5c110c956362df85bd14d1562e21c84310c8914ee284853a9c5b033432c844a97e719943338bf2902b0a5c40a4377ab1638b41bb8da6ab170df41b68da4a12f021484b9504ab1304d421080c2ab0f028c80f5585819611baac1c36d2a0a1654398871906a154161b69504ab03041492e52bb853e4aeaa78c5d529e155fe14a8151051d55f60b485048fef128c25388b28faf1fdc0af87d692130a7c14b8908979b199c5e6557b8b7a2922462c29d053e2312abcc327063635faabbc3311ec555d68dd8300aae712ac2568c6ea4d7) (ReplayFast.packedGroup 6 0x65e1ce831b0611039e6d18d9904020084042839900da56ac6d783bb078236946d5804120da039ca8786bd0ece14cc80d86a31b5a42f42278d6881cf04e40a18d971b26039c0cb8d690dbe4832364cd9d076e36941de8dab077e36bc0d6907f0d9241f619f907ca0ff050c0a295bea0fb006c020820507324bdc718c2d522b90e6e8c48d9d05aa368400982dd1b4a452c6d4833d077a021401390970c0236bc111839a8f6f43146d547b58072106c210947d1b251e9e04386a500591e866d685431b5d1b966c981412b350e6e35587390d461c341cd82d51b424574009909720fe0d442fe94db1b5d1a6e34d83c30dca1c0682f95bc8dcb36741da80392b3e01d2371c7011ad11b3e3678d9a8d3700e415f41978072106c20e80d101ba36a2011c0871b3a02146d38039004601740cb90851b55065e6c980871b3a02146d38039004601748448da3032e0cb438d871f1f861aac9138003005501766b480871b3a017410c8215042636bc6cc8d9b0a6240dc3718da3065a1a6a371cd69010e367410a8d99043236bc29882131b3640dc37287590e06085c6cf80811b2e1e8437180dd2ba91b8e01c80d1083611046d591e50f6e1b8c13b847b09ed1e866c980871b3a08546cc82191b5e14c41098d9b206e409435186e51f86085c6cf90c90006574401541578102365c0428da70072055caea4197807201dc0428da7010e36740cb8daf21120f946d14725842a1c946d181a70a5a00e419080130f4236bc3da83090e3e1aac01547a18a5a00e42a28dad0f420afc6d347a1810a0e7483e4725842a069412e81a70cae4302361c6c30e4a366a361c6c3074e170c1a387a11b3a06dc10d918d04c64374ad78d928f430884043872704421c5402080390a5a15246d18021061e1d9c184841b28fa364c3d981351b56365cada90e71b4d1c961d385950e4a1e8429685d28f43088439344f7821a36521f2c32d229d0afe04f819681fb00e407e8219210903f66cb8d9d2bda365c6b4949f1b320e6401c87a1017a1a141f284e124b603f435b8da50746368c2198da901d644ac43640fd80720e6434284e108361e8402e91551b2a03f413b87a7057e3f0c12e82650d4e570a1f2cd69017a00e427b83e51b5203ac85385550aa615146d18e31074610844288da505c61132a4fc05d00c6019437340fd8d0a018c1cc84e124b6106c23d80fd0f4d1e8611187a11b3152566d18327005913ee1e0868509f543ae29a90eb061d48d63738d68a41f1a1497850e58bfa18048538daea1bf004c84b95a0a1a70a2c6cd50bd804e00140c94557a0be027cade454f8a9e155c3224fc585163652060c0c11f8a4832836c327217a35a2831d0e51b25412e2a694e6a08b083c6d78039076a1ea2810c531041e066c37487052bc91ed61d083ab1b4e42246d14209826a02fa01fc2c70136365a00fc01f007e021483d902b22fa08246d581370282365c6c99063213e36a2367c2130d9d158604283c31b4a0ddc1cd83d2832f0864825415781ba4112098d1e7108d0326105949e812f483c183403982ae35a40738d97007236ac0ac81968073055c6b480e71b2e00e404b8d92807315846d3839f02ae35a40738d97010a03246d180391b3201c43da81511b3e0834098852d06320b7420d8da5008240ba3dac0391b32055c6b487b50402575a3dacd95007a45542b08da7073e0214af4415782ae15846d380c91b4612e619995ce82af15846d38157073e57ca0abc4b91b2e055c6b482d12bad04c601c8d990ac2369c04287b5026248d23dac0c91b460104ad041578ac2369c0428156897315846d380850072366409880e70292052caf58d68810b021404490de82af03246d1813102ae0b7416a8da51b420104009906c82af00e46cc820d1b3e4084af340c98ac2369c3da8d930292365c044839d029e365401e81310072366400f81551b3e08340ab8dab09d603246b4832700ce1d6425c847f1b4a41b416b80131b4103263da8d930192037c869509d86360c1a064c5611b4e1ed46c981491b2e055c6d584eb1b521414191841d10aa032461847b58ac2369c1ce80391b3204c43da8d97011242742138dab02b2054c6cf8d9522aa083401e901ea1a701a4019509d8ac2369c3da8d9701120e7484e8d9f02a2365483a80391b3208046ce85611b4e1ed46cb839d0112434cad6509d8ac2369c3da8d97073a022486994948f6b15846d3839d007236640738147029a052c6b48d951b56367c04284270f69158684e8d9d0ac256b626e8d68a92b57346b4509d8ac21b26aec8d688ac315846cf815502a2364c6ca86c91f86409a364c6c91b5a15846cf81591b5605440a58d97010252546d195ad1b2a00f401c8d99003e04c484e8066ab5b0e94ad0509d80723664037820704024272a4ac5611b3e05446ca803d0296365c04081591b5605546c986c91b5a00e46cc813100de0ea421380c5292a367410386cf1b3515862b08d9302925712365c2c91b2d158601c8d99041a04c42b095ad1b2e020437345618d96406c01c8d990d9236b4098806f0ac241ec041909d9b363674367c1f50d9d1b2601c8d99213a02046cb8149028e052c6c98d951b3e56b43648fc3000a1a9cafd46198c320fb284ed5ff0072366409895f91b4614cc196950f041a367c84e9021a04200b2afcc2dd1b4a57e46d595ff2c02)) (q (ReplayFast.packedGroup 6 0x38c41e9408580260cccadc40258d3600a46d1906d1ad2007c04382d51b42004c04287290d4a0092042c0291b460ec40db852d2a5a03046d28daf007206d40be91571b36165402e835106d6428408a8dab0272021208ac44109fa04520e8c1351b2d06de0608da51b5e00a46d183b1007206d40be91571b3616540018d9902f6017400f8201206e1b8437490410e321c140e885cf04ee17f41f5836b06a611ec07c84f6836b007c0018d990402021c0608da5008241b46b4801b00ba00a46d182d51b42004c809417d9b3e0ec401c8141028a04dc6c98dab1b2e11047dc84fd2121030601495b080bb00a46d1805d1b5e0e9cad0405d818236ac00f80031b320804043906d1ad201743728fbb1b3d030600f80031b320804043906d1ad201743728d9f00720e7c1d683a51b4e36bc6d28225206101760148da30072030402e80d0818300a46d1803901b6034c02ec4412b9500a601c802900c60174060841b01a2036c0694029800636640148da701ce41b46b4801f0402066437487050e3e05f4043869b1b5e47d41908da1065636a401c8683061e365c20d80dd1b26050c6d58fb90bfa174206ec0dd01a105f60018d990052369c073801f040241b46b48087289d039e29a80808183039c1d183a91b4a03046d540e78052369c00f80031b32080404390eb010103060148da7076641b46b480c1064205f4ad283e8818300a46d3801f00063664100906d1ad2021c93e80818d3636ba02ec01f0006366483686e280530c0c00f80031b3241b46b480392b52039c6d7802924de366a014c0031b3205ec8368d69064e007c0018d990402021cae34023a072065a001c0030442367c162801e800700e40018da72062369401480231b4500a60018da70072421a011c0031b4e00e401190831b55008e0018da7003e41b46b4803900460cb41958dad0d3636a46d7802920fe04e40a18d971b2603740674029840a0e8c020808720da35a400d8039207a40e402e87b3061e364caee917e80470e8c02080031b4e007c043906d1ad2008c6d6869b1b5e0814014906900bb14b43934029a0da35a40a28d9f0d8657f2011c01f010e41b46b4803900ea0ed46d786df07c9000e00f822920da35a401c80231b5a0cfc03a80290d92368c2978daf07820eec0d68dab1b4a41fcaef842701824834001871f0d5606d2014d06d1ad236b419f801f0c060f0c114803900ba368c2aa83bd076e0c5c6d786231b5636944e581a101a600a483e405d8a5a41b46b4833f003e021c2978daf0776369436f90708047007c8f48da30e4e14b42a28daf20da565c6b4401f9b3a008c6d6805d003e36642a491888053050c6c9401f8102369c6ce802920da35a401c82431b3640dc370902520821a8c0db80750432085c6d78d9f0742007a0dbc17b036e367402e8073076e0efc6d28daf047e0322121c1b70102369c6ce805d004636b48368d6900721ad4121923d076e17f46d08da500260ccc84b41b79b3a008c12340819b3a008c6d681bd010102162818d96810300e40118dad00ba0ec483c8d990d6a366c0bd861f0d3636bc014824103ca40dc37090410192568202ec0231b5a021430f805d1b3206dca89405d804636b4042861f00ba368c8368d690102369415f8da10642368c0118dad010a1a6c1cc8dae857f0e1c1f540819b46008c042869b1b5e36b430f805d20da35a415f80811b2e0ddc1ccc3ab23da05ec3674377a0da35a419583ed0a0236a215fc0410046021434d8daf041e368c1d58dad0c3e0174014906d1ad247d419583ed1b5205f42808dab1b2e04e47c340859b46369c1ce906d1ad20c9c042805d005200e483c8d99057e0e641bb8d9a8733084c0fa824486ef081c8fa42438426090a15fc05d007241e46cc8da71b46008c6d686131b5e083c8368d69010a569a02ec023048e01cc02e8dac848f06f46d641b5864e56e2014c0231b5a06f4014402b87860ccc1bb90972b721714351870d06a100a60148d99004636b48308daf0a6a368c16e802b1b4e45bc09fc2d5072900ae0118dad0056084c02ec61d048d00ae04280231b5a41846d780291b3214d46d1852d05ba36948368d691b36573c2ca83c3074e004c199837723d6560c28e8588805314b48c44023804614b48648023007214c42998daf1b4608648354023836a36bc2b2906d1ad200e4014802b1b32157401186b500ea366c02e9037204a1a8c832402b805206d46d78565007241e41898da3244a04fc6d383af076636946d5905120da35a41f2871f0d560cb432b9063005504fe8368d69065a414432b90291b42065c009871f0d5656e2014d0c9036a36bc8368d690072083c01186b500ea366c02e9037204a1a8c0148da30756055a014d06d20ca35a2011c20f20da35a401c80730732008c0ab8da321120ef41db8da71b5636942ff833f0052408409f814502f636546cf8d9b051645b20abc32d23e9008e8368d6902ae008a0dad06d1ad200e415f82191b4e01d40428399077e0eec6d18da520e21c7480d90bd231206d46cc50c9a312366285ec039057e369c8368d69077636941df8da320e21c7c355871d20360f046d58399067e02140da8d990aa6009c831d06d1ad2000c0098da120a240a41309062836b41b40da8d68a10b51f46cf4097873a0c8c04b506dabb2575a227c1071b29025e09a8421012d) (q (ReplayFast.packedGroup 6 0x41b46b48077204e408c7e180130d4e3684016923d067e36b200dc0010006026c6ce82031b3e07fc6cd82051b5e08046cc806500c200246c9906d1ad2006c6d1801f0d461ee420d87b5084e36a427d8daa803f00fc001401b8002080c6cf81ff1b3608146d782011b323e7c12e826521810006000801b1b32018c0048d93000601dc83692348037000c00d85571b4d006e00d8da320da35a41cf83a11b5636bc2aa839a803700246c9800320da0e741d583a91b4e417c6d780fd1b55001681487251b4100060048d930036074400d805d0d461c540048d93028636ac00f80051b320004013802904ba09940158da30006417c0048d9300d641b46b490291b420ccc0cb91ef0a5a0c1c6d481a70836565427d8dae8057000c82f80091b26050c6d5813b1b2a41b46b4839b02de153a014c00320be056c00d805d0d561ce435487790df200246c98143003e00146cc8001004e367403b806b20da35a469a9011035a06cc2968dad0c060cfc2bd95b70cbe08c41ea85bf059612948d8401b800200246c9800300ee41b46b4801b0d2500060048d93000601dc8368d6900be0004afb40058052367400f80091b26000c035906d1ad200e401580050276050c09a8d951b56365c82f805d0d4640940428da32b5236bc34282bb20f6434a042c0030012364c09a8d9720be050c6d5801f20da35a404282d51b42437c30186010f424392042c0030012364c09a8d9720be41b425c8d6880bb000c0048d93026a365c01fd05f00ee41b46b491f7005a3684ada95f0800b00a46ce80091b26000c03b806d20da35a400d8767207a404c06286a32056001420d802d03360c1429695c8805700246c9800300ee41b46b4805f0dcd00a60048d93000601dc8368d690136365c09a86e6804f00246c980030136365c09a809f1b4e01dc8368d6900361d9c80986a3002600b46d083272be1007e6cf801f00823694a75801f000e00040048d930282000c03b906d1ad200a46ce809f1b4e0ccc8c580268053007c00380091b260504001802920be1b2a014c0091b26481c8368d690d46021200fc0091b2605048368d69004a1a5c6ce400981ba00ac81280030052027c6d3801f00ee01b4035906d1ad200fc32c805d1b32036c11c907b0182366c12a8009041e08346d78d9f250a0ab43228425087e368a004c05d1b3200ac812803f20f6366c00180290182007c32c80dd0136365c03b906d1ad2006c0c980090ece49a40998fc481bb000c919802881b700fc060801f01963fd43f640c180ba3664015902520f6366c8b68028810f13ac25d405d807e000c014809b2bc100fe01f805d1b3100fe01c80cf000600a404d801f20da00fc0158715000600a404d8d97013e369c00f841b00ee41b46b48327073a4604906830d1b5e369429685331b5a54d46cd82070d7204e43db405da0a200a201fc0f30876368a015c6a3000600a404f8da7003e01dc8368d69213e36a421d94948053007c0148da3087636a48368d69007e0cf40158da6807f007c0148da3088236ac21d8da920da35a46ce800300ee1e9c399802b1b4e0e7c27383d305aa4574ad0402b9b3a000c04e9470805300a46cc801f083600fc351871500560174073830a80bb007c20d803f0d461c540158da7073a0c1a015c03f0d4600a46cc801f083641b46b483270656369c6d480e7086e00ac6d5403fa0da35a40018077005a0c9c38040299b3a00a401c95dd019d00a600f800300d6032c0148da3062a06b2014c01f0196000c03b806b20da35a401486a3034a06cc303802c80531c5400f80cb083600a46d5800300d6578c015c3a90e2a0c3a014c01f0836000c035906d218a417cada81ad073a14b4186401f8072034c0148d9d003e57746cc401f8052367400f8da30072034c06880db000601dc036906d1ad2006c0c88201005614d40738daf1b4e0284193817102d600b43d386a3204a05e40c984e100121a14329903d1b3e49a409e844e805700a46ce820120da35a400f8da30072034c06880db000601dc86b91f50332513c0ab8da1064e409402f8dad20be1a8c0ca8d968053007c6d1803901a6034406d800300ee41b46b4809f1b4e0c9c0128d9f04c6366401686a3204a05e486a800300da01ac29a8daf0d0a108a012c03f0005007e01c80d301a2036c001906d1ad2007c06e82d5004a02841a795a0804b00e4069800300ee01b48368d69013e49846ce87a9040642146cc401f80720344001906d003e417c079401f80720344001906d003e00946ce401f803e36bc8368d691b520cf41e1803901a2000c03b806d045202840b8802d0d561ce401484e71b561384342959c80530b546d082dd0ac1007e6d48029003e3672014d06d007203440018025813603ca00fd06d1ad20cf41e1803901a60344001806d045202840b8854109ce36ac2708653058a367c12f90c0800741b46b48039003e00a46d180251b4e06d400183bd077e36ac6d781390286365c6c9802b01ba36a419e84e70a8100ae0da80291b46000c1de8dab0286021c6c94003804a369c02e80291b46007c0018d99040241b46b4803901821a8c812907b032606646cd800505ba0b5403a8da51b42087c0158dae818300946d380291b4641b46b480852b9d021e0128da700ba00a46d1801f010e41b46b4843b088236a46d5833d09ce0b743d38da50e66) (ReplayFast.packedGroup 6 0x286c30481250b7643e433a8acd0c561bfc15281c70501182e0088b35215e2b2c59386c9160611843b1879f0cc22aec325899d06a62c42167cacb164e1b245818461059d02ae3df87bd0d7a1d6c05542638bfa4a3c59786e1215e2b2c59386c91606118425186b5224e4b0495240ab802242bc5658b270d922c0c23086cf01562bcc2dc899d07ee060c59786970f1e174c13143f78dc242bc5658b270d922c0c2518a1b0c12307a055c011215e2b2c59386c916062b840558b2f068b004459a869b133902ae2e9930080232b2c593834502b602ac0ae83f702c200421fbcacb164e1b245818461215e47443d1869f0456173497e860a81572b2c59386c91606128c23090af0dc20d140558af302be23ac8e887a50eca1e8c34f87770c920f142e58f9509de286c1d480530a6e18c495f4345a15e2b2c59386c9160611848e887a50eca0b3e25186e880231ef43df80670eb240f436090af15962c9c3648b0308c247443d287650f461a7c251801115c20f3c1758f9509ea2bcc50d815f11d61c040298b1107e64afa055d1d10f461a7c32485b907964f0c167860c802342bc5658b270d922c0c23091d10f3a1cf425192eb08120fdc57087a50eca1e8c39183cf068a13d4008815f01551c068578acb164e1b24581846123a21e8c34f8ae1079e3e5450d84a30f4a1d9427a815f11d61e74324900b08361cf41758af3228e02a48d284bc8dc342bc5658b270d922c0c23084a30c4a18bca079295232a198405487a50eca1ba45658b2702b6057c8fe88ea8d931b242fe8acb0d1d1b262fe930f15962c9c3808b1107f6209c36484691fda23ac952815f0dc22bcc2dc83cb0e2a503c27984af26ae2aea38ac4cd24b20b7487e46e187f617f45658b2708220454570928f08ca0f3c370862522b11c36252956e8e032b2c593845b0c9619843d187a50d3e1d9438a88eb0e1a2bcc25285b907961c0427a860d252a0b3c87c470d95962c9c97e8acb164e116c32586610f3a1e943b2871511d61c6433787a30d3e1dac7ca8a1b133a060c597870d0a4d1c6633087a50eca1e8c34f8acb164e1b3c7ca84f51436056c8a380af104d1c565658b2708b6129c0af86e88e1b192c5658b2708b619843d1869f1f2a286c3ce874b08360ba4a0b83471f222c741fe93448e03192c5658b2708b619843d28765094a0f2c7ec84ef163a12bc93646f98a12143c34846e9a5fa13d2373c6490dcb15a42df90f88dc74a9414b91631599186630c8fd48dc30ba417f8b2f0aee1b7e87c86610c5a474a367cacb25fa2c9a365c71f032d1b265658b270946129c5818fed11d51b0e2dc82628d73128c8fc46b5a51e1e12355c0af01e51aa62368fea8d4f4c4c14846a38ca64eec12a82ad262917de1e085f68d3714442bf937a8d2f12a499e4693854216ec34c4683853e1a6230fc56b0a1216f47de952a8c3b53949c6461991d2147a309c5090ad614da0bcc1791ec5182650d829905422b3409288ea8a0314047c9828e8c0f0d7417d83948b9f0ed430c45978caa113229ac3ab0a6a3e722c4c3610af716ac2d4863f0cf612422b0c5e321b9155e329847d84da11f41384553820650da2a7c5c12ab515062d585a5043e17e2299c53308ba21a2299c84f08ae2142298c2d7218d14be137900f04e1140611081ac82a3054415e44fd869618242cb44fb85461a1a27bc4cd26b1131626691c6897323147ff940a88f71334200910a889f116c642444185d2559221fcc5108b630ea21dc51b0b551096a268c2b05da31ca211c4a527310fbe34690a687cb16c4a1d43bf8cc64b3a015c513007246f40fc802a835715140d543bd853a0a5c46143b79b6a39821d8c3b113aa277c1d882eb13890ec692289de875b199ca76437586da0dd47e540dd839203721cdc4c50a0a0ec4224439988ba0c149b09002870f02c41ff841286ef19540d090090196190cae043538342195c2bf9500869f17042de8a88865b55245854005800a15e42bb85711a4d0c9e040857727290c1e2db94f283c3076c0f0821f0be50afe23090f884ef0a2c8f342638796181212fc5b12335091e063825525f5090e2ed90ac847f0bc4918420d846208345c9864919fe192c66e89ed03422c5c0fa81f284631a2c106cd050c8e192c6708b9b0c92343c44680cb08d6100cae042018a320c542ac41f584a220ca0e8c5b926b906de3458c3c836b135c890419b89361e0c277862907dd06662588cfc832b095408641938c76190c137417d80de069a0bcd42f0666360a0b7cfc70385055e16d85a4828f027c7db41398d1202e208ac3fb2a8503f6234911481cf0a842e08045095a3e9a06ec5af2825036e2e2856f0c09031622b809281830ba4293409387e60bc42548408810b4cec07440818aee149a031c29d26f1017e0ac84e080bb075c2d5403f85f246f201cc3610b5500ae02a806b01263f6c0ee402987fe4922013c38d072a00960498054803f051c0ed93a31fe9006e320863904d9004e23f908080130e248984005a2d248fa001c5f10bf20eec2d54001a0da006c0008003000a36740508205010100160048d99000241b46b49189004a367c0098d9b041636bc82881af0aa609740024013804a367c0048d99035e07d47f040098036000410682071b3e366c0048d95025e45da004c0091b2600041038d9b000641146d382011b3a)))) (q (q (ReplayFast.packedGroup 6 0x6946ce8dd703ca019429f86570a5a026426e95d3206a114c7098e491c9e1b7412e88470646101c16c8309076e0a2c03f4e13840a084403081b1006e00d404c84dd2ba640d4a9780d7087a3c1c7538e1909da005408b86da8d6706c426e95d30d663954757952f058e3c32359c1b1006e079403295d30406385c359952f05a23aea359ce13036200d403595bb034a367429f86570a5a026403b95d3206a39ec6de8e5d06460974423840705b239cc1db86b321b6399a70bc0df05a23902709ce812a5e3cfa6ebc1e5036200dc26e95d3206a38c46eb8d931c5a037c77082d11e55375e6eb820b040a3a846ea8ef121c203947094dd79bca07fc7818dd71d4a03948708e169bcb3cac6f28eaf01ca43847114e2d89ba364c7164e31836200d403595bb0a5a137438c8d931c0a38b672381ff1ca9381622981b1006a01acadd853f034a195c04c806d00d2574c01b82610196369c3228dc38e6a0ffc28282ae9b271374108820b040a390ca978ee88e330194030842101861b3438f830e8d8b1b1478f820b1dd91b160ff82051df9029e38c80a7204e364c3628f471be21abc7ba47199d363a5438c8dc29c0736e44234d979b2e030a3d3c143084e57d43d34dc1826a050475a4041807601046e046c7807a1b1a700cf4706fa37c26f9cec706fa374a184c5a5061136e67d18da7021102261d0801d007a04ec0538b03203e02247554daf9b5e3d021b6c45719b5004e78d8f131e4e3c847918e8f06da004a39bc3d90e6e17426dac1970e2e40e435787331eea54146f94daf803a3c646f78f5d1d9208141d3813521b117461d082050c021742185c30b1ed136b632c844d2412190c53044e7883e139c5854b918c962e426cdcd9b1d5d1c6621087189b5700841d5903a9b53195c6d0c25104dd1cd66d084da889f192c22746dd9c9e38d42768e5086134a7c0fe407f861201fc0448db086131acc1e987330e6a40e436e830900f6397c6db90db1cd1369e20286449b4b063428895148e730b8c8a943b79b6a0edc6dc837d1ce11ace35886b320721ce418483d31cda13b471c4da3a1c238726d0c68b09c5180e3018f969b27364c05f407b9e363aac7468ddd09da01ea6cfc45708c227a26cec6570a3215626cdc0971e3d36666cc842105923c626ccce5b08423cd21ecc3a10c020f626cbc3ab295d3656ac48d93884252ba6c1c0d720a60342428c51310a215023c6c49f0a1a17143c64d698cca127ca1c4d35a6e64a4c0eb88d727724b0a682c29f11b932ee017817101413216495815f189d081e0bd8207039d307e0eb81fc83bf4a0c0ef826c90eb115c43a48bb93ae011445d41b98372152401a806b034d1c6638c8dd91ee92cee60b8c6f05de324a59ac4b118752cbe2b486492ac12c9e7ad8ef50b2a3d2a58ec46308c229420d2c03500d60692535c45d08c629aa225c40108952c5e58a8457160d2c4628d83670b592c0e1d092f695e7063410d8ae184a240a2566c9af08c226a2565c0550725286e2df85bd29f1277e2dc87aa93ab15ac284952a8f070d1c3c1497f88a603b21d6c5b7075915d62ba930091d70f2c30648e9894230f2472c4610c6d230e1a3856084c715dc2de8262911b0f3c95d4881899238b2434ce051c060b247004225844a0aea413c659104d0886888883304421a2c15d48518bce4372413c44d0327064c110837480f301e48d047f5894623923dfc5b715e91ef64ea85b713ad1ee6591815f11cd1ede2d780108f6b100426692570ca2433c22547b3975616c45da4437a03210dc867913e80f704cc03d47a98b7649ca34bc5bd0d2d1e9e1d495ee812f022404b47a189463f423bcc3252af11d4e1ae956283db16d40f6453b8c9214ea393c51d11011c9628e897e8e47129c87945cf813e173a38cc39d213908c627282308403195410047158a2e5502380c11f21fd1ba60a7810c8dc719249e146cf853a4fca364c6650ea50ee61dc94bc8d8316c498d46b58b6232ea30cc4a31e91182e2d8937482370a7408d460989521fd229ac4a31fe50e06252838089df13949e544238aee4b7a1fbc2d505be105a03dc07b2ad5083e107853486eb18ec92f417982f250bc1958323063a35ea0bcc17906ea0cdc1978d8086eb3d0419e8d7882f305e47a143458a1215a422b8618859f199c83b42b9894a0bc42309550838f11840e340fd816203f2131c69921f21db431391c48457119421187610ec61dac3cf93112389071e1fa87b1050a1d441ba84808023004459e416189464f1c15f415d8ed612948e285bd0c5a1e12008c0110d122cea055c4ef05721202008c161045600440e380aa80232b2c593815d04c64bf400842638c160b3a115c6e1215e2b2c59386c91606118425183c50022182c2779509095e12d42598b11163a1b8c8cf85b9068a2bca008c6e115962c9c3648b0308c2128c2fe928f07ee004416582d122b105863708acb164e1b245818461094617f41e8822f02c213d43b0860b0d6a004430441c795962c9c2fe822b038e4a3c00892fd07ed00462fe928f00222cd437090af15962c9c3648b0308c2128c4ce88271576068413186610c962c44a688acd052e4a8457042638bfa4a3c59790af15962c9c3648b0308c21e743d186970d3e2bcc30683c304c5071e5658b270c160b3c0af88eb25fe1b848578acb164e1b2458184610946) (q (ReplayFast.packedGroup 6 0x3c3a03dc00108a606c40d2803500d656ec32b8d9d022e01ec98e80ba80f706c40008453006a01acadd81a51b3a14fc32b84dd2ba640d41288da91c06082c745807b1d2e07a40644001836200dc26e95d3017e00040728f1b014f0b447654001861202fc05381b1206a069426e803500d656ec32b8d9d022e018404c80772ba652a49c6813b1b9237c46ee8001026a545c30080a30f76407a09dc309017e029c03081b1006a01acadd81a51b3a14fc32b80772ba600ec2038e0b1da2028c1d0901f027605040a18e851d6609dc7664407861202fc053801d036240d40d284dd006a01acadd86571b3a14fc08b806100ee04d41eb8e2b1c4a38741d0837d002e3e3c0f281e9087a38521ebc1350076028c871901f07423802184c0bf014e06c401a806b2b7600dc0d28d9d0a7e026426e95d3206a3c646f78f631d92039471490e103ca07a421e8ef6817f06c401a806b2b7606946ce90352ba6137404c8657022e02fc1848ddf05a2372a184c1b1006a01acadd8037034a3674ae984dd00ee026432b853f00c2045c05380bf040a00ec1eb8e0d1db6028c1d5901f0276050c6e08e871dae09de12e884704ee369c530830887af00ec0d88035013201dc26e813505a23c9470f83ab2b0d081607282039e460b4476a41178a522b840c640bf814e01840d8803500d656ec01b81a50a5a01dc26e95d3206a02fc1018117032e1c6c38e8fc30eb6081407282d11b99081629680010f5a17446e94117840606c481a81a5006e574c26e803500ee01acadd852d00c2029c05f839d1bd237b46e3811701ca18049c687bb0409080e0d89035034a00dcae984dd006a01dc03595bb0a5a018405380bf073a367429f86570076037c10180e5040a3824051901f027605040a18e831d623b0c12e884704ee10bc6d38309a3ce4ee49784205873a007409a86bf203e1c1405185d11c4d080e1ce801d1eae3b0409a95a2822f029c05e8061036200d403595bb006e06946ce853f0cae01dcae9818d295209447ff8da901ca380c7608e91026a1b1a06fc197040a1c5c28e86af031607947ba40bf817e03947958ead1bc23c4c09a803b063636aa05fd4a90a3a02fc0008dc51bb61b2c3d640bf873a00ec1028ea91c3604d4ac340a7836200d403595bb006e06946ce852d01321374ae99035017e029c06f8e351b66393c72880e5295237fc29481171c9642946ec819681bf06c401a806b2b7600dc0d28d9d017e029c2968099206a037c07294a90a3a14a41018e7b1b7a399c102c37d002e0c6c0cb870f05ed080e0d88035014e0264ae9820305a238ea101c0bf075606c401a806b2b7600dc0d28d9d01be0394a548529271a029cae98601040636a4571831b1c6e0b1c72b4203836200d403595bb006e06946ce80e5295214a49c68061017e029c010853f0cae026403b903504ba211c6d38a6107e20ffc23784e5072e0b8c1db8c1b18e6321c3e983d718f6192c18d922d096e10aa06fc0a70362574c1688e3c817f13740d88037017e393406f8f1a817f06c4ae980a705a238e2053c1b1006e1374ae9952f01be0592030c1b1006a01acadd8037034a367429f84dd2ba640d405f86c5087a079403080a70d6654bc06f8f3704063c6a053c065040a37c47b78ed121c2039471540659e363aac6ee80e51b45018626e80bf0d8a06c401a806b2b7600dc0d28d9d0a7e10f432b809900da01a4ae9903508a6101c05e8dad00c2061c0ff929f0612082c1b387350a0a019410882051e0901967b484e71ee1018622980bd1b5a1b140f2806500c2367429f86570a5a063457982511ffe1ce46d48da702120c2415684e30db63da47a3832f014d1b6e1028daf1d1a3c5c7878f1d065e11fc62346b39cde0814726440789ba02fc36281b1006a01acadd81a51b3a14fc21e8657013201b403495d3206a07fc184820b0226098473782111cb1044e2298112841706c40d2803500d656ec32b825d080d07fe229806d00d20954089cda70c8a29846e140bf836200d403595bb034a367429f80bf022610f471884dd036200dc6c98e2d01be07fa089c1b1006a01acadd8037034a367429f8657017e4a1c1288da71ffe5664294809900d21374ae99035021210f471886b3041608147448dd51dde3a84775811320664292359c1ff01ca3fc20ffcf2b03fe3c0a21ec1b1006a069494382512b3201acadd86571fbe101c88640bf80ca01840d8803500d656ec01b81a51b3a14b404c84dd2ba640d40f286b3087a1b6c38c86dd05a23b8407294a91c2214a40518ec7017e1b2e36586cc8dbb3df476d8df901ca438471746db9e4a3abc6f283231b2910f635981b1006a01acadd81a51b3a375c03086570a5a026426e8205087a10846cb8323063a3c442948af2887b081435981b1006a01acadd8037034a36746eb81e50a7e195c04c806d00d21374ae99035087a09744238da714c21b6c20382d906120e44156828b09c6004a36dc1b1006a01acadd8037034a367429f8657108e097426e903501ca096c1718309055a268221ec205042210f47538f0921c2039470c46b3836200dc0f2806109ba1acc10882050dba1b6ca9780df1e111b6e0d8803500d656ec01b81a51b3a14fc32b84dd2ba640d47288e491c6a36cc072825d108e37fc53083ff002a045c23784e50db51b763598205042206c401a806b2b76) (ReplayFast.packedGroup 6 0x214c5ab825322821a8a18fc2af08de358c6aa8d3d084e2d52187c6671082199c560830f177a0c6e0588ff116810c3e3338bcd158219ac336868b0d122f0c5e5846113760614a7e8bc4861b02a4105430ba8ea04ba184c85509862172164c6651f610ae617c841080f74c7c2bc915b00f50a4e28692d684ef119425394fc84171894317919484130fcc7fd42058eda1b4a0ffc5c50f5106e62e187a8834b1994a5241978b7a0ae2098c4ab0261058e12986708283224487b413b8a124f5209bc5b1288504d62d785c50c0904ce902863f221504c622b8fd4822f14242b3851e8227075c88782930c8209540ac901721f50446322828d03b5037e268923a811302246c594d71ecd0326320863d0abe27d491240bf94fa117452840a78366554a051c5a50b56087c0ed409785da0c9a044d24b0ef2361203fc3dd07c601d203dc5b9236901968e4913512a100ee235957c802b1a244d04013a80a2caa005cb99248e27ea000c1b1006a069403595bb000206e416a86571b4a001e12890c0800306c40d2803500d656ec32b852d006e026403b806909ba574c81a80010a8a1534005801504a23ffc6d38a610c8a04240038da9241e00ec7fa93d3052a40a439c80e50722004c02591d91fa617f40f28065014e01ec7af8c470f4e2cd473a83b700fd01ee7bc8db51ea5019600e82d11f99018618f9576809742dc448403b806a36a40349066803b3d547b6831b1ef5004e0098e50800f06c40d28015000e00da00ac1b1131a06c40d2803500d656ec000818d0a8a369417e8657002a09548144015836240d426e8035013201acadd8001031206342a28da529b2069432b854d2bb6079400595d3003a005401d8df71cf2438476c403b8af23e5a00ac18d0312079401b803500ee01a403584dd2ba640d401d80611c7e3b3c6e880a3002a019402586b1205a489c8f18ee3212a3ae2032c36b06e255d4769403b831207940c6803709ba574c81a803b00c30c9430180651c9900ee01d90e105a2378a01dc2d11ca500760d8903509ba00d403595bb000206242a294d9006e002cae9801d01ea01ec01d80e500c2383c1688e20807706c40d2803500d656ec32b800109ba15146d2818d0312002cae9803b1dbe40a4163825d1e7901ee01a809909ba574c01b82051c1a0b4470f4061824e0c9408888aa803b06c401a806b2b7600042a2800b206a13740c4801d2a9a1d3c0fe401d806a51fc01b806909ba574c81a801c80933dac7bc83251f0500ee19286031e3500760b280e510d204bc083400b836200d4000806b2b7615342a281a50cae574c01b8453001606346d295db1b5a09a415780178d162682005c4530cae02641288da714c219141ff82af0a0a483c6d4800781ae3fc2000c1b1034a00d403595bb0cae14b404c807700da01a426e95d3206a367429f8061022e00042298e051b5a001c00e8323001600ec0248e4b002e38da024c323032e037c81c8db31b621ccc27683d8807736f406f8e6680170e74191809708421e9c18690390e66002c1e9803b1be5002e22984e50016373c06f917880770f641e98ea906fa371200ec6570a5a01dc00e8e3b1d7e372c76d8421063a00ec1d587a71b5641d476b8dc11d0e211c0ff91e6803b114c6d686570a5a01dc0368069009200740ff807b08425624366871f01120eac18740899ea20c74185407b8a5a39ec6dd8e6300760c746d581370266396c0988e32803b114c282801d083a0ea461887d5063a40bc731404989ca13a4005801d9cee3e046fa8421075600ec817400b88a60072003c1b1034a00d4000845300d656ec6ce8e051b5a195c08b809900da01a4ae980071d92002c27284e91eca007626d9137055d002e0d880350132001c7b495d31d92137478c806b2b7606946ce853f00160e9c7ae820b05923cd2005c1b1006a01acadd81a51b3a00047028099000e39acae98ec9026a40d46f7803b003a018429f865700ee137481787670d8e1b6474c8163021e366412e8e02800f06c401a806b2b7606946ce80011c0a40d426e8657022e018404c80772ba6002c6db8dc91be237746f3801d026a13b4a8b832f07b21ccc397902d0ece001c104400b836200d403595bb006e06946ce80011c0a137432b811700c2574c0058e5f065e0df471c8e6f009200ec276807b0c022c0c3e8868d0f9101ee7268f0f01ae0df48558e1c8093002c0d881a509ba00d403595bb0cae367408b804929524e34044813700f61804726952f1e09022600081b1006a01acadd81a51b3a14fc32b809900da01a4ae98e3904c2044a03dc00b000206c481a81a5006a01acadd86571b3a045c04c813700f6397ca978f2e80f70cbc1be83971835012600081b1034a00dc26e803500d656ec32b8d9d022e14b403b95d301ae397c71c8e4d065e005e2768736801700ec00081b1034a137401a806b2b76195c6ce853f022e018403b95d3003a002c7688eab1d7a0e84300832f06fa005c1ea906f01121cc40a08e850d5e3acc024825d108e043c6dc400b800206c426e80612ba6002c1688d9a801706c481a803500ee069403084dd00d656ec32b8d9d022e0f5c00084ed026a02f400e803b0742407c36387670d7a002c35686d90e5e1bb4851810f00f6389470e832f07b101ee0d881a509ba00d403595bb0cae367429f811700f610f40f28f7505a2))) (q (ReplayFast.packedGroup 6 0x54cc2d285d907de017a033c021185a30741788067023a24b209ec63f091e0a2c2d5411d9a9e00843328c47080230ec3218c1d0cc6318c187866b0c5e19a424a910f068e0b7452d8d4b008a107465a838280cf0084187866500ce311a088c03f0d1a00846168c59183a0bc401f866318c60c3c9958309087a11bc62f85172986195490b403f80420c3c3328c470cc6318c1538145007e04f41b383fd0a260e74915908f221a125c0ec8863078217e42a882fd05cd00fe3328021188e05141fe866318c60c3c62c811d06c2444c7cd80f5125a00fc0218110823b00846328c1d023a31441f383cb07160e840108c1d054e198c631830f245624b452d804500b634e21d0c0210cca311c153830f02c7058c572438b823a008460e8c6518a231643328c47028a0ff41878625092249b49c5892d08a615cc33087a50eca08160af870c823b008460e830f0cca311c3318c63054e05141c5839d125a48ac52d804518b20ff4632866b0c4a19a43368573022203d424b938b08a64642088c02118ca15cc3328c47028a0ff433586690c5a19b408884532256104405482e9023a081428f439d87fa0e721c5c6650042311c0a283fd09224e2c236885c828b0a9c331802118c61994623830f074205141b083d105f600aa0a2c6630042318c1d08513071631446328c1d07ce0f2c0a280210cca311c187932b1aba11bc21a84010c8a09545b14145854e0e2c1f3802118a2319460e83cb1a8e0e846af81450042314460e83cb0cc6318c3328c47061e4cac6ae846f06ce106c6af85130cca423c6ac9569051a0e94ac584bd1aa61d5c81c920c87430084632838b074231621e8d34128610e86010932b02210e2e0108665188e04f4153830f0716190c2458290871700843328c47027a0e2c18784c1054e0e8424683aba4ba2b921d0c0210cc6318c2898665188e0c3c8478541092e0a348a88b62873b0d9ca18438b80421994623813d097e30ec6168c6518b219ac336845729f90df6a58809104890c7e202910a8613008462c8c2d183a0c041788d4c854f00843328c47054e114c184932b22560df442e4309863e0a9c0108665188e139425f8c3b08ae0c2461680210cca311c39d837d81622b9218fc2a708a600843328c47063e30b41aad38b21f90c7e3328021188e0a9c229845718762174200935716c50a9e0108ae5061e00843328c47027a31943318c6302223164a468253207e429c108c40522a104f63328021188e198c1ee8c62822319ac33694fc80cf1014881402381523fd2010c3d50cc60084011868b2789008e344866300420f541be830f0046019c327813d0222130c2378211054e0c0c98b89c884230f5409e837d0222130c237802100ce193c296830f0d0a0a9c1088d5b091a49741e942a78cc6355482e90c08423198c332951f07460d5209ec37d0042008c0338511061e1004972825307a504461be80210cc60f541878c37073a1a2c626846f1ac651a416e8d55084e34f41ec91dd07a6350c0b1815f1251019e010866318c20f54614837d061e19ac62d93270ada1e9410587650152019c25784c3189a4f3c900892902b647f2033c66300420df4011830f00ce1004328801104a6061c1ce838a80cf198c01083d5185219ac6308c5b0ada082c31793270f3a1cf420480190f461a7c3bb837d004614743e7830f186e0e743458c4d08de358c6a484b500ce170c93d86870c764bcc24882dd229a0c7a033c6250cd218b430285390d860f44388917c8047198c33586250cd219b462a93ad2321008601084530046144c1ea837d061e1a2c15784010ca2133492c82dd211e55a402e81108043008c289837d061e008432785e3221a53a425b848905ba191412a9566804310ac33d83a1061e0df4011842b0cfe352426691491aaa008426984d10cce4434a748d67091a076410883ab1a7e01d401e813d00ee019c38182a687431a2c1ea837d08de13341ee402387aa1a2c1be842b099a0abc34483d50d1611bc1be8663080e14b428b85e3240a359c18083e71a9a35741d0839d1a92084486e85d305ba1e1c0118d54896f193c2f1839d0d0d10ae1ee837c880f00142c28d6487bb1014a7743d586fa0ff41ea841707ba44ac16b90fd0986133423b43dd86fa0ff41ea841705d244ac229830f0cd60f74203842b09b6139c27482f905ae12dc2a990fd092e10f449384af01ea305c9e7913d023512de187837d07fa0f5420b83dd09ce10ac203946f05f20b5c25b85d702ad13a6529843d14a9139e32785170bc6191416b8b11051a125a26dc1d705ae15ea25bcc1507ce00142c28c570796358221ec6690c5a4d2c2b491d288570f741ea837d07fa51bc1878b590ca60954210c51b0c89101e1ea94c687bb0f5418783d98cc63fd400843d58d160f741ec83d506fa0ff423b910887bb0f641ea837d07fa0c3c33190fd2862130c0b9847727d6350c05a825307ba146c33c864487bb4ae462643d987aa0df41eb830e8223076408843d7899a43f43288235016a094c8f043d581620df41fe83d307aa125c1be80b107a6146c18783fd07aa0f5c322828d0af50f5e1be83d50cf243f21eac36706f90f4e33180108753178ca7143a78a36369a1cec689061e0ab41878aab04a619ac331866d16be2d8441689a51fd206145a98b5b0a364fd4a7e845716a90df6332830f15b2) (q (ReplayFast.packedGroup 6 0x1a2c992422185e212a4010839d18b6058e14b952680cf001461f8c5518ae314c1fa834b0b8a43d4286878d09fa4c0c2298461095e03dc1e18c4910ae5164492406597922f145e08bcb178e0d2c17885c500c9017e033827f0b1e05145a8806704fe163c0a2805f16a505162f185170c9e0684aac405f807e017c033827f0aca0084254816304f2051414b87950ede08fc3138220828b12a407a8021028909e602f8067007e12a40b185e30a2e03d45e082c329be4dc20b1c0f5004230fc5e28145852e04762f185170f561d24a6f90ee80cf001413c803f00ce09ec02f8067007e161400286e901ea0c0408e82f11cca05141788c4518ba0c3c6df41458dd20bc425480f50042058c8f38f59021a51d4a8c868b1d8a3d3c2758144861f1dc43a187690e9212a41fa90ef245a120c2068349083e050ca5086cd0eba12ec8bd84e507ce3d3a0b1c02102c631041fa829723264cdc2298457095e46bc61a416380420e7208ec4a902c5019e002806680bf017c08e82e30ac10b0e345948084ff553416e8560823b001413c8005007e019c08e827b984230ac6128c27052e127c0108364823b12a402f8005007e019c1f8816305e20a5c010811d233a317208ec021073a464c230834480cf2f145de8bc70c92065c3458bc280bf017c16e806718222eec60d8c0d182a15cc2db811d0c92305c5a885170bc64c64aa681a10b1d047624e811c83ef00840fb406780be0b7403385170bc655342c7864f014d019e02f82dd000a019c61f8c2118821924110c197036d019e01f8021093e08840338585000a00fc180802107ea09ec5e58c5d18ae109432485091d263bd413f901c84f7019c24f8585000a00fc1a3830100420b0c1788e931dea0c3c13d872d07160d163458c4a861f0bc424f8bc7074a0d1408b8bbf0ee21944a2484468587127c0b14067893e00fc01085a300ce08865de8c2b184a309c14b836480cf127c002803f00420fd40338c5d18ae10941a285090c9230e480e824b25c9019e24f8585000a00fc180816305e2127c01080670d160f9c7a783cb028b0e74625406785e2127c5e3830f068a3f9c5df948b1681017e02f82c300420514002806718222eec60d8c0d1492305460b85bb093a0fd414c85090c923ebc37282bf0496114c22b8c1316a2303c42688810441019e0a282c30602008403383828587145c2f185ac80cf127c01f8021000a16141618371093e0bc477a80671d260e9413e8f330d0a0eae28d85ac874b0bc45e38649032e0d145e184c7177d05162b085a9000a09e40108145178230fc6108c4518824b1c254839d852e4c1a0a2c03f0b0a0014180849f028a0e741d0cad5030226fa1cec2f10cf6019a1c5c021260d07de15f868b1825017e02f81f706110e0e5e08c3f184231146208a4f258e12a414c930686e32ef46158c2714960a641b2d2dd0f290c3e6b48bc68613146c05142c3800a00fc0108bc5184a294c62982990c920a9e15f82898d1631220fbc561000a07dc13ccc111776306c6068c15182e12742db8649023b0084345811d182507de2b08585000a0c0401081f7178230fc6108c4518824b1c2548f331d2609e498341f78ac200fc2c280050602127c0b1849f004207dc5de8c2b00421a2c1f38c23052e0f2c79d82c5226507de24f82f11e663d2c033868b0cf60f9c2d28f4f0a0e0dc411f8deb0ede07dc3ca82c31e29058e01f8145800a2f146128c530c9200843458c49023b0a5c15f40679eb23d2c23f8e9280bf19f428d85a4807f16e42de8c568043198c0108c63007e017c1878665188e04740338367221a183c134413d86ce125a08ec40505f60472033c0210cca311c2028021007e017c3318c63183a144c09e806700420c3c3328c47020624b407a803f00be198c6318c2d0a2619ac248805d095e296c3468c512656057c08d913d240104f6010803f00be198c63185130cca311c24b8067a376160c4e6405f807e198c0108c630cca311c187806707fa017c17c811c80bf19940108c4700be198c1b38c6280bf00841878665188e017c081866318c604f403390fd2456296c01f953318be12bc49680f5183a0ff462c866b0c4a18b43468c5102be046c2b486d323061db42299107246104f6010830f007e019c3318c6318b219ac31286690cda0a2c34694c318be15a442e8b63230e10fc8c8405f80420c3c1d586650042311c3318c6300ce48ec187803f00be0a543208255207e169a02fd23b02b20ff424b836503b20a242d1805f239a0af2033c0210cca311c202806680bf1a3402f40678042198c631803f0cca311c03383612a66317c62c830f023a0ba409e8021265610f209ec30f00421994623866318c600fc033811d05d20d84a998c5f185a3164335866922520d1461d411da22604141b08fdb07c601fc12181d90b51026e8898361051610ea033c021185a31643318c63007e1994623866b0cd2307418082f100ce026c3218401187604742479533068a317a08ec291061d04460eb939300b9026e0108c2d183a0bc43318c63061e026c088892d2456296c022805b1a6d044618780210cca058c623409b80420c3c3318c630cca311c8818493125a04140888c5102be35040ba808f013634dc60f804514b50446346803e80cf008462c830102220c3c3328021188e198c631803f027a100431f80670912) (ReplayFast.packedGroup 6 0x843258b1b0d3209fc0f3829f259909fe0108683123509f656983f300420bc48c9827915c5093e24e84a918210036344800c845f16fcabd42218ca210dc3da4107895612a448d40a58956128c491405f820e1252006c22f1856093c02f80a5001a008414b8221095e130c2668c4f264a30e425183f30c962d8413e8565001600140d0871518c216c48d8885b15c63ffc642427d989e128c99280210cc243e48c185bf190a296413dc053257d0886052822f052e30ac006824f00be00843458c4f09462d84329827b0c56192c61c840108f6495c2488c6101ea0d1c2d891d70f56170c37d822084f708bc052805f001a30ac3458c4f09462d8414b827b0aca002c00281a10e2a10146308491068e4a6457181c90302296213dc22f18560034052805f049e1a2c62784a3264a0a5c01090f90b620c7c630422f8d160034117868b014a017c13d8c23052e53f4253891d16a62b547ff884e84f7029402f868b052e09eca7e84a30d1612ac4918adb1ffe215213dd4fd09462d6213cc5730ce60bc40f386270c5246b4932424f80be02940068021049e30ac60685b70ae60a5c34593bd18460f2c117915904bf0b44899424f80be0294010868b277a0a5c1278c1b084a4c9401f91930d3218c43b68524849f029414b800d277a53f4117c453055e21b427b90ca8397189c87c405f95ba00341178c57184a02943458c49039a017ca8e81811389017e62b84a316b60a5c01086990cea1e7c37a932718a6017c2b2800b03421c540e58c5480bf128c14b8021057e017c3258c5508f630ca126c0ad228d08be6128c1515ba315c01f80210d1631240e683cb25762d6c4928fff10ad07de168870c814b1a2405241ef89520bc40cb86270c5246b491841e78d2e4ab2052cac1178a2f2c5de8b410d162f0ca4084a3014a2424a7e400d8d1200320e7c04f18fd07362308c4881f3014ca0b812d068e4efa032c5bf0b62295a021c5171a3d00360068c211856010c24d868b1845010e5de8297184a15cc02193391851010e0108c250ae616dc14b87950742292c3c885c30de61dbc2db87890a42071428385a6801b003403280f9039a30fc6228c4316ae010c255892115b23ffc42940438b6e15cc14b80210f2a4dbc56c86f30d3e0ba40e78a4f045a07247ca81ef25320f0c02183470721073e0c089c2839b03e403281cf039a4eb424e8297004216c43ca8781000a193c005850b0aca15cc5b081a125a6060452c81c90b32170c03341cd80ca03e40e7849d052e073499c8c60839b03e403281cf052e12740e684610d164ce462641cf893a008462b8c550b5e0a5c3ca86f300be002c56e81cb8302294c0dbc1c90f11017e14b81b70b5e2d6c2e2805f18a6192c619885715ba27140d081f4836f008414b85af0f22294c08ec9c501f7060456e40f980ca2f145e08bcb179212742b9933901f22d02032c00d00ca03ec08e8c45052e072c2b985b700421e540db876f0c4e14820dbc021057e06da0e5c4a3036d04760068065023a16dc2df8a5915c606044e5411d801a019408e85650016001438a81a1024f15cc5b0411d801a019407d8127052e072c24e83f500421a2c08e93251ff602a47f88ae2823b047438581cc823b127401081cd08c221b46258fff023a03dc49141cd893a53f20e5c021093a03ec14b81638f2a1dbc8a24127893a0fd40938297004219d437f8b5d0c9e145c2b085e30b4e0d1c0e282c9095e1a2c34390cb054643e43158280824f127401082970c920afc3458b5881f72f045e5849d05862d04a7e80f99fce2424052cfff10810196032808718a5022e0d08714810f0d7c2b04065987e2f1414b8c57093a1f343e5859106d600848b2864900ca43e42dd8649052e12741fa91950cc21e7437e873d245a006404386330a1e0bdc37c8713014a1bb41418287054a073a043c797049e0934348400d8d120032033c5190ab50196230828880bf0084153400d80be49440328c111776306c60c8c0d182a008424e82970f561bec2b9800d00ce021c2ca81f70c560a1a043c49d0ae6079c52489bd03022b4a033c00d069a008424e82970f561beca9382f50ae61f0c3e080f901f611fc0fb862b00ce16543458281287e118416391b080cf1e5434f857304be467c98681cd0396022c34a400d804212741fa82970f561d243ca87812a4e0bd42b987c30f82254487890ef0902171c2e481cd01f203ec13e81f702c60034325822f0eb244cc04382ce80cb017c928802100ca30845de87c7185230ac3e28c25093e0d2c0338c270c9e15cc1a5849f052e277ca93929923ae1d2437d82f3039a072c2e185c7024e058c93584850c6a12bc110c4fb0505058e07c80fb0d29049e1e6822f2265019e61585c5052e475a032c05f24a20084033812700ca3114630850b06960fd417884a9052e464c9b7926b2532197484c406580be019c09382f10952494403281631885019602f806500ce049c92883f505e212a4010829713be1e548c9877b0ede1cac11093ad069625442ff837e8443114c17891c92652329c42c84c716be3e944e44127a4a2315462b8c3f06960fd42548021052e49ac3ca86990f6203d407b872b0e7e1d94492868b18921184472870d070202a40ad8043024d019e2548bc9178a2f045e583f50ae60b0c35a4065a4a20014032806705e208846308c5d165e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3ca8d812705ee43e21c0c0211256248c48f92b30b6e192c33088f311b643e43ce865304a2126c3b5892106e314842838da686cb00341a4cb5b15ba0d160588ff086171a2c089890908a611dc18588170ca2216c42b803f8b6e00842b9884110aa1fc40af84a725760604a8183ad100612bc383803f0f210c2e08987de85ef23cc2538b58844313341104233846608e403a42c980d63ed213dc64f0bc61a1a096c4d500e90476185812c822709ec006802106923fb4089868b024a04741b282f718ae296461c8c4f188a0a0414e845b0c96126c1fc84b10dca0b244618c5c85ef044c13d800d06921a2c08e812506ca0d142b9951d001a1a2c7f6837f28160bda1a2c2f500190476006827b069202bc08e8ff515c504760068349015e0474089951d001a09ec1a4868b1fda02bc1b88381281615cc1a2438184f60d241bfcfe900190dc67fa8adc82270d2413d8113001a3fa45714113801a0d24057802902250bd67f48adc8227003413d8349015e037c089811d88a63fac20c863b0c8640a2089c00d1fda1a2c08e80af0ae63fd456d8ad705ea50747ec8ad881bf040c9368f9b01be044c940436586c23e6a1a4c27b001a502440b427b84f60d249698adc869309ec1a4434d89363f6213dc00d016609ec7f8812716b509ee00680b304f61a2ca4e8ff104b60ba4321841308a60d3407e8b5b059e149c3b787a32a3619821a6d40708ee054c266810c84f709ec56e8ae30ae609ec1a4cadd15c616dc00688171fda3f9c345834907fa0bde0108ad705ee0c3c9eb4349902e02bc7f584531fda49241a2425f8796097cab8434580422b5c17a93d6863f0fdc931430fa74a2b6a17bcadb09362b6217acadb094a2b4a179c05328510b3e2db8b608587091410b82190d0d0a960aa845084f71a2c00680b3293a3fc412d86430c7a0b5420982a504f600340598ff103022692152c27f08a211da144c297053a28da143c06900b109ee05982d7005209ec87e806900b250a2042c1bf010909fea53951084fb02cca4c427b816600a416b8fef21fa043211ad2c7187d07362b489c68047115c48f400d8d1200340118c2b184a1a2c61181cd123a0a7c2538b53055a213c56a8b53223e0abca7e41cd909e2b547fc800c838f146c9fa413785e22132052d4ab04dd00fe2e186010d0e0a8c16940238046003401f8ae316c20ab488f885a807f071c01f868b014a008c00681cd026e53f20e6c03f0046003414f88db11e60ab488f87de838f003462b82a5007e24943458c4915ba0a7c0af81cd18ae0294011800d00424aeca8195290cea0f0c25787070dea1b3c5ad8a53055a060488f858f001611e40b99402826f21b438590cb055a447a01fc023001a08d4345803f093a128c61e40f984aa0ab4888403f8d1600fc43690cb1ffe1c2a01fc0f90d1600fc01181c7189e2b8c13f800d046a3114328827b026e1c9a13dc3f5004209ec14087b10d320a143a887650f3e0ba45b080ab269612bc13e8c5c84ff0034328829d15c604dc52c41c7a9fa003411a8651038e1c9c029813715b62b641fa92bf26962aac4c688171a262b7a0e3c1c72816075c9dc8aaa838f0a7413d8a230972200a07cc68b001a00fc011823518ae073461f81c7054a0fd4624800d00421ec434c82851ff61d443b2879f05d202a4055932701f212bc6298b5b024a09f62f1927a838f0034328829d15ba294c09bc25300a640a4083d1e1072900fe345803f001a041c3858ff910d9041e00681071836313c0f78b610016221c0024107a9fa09e45698b511ffe213207dc51b21f500fe011800d046a315c0e68c49182a00fc4e2810701f60492083c9c5187e003401081070dc6071c62984af0bc649ec5ad4107853a2b740c08a528047003434582af0046029413e8289050e0034011827d020e1a2c05282af0042192c13f825305061a6446282c3026e0a7c4954137804215cc330879d026e1a0c49442c384a6075c8878589054f55fc084427d820e1a2c01180a5055e00340108c57186631244928add07e6057c14f825316361d8c34c912d2a3a16bc61f8c5503ae1622083c68b00460294157800d04fa0a9c08382899872247c14f94fc84fb008462b8c49124a30540af829f007e4ad2011c68b055e0034144827d004630e461885730b6e128ca7e829d149a2b5c13d8c37059e18a45154023801a1a2c13e8289055e0bcc01182878b6e0a04161828685e7003424e84a3187a313c081864b0ae6493c1798727189a014cab0812b05d23f9497342f3880a444a011c68b04fa003414482af00450b3e09b860b0ec21e3c174920307864ac213dc1d721ee146c33e90fa80470fcc325827b04a6008c3938053059e15cc330879d257e04dc626427b95c615cca7e8661281609ec56d40238042094c141869900460a7452c82c383ae4ee45b0427d85120abc9de82a704fa30e4607827929f90a9e2de85b7183509f69de800d004209f412982a705061a6416182cfa282216a161c64b0ae609e43308c19026e1e72153c00d04a64ef401082830d320a740118c1b14b2313c0f783a90009008e32583f30ae6008c8ca428985120032152d51d0b5e31540eb93b916b50a2656e82532282215a143c5b10b6e3182141c3f308ae2c6a140c5bf0b6e296213fc64b08ae008496988db053e43e2083c10708ae09f412983f3020e) (ReplayFast.packedGroup 6 0x198c604465f8cbe31842da8a588cbf16bc2dd8a5681931aac005933f0d56032432f46b596f2127c5b2465f80162abc1e8c1851351032632f80c8842718bc20441198956128c45c40c98d561afc0c286890172002c456829f0d1a002c355868901721afc0c288ad09564e3417485110aca03241298ff51fa602a41e880f5229a103c23780b70e8a1b5c08c815b09aa03c41098035283643da064c00b0d561a2405c86bf030a22b4255938d05d2302c06489ab07e6464ca44898681931aac3448c0b001602e435f8185115a12ac9c682e901921ad44da85b512ed1afe344800b157d1af625593628d6b505489746b3852e0a7451f46b180162aaa355c6ab001a15e42bb800b17561a2435546af8aee15e469746ad8aee0c6a355c00b06361a562bb8bac8d23094c1e6468588c621ba341c49d172918ce2bb800b156d05360058577136103262b283150191002e319800b030a053233fc6670cc6290a2ffc08d025d165e036824489df13bc9bf849d150d086610c81c2829b165c0a686890bfd19b615a95b28b2f0534319800b0aca194c0d086010b2d18ce31985a3001619b4128814d0aca14443298679a05214aa338d333025d19b631993f68897112c497465d8c8214ba31ac4cd203118ce344814c8baf1aa49a2414d829a15e42b685d718bd18760d0860185aa47ea0a6c14d0c02175e2eb800b0aca195c305c1a123f614448264437a18e0b7421b4603914616d440746018c0234c22ffc5ff0ada4fc2300c57118c917fe5718571166d177e0d095308bbb159413445d7829a168c00585650a2214ac32b8ae1029a4fda2e9c9cf095a22ca2e8c4a9116117264cd856d133d171e29585678c72190429780d100de05542b345a98cc6280a2d1c5a30f5e272a2d1c5790ae227fa2ccc22d1f5512f66cf84bc8b2f002c2889352829b1a340a64589894212b4641400f910a37ec6c68e7d001e3a72109c1dd04264aaa2bdc29f1179159e0d3801a8ac3031c155826a8ab72f6c22d8bde8aab332422d8cb2890b015482b94be829b002c2428185029a53220fecc6b1ff9015e02b81fc890b053424245538c8218e429745518a2a525a2a6cd0f19ee12c468e452581de574c076450f88d20452242ca01139905360a6800b01724e3424285650c3a445c8a987ec890b159413486570aca11bc16a91fb00021d54aed80ee84c301b40388174829b002c2b2814d04d209820a6c565001609a4065848500164df42b286570a220c5c9c680b92aea445ca41953104020c5491494d5034600042cb945b29c2447c05d818901d20534874917303f9098632b911708f254c4100831504c2111a215c42b10f913f614e829f119913ee254893489d30a5c564447f8936128c65c400b88fe1a24005447f89d211fc2b88c5889db130c56544eb911e1184437447f89d211fc6944499880a1262274c47f0ad215dc62f44e7853e540a272d4ab04d5136e2568c6c87df199c1f744cf87f61142211c401099d073621181cd0846271226acfb301e10c5e2ef83170ab1130e034875e89830ff432244bd93b2116c4ee44bb852e2b0a25cc0c704d5122e15482ab00e9122614e8a3c88ff11fc245800b0bba1222245c48b04a2195c2b2851913dd12de0278074896b09540528290891f40a41c643bd853e0ef2244c4891399123624e84a317dd122e23f898d0aee2662244c57713f909862aa854d0b2e033413091cd2091093e231824e890b068432b85652a01120e2bb8cce890302bc014447f80161a2423f91ff166611fe0d086570aca0f7a225c4ab0fe910fe0b686aa85eb1a2c9f4400b801615dc17a43838cce0e0a21bc4bf0f2510ae22b886e883f16e40d2441d855a47c2206c5ef0bda01d217bc653055a0bdc3514407880a454a1fcc6631a590fbe3318bfc8017002c2bc82f48017159400580050cae068459883df84a2146486094dc87b32444255895c87af0f7c1ead46305ae480a1e9c29f2a510f462019390879b100c92943a587fe0ae21d0c35f004d0e1e2368386873b119c85f438b897e112a1c1c29926f10e061a390c686ff0d9c2d2427d816609f21b2c0b10e7509f613e841286930034572431b801a2d8a187c00d18b10bd60068c590ae63192140c16d02521ba4076402380462472089c5e50bce01d201fc16d025e04a481a86e901d50036344831b15c60d24089831b05ea00fc0068aab04aa0ab4888868b061e0a021a4c31b15b9044e089803f06ca003218dc2f506fe00fa17ac03f02260e04006412787f6494a01fc03f001a049c571834516c1049e006811305ea00fc1c183490d1624242db831b1556461c01f868b061e049a18dc0b122560c6c1c584a711d10e2e058912b00421ec43a8834516b22d5c82d911516a90e0e479834511b500fe00682f50692044c484885b102e20b412886530fbe1a2c01f93eb07f63f721a4c34910ad0bde1d3927e85eb0bd417b8453022600341b2838108d211b47f48ae305030a7c2b982808703205c41682531fea194c15686a3277609bc1eb94aa86cb236c7f487de8617193c82a42f585ee003417a885685ef003418584690d16114c093c00d022624241b28381024e0a0400292d3059f0ffc8a9428180420b3c61c8c4f15c6272c32584a703020a0487c42cf8b6e53f425384a118622b6c61e864b01620ff43308417290e1e72093c9090042)) (q (ReplayFast.packedGroup 6 0x3245d6879905de2edc5a78a35050a0e023f2c4630f331f4c5c2438183922e6c1c087988e0302fc347447d81924cac87c8629176e2e148e58bac83e720fc05fc68b0e0207cc128864f034209b415682a3001a2a6c23e8fff017e212c3f2893f0ea6166a425c1f303421c041a2847c8fcb0324a7e83ef21f218ac3258beb14fe461467740bf88ba119467380bf17d2338c397c1c9151511f6128864f08f91c060f9827f84a21d320f9c27f15361cbc34582530c9e04940f98fe91fea11bc28c90c11fa6369c158914d0e0206fc07841f381921f94092847703e6216442a41f382e607ca3f2c2af1fd24faa397c68b109609fc0068a9b01923e3439787e50e7622c445f84a3089e2dda3f2c00d1f1a193c54d80b10fca449417488692282190416b83f721fa19ec053922490d319ac3da88812aca2e1c25388f88fcb03249cf87e5016252741ff82e924920c9c9f093de8fcb19ac440888f0fca243a397c0c90e5e1e7498f864b27be28a44418b8c8e5f1dac064872f0f0a02c431683ef17e64404892485b91fe12845ca484b953609fc345800d019211dc434884b10b61cec064884b10b622c445f84a3105d22fe9ef953916f522c65be84a3173921a643480c91096215413e885884ff1a443458a9b04fe03f400690cb0e5e21bc868835d0e6d1cbe064872f0d3243e43b686270a422e745d48a2f110708b41df472f8192199c312866307de19848f98be483e7198c6a192b903e509fe13f868b0c9e11e418a872e90eb0c54396427f84fe133e129812684ff00343458a9b110621d4059827f0c9e146418a84cf014d223e46084a71459220e3458883016609fc44748a996da12945ce488f8c9e0c5410084cf8cf6133a441c00d153621d6345884b10d221d4345885890eb1a2c0648875267222065d0888d120521d65ce888d11fd21a623281f2891b13bc434921d03921232434c86903922f7424d8bde90df4e04251942490d33284662486596fa54a447f42b184a63f4c3278da70ab204242f782b090ab215487c46e3a1f218a437148639722126487c485d8cce198c5a6485b8f0a1e7465488550cc11b8e12d80a929fa3fec5be467fa75e1b8c2568c8e808b199c331867f1a7624540228bd490b31f74253883490ab192c418484b8cce198c4254847853a283a420c1250e31200e602856917fd1fde3fb8913054228fa3fbc299053623323fac297053e244a2fbceb70bee4d0a3f8cc99095a25aa3eacb2509462c023e9c0b123511f4625f8730849307ec12447cba5d2055407846cd8f9615b4a9f46c58d9a12b436247cf90ea220a37ec6fd117e0a6446c44998f9e12645bd47cf88c2116c5bb47cd974611845c147cb92da15a44b447c98cc634aa3e3c8f708ae23e23e2c00b17561f0e2b48bb08eb71d6c25184ab12bd1d6e66184a7128913ee3ad957309f51f063e08947095224da3e0c4ab095a31c23ddc46108ae2c2a3dacb9d094e23fa3d7cba308b62e3a3d6c7ad12c6128468147ad88b6129c4a747938f2625242538cc68f27128c25589628f1b2df422b8b888f0f333422b8cf08f03192c5c747798fce12b443247678c6e55b46704555a4ba43dc07f81d300e9126622b8b86829f15542308cea8247053c09180e8820b041424c4763820a125a0d6c1ad03851d7e14e829714811c3e9af8c6d093e32da341c68316f9136e38784da85630ac4a1a475d8c521924a158b6f253a2e9a372c6490dc91d66005875889b7136c4a1475baae625123accb9f0ad22e723abc29f053a22a23aac96f2a5233523a8c29f053a233a3a4cb9f08c22dfa3a2d27515fa12a4576473f993212a466747378e6e2dac2548b7a8e772e842518b808e6f12942518b648e6749dc5574731884610049a1472f880642e2396c64321711cae14e8a468e3f05640aa84488e3b188c828855c8e370a7414b8a208e330a74a6646f98df2129c2568b6a8e2f1c5c4a584a912751c5e25584ad18e91c4e41784ab0fb91af635e8b7b094e23da388c4a7094a22c2387c4ab095224ca386c29f053a2352382c705145e16c451847058b6a16fc5d4415184a650d40a88fd2842f085c8e14703816e096a37ec2a10536282237cc8f5094a23f2371d3af12c11b5ea288a710b6a332a355c5d316ca12b447b45d3895612a447a45d18ba612ac2e843d992220f64660411982321fdc4ee40c98d5603240c286e300162692064c6e301921b5a376c6670cc6300a372c64b17151b8e35586e3030a15c4064800b13651b8e2b885770192002c5d346d780162d6c2b48b5c8d63127c2528cfe8d571ac42b880c900162ae2064c6d701921aaa36ec6cb06351b6e56984ad11b51b6649684ad18391b5e06486b080cb019452985b518a91b3e3678939093e2562367c4ad0942321a319c68b1771053628885fa8193053406485790c6606142bc80c900162af2319c00b136d05362bb80c90af2002c5d540c98192002c99f80c90c6606040a6469d9c0e1a746bc83311b011a5623483fb0571032634680c8870b12b42508b688193002c34a86890172159406485110bf64e341748b75174a241c51a8bb7078e0e12366c953093e24ca34ac68900161a52362c4a119010e1633183848193032436286ab8d56002c365c1851349032636280c90d56002c2bc8185136d1b1e14b829d14891b1635880c9001615e455e46bf8cce) (q (ReplayFast.packedGroup 6 0x3745d946e3a2c20324129872511162eac517829d0dc5217634686e6905f43e432488388dcf204c0c28841024a1c6c42e8813017e198c41787ff106e20d441c84a30dcd217640980bf01920614a4e82e911260c6c0c0885d200620e242ec79d0f461dac34f91c910b9224e0648813017e527417481850d1220dca11956091171c94445488f853a281a445d3770d05220e6688c7113aa30a2433d35106351fa614b829d1471135e31b840f05d632021b7c3cf191504d68dc836f026904b626b812c8827104c41d46719a4a0c1462a44139026061406488130ce21b9433087a30eee1e743b5879f0826198c3f481810e0a0c6c4179351145e0a7434c868d11611fa6372831b0fd2557c417486396ba288c0ff8b6090bf0034616485d975628bc0ff8ba6908b16d42d98a2490870a7c14e88c890630e1447a81a511f51c0614f829711e1104e416881310621c0437280c90cc21e8c3bb879d0ed60ffc0598185082e104c17484770f9a472434687e890631c0437280c90cc21e8c3bb879d105a21043ee829f106220ec41c87ff0526198c2da883d0f0a1a3442c48418302204a400c90511f20a4c48047e997562e9c5d4829317111f363458bb68dc321049b9443f88da10fa0f7c46103dd08ae2bb822a869b116c1a641178b6e045a01dc4c90075010633186e0807b00f402040ab893602aa3e4c4a3257d058623081608c9b1964a8043998ae20e6215fc4a3057d036e2d780da8c3316c430c411b894e046a149c64d05251ece5b384a5170d1ebe3d985b70b5e2ea20a6c57f02991eb6514847d171d1c0605f881288fb0f247ca42a189422baa14dd479163a1194537429985360a8414c89148537290c14d88d0817f02fc23e870108a606043d683bd030a3ffc8a086431fd61f3437d47ad817e11f4380818104a61a447f491410f0f231414e8a6a8e0311f405f81810e020ef47ff871a8e03060423e80bf0ce6032412986911fd23fd48a081850a3202a415884fd241628ac3b886290c8e192c3a18da70e1a102c3518b76899f19cc25bd5390c52472a23ec0bf0ce2060425b847d08a6133c1de8ff70e01133e267886c88fb12dc0c080bf0ce6032423e81250c661e1c37d87ad030a3fc435980a9241628ac3b88629232d1eb605f8181096e11f43d5c1250e351e1ea7b871a896f060433880bf096e1e1c8b087008f270a7414b88008f0f12dc0c08671017e0ef412981270e030a74a1e44b7830219c405f8673019212dc1de863322c21bec0c286b3241628ac3b886290e86102ca22871a8df70a7414b8a3a8d7f0a745384671817e060425b871b0cae09440d093ec8c670a7414b8a42896f02fc0c0818508fa1c9c14e880a88fb060405f8441853a0a7c3ec4317853a0a7c460430d853a0a7c46342b1853a0a7c46842259086115c42241b1853e0a5c485419fa1f20c6c231845d16ed02fe0c080be8247219c25687e881830bbc176885e817f061406080bf0e021a2411240c1818202fc2c0812304a61a448a08fd30362054403780730bc2067c08494b3080a124434684e083631464129864f21820ac2091c0bf0d1a02fc344870510ba032418681231722218c1578bad14561cea091c30d017e030434485810e0a217432a844108fa1af48a080ad0c820c5ca98819f03624ccc3388129024612da23ec47d06351106382885d0e6e0c6c06487950f0a1dbc3ce90cb0cc2189c5d6952b16e90c3606080b100520c321fccbad0b7e28d2186c0c9017e030434480fd1722217464a92d91f1a1be407e8b910cc21e743b583ff0bae0ba4293938685eb0c0433193b507f24b846a841f385de2d920e5c2ef05da2f3a060c0bf0d1220fa05fc0c1110602fc11281cb0d1607ca167c45d088107ce7ff82cf0f25072e05f88830182089444386bf04a206844198a9b0192072c17a838721f21e1c064800d194e0f9422e8cb08397089444386bf04a2195c0d0826d054620cc06487ab0df60b3c67490f90c56192c5418bed295a33e2060c883017e03240e581f30f02030418686610f3a1dac0648bab24162ed2186c7af170503061c38781153603241868bab0cc21e743b58633120a0304a4e4633894e2e8a186c0b108a644ac20987ad0c8645020f9c1cb110602fc31980fd0f91072e54d80bf1106072c18683870f020324445866103e61e72445c0c90f0e4ce465347af88ae2e3a186c78101921ebc67490f90cc61afc66b830d1fe91ebe3c080c91fd21afc3d790f8839702fc31981ca8f9b118c18d41cb911602fc34887cd0395222e05f88830d221afc54d80c908d202c420a87d305d23efc18d81cb08ca3462441c88304a2195c0d0826d04e20554068827f110702fc41e48819116126c44943d3999a0f4c4b447c99746128c5c141f381921e148c887c883971afc54d80c9039607ca434c51927e907ce54d80c90d7e4cd45d540bf817e07cc434822584a2195c0d0826d04e205547ff91530a3236e416f8fd3044a158a3ccc7991876115c61648698e0207ca42ac96b0942342a380c251050b195c0d0826d04e2055413f80d083e702fc18d82850e0207ca425ccc5094e251a3f2cccf095625aa3ccc45d08c632ca380cb910e022eb43cc8387170a557c5db4799819219843d1869f174a4f9451a470188ba118c7c6838719650e0666784a31a350a1618d80bf15361c040f987e50d22) (ReplayFast.packedGroup 6 0xe1c5c2424b81be092c12f80df022a03243ae839c859f4d3435a411b81be046c125c68b1759046e064811b2671067e05f89b88237037c08a811b04be0b3c06f811508ce03ac18b411b84be046c331811501921d740cf8b8913622df43c683f3017e19845d3879d0a1a1e5c125818122821c1418b8864833f106412f875d0236198c06485b1033e037c08a82cf859e105220cc25f0eba046c33181150192236c20c878d21f20a742338a2e8833236c12f875d0236037c33181150192067c1ce841588ce0c5a1cec16d015a04a48a6897f14550b3e12687270e35097e46180de8237037c08a8387156e045406f811b258a16c433180c926de1e14174879d073a2ac4325866108ba2aaa08dc46d1fda02bc5588419059e2aaa06fc11501be046c12f84150d7a21bc09c840505f6181c1ae948f009e3edc248441590b6143c17f8ab5094e0ffc2eb88d684bf045412f8415077e432a20ac25f0236032420a88b1145619242d984a30d95105612f80df10b604521dfc0fd1f19097e08d81150e662ad455b84a70936235c5598fed015e2aac55882cf2249046e06f81150236216c86584cf0236097c0c384150cc6032436490f9077e1924365c9af017e2e7a364c5b5030a25da1dfc1870cc643e4314862b1ff602a47fa818512ee268c4dc91850d120b144d283bf136d133e08a80df0236097c0c3841510b6198c0648a27219616d42d990f884bf046c331825f099e1c140b087850d321e743b6890910ce046c064825f0cc6133c0b087050f0a1e742d990cb0cc1133e08a811b019223dc233c29f052e119c0c088ac88cf02b447c425f8236198c08a80c901fa1d747c686610fc61e74382878502c31eac18b411b8cc6032408d8467156a222c557825f118205842da8a0682c3262487c81610c920ba455c85110afe14aa233c11b01922adc557846707ca2aaa233c11b155e222c55b80c9099e2aaa08dc0df0cc60454064811b0a1e119c55a8ab10c96116c87c85b51182281a233c34b0e01046e55a889301be0454064811b0f3a198432586951561046e3b5920b156d037e08a811b01be1cdc37c834b815e531a06fc0df21960d2c06f811b0cc6032423386cb108a1ec487c87430c521b245bd8b6b0dc21022364c0c90236037c1a584670cc61b2c42290f90c921b2437089a7017e2dba370c18513520bac4d246cb8192046c06f834b030e119a364c0c921f205842d9c9a9017e50aa233c663156a2ab455785b302c20bac555434b82360d2c20ac415030e0c5a20ac1870f550d2e08d825f91821b8206fc11b022a032406f825f0162061c2338fe9108a1054229912b0d9623f45b58a2d17262d241a580f703921b22365c4650d95105608a811b0192037c12f8187108a02c433190f90eba11a417e84148ebb192c4d580bf0dc9097e3318ab5155a16cc4498abf0d12097c55e40df8236045406487011fda02bc3d58139030e037a380c317030e4b1208dc1150192046c39b86f91fda02bc3d9864b0e0244ac892845305d255844544701a7c24f02379c75d21f1046e46e866311b6032408a86f30e021a643cf811b1202242606489b111d202fc8e88ba69203237406481150de61c0499c411b8cc6236c064811511ba1bcc38086990f3e1ec436a80b11fd223dc99c88ff173a2db44d88a2f169602fc08d8ba701ee47449778b9491ef060499c89b08e0323dc7f4870091ef0a7c47e88f511fe07bc47b46f391ba236c3318115019202b448087950de645047fa824b26722d2c4d88181145e461416281ec9203045446e80ad052e1eac47cc1811fea268a478cb4516922d2c0f78b4291d34dac5be48dd8cc6236c46e92c511d1237606488dd156a2ab455b81ef155d237646d8663022a03247f680af11e2237406f86990f3e2ac4a068f8b0cc1037e14b8abf15622ad45568abd1552037c1e5834d156523c646d8663111e23a63ca876f155a2adca138aaa91bb1a2455f48db8b6216cc5b6484b9096128c255896091b303248c748d185d600823e4c3f30f91233e0b5804c91871a2c55f48c183062622075c46b02da02b4345812f0252023407580090dd20164035941b2869002623590c7097e0024a2c48bfa4a61632244c2970911224e2328aaa91172ad42308aae90f34aa40f38d0490c329e422b8a84849b05b4126485d999e115c679485b816200a2429c85308c6117457c485395ae115c56a484d927a1174011484199621174615483b8b6a2872418c8dd093e238a3ddc7bb15f2116c57e482f87fe550a1ccc50d07311f8e0c08a2b13610a9e153829489f313e424846a987fe1aa23efc16d015e11b488c40ab896202aa08ac115105a119441a868b107d1ebe3d7845d10c2069443c47af909a06944294713929a128466e46e790c2117442646e38fc611743ef4531a6b643da08ac1150fdd119e17e949c8827404410d90f6822b20ec20980c90cc61b8c445884108ce4f242988813017e1b9c18b882f0f3e0454389453188ce204c05f888b0dc6104c06487af0cc61b9c3ce876b10ba20bc389839d05d24724298885a88cf1a34445411588ce0e7408a85311061222e4098185102602fc42086e30cc6032438286e7062e1e7442c878490bb0a7c3ee46e7a3a220e2371c813030a2174420841310261b9c05f80c90dc61a2ca2b46e38cc64f24371879d0efa1a2c5dc8b4f146a)))) (q (q (ReplayFast.packedGroup 6 0x508c18d8bad07f215ac9959190918f53f45dc44678aee098c2338c74917f20fc058825b0c820024347886705ae526a45cd191117d225645c88368fd716fcac744e7aa161fac27388949183000493148bf8416333a45cc573107922ce28d85d5289522c677182d11e59224e0378865112522a60608836836309e40d841498292033a451d38b2aa921d631e8874912716140d64341868235da418c25303c220c22b5cbb30ad62eb2445c581298654cc2ea94c090fb08f40b2487b8c2e070a1d0c2f90741219ea3d85a482af0b5ca3d815690cb01bc034824490c7042489c4727a94e423414843198632528c393485b8a4e45141788c9c908b16ec2db880a9063190490f480d8cca199c5f847d38fa60a6200fc01f262603c2402c2f11ad12006129828f052207648a6801f01e11ece330879d0ed61cf429387b2833306642b98cf320b2342a001c1db00050a961b3923882b318f4321815905491fde58890a707b91f8e66686371a111f7e69891451a5d1f4e1ec8a2b10951f365159145113d1f1e3e385bb0b7216dc53147c78f8e2a742e08c968f8f16f42df8a668f67103c667435786ae0b9a213ce7f1eda500c7c1842710f51eb62b68573112d1be63728805232a0fcc4a08a7a889b16ec2df889a87c74304226408f87c6023c1c84299853243e2223c44708a11b8618086f8888f0364223433da14251dc22443378dc21eb419b833d1e211eb66b9832f1ae11b863708d748f2f163485b43419e720ccc798433bab16022219ac17f05aa0cc63cb833106820cd419d8d7a8f572a4c90c921b0a3d1e5e1988797066e0cbc6c547979afe0cf47a7478d871a0b74044433f84fa0c0219cd14905cd0cc619f833906620ccc6c743399b120ce47bd4299853228ac3fb472785ba1c9a3aec2dd22e2443239dc8850e7506ae10d81ab29d1083e26c81790b663dac7c2820f1dc91cee26c8f828e4f45c42d640038006169a382c2dd0a8644320f9c1f316d91c0628d85a68df3022418d433f9eaa3d3419f8d7c8d031a0432d46e1aa8a3c8a365c6450a2a062a364d17105cd1ad637290f88d63228c2dd880c8d3b3d546c78a93066654b47bd468399120f9a2c4c31300e914362c48b270642143203ccd8f00f237f22a3c547218116ce6238b3518a116568398c6481131a7404445899b0e35bc2ca8d908a3f4864909450d9ee63d842ca8efa899f0f9c0bc41998332348a24fc64105cd06660cc8d1488cf1e543b782ef0a3e18c48c9438b8cb211ac065838a849f115c23184530952093c21b8c0e884732f425089488833317c6988aa308fa327a20ac6b11906126c64643d18b1224d21dfc94b094232fa1cec45d10f90a8641884ad05410e661cc84ad093e232a1ccc8c70942297a1c4c38911c6127446f43898956128457d438591de12ac5834383916e127445943659a16127466742cf97e212745f0425f92d203dc684424d93a612b445c424b92be128467f4227917212844f641a984aa1d4a0b0c35d21a104563258398809b192c22d90f8801300243e68009044e002401f89031742057c253829f022a03245d4804d02c22e0423081a90e0a26d405f8baf23a223643ce41a98012092c02641619742032407e83bf171a192c5af86610f4a2edc3b284f5079e518201fc0090f9a00241138009174204540d48b8d1fda2e04230873b007e2ed45d4804d04960584a7e424b830226d20d4c00903522dc45d081150192192c22d86610f3a1dac125866f0e76126c0578b9716be449417482ff01022ea2125c0091742116c064864b0cc21e7c0d48b71007e2ed408a824d049628c409285bb169a199c0b086988497014c1a5824a849b00245d0845b0192192c330879d03522dc408a8ba9009a0934518812507062d32126c05310b6092e3e48b808353002401f8bb51742045406481a9171a3fb45c081ef1752089e4da8185157506a61e585b9094a0324325845b033f19843d187a50d3e1d9408dc60d01bf0b4427a404d80122aea01fc0090d122eda004c0df023600fc004868b035100fe12580df009a198c064825f00121a2c0c3831727921e143c7879d033e092c08d80c9007e02fc075c9a508c626a201fc03f01d6118c43140eb944e07fc5bf403f9706118c5b0400984be092c06f8115044e11ac026816d030e02b40c280eb025e002401f84031912094c45f419f833e515a125c68d01bd089e08d80c904be092c12682270eba0b3c25587c7115a23cc33080bf0f461ddc40042cf84be013408d83d0849b092c12f811b009a061409c88ad095626a2125c04d04be092c3648227062e1d7406481851356269422e866321f1092e12f81870099089e12f804d01be04540b680ad030a04a4097914d2aad046e02680df0cc60454064811b0e02097c42d818706ca1f4c4228227030a1e143c7824b21f226ac22e89a48497192c5c8951b16ce1a243d64227870a23d424f88fa82373fb43ef404d81be045408d825f070e092c235804d16fa1a0c25484ab097e431c5b688ff28b205b40568389025d013606f825f02360454125868b070e01340d4c41517090136235816d015a04bc026872700120a02026c16d015a04bc235868b049a0604346804d059e4ddc25f90c70802108c15b850505ba40c494b81a90be207e40fd82268497037c08d824b0d160e7420ac4ab120d0e7612f811501be) (q (ReplayFast.packedGroup 6 0x124067827d07ce20b40a4801c82a70124067827d07ce20b40df81790293061418040cf83020524347804908f211dc059949d07fe096c06782db02ae50dc31e8451152e054c02c8177025d052634780612a660542067c149019e0a1c0974151807e0122072c0e504460862072c5f90b2e06b2030c04900c202b40c282d7077603940a883e91f9200bc07940e588a6012403091410302061416b949d063603940e081cb975a0fe45c282ef28460c9a0e0c5810c2a0662072c4530f8e0c6c5d68b8505de0c9c39b862501c9066646086e081cb1f1c18d8bad0e36119a030c18100920b5ca4e8061030a477c07284710cb6054401f85d507cd05c637d86330c121fa2072c04900c2477c0c282d7293a195423c80e50c2a054618d810582f206fc00e40e5877617e42f8806f06ce033c824844880c3012431e80610e5a0b5ca4e83bb056e32a441680e181c20f9c1f4861101321eaa070c179003a1aec0e0406180c2012435b8259280d018602482d7293a11c431e804905c61144a538149019e01a495e404983020184188804905aa009a069d36527b101261888061039620fc129804901c2039443180d3080a124408280f102a217cc004416999b64b6c66c4151a07e49c414740f1805e05c4078410580920c440e5825301ca218c20284f881cb20fc0e582530622012407080610d1a06147f4818100de01c40b4904710ca05442f9851b07260e542a084ff05b214f407286af063503963cc823481c311ac863832910c501261888061039620fc7fa81851fd2060412980e5069e01bc03480712976411c082833d02a217cc2b584dd037e0004070851b04a60abc0f5863b11660fb418d8049033208d20f5c2af127e157c1d985b30a9a400c2b8879d1aca3ca46fe870d151e07ac3c243b39dba0b44793434f84a6218c202849109c201cc1e085f302a10cf607281cb107e3fa4237432399b653f466742298cc208dc3ce873d0ece336c2dd8a7881cb072c41f8ff504a601840c082290c720c8c072802f0652218c8ed807500120cbe0ec921e864720fc0e5818100c208a4201831104a60c8c19488630922110c078936921620e4a194d4bb0efd0c8e18881cb03020184114863929a60ba4323840304a6494c2298435064612444314323839620fc1298501062201847fa80a9030a3fa40c0806f112604140a885f3063a159443d431d927e1ecc330879d0ed61cf42078ccf0b7e148c2848a72862301840e5818104a60d7c1ae815100de218a114c25323be40a4013406180c21a34114423d8cca32fa114c83f03960184114825321820b7c16e82e1047a196c2a585a500110a6e19a9521038508f686388632a3200ea11bc8b921f108a6030868d045108d676f82d11e5108a641f81cb030a3fa418080611fea08a418d8253046a1eac017801d2a320fac43183af076651a200ec01d06520c747a783231e8908d607284ff011108a60e581bf0aca20fc0c28fe9060201840c08ff504a6161434882290636151ca8c886325d210140b88fb9202a12440399030845302a422987c704520c6c47a83170ba644bc31788f5062e464c31288b88453210c35588c716f907f627e830d05e23f8c20741f38c6e55b41a78c7680c320fc0e581851fd21a3c0c0805b1fea02a412981fd0a0210f411482dd2182191c32d8439088a0c4411a806116c60c0411b81f326560c042cd8aa5061a08f43168d4d24224e5c64c423d8f0a44bc3ce9003167507ce2318aa503e6286c2b88c9283e707cc7aa42378b36210c2f0932b090635943794235838603c411e917524cd08a621e81cb107e06147f483011fea08a4072806116c64cac00e406183963fd441f80d7005e039434781fd0302094c635833d07d2218c32d8073074e054200ec061003908a621e81cb107e094c34781fd0a0206147f483010b363fd40548181038608a411b823d02a20cbc3d58021118a08bc33a87b116a61bd43a18235055e0a6c298871f057908d6010851b1ff644bc31b83f105ce0d9c11a432f8a3608a4180859b0152114c23794d306ce0d8c1f4861701120cbc3808021118a08bc0e28ffb1f520fd4527443d839620fc129868f03fa06147f48ff5030206fc21e82e105ba430432d8439088a03c416481510c1e16922f0c8f30b7a16fc52e443d96c60c0421e861b02f110f62b2859b0152114c197843d16c508be1178c150b82294a21ec8f5081e1d0c3d29456865f210c5a9880116ca2df45bf843d04c507f67f481810d221604237832503fa0b74189953302a201ac1f4893083fb157438e800103fa31ac97443258baa17840a8406180c23d341928f42863b0cbc18e8f6691eb0bbc1758b6c90032d941768b7c8f970d9c173459994f2336c63a8599197d151e0df854702f115ae400814b0f95072e0c081ca838307040b241cb8ad61a340e548f394e2170463641cb83960024184c35f0611237e1af85170145072e0c28bad107e15ac1c386ab0395220e34c93391f7e1db49708882839720fc2b583870602237c3e383bd0636238c0e548efa2be4eb20e5c4670cce072c6a648e388c62e1246fc56b107e11b4355883f0ad60c6c23684530f8e0ef423386670c4a072c19348dd85d2236e1a3802691b31a643b68fbf228a490a45fc3672ac515ae34780090ad60d7c445c51b10cd15ae1de88bf030a1a3c004888b0b36) (ReplayFast.packedGroup 6 0x29e214dd11f03ea0674a708ac5227d092602485b70b7e03dc54641ad884612ac24e895883330adc25584a114d9065e12883a6810b09440e3406385d20212021c01d0d16002400e824900c60c243e381ad00860cf40cc819711d21cdc34c876d228a1d220ccc33d03321cdc379419788a6199c0cb833324b20b74868404380860072143c287077a0cfa143c29b06520a1a19fc33d0d7a43e43248bb129fa2e9a19ec33d175615b45d3433d8ae61f0a192c3bd001219a433386250cd60c64192847b066646445a5433b867616dc2df8a44867728fc2dd8bfe8667156c22b846117d1065e33286670c4a20345ee832517a2065c5f741998cce0662169c7c70dca166c0cc86670f0a1e7424c86611f9e1b343ac87c507964aea0ccc32511e1018e004824905a6018c059819904b5018e0048249003a010c03143179a3216ec5484063801209241de82d306320cc405880fd298a0c6c00286e51f1a0ba433083170f3a0c9c337806286630c641de883d10b20ca43c2879d063620e441a8465264d0ca62db829a864b495440143198cca199c5a3431785361ed487c431197ee4f3c48942d38012092428d836701450b1e32886348087193c2f190dd05ba010a15ec56903dd0ade464849d11950a6e51785bb17550a1e2df8a32835b06b424486b30df607bc3f4428397ae2fe45f38803032d018e2db806314650a061bd8f9484930074344824884fb1a2400e424984a60074124914128123fd4054813d038e32a413e8281050620f43d6829d0df10a0e28d864f0bc6430498c81b30ab10a06a04883d04a6071c65494fd106d09f609e886e84930c5c00e824904fa0a047f488588503094c140427d84a6071c7fa80a905460a3c0e2829101ea09f47f4828717462e3c4828b8325460a0c369428784a6071c143849929f90a1e1298a2f17122df43c482830de109f641e883727d653f2124c31704a600741248fe904fa0a0649f859b074e19dc2f9427d803a094c0e38fe9093209f4a7e8781174628cc5c185bf0d5a48da13ec49904a62e7451788ff17562e245be822d02be0fcc58d870905a50966024815f0251092642c8837107a1f7444a85b7106a1ffc0af918f0e0e514a122c809094e1f62117cc990b822a7a0e9cc6903a61a6411784d70bc108fe7e981dd021108f60f985e083bb01bc0ee957e8267170c099422385e22b3c11f42179932342c54f829d083d08060318a7283a713ac10c41cb853a1e420b3c167122d06c624e895a835b1b1c2b986b282ef18bc205823c82cf24340d887f482af3b0476a83331ad5054616e888a826f213c09b8856825f114c85f93ea825316fc2db8a9481c30b5c28d80e0823f1134422880e8203027484540e58c4a1b7a060c8ef0a4d02168de80251fb50166a5b84ec809316dc2df88d28067564c818401d803a1a34019403f82520472019c049007e0404060804900b23fd428d8253228200740b381850302502408f85850636001407285f3010a00cc0dd941b02ed02160c2830104a614040e182170109040602c8253009245040c281812812047c2c2831b000a196c23a853301ca40a47aa85f31151030602c825300923fd408f9141003a059c0c281812812161418d800501ca17cc180883701820b1c7624085830206b4122806d013e0cec14d405982a2012402c825b016606140c0811f0636238c0e54059823e007402481d302020604056816d010a0c24097824900b202340ab41018092047c320819906ce06044188259030a074c18c858500c2039419f8b11020245b494181c283a7012431e8643003a074c0ccc2590302059608e8831286e04a602c806902190396072811f823e2e44024812904a645040c294090636229c43b8307113904a600e811f009220fc0c080ad02da04bc094914d01d2023446f803e810b02b40b68084823f1a441e68655003a012432181d3023e012400e86550c860594100831510ea54c411185f704fa06140cc427d90620d7c27f9462833321d418a916109fe06620e9d0c7097e0b74996873082cb05942bf86410caa0c5405341658c86195400e80490a8605943e884bf2659059641f811f815a11ac140401d80920074129940903024504092851b023e17cc34787010b4a074c1b191df02ca196c00e8253009250248a087270302049428d811f0b4a04f41dc82dd08f211220b2c2dd0b02080438e855d08e632a46358fc9035e0af40b2413d8206101409e42198d7e18dc8d140e5819e00cc072411f803a094c02491410302049410c868f064a140408f835f0c2a185c1c9804f27b5047e00e804904a606040929409030a450423c82190d1e1764180811f283600cc1f483311059047e00e825300924504a04886d08f23fd41488555023e21f210cc60f0d1d04060468100803b1a3c00e8049030200fc0f5c5f311161c041b381db00d601bc02c81488383142429b91430a41055e03581ac8293043408e94b502550076024803f0302007416e82e101450076024801d02921a3c30a838d02ae00fa0bbceb905a23c2a0abc2db0302028a0a9c1e1243d0526024801d06be00fa070c54100e6000a067c06b00da17e2030c643093d00760308049003a45040c086410d1e219c01f401d8092033c15b814901c209f405c882d06021eac944801c81c309f4308858310da0c0418d8179006601b4070414982a6))) (q (ReplayFast.packedGroup 6 0x66454d86610f461a7c1678d291a5e2a7c0ff8d2c82a7001c06e83ff1fd2029402194f70016094428d83a1032e0f741b391cf0f8e191c330879d0ed6018c08f87f10cc21e743b5852705d20ce208fd191113903760038043014a037408f800b1536086415194f705ce092208fd4f7001609441a2811f02a6146c8e74153a70619843d1869f0f3a1dac42a866f0a4e04cc8a2850702a61b3c1cc828107a1047e005811f05450376021800729ee0294005825103722a6c12c86470cc21e743b5877d048a0b3c06e4245953602c489282e90a4e03720dcc00707fa010ca7b82a4814b001c021825103723fa405241b98086194c00394f7001609440dc834504b22a6c15182490d16340448782450e5e220212cc3fd09820b9491c41b98086001c12881b88493222425087e6826704cc290421980860d1400341338ede1e8c099866083db04cc87c41b98ca6146c0aac3ff0c89001e0218251000e3ffc142804304a2001c7f880a91ffe07b4052811f001606e4392930906761e7439e821906ca05520dcc00b0a3604f453093830cc21e743d1873d0d3e09243f1821902aa1c3c17b81b90be509263b585210a4e4514316863105d2080414d835f0d1e0e341ed854084031cf42058200814b194c9db93bb055a071c05241ed84b207b402180071fe202a47ff800b0492097c15b8309041a0d9212fc0430016001c7f880a903da092412f831706460cee8e88d2886471e743be80dd9a5234bc6008a9f01ba34b218bc1ed0086065c31c81530e7d097e7ff800b04be0b9e0cc82cf8cc21e743b587cc84bf094412f8647074d097e00582510cc21e743cd876b0e8e148429391450a0e18c417491cd07ba10141b384af05ce0c0c2148cf684930924359815483db07b412cca9b06121f1a0f6c25f0086001c7f880a91ffe002c15b83090016096410682cf05ee07b48e8889683db1e74377873d0fc608b40f6889885ef29c424e8a88841b0bdc324847f041a127443842f78cc228ac3ce876b228a343424e8cd0856f0a8c14d94b90e1d0a8e12486b3101a43e432488968493092431386250c921d7c99a42498cc246443ce876b04910a6e9c2849d0952320a12fc0430ca609440038fff074e0a0c0998a9b04bd0a0e8e682e521a1097e329800b0cc21e743be825f1136225c424880b01ba226212fc6610f3a1dac1b84259801609643ce91d10cc2225c3af86ed0c4e4cd212cc76b010a092636386b322ce1d7a114d0f90333192445041338c96192443f4007800e564402140498cc243e43d1862d0cce082c3bb853917c5001e021800b000e3fd40548049026648a4348840503621c340aa82290c964fa42db8cf28267010c0038ff5009202a4005825102664d9c11f81c50a3629849c186610f3a1dac3778063033208dc3e381ad86be17cc067c541019e0ed4565419983321e240d641338086001c024840502662a6c3e3851b06be08c68859205040b0f042a041338086001c7fa80490152002c12881330cb20e2c1d3870d040a055611b83230c4a18a47fd4133a70619843ce876b00c608dc335813307a6097c8a28cd282674e0c3f286610f3a1dac8b3852709f60ba407bc35d004d018e27e878b22ce1d42024c25105ed001e021825100c6012432b81a125f2446c05f947f02aa145c08980070ac501260318043001604cc0248a9b06760ccc9c1866101ee1e72024c063026606c4031813317ea0ef4021800b0cea43e437f80490c564e0c3248231223e301c4b782a3235504ce03183bd0086002c14d93830cc21e743b58133049219ac12c83d319b6097e255896d1b7e0bbc49542598fca4e0c33087a30d3e1e7412c84ab0cd61dac1de87550e2e29e46df82b71f2a0ba41e18fda84b34e0c33087a30d3e1e741de89190cd61df43b587550e2e23546df8f9501ba0ba41e18fdb12e5092600586610f3a1e143339191180104ce54d87c702660d8431c80a280c7010c128865300c6068405f85e30a2e43042b140f78f8e1cf43a5824901ee16ec6668d0904be096207bca711512233491680f705d2236c87742498e961cf42db85bf049229dc5468259a1de2374916406380c61a2c024c3bd0086002c141833b0092474412c8d270b762a6212cc5b70b7e2a82024c7c706d62a6c2c8893f0f3a1e9439e874b0eca012418b8259288a1f8a12cc5bb14e22a2446683f5245a18dc07b815f279e121c00c84f5096604a61e791ea80931e943b2879d0e961cf4368893f025201242db85bf04b2092453b8a8d09ea1c8c877838f24590a0e49f800b05061e748e886610c4e189434c876d0a42345c6938967111a0c3a188c93f0816251465c8be32002330a141c76b0f0a18b4290880c80c7010c329868b00c604ce54d81970085018e021800b00c604cc102c3d90eb6212c0dbc649145504ce1de8043001602143ce91d10cc21bb431386990cea1db437a852117f6349c54c81b71a490216005876b0f0a18b429083ee80c7010c00580850266166c1ec875b26961e743b580631b7d04ce1de800b0266474433086270c4a192c34c8ced0eda1482099c3bd00161e743d187a50f0a1a7c3b286670c4a08148c8831117fe28fc25781330f5108163ce8785040a1894333828317fd08163ce87850cce1e943b2800b231e2f4c5fb820512250cce12883298a3629820d8c3bf095606c215bc1690f52) (q (ReplayFast.packedGroup 6 0x1d0c3148649062100b63d5800c803f166c87c400f800e003c00f94f70741007e00382510652010c001800f005a1a3400f8007001611cc65480492b2204f439d40498c1e17ca016c309001f007c0218003000e002c1288049066600b4a7b83ff00b601e4346851b02e6028426c93eb08ee01f415590a9001e4a240dd81bf0c4645c4213407d89ca0a42007c0d10212003a03cc043005a0ffc00394f70666007c001800b077a1a3415293eb035900b603e800700860ccc016801f00f2000a03ec00700860ccc00f8533005a3fd405493830006002c346813d18d219843ce879f0ed61cf40bb823d03a614848a28631040101e62998ff501524e0c005868d0b36110440887eb046d00b600181f30092007c2c88007001617f4016853308ea01f40e193db011a01ac03c407d803e000c003800b008607cc23a853302a206fcac8868d0a3607f40f58bf518d218440b78179051100b60de81bb005901e60ed807c8093007c0218003000e002c12881af03660124a7b83ff01061a340b9851b239e01e4050c0a507ba0d9c3b185d909c1020e0218049000e007c005825100060ca494181b3035e1a34a7b8173018201e626c88851161012600081b3000e007c005825106520c04016c53308ea1a7409b8f54803f001c1a2801f0086001c19993831ffe000c2c8800b06123fd4346835f0152146c2f9832f0bb200b42b0807f00ea13840179469127e45c4157846f0cc20c743ce82e90e7a05e43b3885e805b0dac0d781b3000245c4157846f1eee363c7b68f290746020c1a887290d4a01e401680250669007e0038333068a001c7ff804304a2000c00f80490ac202842ec824326aa00bc30781c28143146c2b080a50e02169408481d905ae477c16e8363052201d49aa84e304ce00bc3469493038611bc30d820e8093007c0038fff00b6000c2c8800b0bfa01242ed81db0d1a183c30b82af08de01f2024c0071ffe0ef40bd80a900864e0c001800b014a2fd43468134803f05ec05480432706001c7ff805b0016000c0d781b30002012400f868d0c2a166c0508335055e2314010816e81433ffc2cd85d901524e0c005845301c61984050879d0916090c39e958102ee05bc27e88430d2e0c320fec4050f9507a61559580803f146c00081b3035e06747ff80030016094405287010c46169434683c3068e477c2cd82650522007c22986610f3a1cf40bb823d21f207f44214049832205ec05480071ffe010c001800b077a4a0c38085c30d1a0304024417b9fe2001a03ecee71bfa3c04794807d02f607a437541f385ae222a007c4d9001d06b65fa939b02df4e0c87c958d045d04d62cd82af0cc204d487c4049a706166c15780490cc204d62f086a103e5039e56294e1092503061b3843a814b146c1bf40438d12000a003c27d0007010c1288003014a010c00180c1000e196412880e1a0520fec11240c181c22a6c003816f0086000ca7b844108a60ffc15c80e7044a0ba412282490181039e070800307fe001c229804305722a6c0d6816f29ee1104005913705d2091406087690ed61dec3c78419114a1b9c4538135267103860d6800702de010c00194f70882114c00583ff01c20ae43e380e704620ba4122825f8a4e09263b687ae848b0e7442b423180060ffc112800681cf53dc22982b904a2146c322800b226e0f741b382d52976125c2c2823104e600040738d5700420cac699423185161fda073c265051e071480686e301ce1b9a070c3ff01c208962298410835b010c001800708a609443298197a0524c720a9c1550ca60b6c170815327d905be02183450007001c02182510006195c0d0816f0e9a4fb20b7c1a104a220cc0b787988007010c0058007032e06b40018a9b043222848a2876b114a2044453878f03fd0866342885682c71bdc0b14217a6724cd40dcc509113d058e0b188a0835b010c003845304a206b432c80cb218236b20d6c007032e1e620ccc84108ae118c61c41978006010c9db81970006001c0cc8043000e0944329845314c2430499184c710d9066611288730856201c39787ce832f010c003865304a2002c81490c102a620cc0b7c68b055d053e32982b3209d000e003804300160944001816f029e010c128800b000e000c0b78fff0a3629840cb9367038a06b43c3885d0b32115c67b8c7d19c2201467e41978006146c02182510016001c0b7840506ce08c400380431ffe0944001851b14c21e1c005816f0e2e000c003804304a2002c0b7851b14c21f1c0cc86990cea1db437a8861032e1f7a0ccc62d10ba218429087730dea065c1b68cfc832f08b43c48531038a1fda0b7c653055a49a481490c102a5000e003804304a2065c001814f865232ba001c04304a20ca410b819900863ffc0cb80070612053c229800b0a36000c0378073033a52c427181b9078614142c2816e842f3fc402141b983620ef45fa87c710ba1a643b691450372216c66941b98f0a1e3c7ca88608333010c7ff88be832f010c128865301b9054e22980010366147c00640dd8a36477c031c5a50b5617ac0ed4007808609440038063014b195c0d080bf0a2e0d141b940638086001ca7b800b04a2029406e8153047e4d9c28d83a1038a473c9c186610f3a1dac3778063032e1b3c3c48398832f19843cf87c721f2464433282171a11054e06e80071fd20294021800b02a6) (ReplayFast.packedGroup 6 0x5c40128003030a04dc23d81870fde03f449f89b10b6e268c33386990f3e05da09bc0030d16269c09b818502e2061c4d18667136626c430f831a830b0a5c14f88ae830316e43de41718012000c0b889b682f728cc2e08b7282e30094110800302f605c4091417b80060ef434589770b76268c33386990f3e05c40bbc9b3159a4c9a0b8c68b004a03f4198800305fa1e5a0b1c5e302c606ac5684025804a0024327800302df145c2f185a7043655620b1c7050b1d0546001858e804b009400441378e220932012c689004904264d489af134e0af44d9402582121a2c24c86e500060094084868b030e27e409b86bd0cc21e7445681511361054e1b09113092a18fc33d920482a30eb44db41378006268a084c109023f0ff41524109823e042209ac9ab136e269c1e5834c826716f43de411f8d16000c4d786e5135a22b44d589b30936057c22d84b10ad2460a084c025030e000c4d84025804a0386001818a804b002400180250d12190407040258d12009409983bd0d16047a012c133004a1a2c12d86890152000c004851302120d840514109877a166c08489ab1f1226a44d186670411030606089850b82275a099c25b0162045600187ee804b1a24345825b0152000c099813513f2045449f83bd0f8e009424c86b4826b000c004851301c3038403141338d16096c058833104b61a2c058800308ee00dc2c6882d0d0605fc3ae8008825f126c45b41238706128425589da823f0b4c08ac003064a3e241434109936e041e2dd85b91449038e1ff946e81c316348dd40cd8aca42dc06440c18b7616e44bc40bf80061632050c0d904b5024e2dd81ca810747541c9407d8ca619b203cd1df07290196177800c80b32b14a20812a80ab0224006404587920dba012c62d0049010e16b908e804b1994333862f101a2f441118bdc803f18e433b85a4803b0bf405b40038302000a007c4d32909001e1b185e90b49000e0c28003000e160405f8689003a195c0d094f0800f000c0038251001e00940ee80430cb2478493f90290552007c03f838c803f010c0038659004a094400791e100064ffc11f90c720521a240058c95003e3fa487e812f095e011431284e6803f003c64a8007004a010c32c8ff504a243048f0840300061a24005823f016e431c0fa953d0b3606cc22982f50e1a007c441939c8087003c0038251004a0774001868900861a349ff823f06ba101402c84908087000c3468042808b325402287f109fa047a022c6610f3a1dac2938a2b228a4902021c003000e003c0128689008653dc7f483ff192a4e0c00580c108ee020c3308411023e1e7417484fd28220ac2021c00f004a000c9ff800700060094344800f1fea02a4005868d192a4e0c2cd82af012613f411b4025801e001c001804500ca010ca7b865904a2015401282f9020d015634494f70cb2094417c839700aa12140d9947f04d9010e001868d000e019432c8003008a09440218fff080611e41f180790c360334944928b00fd010e00380432b2101e68f0848e80870194003804300f90196001868d008a019403c808588ee0e9203cc007068a019600180650d1a0aba032c0030d1a019400780070016010c9c186610f3a1cf47f880a9010a19bc36b80792ada34b42da8a7e810b002c9c186610f3a02843598381010902869c182ce80cb000c346800f000e002c23780e100ca1b5c050879d0f361cf43a380e302124b546964109801e0194071800704a2194c0ef90c1021216d453f8a99022a0c142c98ef88213094432990c10016349467786490ce20fcc2168f6d017a06cc13840e38cde16c42df92cb150103860038fff001e002c001868918164e0c3e940a18cc24744314864b19ea3394656861919d901e62d885bf154d0116007800704a2000c64a807929ee0ef402280a10cb21a340708345181653dc005896504510286050800700f2114c1a2800f29ee09141de8c9500160ffc20888a305d2097a060c34527d5028602293830142003c605800700f253dc1de8c95001643e4060834701c6555436240e3a70628ac09140c1a70619843ce877d0ed60ef464a8c0b21f21de4091850b0b3a1b64a138bd9039229a2050c00700f2003c0228c0b29ee32540058299070e020e9c48a2b0cfd0116003807904a2194c0228453032d01160038079008a0d1400794f704422fcc34583bd192a002c04186c50cfe06dc20a4045800e09443298079001602840a9800704a2003c05085570ca601e4a7b83bd0016016c0d98259008a32540f686c50266142c0dc40a1800e0d1403cc0430e56001c128800f008601e40508fff1fe202a40718c0b192a042406082191ffe002c0b1410981c6302c64a800b09d6324410b40e39816325400580e3010605c435940e38016325464880c1041a1c3a060d1cd05ca431a050c00700f2003c0218c0b192a002c1de807d0142114c06084370016030405080e311060862071c24f0fc10306050859b042e13aa050c0830f82136c0db84fa80fb07d40ce807c80f3010c0078007001601e47ff85332706302c64a80a101261aca050d383192a43e439f80938cc21e7439e876b1456451467a8c9b0126334203cc0430f32001c007804327060ef40058078810743e43138649266a225a03ec65904a2447c06594e114c2100c170845080f3302c64a871721f101263d890f90daa))))) (q (q (q (ReplayFast.packedGroup 6 0x2762067c5b90b76283205fc97d13a2153c45a40b7a7ba469a02fc361240a01742a083c100e2017a04ec361019e481202bc2130f09015666d8a7918ea11f4616403f94d2327c0ff8ca2806f003c00189e508ae27aa018c00f00061fea012c4632459007600780031371003e00e8251006e003c01283cd0ca60ab47ff84b4804b00dc012800f003a194c018825120521ce4a0b4031803a003c1288869001e0074203868b006e0094344801d001e14b47ff865304a2000c01880a9016611cc654830b20520fc41848739218207845f9855700020e341ca9593009e03447db803f00aa12343c98ffb0fe501566b68ef31df2391477f83210f4d00fe30185af0d6100c601b801d0d160094344800f0ca63ffc12880d72052564c39c838c804b00740078057004900b61f38334804b1a24012868b003a00dc7ff865304a2000c0c3802d08e640a42c790c100060552016c01d29ee00da012c01d004a003c00180b70315009600e800f04a221a4344801d04a2194c01b802d0d163ffc6548473001e000c01280a9061640a41f890c10aae03740008a6517e631a41f3817905123fec4df402d816600fa007c01d0ca60944001800f055a4ee48c6826c801f1a2400e80371ffe000c3298251005a1014141852f001e0342016c037004a02cc34580d5003a194c12890290006161c7ff80bf218218fc29786e9021a06d4018909308f200b2018c003029204ac04e803100a904362398d830059035e08693e281ab007401b8fff030e194c12880030aa21b2c2ab817d01a204d203cd02900f102fe00e80371ffe194c128800314c240a4092403f807e50da01bc01d0ca6000c01b82ad0d464ee493484072319028600194fe806f1a2400e8251014221a4050801d080e00da05bc251042100de050801d0ca6094405b8187017e035400090c1205200b400e80371fe202c40b740d5803a194c1ef40bf82a202de00e82510142194c00180bf016e062a05fc0bf0002007405081a32506000c01b82510ca647a429f85450c8a0fc41a28ff101520b6439c83ab0d16009c23782af127e2fcc1de8a6507ce3fec0bc89be817f028400e8251006e194c136800300fa43040c5906715a102de28886788143007401b800329fe007401b865304a2000c05b80bf0b0e403c0008da120524304050802c817f02dc00e8251006e01f43298003201e069ca3980730d0e14546d38734816f007401b865304a2000c138802501b2035c05b8587218240a401640b7803a194c128803704e2009406a80d90162000c0c382410d1602fc25e80dd019208d201bc689006e007405b8251022a049cac84115a7724eec156865304a2000c8c6827526264734266927b043e167c2d084cb0be900de05b8037003a015e12888688097145c2f190cc806f00741288703000600dc8c680b7003a194c12883fb0d16012c0d3900f21da01ac3448215000204540c380570b0e00347db90290f190456001818b003a02dc1288515239d00de34480b7003a194c128800302c607940c3826d0b0e27e438191cf0d16146c80282e5218240a401b800d0cfa143408a4163816e0074329825100061c0c1fd86ca82ab00dc01640b7804a02dc00e802504a245ac00e865304a2055400e80030acd05062f194e8826b094400193ed0326069a092c0370b1607340b1404b8006012a08ac1730fae3a7c751907b2086081a025d04b28e500967f8801d804a094c00e91410229007600e8651004a094c0928401099a012c14a81351fea4304223413584a6529c8608450824b009412982a700970094025801d0ca20094129800308061b2a07dc5172ab103ae17d8026803b0074004401f86c2007a00ec135003a03ac004802504a6000c1d480fb02821a0428d91df00b903ae070801d8d12000c012801d030e104c0b8868b024a03ac001858d191105c60018025003a061c209817101d63e820b8c02504a600740b880030166061c345812502ee53a4847867723bd05de0e28c6901521b942d1817681d7144c32785e32ab10076344801c8183000c448401d804a094c153804b003a009412982a701d6000c4488024803b00740c380c0803b000c0128171003a061c12982a7047e168c372868b074224fc0e280a902ef12f4330879d0dde1cf40bb878913c627c447289f682c70034157846f0d3905460c38150803b00940b1801d075200220b1c01d0006062c060c689018103ae129823e8183000c012841304a608fc0b18714803b0074012825300960a9a00ec689003a00940b88253054e02c405486e5038a000c09180c10f3a168c075866081830304377873d02ee0a743c488bb03e105de4be956d12f505c67fa8024803b1a240128253054e0074025c1d70011007601280031fea094c153818b047e000c2c6801d009505be345846e82cb17ac2f48074804b0024012813587ba042633d80a4815b02b463985c114ed02b62dd85b914b900963448025022a02b4004810904b602b41798830808f363c0238dfc8213002400181090c9e05ba084c68b022a00940018165026a04244d841359fda000c4fc89af026a26b20b2c009004a0454056818702ca4502099c133030227ea012c689004903f664e85bd1a4d009607e80250006002428b85e302ee43340b8800882ef178c10d898082e3178c32894e9221a04de16e956681fb000c4db868b0012) (ReplayFast.packedGroup 6 0xacc2c441ad8226160400180b7037603b405781210cae06842c080030016147428c94c505aa0ba405385270ede1e8c968814b84921032090c0af119d044e28e85850d1a000c089800b0242214c0a4823503fe06b40a54121822611bc0018149001608d4089851d0b0a08ec001814901da002c0df823304aa307c090910e846b19cc337866b032508ce42981ff04da079c25d411381da14742c2868d015e1a24089817b800602dc0a4800b14562cf2089c51b0c1e169416b94c48223044c07d40ed800603b40888581105216dc85d8003102e208441580030fb6129c0bd800b110e05149499295260a0134a864111800603b428e81510b0903b6001800b048a044432b8581034203b4139868b01ce09d4036c27d071201b43a982a9254d01b6001800b04fa0e24073823323aa01b411a825506b2123a13ec85325a21e7413c827d256e05ca13ed2a9237e4aba11ac00b10a64b443ce929305764a54a2e823507121e1413cc5b1002109d607d85e70bca08ca073c00b10a64b443ce873d00de1584063929304d60dd4073822307121e142db821115c508ce8ea80750466014465d42738006214c00582c103fe09c413640ed848a000c429811108de002c2c0825f04e609d428e85810342195c001800b037e02ec131851901e603b4953826105924c2c8749525014e0b541cb42758222002c00182450b02097c0d0865701f617942f3846f037e02ec07980ed06be4c2c874839284e70444443800b000609142c0825f028a214c131425f8896214c12f81ff04e34aa413c92c8822314742c2868d0221052eab080108223000c12288530a3a1614344844b0292002c330879d0e7a04441a440ed818e03b40a5826a84db214c0ff85bd29f509161228581044a0994347826788da0e92132c68b110e000c0a2929525261474006800b016e1d4c94793a121f2192c5858b13111a2382131c003252614743a9928f274253ea112c003001606ec131826508da000c00583ff082248a4174929311460a841124265a586097a131c0030016221c949868b04bf06ec9a480b729f5091628e85850d1a09140018149016e000c005825b94560934008425985f217cc1af86c884a70ffc21082f90be60d7c8b88060849f0b24a20424d83a60be41af81f90729092615a84b8848b14742c280030d1a002c3448241816e4d240a486610f3a1dac11e823f8b7a2bda11ed4fb228a4cba11bcb2916261f2458241f782921eec330879d0ed645143ea41938f76064a0dcd145160103160a4800b0f7619843d287650f461a7c3ce873d0ed603140dc81e7228a2bc20dcc1b515ce07dc0dc4235a66201d20afc44b0f7616c42db8b13165223b40088b051faa057c17484f5225a0f0c7ed8b1e84630ab4934422fa28a4cbc3ad94fa83d7000c160800b258607ac57b4229903620640f78820844f0b040a487bb10f253ea07ec51d0a46149c28485b701f908967df82238cca2c82102c2050b4904261b090fd02121a3a0a9c10302a508869b6932115f9087e1fe84d1288d086e1d7930a840316143c641ed89be41241ad41b9836a23ac57340c596162bf40628aec82c706e465140658402327a00ec01d0aee1b7400e851d0aee0d2200ec51d0432003c10d8ab503da00740328219043614740b14215aa8e47420b1c00f042a2ad440980090d2a2ac432586610f4a1d940b183fd0d12442c55e831b095e402a0b1cab1156644b40af88d680cb08640078aaf001201940b183a9157247443ce876b22ce51520b1c219001e086c55a84a30a3a4dcc0b140658432003c10d8ab5155e128c28e9293043e2af42db8064843f1a2410c4163940e16fc032c06502c5086e34582199372000c55f421782ca0d6a10ac8d7094e2ad2088cb0725962c5204dc36100ba044431f809a825f089c253812e8427084c24d84a112c5084e68184a712b1084658f80251609083e14f82971231083612180a4840334740f78cd4804b0bbc012401d803a0802105c66513e503060608253054d08065568d1111ae12b4004820111862ad40f88aaa84130a7c47342078d162cca100c29f1a6907fe5738ad303c22ba20f9c04d132507ae2de8b07162e07aa0f8c46501c907b6232800c81cb16f413182ed01c907ae178816283c30bbc0d541df81320faa0d6c51d035907767f685d683b319ac10540078a36001a0e9c51b243d073617f85c6814f029c2c741cb8b7246ca0e4c5110aa50386070818e838b16c422741c380e621420dac1b515e906ee2de87be837334840f78cd8836f0ba4a6241b5965207bc58241af95e20bc458041ad85e20bb442f41ab88c64fba0d3c2fd226d0696254846305d6058a0c2c1852245065e7ea922d161100fe01f8ca483271d1487c4185825a0606159819d28bd05f6a0790f90d464a4a0bdc45d103905be3298255055a09bc0b786a682ef4b0c0b941698cc605a20b9d29121f105c60b8845d0db505c657484ad11c105be12a8515098105a667d845d18c502d68c380b482c7015c3ce86610c4a4f1a02bc73d00ad05569548463255d0546344882a8293192c3248b0e826b05a42318594824f032c23580ee824b0b8c2d241158d1a1632086ca650dfa1e12083c2fd082103ce079958501d103761e68643062a114205ac0b52351035e083817a81ab033c58f81a515e9033e0678a1d0b822bd2068c9bf08ba)) (q (ReplayFast.packedGroup 6 0x1a403286610f3a1dac04d40698e160f9c28e83010196106c0058181001a01647aa8e651e9e01a40478f59229604b40178088811f050c1cf9221018501a61e781b480b31474136800c80530094009865900de002c0148059018a08ec344806929a2091c0c8819d00fe188c2e1811d1672192409d900280d34a4c0058013230e00a4062844b2672004403485db0be501a600980cb0a3a461c01480c50d12016405d85f30b8601a4074802f0002090ca2f883302b20c0c59c83490c92400c3ba861280d3004c06594412222517c97181a9032200041af806902ea07b40af808e80d3047403480e4823b14741a440c58d1e004c01484c50d464a4c02c851d230e112c065800b29fa0034062811d0176055c0af815b005e0004a2f8249299e0acc131821700e9056e07482612616056a0afc2d505b2448a0adc2010019055e06584af229610bc0c2802f01d2056c2788b28823b055c3b040c58016004c8c3802900b2131435180cb1b5a02ec13182df03a654dc9ab81d5005e04b202cc013230e1c2a014c013230e002c38580290d120194330879d0ed61cf411785bd03e100a622581bb29f609c468240138026009628e818c80270524037800b004a1eec0098029018a0164515801080b308ec8db80530f761a2460f81d500b211bc79482c51e79031601480250f7601bc005851d0d124b443ce846f060205ac7aa409b8a4e45140d74029802600943dd8149001619843ce87a30d3e00a402982370b6e07dc04d912705d2480c1e1860d059653f204dc79d0ed606e2014c1bb0189004e01287bb0292002c225802900261a2413c8176802700a4012800b0d120474237801301361d4a009c00b0f7601bc26c80131f05047611f8226805300943dd8149001619843ce87a50ed61cf43b2802902be08ba014c1bb044d0096014817b004a00a43478121015e0474a33820c823b146c08e94c505ae017208ed4c505ae04740fc843a829f06ec0db4029804a1a2405780290016052405b86610f3a1dac0a741b78cc21e743b59145012e2bc20a7c1b701f9009600580b7004a4b443ce876b029e059e9058b3c829f0094005824d04810096344868f016e002c0a486610f3a1dac012816700fb087c0d4814f00fa01d4028955c82cf194c00586a304a6098a012d349037608f2011d3b300461c5c118874124461dbc325920b19f5008e6178ca70b62142c90585d1266a1dc414f8743109a0094011406f80de059c28e868d0b1d059e0fa803102cd07d60b382511fe2003c03782290cb2028488881f503463e64201844724525382114c1671fe202c47ff82510152003c037800b0452195c28c8da7049f093c13ac64b13d5093e49f84bd0cc21e7439e8230846718dcab689e684631d9c4f2416780de00540b342298a3a01bc2c5416780de14742c740fb8a3a059ca7d40a7931e265c0f7899080df029c346851d0b0a000c03780a7217611ac1bb40a780de000c00580fb0e16029c40b8821103611e417782290b0220942848fad23a108a6001881705de002c28e8585105206841e7857523821ae42e18721095e0d0c181882b26464c62053c1b3014d0396225870b00162c1c1778b3923a21e743d1873d0eee1024207853b07e202a418180f32166448a053c06f01ca029c34480fb29a208cc00181b3037e517c05d824f01e5055e39e82108227068406594cf0cb2517c06e83152a4503ee0378003230e0544347851d0b0a221c03780e5230e000c4148821102e196407d824d02ad03ee3ed929304ed0396001800b01ca08a4072806f0016029c2c0811300ca03ea0f3c0030e1601940f38b0681f7000c385800b0cc21e7439e876b0366534407d81f195a603b607680810a4619bc3188509081231ba07dc5bd012e03ea032c64900c9044e34480a681db0bbc57340a78a3a16140d0806f0196517c91780ed28fe14742c281a1299e01bc32c80dd062a3eec05340fba77a3f9ca7d40ed8342032ca2f81a1299e196406e8315099a496c98c40e581ca01bc0018fed104220640a880030a3a161441584a50016000c40b80ed03e1039603786590006002c9a481b3037e0394a68945f230e4a4c05d870b01e60b24a208689037653ea072d3490016205c410881903e24a4c118882a80df000c03790bb00de4fac07280030016205c410808510360bbc07d85810292209433085091f5903ee2518003102e002c28e85851052195c0d085752382170c3ce80fb0cc2004431486c081cb0394001806f21750396037847727d6000c005851d1032205c41081ef0456129440d84af01ca0d5444286890b0a03b6443881480df044c076851d037a0f5c28e811301da12040018853037a1a2c029800b0b0a195c0d092d100de1e7413a876b0006482c00841bd837a1a3c119c61b07a901be0378561018e016413541bd8d12194c2c28887028a055e0de83d5236e1d3c80281e30d0e01ac7db411381da000c00581130b0206ec0ab86a910a608cc13ed2d10f3a1dac00580030a4e05ae429824503fe1a5c0b54245848a09b617782ed15cd091656984a915a908ce3458156835b002c00180b725a21e749de81ff0d2e2c1a0abc1ad08de147418081130b020f9c00180b7037603b400581bd037e055c968879d0ed614842938627046a07fc0f3816b85da2b520abc1a1001a092419b810505a2055c0b582c50682) (q (ReplayFast.packedGroup 6 0xbfc1fe934502de1d4a048c6570afe182a047c5fd0116023c2dd85af002202443fe8097019d02462d7801108ca002c1e78145029219843d2876509ea002c23286610f461a7c00985bb142e0f3c2dd85fd006e0b44067954b0121023e045846500160f3c04780990c4a192404d93ab0101026e44393a70e32553a04cc46500160f3c0cf408f8116004ca10865308ca002c0478887028a4a54040408fa84211941e78b2d011e400c3d2876501bd025e07c83088123144c8869205068e4f345094081879e0204899408f8bfa00142c291331ac2351404f81470585022e2fe868e810f144c9024085845a13ba041c405291e52dc248408185a24c1203fc053037a3db4037c2dd027d01b62c280051e9d01a616b80a280cf194c0d0814b0ac501969f38b0680bf058411040598052100464884cd21a20b749a3402381a2115c4e040138046000c009851d0315006e048837d2186006a025c3fd24521d4a023c99f27ca25d201bcb13065a3e545084033964a28649f28b3680534bd4a65402582da02bc2ff843e8047004c28e818e8027008c018801280470094346801300163fc4019805d004a008c00180471ffe00a40548059080e00dc025405d801e000c13a404ba44628ac4f086370096310a02cc00f00064e0c01b9223145627840258c5b042a3182025c30705de33e40988970808f074c1af81f903aa0e4c04184ff0a06031c26a40238016004c7f880331ffe00a401280a9001e000c02580230d1a101c023404b804a1a34005801300663ffc014800f00061474023840701822fd4091820f009604cc07d404b8a3a06641d88fc0808f003c001851d270600dc330879d0ed60ec407e4029804a004c1c38030804b004c0188013005207ec7f880b11ffe02a40078003001600cc012824f06ba1884347402980263fc40588fff0152003c001806f001600cc012824f080a1d4c1ae868f03d251b42484025804a00a2019c251079a0282014c00b0026000c0078fff1fe202c42cd81630af64ce2012c013001e3fc40588fff01520944001800b0a362984127840507ba0d9c05284c31f7648ac91c4017a06a00d404c83968027005c00990ba802f005c00987ed00de177c0098821102e119400588250a12400c3ce876b004a004c40b882510421194801879d0ed6275440c800b0c92096a00bc0132176004c3f6806f001620849fc801702a220a42db8477102e0f3c7bd83e70d1e022c008850b0a424e5c1d287710c52206c3a187a0802f004c9fc800b104a14248e8879d0ed6205c00b802590360bbc2914017904a4fe48e8879d0ed6142440b91c5010a2062009c013004a032c00b846b062a36b200bc017002a005c005899700de004c012898d08ca00a44c884a3096e2674053851d1342012c1d4847b008e068c01940478016265c4c684650052264425184b7133a1474023851700965534218843304f609749724047931a00a44c889970946032c005851d09ee1a8c94983e5133a012c00080bb01dd00a64cb898d220a12bc1158695131d009600b8015002e264c325800b004a263422e802904ce264417781ab0cde0c9a014c98d08ba192c4c781bb012d009600580171326192c4cb845b131a009400b89971326004c00589a1038a021c4ce40258cc21e943b2879d131e0574166946a802f004c03781a10c9a01bc00981a1002e195ca78800b0d121a3405b92d10f3a1dac0b34017802606840379531002606840378025002e1464a6e82dd05aa505a00bc1bb002e0094354885300161a2c13e4025802e004c0d086570016009402e80290d16039c088806c8053099c012c22504e5005e0098657034201bc0f2800b002e043c05b802500a612042378047005e1a3c0a58066804b005c05b801300de002c28e83e7004a11bc1808f7b1eaa0914212805903fe0f240d640258cae06841ff80af03ba0c7c8144017802e004c132868e802f004c005822504bd004e009801700261a340098025019611ac078800b00523fb40b6868b073651942648075033a209ca2f94cf06060b7416a909b22ae16b4a0b928d023a2ce432481c1026a026a014c013004a0e2c00580b5071200a43458223023a01fc59c864900ca400c3ce876b0e7a017c108406582aa118c9838b0480530e2c05a838908d6032c00581bb0176049c00094d110664a4ca7a84c704462362012c0130d1a004c012800b0d52214c3458068804b0524009800b004a264c4c6845d0cc21e7439e814f1156099c4c882ef02610096012800b0052214c0328069a5a21e743b5873d00d101fe1778b0680bf55842db9265022e141c99786df0712017c0084069829201a4583830705de2c4c040866f259501a6571916715bd0196345801280bb0f840288239197500a61338012804b00940dd81490a3a07ac429800d00b20c9a012c1bb0292004c005846d07fe104417482d705b6149c3b7876d0f461a2c330802500ba05a496181710d31009694988a30542088c3ca4013804a00a40098069047601948db807f033a0874a2f407f8cb2023c123807f07a9023e11d91b703c617cc30a83d480cb004c0148fed00d21c2c005868900ca023c04dc6610f3a1cf43b581b70b7a03b2047c1e715a501a6009802900d2022634780cb0cb213140c0803304aa4f42019c1cf025a057c9018033282d01a600980291fda1c2c0dd806f0016) (ReplayFast.packedGroup 6 0x2ccc0028887028a13a41f79251006500165868add0b0a001459683051ece0b748a490fd1efe12c458c4025804a00a60098206804b0044010802500a601bc0de848108de00a432b81a10a32157a014c013161a2c8c56e8459000a01fc1828b2c804b004c56e8b23161a116459883cf004a0f6423780291666221c0a284e907de1edc019c00b27ad00a622c8585000a2cb47bd83052a5a3db2012c01316462b7458683cf0052012c00580248053004c5998add16460f3c0088021161a001403e8025869a2c62010c0110306006e00988228023062400d868d0036004401b80cb08d60e2c010802502da541c1cd808d03be100ca32803b008e54f2012c01b006e0044020818e8043006c0088037007a0382008c01b0d16268400d868d0022033c00d868b00b6004400d803700420094429800b25a21e8c34f802901220524583803327621c6494a90f9095200fa019c51307ba0d9c102402990a64b443ce873d044600a43c2940b108e065c17594188023006c345801100be287a008c01b006e016c010802510a6002c96887a30eee1a6c01980650072004459c8b3f162a0a4c5724033801605240198039280205ca019c00b0292088ca0090f8804b0164012402180b600dc005801b0066018c345885325a21e743d1869f019e0b049b9878500aa00840d28af680c711b41ff81068067016c01b800b00361a6c0a4826710a61a2c50f83850066017e2dd8b3e80674dcc0b990f90066088a02dc013040e006a02cc0af05fe54ea020c5150081011e9268195025501068c380cb08d602ec0938dad05aa06fc295403da30e11ac01e95372a0e05b405d403d837e322201cc51306c200e410281c324f2076a01bd0bb003500ce289809c805f199425881ca804f144c1b080628037009c00d898c804f009c00d8ada804f0104344802f0066009a017c01b004e00bc1a9804115be19245718a0b0b76205c07c8181019600dca0580210836002c3c290f90f1e114c38584f7074a44147f682fd02160da41f38ad300b612bc096803d07961b0c1db807709e6172c2e6902e804f0104005801b005e009c443857f028a4a5432f8ae319122b4c25283cb0135009e00d802f008e126c25384a3094a2b8c05b8ad3004e2b52023c01b0292002c0108ae3016e502ca168a0a805f00bc020c01b15c900ce251801b102e461c56a402f801a006e017801b16521a24595802f803601040178689133d00be0208689008e0104232800b003620a49fd802f06a603e401b929500b2017c58284a3057e1e54324869f0065017e02c882901f24a54065800b1fda0b1c287821302fa0434324878f006500de07c818103b6144c84794e905ba0b8c8dd8529224606cc0fe925b28bd00be020802f276e0104329802f055a095413780bd0036221c00584651626192c330879b0e8e1e8c34f879f008e00dc582886b060a00ca017c01b1626192c9fd8829008e002c02f929500b20afc0268b05010a00bc1a5821280bf002c232801b1626192c330879d0e7a1e7c414804700820514289875d006e11bc58284a3035655b417480a9216e06fc0318105043603ca01bd3fb006e017c06a40478026006c59886890083268402084650016011c34780b9010e2ce450f882b0c9201a412a8a61230e144c22581770b6a2cf2043c5830bbd01a6023868f00d202e4232800b010e4d249a78176810f160c64440698b06524202cc83b002101064d0868f08ca002c02380410b0602e49c1913b26e60164237844b1aca3db487c80690a26322402d90b72aea37f47bb837915e20c14574406980d20c1459c4069802216d450840598d1e011c2c18268808f004c59940418cae4e342be861d031100de3298513028a13043ae825500d207f2017c3fd074a0bfc23b81dd01ed00b6289802d0afe17ea016c50f00bd006e02389970082011c00d8821230e08842628b2a80370104335866f0ce6011c2fe801310422c8c045805908de112c110841d003615fc9d381a10bde17b41248075191200bc016401b816e002c2fe8149263e064c3d1869f006602dc0a4931f0f461a7c3bb846f00262c8c00585fd006e28541828293045a006c00840598116004c0238b2310420104042814d00b102161a5934880b3025c02c408386ba020a02cc059074a0bfc02f8453263e0ffc3d193450eee1c4c12582931a01006e289875d00720d840438f1b2506173c00d83928083011c4cb80470026002c4108041164628541a98b25165603e40c08ac703b6199c04985c30b8a53a40084041a752002c00980b716462c2c50a864b0b764c7c87c87a30cce0104595869f158e144c32987a904aa19142e1812480bf144c1ff825880b3192c3248ce4808f17f4009805900be128c252800b08ca1fb44c8898f1332143c023899280bf01643f693fd00be264c4ba89a101f20214333898a810b16ec232800b0101017e232800b0bfa011e32586610f461a7c0234059811e126c25184a5010a038404c809f00be016204fc09f26920d2c40c409f8a1e058440f4099960e027c04c9348813f143c415408580161294251818f010a4d2440c834b046a192c6334085831e1194253849b004e1a6c232800b094619bc1e78149160219843d1869f0c0a183406d85c3010a021c9f28a74804f0bfc1ff9345004e32241a3835f06ba15fc4ab90f512a902667f68818812f)))) (q (q (ReplayFast.packedGroup 6 0x4c9c008401980d6194c004801f06d616440068069005e003c3288647019a19843ce873d0e96008cab68fd5003201641a68f91078a04a2035c00f007501a632882ae80cf01c410b4065837e42da030c6652169017e23784ce80bb119401a405b801e010202ac00f00a90166007803e80ab00045cd4053801e005a006c51d0082003c01d800100a6002400e8013001a01540138fed00461a2401b83cf00b20d34252803f021200c202cc4650c9619843d287650f461a7c2db83cf0235015628e800d08ca003c00080530012128c0f782ef00aa00c4011847b007e48b43a087430ede1e9433086270d12499401b40558aee0782029c00f0ae601463448036809b0d7c1c64039801e00e2025c183002d012600e8024808f00044d3404580020c62020c001043100fe0008ab2807b16e4475403b80022ad201cc257038d00c60008aac8057000400440138062004a005c00b005500de0008abc806b00045bd402f800200bc00080030e6500ce0008aaf000626a2017c9a9094626ba014c0011361009e0008aae804b000455b402380022ac200dc01b00430004555401b80021b7200bc0011311005605980af00270004409401180022ae2005c15306c2505c01340018022002c13f800080230004008855100150046005800101420044000400b8016004c0008251002a4e3416c9150802b0004007800b000209440099151222e1594000800b0cae004c00a8017016209447ff8003030e14446d3805d004619840d8879f140a22f44c3820b0d25005e0188000801700040058fff0061002e0008013030e005c00a80a9001e000c00d800b27061744011802113ca0764330879d0e7a55b434680bf13d1008600180230ba2003c9c1858d00420ba485b8a650eae16a487c40218cc21e743d1873d0d3e103c02a401b800200540588030802f004c0008003191216343468013000200540c3801700620bec02e800b0152003c1288003055e19843ce873d003600dc2b08083127e08c200dc3bd06121d4c605893f009208cc4f085b5130d005e00180b1105e073408a8476802b3fc400040138002003c001801313f9004600180130ff10006000868b0071001625481d08003006c00b8139002a000400d8011000a00a406581c90a56005c7f68659132e26444c6868f01ba0bec25784cd131e14d44ca40158036004400280010052032c0e4852b002e3fb488e82fb0c860b549a384af131a263c09c8fed1322265c3478535098a2652008c0010052032c00b8fed0cb2006c00280250a2215f40108997132226344cf845f079e1a3c06e84af099a0c544ca94d307ea1e0a000c01b005e1444008852b000a195c0148017131a180400082fb00660cd400a83e680670d2c2374011800a265c01780290036005c2be898d004200444c783e70066264423792ec806702bca6240118036004401780050afa00844cb898d133e0f3c05b8993002e014ca0b8347279a181c4ca402f8036005c0028025283e0bec4cd8993227626341828139132e26344c783c7133e0f9c2b78f66804b006c00b800502721632010c5290035005e00b86890071005e0148005002e032c010918701761492010c01700520014234898d133e00844c785b9007203e4949800b034a2642010c005002e00a44cb899f131a0f3c22980cb003600cc32b803901ba0f342578433099a0bec0308c89132a0d1c2b2819a802f006c0198029000a00840178997131a00e400b898f07ce00949768990804b02ec01240178a220bec2958035049202ec00b80f305920984874930b07220b740bc40358346152400081790176149401a80f2807300144d0402f88de008600d8033000a0ffc4cb898d133e0f3c01081a7105e04bc4c783e70b7202dc6ae85dd24524a4c0f94021800a006c1ff899f132e00cc288845305fa14ac2b29229252600844c784a50b72264c017804d132a047c94a40218022006c1ff80330a220014014898d0d1e48a4949915105fa14ac2b28453132e267c1e78417049a00843a980d9133a04bc5f985af007212bc01d824904d60acc03a805100de553c568403b8cae151412e868680730f3c7e5403584c20402019c0290036001401980350cb2032c88e865d0c86095405d9293132e26342c68119133e14ac29283cf05f6114c4c782d50b72448c2578fcb0c4a402a01ac005003600cc4cb898d0b1a0abc237913b0072267c1e7803b242a00d47d98095040500ee0bf87ab05f60f9a01cc06b00e60fb401a817e806f4634807828e806716341344029800a1fb2012c65705aa149429495db23f500861898356803700140098998800b00440c18013004a00440c180290022060c01980050036032c009800b07ce00dc7f6830116622c8c56e8aef15fe00842dc82eb034a01b49c784e8806f00cc00d8013001600145988add04122bbc2dc81a5230e2bfa019c00500360044044800500361a5400980d307b22cc45918add079e2ccc0898b2d264e1e943b287b909e900160028183002100160098005004b1a2459940058022060c0098207000a009400983e7055e11bc00580330c961984187879d0e7a2bfc8038aee80670c046718cab18664bb463c4021808a0f2c60a400580262cc40128011004200cc1f380af0242004c56e8b23008a0014599851907ee019a019c013004a4e241f38add16622c34591804508b2) (q (ReplayFast.packedGroup 4 0x4ac027806707da0bec026403580021a2c0068689000a0114004800f007a04f4025852905aa553401a404b8002002401e868b0d12003c0068005008a014c09e90b70afe00d602880338066009c01f80370062004417583f5264e00bc3ce879f0e7a102401a8847015a0182021c00501fe00040048019008617cc0b2804f0095010e0008009000a040c07a80530d160064007803d00a200cc021806500ae0a348478347004e00fca19803080af1a2400080090d1600640e390c100bd010e814828d0085014600780208097074c1468078808b00240078d0700490016007868b001a009400c8001000a0024289800f04ae369a002c00f000a012c01e40058d161a240008009001e00ec013803f006e01141fa8461001e1c640108005061200c201ec68b001a0142019c46300b900663458018803f11544c140198066003c0068025001e193c034801f00b21e7400c8653005e00ec01e806b0b72015c468878480d7003c018403d80d600f4556406b8bfa17242b68183275500f63d1869f059600f2028c00f0049006600c801f801e014200cc6530012007c0068069005e003c327865100d601643ce87a50e7a1d2c3b2801919be1024174806d01562c32036c00d001e2c6200cc00f0c9e01a402c879d0e7a194c004801f00320ba4916803e80b3) (ReplayFast.packedGroup 3 0x9c01b801108c215b4993879d0e7a00e4005401f803e53a42e1868b0d120064007803b004e00dc00884610c92008403d81d30061007e345801900661b94157801f0aca19843ce873d00171a24345802f001e00ec01380370042008c1e790071fae0d3401882e9001600fa00fc01900661d74345846f0d12003c013803700220084011856d003d00ce00780190d12075c345803506be0d9c0194035838e0a3400780190d12075c002868b233203ac019c0330041006600c803d0056178c8868141000204da003c00f00020122002c03500020024021868b001a1a240028045001e063c025800705f64c2c026404b8a26))) (q (ReplayFast.packedGroup 2 0x1894003900b095e53ba001c03b094a000a008c05b006d003e02d801b0af200dc00280c900b6159400d857100224a6ca99400d80b6005a001c0310006011a002c00d000a0102006c00f003a0054007800d01c6004a007c025000600a2003c055007d00160158005000e0004005c01f0d161a2400780190076) (q (ReplayFast.packedGroup 1 0x16c00d800308ca00ea001c003000a001e0058040800700140068003005a004a001c00d000a0ffc0c1801100b6003c00d80d7000600ec44780810cca) (ReplayFast.packedGroup 0 0x400186890081000e00480050006001c03180128007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35842 : (runProg 6 (evenMask 217) (s35842,get4 s35842 0) p35842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h69 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u33 := (R u97 Z1659 97)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s35842 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4770 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1135 7),(R (R Z5186 u20 20) u63 63),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z5576 u63 63),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2888,Z7053,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),(R Z4872 u12 12),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1469,Z5281,Z1469,Z1469⟩,⟨Z2316,Z5726,Z2316,Z2316⟩,⟨Z3255,Z7289,Z3255,Z3255⟩⟩,⟨⟨Z629,(R Z4961 u27 27),Z629,Z629⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5377 u26 26),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2498,Z5819,Z2498,Z2498⟩,⟨Z3609,Z7683,Z3609,Z3609⟩⟩,⟨⟨(R u82 Z901 82),(R Z5066 u20 20),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1948,(R Z5469 u27 27),Z1948,Z1948⟩,⟨Z2699,Z6864,Z2699,Z2699⟩,⟨Z3806,Z7847,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4792 u12 12) u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5208 u27 27),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z5664 u100 100),Z2198,Z2198⟩,⟨(R u128 Z2924 128),Z7126,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z386,(R (R Z4897 u12 12) u63 63),Z386,Z386⟩,⟨(R u62 Z1520 62),Z5304,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2358 62),Z5747,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3337,Z7423,Z3337,Z3337⟩⟩,⟨⟨Z680,(R Z4994 u100 100),Z680,Z680⟩,⟨Z1822,(R (R Z5396 u26 26) u63 63),Z1822,Z1822⟩,⟨(R (R Z2582 u18 18) u58 58),(R Z5849 u63 63),(R (R Z2582 u18 18) u58 58),(R (R Z2582 u18 18) u58 58)⟩,⟨Z3653,Z7719,Z3653,Z3653⟩⟩,⟨⟨Z952,(R (R (R Z5087 u20 20) u26 26) u63 63),Z952,Z952⟩,⟨(R u7 Z1987 7),(R Z5490 u27 27),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2761,Z6893,Z2761,Z2761⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4814 u12 12) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1230 u96 96),Z5230,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2233,(R Z5682 u100 100),Z2233,Z2233⟩,⟨(R u121 Z2962 121),Z7201,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4922 u27 27),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R (R Z5328 u26 26) u100 100),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2429,Z5768,Z2429,Z2429⟩,⟨Z3415,Z7464,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),Z5014,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1838,(R (R Z5419 u27 27) u100 100),Z1838,Z1838⟩,⟨Z2644,Z6319,Z2644,Z2644⟩,⟨Z3712,Z7798,Z3712,Z3712⟩⟩,⟨⟨Z1015,(R (R Z5129 u20 20) u100 100),Z1015,Z1015⟩,⟨(R u71 Z2023 71),(R Z5524 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),Z6926,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4469 u100 100)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4850 u12 12),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1381,Z5261,Z1381,Z1381⟩,⟨(R u60 Z2254 60),(R Z5702 u100 100),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 (R Z3092 u58 58) 60) u64 64),Z7266,(R (R u60 (R Z3092 u58 58) 60) u64 64),(R (R u60 (R Z3092 u58 58) 60) u64 64)⟩⟩,⟨⟨Z583,(R Z4943 u26 26),Z583,Z583⟩,⟨(R u97 (R u65 Z1701 65) 97),(R (R Z5359 u26 26) u100 100),(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨Z2452,(R Z5795 u63 63),Z2452,Z2452⟩,⟨Z3500,Z7485,Z3500,Z3500⟩⟩,⟨⟨(R u32 Z778 32),Z5038,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1905,(R (R Z5451 u27 27) u100 100),Z1905,Z1905⟩,⟨Z2664,Z6683,Z2664,Z2664⟩,⟨Z3759,Z7821,Z3759,Z3759⟩⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z5153 u20 20),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2071,Z5545,Z2071,Z2071⟩,⟨Z2858,Z6988,Z2858,Z2858⟩,(R Z4741 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4777 u12 12),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),(R Z5194 u26 26),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u58 58),Z5581,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z2902 u64 64),Z7074,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4877 u12 12),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1484,Z5286,Z1484,Z1484⟩,⟨Z2332,(R Z5731 u63 63),Z2332,Z2332⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7332,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z4967 u100 100),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R Z1788 u33 33),(R Z5382 u26 26),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u57 Z2509 57),Z5825,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7701,Z3616,Z3616⟩⟩,⟨⟨(R u82 (R (R Z911 u66 66) u81 81) 82),(R (R (R Z5073 u20 20) u26 26) u27 27),(R u82 (R (R Z911 u66 66) u81 81) 82),(R u82 (R (R Z911 u66 66) u81 81) 82)⟩,⟨Z1954,(R Z5475 u27 27),Z1954,Z1954⟩,⟨(R Z2715 u100 100),Z6874,(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z3823⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4796 u12 12) u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1182,(R Z5213 u27 27),Z1182,Z1182⟩,⟨Z2210,(R Z5668 u100 100),Z2210,Z2210⟩,⟨(R u57 Z2940 57),Z7153,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z4904 u20 20),Z440,Z440⟩,⟨Z1590,(R (R Z5313 u26 26) u27 27),Z1590,Z1590⟩,⟨(R u62 Z2365 62),Z5754,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,Z7436,Z3357,Z3357⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4998 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1826,(R Z5400 u26 26),Z1826,Z1826⟩,⟨(R u82 Z2602 82),(R Z5856 u63 63),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3665,Z7728,Z3665,Z3665⟩⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R (R Z5092 u20 20) u27 27),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u7 Z1995 7),(R Z5495 u27 27),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6897,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨Z269,(R Z4820 u12 12),Z269,Z269⟩,⟨(R Z1234 u96 96),(R Z5247 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2237,(R Z5687 u100 100),Z2237,Z2237⟩,⟨(R u60 (R u57 Z3020 57) 60),Z7239,(R u60 (R u57 Z3020 57) 60),(R u60 (R u57 Z3020 57) 60)⟩⟩,⟨⟨Z526,Z4927,Z526,Z526⟩,⟨(R u32 Z1614 32),(R Z5334 u26 26),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2434,(R Z5773 u63 63),Z2434,Z2434⟩,⟨Z3427,Z7469,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),Z5018,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1873,(R Z5424 u27 27),Z1873,Z1873⟩,⟨Z2649,Z6587,Z2649,Z2649⟩,⟨Z3733,Z7804,Z3733,Z3733⟩⟩,⟨⟨Z1032,(R (R Z5134 u20 20) u100 100),Z1032,Z1032⟩,⟨Z2042,(R Z5528 u100 100),Z2042,Z2042⟩,⟨Z2829,Z6939,Z2829,Z2829⟩,(R Z4485 u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4859 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1387,(R Z5267 u63 63),Z1387,Z1387⟩,⟨Z2272,Z5709,Z2272,Z2272⟩,⟨(R u62 Z3181 62),Z7272,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4947 u26 26),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1712,(R Z5364 u26 26),Z1712,Z1712⟩,⟨Z2461,Z5799,Z2461,Z2461⟩,⟨Z3506,Z7634,Z3506,Z3506⟩⟩,⟨⟨Z791,Z5044,Z791,Z791⟩,⟨(R Z1921 u69 69),(R Z5456 u27 27),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u60 Z2668 60),Z6713,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3775,Z7826,Z3775,Z3775⟩⟩,⟨⟨Z1079,(R Z5158 u20 20),Z1079,Z1079⟩,⟨(R Z2078 u100 100),Z5552,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2865,Z7012,Z2865,Z2865⟩,(R Z4747 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4783 u12 12) u63 63),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),(R Z5199 u26 26),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5655 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2910,Z7081,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z363 71),(R Z4885 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5292,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5737 u63 63),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3317,Z7373,Z3317,Z3317⟩⟩,⟨⟨Z653,Z4972,Z653,Z653⟩,⟨(R u97 Z1802 97),(R Z5386 u26 26),(R u97 Z1802 97),(R u97 Z1802 97)⟩,⟨(R u121 Z2535 121),Z5832,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z7707,Z3635,Z3635⟩⟩,⟨⟨Z917,(R (R Z5078 u20 20) u26 26),Z917,Z917⟩,⟨(R Z1973 u118 118),(R (R Z5480 u27 27) u63 63),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2719,Z6883,Z2719,Z2719⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z4804 u12 12) u27 27),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1205 u20 20),(R Z5218 u27 27),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2217,(R Z5673 u100 100),Z2217,Z2217⟩,⟨(R u57 Z2945 57),Z7168,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z482,(R Z4910 u20 20),Z482,Z482⟩,⟨Z1595,(R (R Z5318 u26 26) u27 27),Z1595,Z1595⟩,⟨Z2402,Z5758,Z2402,Z2402⟩,⟨Z3375,Z7453,Z3375,Z3375⟩⟩,⟨⟨Z705,Z5005,Z705,Z705⟩,⟨Z1830,(R Z5405 u26 26),Z1830,Z1830⟩,⟨Z2620,(R Z5867 u63 63),Z2620,Z2620⟩,⟨Z3690,Z7772,Z3690,Z3690⟩⟩,⟨⟨(R u82 Z999 82),(R (R Z5096 u20 20) u27 27),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u71 Z2010 71),(R Z5500 u27 27),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2777 62),Z6902,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3876⟩⟩,⟨⟨⟨Z289,(R (R Z4840 u12 12) u100 100),Z289,Z289⟩,⟨(R u121 Z1265 121),(R Z5251 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,(R (R Z5692 u63 63) u100 100),Z2241,Z2241⟩,⟨(R u121 Z3056 121),Z7244,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4933,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z5339 u26 26) u63 63),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2441,Z5779,Z2441,Z2441⟩,⟨Z3452,Z7473,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),Z5029,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1894 u33 33),(R (R Z5443 u27 27) u100 100),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2656,Z6623,Z2656,Z2656⟩,⟨Z3739,Z7811,Z3739,Z3739⟩⟩,⟨⟨Z1049,(R Z5139 u20 20),Z1049,Z1049⟩,⟨Z2050,Z5534,Z2050,Z2050⟩,⟨(R Z2850 u63 63),Z6944,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4501 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4863 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1391 u92 92),Z5271,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2290 u100 100),Z5713,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u62 Z3192 62),Z7278,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4952 u27 27),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1729,(R Z5368 u26 26),Z1729,Z1729⟩,⟨(R Z2477 u64 64),Z5804,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,Z7639,Z3530,Z3530⟩⟩,⟨⟨Z802,Z5051,Z802,Z802⟩,⟨Z1928,(R Z5460 u27 27),Z1928,Z1928⟩,⟨(R u60 Z2674 60),Z6831,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3782,Z7831,Z3782,Z3782⟩⟩,⟨⟨(R Z1101 u18 18),(R Z5169 u20 20),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2083,Z5560,Z2083,Z2083⟩,⟨Z2872,Z7021,Z2872,Z2872⟩,(R (R (R Z4756 u12 12) u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4788 u12 12) u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),(R Z5203 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5659 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z2914,Z7119,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z367 71),(R Z4890 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1509 62),Z5298,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2347 u125 125),(R Z5742 u63 63),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3323,Z7378,Z3323,Z3323⟩⟩,⟨⟨Z675,(R Z4978 u63 63),Z675,Z675⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5391 u26 26),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u121 (R u97 Z2547 97) 121),Z5840,(R u121 (R u97 Z2547 97) 121),(R u121 (R u97 Z2547 97) 121)⟩,⟨Z3645,Z7713,Z3645,Z3645⟩⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R Z5082 u20 20) u26 26),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1977,(R Z5485 u27 27),Z1977,Z1977⟩,⟨Z2741,Z6888,Z2741,Z2741⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R (R Z4808 u12 12) u27 27),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1220,Z5224,Z1220,Z1220⟩,⟨Z2223,(R Z5677 u100 100),Z2223,Z2223⟩,⟨(R u121 Z2955 121),Z7195,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4914 u20 20),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R Z1602 u96 96),(R (R Z5322 u26 26) u27 27),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2425 u63 63),Z5763,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3385,Z7459,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),Z5009,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1834,(R (R Z5411 u26 26) u63 63),Z1834,Z1834⟩,⟨Z2635,Z6083,Z2635,Z2635⟩,⟨Z3696,Z7787,Z3696,Z3696⟩⟩,⟨⟨Z1006,(R (R (R Z5101 u20 20) u27 27) u63 63),Z1006,Z1006⟩,⟨(R u71 Z2018 71),(R (R Z5507 u27 27) u63 63),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2786 62),Z6911,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4845 u12 12) u100 100),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u82 Z1322 82),(R Z5255 u100 100),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2247,(R (R Z5697 u63 63) u100 100),Z2247,Z2247⟩,⟨(R u121 Z3060 121),Z7258,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z576,(R Z4938 u26 26),Z576,Z576⟩,⟨(R u97 (R u65 Z1694 65) 97),(R (R Z5355 u26 26) u100 100),(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,⟨Z2448,(R Z5785 u63 63),Z2448,Z2448⟩,⟨Z3469,Z7481,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),Z5033,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,(R (R Z5447 u27 27) u100 100),Z1899,Z1899⟩,⟨Z2660,Z6655,Z2660,Z2660⟩,⟨Z3754,Z7815,Z3754,Z3754⟩⟩,⟨⟨Z1064,(R Z5148 u20 20),Z1064,Z1064⟩,⟨Z2055,(R Z5541 u63 63),Z2055,Z2055⟩,⟨Z2854,Z6983,Z2854,Z2854⟩,(R Z4734 u12 12)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4868 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1450,(R Z5276 u63 63),Z1450,Z1450⟩,⟨(R (R Z2294 u100 100) u124 124),Z5719,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u128 Z3243 128),Z7285,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z615,(R Z4957 u27 27),Z615,Z615⟩,⟨(R u97 Z1743 97),(R Z5373 u26 26),(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨(R u128 Z2486 128),Z5811,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3550,Z7669,Z3550,Z3550⟩⟩,⟨⟨(R Z810 u96 96),(R Z5062 u20 20),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1934,(R Z5465 u27 27),Z1934,Z1934⟩,⟨(R u60 Z2683 60),Z6856,(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3799,Z7843,Z3799,Z3799⟩⟩,⟨⟨(R u82 Z1108 82),(R Z5178 u20 20),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u57 Z2095 57),Z5569,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2876,Z7030,Z2876,Z2876⟩,(R (R Z4762 u12 12) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4772 u12 12) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1137 7),(R (R Z5189 u20 20) u63 63),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u97 Z2123 97) 121),Z5577,(R u121 (R u97 Z2123 97) 121),(R u121 (R u97 Z2123 97) 121)⟩,⟨Z2897,Z7057,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z340 7),(R Z4873 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1470,Z5282,Z1470,Z1470⟩,⟨Z2318,Z5727,Z2318,Z2318⟩,⟨Z3256,Z7299,Z3256,Z3256⟩⟩,⟨⟨Z635,(R Z4962 u27 27),Z635,Z635⟩,⟨Z1765,(R Z5378 u26 26),Z1765,Z1765⟩,⟨(R u128 Z2500 128),Z5820,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3610,Z7684,Z3610,Z3610⟩⟩,⟨⟨(R u82 Z903 82),(R Z5069 u20 20),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1949,(R Z5470 u27 27),Z1949,Z1949⟩,⟨Z2705,Z6865,Z2705,Z2705⟩,⟨Z3808,Z7849,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4793 u12 12) u26 26),Z141,Z141⟩,⟨(R u71 Z1174 71),(R (R Z5210 u27 27) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R Z5665 u100 100),Z2200,Z2200⟩,⟨(R Z2927 u118 118),Z7127,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4898 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5306 u63 63),Z1553,Z1553⟩,⟨(R u62 Z2360 62),(R Z5749 u63 63),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,Z7432,Z3351,Z3351⟩⟩,⟨⟨Z683,(R Z4995 u100 100),Z683,Z683⟩,⟨Z1823,(R Z5397 u26 26),Z1823,Z1823⟩,⟨(R (R Z2584 u18 18) u58 58),(R Z5851 u63 63),(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3656,Z7723,Z3656,Z3656⟩⟩,⟨⟨Z961,(R (R Z5088 u20 20) u27 27),Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z5491 u27 27),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2764,Z6894,Z2764,Z2764⟩,Z3862⟩⟩,⟨⟨⟨Z247,(R Z4816 u12 12),Z247,Z247⟩,⟨Z1231,Z5231,Z1231,Z1231⟩,⟨Z2234,(R Z5683 u100 100),Z2234,Z2234⟩,⟨(R u121 Z2963 121),Z7227,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4923,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u32 Z1608 32),(R Z5330 u26 26),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2430,Z5769,Z2430,Z2430⟩,⟨Z3422,Z7465,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),Z5015,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1839,(R Z5420 u27 27),Z1839,Z1839⟩,⟨Z2645,Z6335,Z2645,Z2645⟩,⟨Z3713,Z7799,Z3713,Z3713⟩⟩,⟨⟨(R Z1021 u92 92),(R (R Z5130 u20 20) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2030,(R Z5525 u100 100),Z2030,Z2030⟩,⟨Z2825,Z6931,Z2825,Z2825⟩,(R Z4471 u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4852 u12 12),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨(R u60 Z2256 60),(R (R Z5704 u63 63) u100 100),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7267,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z585,(R Z4944 u26 26),Z585,Z585⟩,⟨(R u97 (R u65 Z1703 65) 97),(R (R Z5360 u26 26) u100 100),(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,⟨Z2453,Z5796,Z2453,Z2453⟩,⟨Z3501,Z7486,Z3501,Z3501⟩⟩,⟨⟨(R Z780 u12 12),Z5039,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u97 Z1909 97),(R (R (R Z5453 u27 27) u63 63) u100 100),(R u97 Z1909 97),(R u97 Z1909 97)⟩,⟨Z2665,Z6691,Z2665,Z2665⟩,⟨Z3760,Z7823,Z3760,Z3760⟩⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z5154 u20 20),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2072,Z5546,Z2072,Z2072⟩,⟨Z2862,Z6990,Z2862,Z2862⟩,(R Z4742 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4778 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1145 7),(R (R Z5196 u26 26) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u58 58),(R Z5583 u63 63),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z2903 u64 64),Z7075,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4880 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1487,Z5288,Z1487,Z1487⟩,⟨Z2334,Z5732,Z2334,Z2334⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7336,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z4968,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R Z1789 u33 33),(R Z5383 u26 26),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u57 Z2512 57),(R Z5827 u63 63),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,Z7703,Z3619,Z3619⟩⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R (R Z5074 u20 20) u26 26),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z1957,(R Z5476 u27 27),Z1957,Z1957⟩,⟨(R (R Z2716 u100 100) u124 124),Z6876,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4798 u12 12) u26 26) u63 63),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u32 Z1191 32),(R Z5214 u27 27),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2212,(R Z5669 u100 100),Z2212,Z2212⟩,⟨(R u57 Z2941 57),Z7157,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4905 u20 20) u26 26),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1591,(R (R (R Z5315 u26 26) u27 27) u100 100),Z1591,Z1591⟩,⟨(R u62 Z2367 62),Z5755,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,Z7437,Z3359,Z3359⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4999 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1827,(R (R Z5402 u26 26) u63 63),Z1827,Z1827⟩,⟨(R (R Z2607 u118 118) u122 122),Z5857,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3675,Z7729,Z3675,Z3675⟩⟩,⟨⟨(R Z968 u67 67),(R (R Z5093 u20 20) u27 27),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u7 Z1996 7),(R Z5496 u27 27),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6898,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3873⟩⟩,⟨⟨⟨Z270,(R Z4822 u12 12),Z270,Z270⟩,⟨Z1235,(R Z5248 u100 100),Z1235,Z1235⟩,⟨Z2238,(R Z5688 u100 100),Z2238,Z2238⟩,⟨(R u60 (R u57 Z3021 57) 60),Z7240,(R u60 (R u57 Z3021 57) 60),(R u60 (R u57 Z3021 57) 60)⟩⟩,⟨⟨Z529,Z4929,Z529,Z529⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5335 u26 26),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2438,Z5775,Z2438,Z2438⟩,⟨Z3428,Z7470,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z739 71),(R Z5020 u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,(R Z5425 u27 27),Z1879,Z1879⟩,⟨Z2651,Z6603,Z2651,Z2651⟩,⟨Z3735,Z7806,Z3735,Z3735⟩⟩,⟨⟨Z1038,(R (R Z5135 u20 20) u100 100),Z1038,Z1038⟩,⟨Z2044,(R Z5529 u100 100),Z2044,Z2044⟩,⟨Z2831,Z6941,Z2831,Z2831⟩,(R Z4489 u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4860 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1388 u92 92),Z5268,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2275,Z5710,Z2275,Z2275⟩,⟨(R u62 Z3182 62),Z7273,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z594,(R Z4948 u26 26),Z594,Z594⟩,⟨Z1723,(R Z5365 u26 26),Z1723,Z1723⟩,⟨Z2463,(R Z5801 u63 63),Z2463,Z2463⟩,⟨Z3519,Z7635,Z3519,Z3519⟩⟩,⟨⟨Z795,(R Z5046 u63 63),Z795,Z795⟩,⟨Z1924,(R Z5457 u27 27),Z1924,Z1924⟩,⟨Z2669,Z6789,Z2669,Z2669⟩,⟨Z3776,Z7827,Z3776,Z3776⟩⟩,⟨⟨Z1092,(R (R Z5164 u20 20) u63 63),Z1092,Z1092⟩,⟨(R Z2079 u100 100),Z5553,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2866,Z7014,Z2866,Z2866⟩,(R (R Z4750 u12 12) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z4784 u12 12) u26 26) u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1158 71),(R Z5200 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5656 u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2911,Z7107,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z364 71),(R Z4886 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5294,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5738,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3318,Z7375,Z3318,Z3318⟩⟩,⟨⟨Z654,Z4973,Z654,Z654⟩,⟨(R u97 Z1803 97),(R Z5387 u26 26),(R u97 Z1803 97),(R u97 Z1803 97)⟩,⟨(R u121 Z2538 121),(R Z5834 u63 63),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3639,Z7708,Z3639,Z3639⟩⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5079 u20 20) u26 26),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5481 u27 27),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2723,Z6884,Z2723,Z2723⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R (R Z4805 u12 12) u27 27),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1209,(R Z5219 u27 27),Z1209,Z1209⟩,⟨Z2220,(R Z5674 u100 100),Z2220,Z2220⟩,⟨(R u57 Z2946 57),Z7183,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,(R Z4911 u20 20),Z485,Z485⟩,⟨Z1597,(R (R Z5319 u26 26) u27 27),Z1597,Z1597⟩,⟨Z2403,(R Z5760 u63 63),Z2403,Z2403⟩,⟨Z3380,Z7454,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),Z5006,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1831,(R (R Z5407 u26 26) u63 63),Z1831,Z1831⟩,⟨Z2623,Z6023,Z2623,Z2623⟩,⟨Z3691,Z7774,Z3691,Z3691⟩⟩,⟨⟨(R u82 Z1000 82),(R (R Z5097 u20 20) u27 27),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u71 Z2012 71),(R (R Z5502 u27 27) u63 63),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2780 62),Z6906,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3877⟩⟩,⟨⟨⟨Z293,(R (R Z4841 u12 12) u100 100),Z293,Z293⟩,⟨(R u121 Z1268 121),(R Z5252 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z5693 u100 100),Z2242,Z2242⟩,⟨(R u121 Z3057 121),Z7246,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z4934,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5352 u26 26) u100 100),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2443,Z5780,Z2443,Z2443⟩,⟨Z3454,Z7477,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z746 71),Z5030,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1895,(R (R Z5444 u27 27) u100 100),Z1895,Z1895⟩,⟨Z2657,Z6635,Z2657,Z2657⟩,⟨Z3741,Z7812,Z3741,Z3741⟩⟩,⟨⟨Z1051,(R Z5141 u20 20),Z1051,Z1051⟩,⟨Z2052,Z5536,Z2052,Z2052⟩,⟨(R Z2851 u63 63),Z6945,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4543⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4864 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1392 u92 92),Z5272,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2291 u124 124),Z5714,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u62 Z3193 62),Z7282,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4954 u27 27) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1731,(R Z5369 u26 26),Z1731,Z1731⟩,⟨(R Z2478 u64 64),(R Z5806 u63 63),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3531,Z7663,Z3531,Z3531⟩⟩,⟨⟨(R Z807 u96 96),(R Z5053 u63 63),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1929,(R Z5461 u27 27),Z1929,Z1929⟩,⟨(R u60 Z2677 60),Z6834,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3783,Z7832,Z3783,Z3783⟩⟩,⟨⟨(R Z1102 u18 18),(R (R Z5171 u20 20) u63 63),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u57 Z2086 57),Z5562,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2873,Z7024,Z2873,Z2873⟩,(R (R Z4758 u12 12) u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4789 u12 12) u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5204 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R Z5660 u100 100),Z2189,Z2189⟩,⟨(R u128 Z2921 128),Z7120,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4891 u12 12),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1510 62),Z5299,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2351 62),Z5743,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,Z7382,Z3326,Z3326⟩⟩,⟨⟨Z676,(R Z4991 u100 100),Z676,Z676⟩,⟨Z1819,(R Z5392 u26 26),Z1819,Z1819⟩,⟨(R u121 (R u97 Z2550 97) 121),(R Z5842 u63 63),(R u121 (R u97 Z2550 97) 121),(R u121 (R u97 Z2550 97) 121)⟩,⟨Z3647,Z7714,Z3647,Z3647⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z5083 u20 20) u26 26),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1981 7),(R (R Z5487 u27 27) u63 63),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2743,Z6889,Z2743,Z2743⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4809 u12 12) u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1221,Z5225,Z1221,Z1221⟩,⟨Z2224,(R (R Z5679 u63 63) u100 100),Z2224,Z2224⟩,⟨(R u121 Z2956 121),Z7197,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z4918 u20 20),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R Z1603 u96 96),(R (R Z5323 u26 26) u27 27),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2426 u63 63),Z5764,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3386,Z7460,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z5011 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1835,(R Z5412 u26 26),Z1835,Z1835⟩,⟨Z2637,Z6095,Z2637,Z2637⟩,⟨Z3707,Z7789,Z3707,Z3707⟩⟩,⟨⟨(R u82 Z1008 82),(R (R Z5103 u20 20) u100 100),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u71 Z2019 71),(R Z5521 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2787 62),Z6912,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4179 u20 20)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4846 u12 12) u100 100),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5257 u63 63) u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u60 Z2248 60),(R Z5698 u100 100),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3069 u124 124),Z7260,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z577,(R (R Z4940 u26 26) u100 100),Z577,Z577⟩,⟨(R u97 (R u65 Z1695 65) 97),(R (R Z5356 u26 26) u100 100),(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨Z2449,(R Z5787 u63 63),Z2449,Z2449⟩,⟨Z3470,Z7482,Z3470,Z3470⟩⟩,⟨⟨Z758,(R Z5035 u63 63),Z758,Z758⟩,⟨Z1900,(R (R Z5448 u27 27) u100 100),Z1900,Z1900⟩,⟨Z2661,Z6659,Z2661,Z2661⟩,⟨Z3756,Z7817,Z3756,Z3756⟩⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z5149 u20 20),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2058,Z5542,Z2058,Z2058⟩,⟨Z2855,Z6984,Z2855,Z2855⟩,(R (R Z4735 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4869 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1455,Z5277,Z1455,Z1455⟩,⟨Z2295,Z5722,Z2295,Z2295⟩,⟨(R u128 Z3245 128),Z7286,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z618,(R Z4958 u27 27),Z618,Z618⟩,⟨(R u97 Z1744 97),(R Z5374 u26 26),(R u97 Z1744 97),(R u97 Z1744 97)⟩,⟨Z2487,(R Z5813 u63 63),Z2487,Z2487⟩,⟨Z3589,Z7671,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z5063 u20 20),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1935,(R Z5466 u27 27),Z1935,Z1935⟩,⟨(R Z2689 u20 20),Z6858,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3801,Z7844,Z3801,Z3801⟩⟩,⟨⟨(R u82 Z1114 82),(R Z5180 u20 20),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2112 121),Z5572,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2877,Z7031,Z2877,Z2877⟩,(R (R (R Z4767 u12 12) u20 20) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4774 u12 12),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),(R (R Z5191 u20 20) u63 63),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u97 Z2126 97) 121),Z5578,(R u121 (R u97 Z2126 97) 121),(R u121 (R u97 Z2126 97) 121)⟩,⟨(R Z2899 u64 64),Z7059,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4875 u12 12) u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1471,(R Z5284 u63 63),Z1471,Z1471⟩,⟨Z2319,Z5728,Z2319,Z2319⟩,⟨Z3257,Z7300,Z3257,Z3257⟩⟩,⟨⟨Z641,(R Z4963 u27 27),Z641,Z641⟩,⟨Z1773,(R Z5379 u26 26),Z1773,Z1773⟩,⟨(R Z2502 u110 110),(R Z5822 u63 63),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3613,Z7698,Z3613,Z3613⟩⟩,⟨⟨(R u82 Z905 82),(R Z5070 u20 20),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1950,(R (R Z5472 u27 27) u63 63),Z1950,Z1950⟩,⟨(R (R Z2713 u100 100) u124 124),Z6867,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,⟨Z3818,Z7850,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4794 u12 12) u26 26),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1175 71),(R Z5211 u27 27),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2206,(R Z5666 u100 100),Z2206,Z2206⟩,⟨(R u57 Z2938 57),Z7145,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4900 u12 12) u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1555 32),Z5307,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u62 Z2362 62),(R Z5751 u63 63),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,Z7433,Z3353,Z3353⟩⟩,⟨⟨Z689,(R Z4996 u100 100),Z689,Z689⟩,⟨Z1824,(R Z5398 u26 26),Z1824,Z1824⟩,⟨(R (R Z2585 u18 18) u58 58),Z5853,(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,⟨Z3661,Z7726,Z3661,Z3661⟩⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R (R (R Z5090 u20 20) u27 27) u100 100),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u7 Z1992 7),(R (R Z5493 u27 27) u63 63),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6895,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨Z267,(R Z4817 u12 12),Z267,Z267⟩,⟨(R Z1232 u96 96),Z5232,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2235,(R Z5684 u100 100),Z2235,Z2235⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7234,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4925 u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5332 u26 26),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2432,Z5770,Z2432,Z2432⟩,⟨Z3424,Z7466,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),Z5016,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1844,(R Z5421 u27 27),Z1844,Z1844⟩,⟨Z2646,Z6527,Z2646,Z2646⟩,⟨Z3715,Z7801,Z3715,Z3715⟩⟩,⟨⟨Z1023,(R (R Z5132 u20 20) u100 100),Z1023,Z1023⟩,⟨Z2038,(R Z5526 u100 100),Z2038,Z2038⟩,⟨Z2826,Z6935,Z2826,Z2826⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4853 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1385,Z5264,Z1385,Z1385⟩,⟨(R u60 Z2259 60),(R (R Z5706 u63 63) u100 100),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7270,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z587,(R Z4945 u26 26),Z587,Z587⟩,⟨(R u97 (R u65 Z1704 65) 97),(R (R (R Z5362 u26 26) u63 63) u100 100),(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨Z2454,Z5797,Z2454,Z2454⟩,⟨Z3503,Z7627,Z3503,Z3503⟩⟩,⟨⟨Z785,(R Z5041 u63 63),Z785,Z785⟩,⟨Z1911,(R Z5454 u27 27),Z1911,Z1911⟩,⟨Z2666,Z6695,Z2666,Z2666⟩,⟨Z3762,Z7824,Z3762,Z3762⟩⟩,⟨⟨Z1076,(R (R Z5156 u20 20) u63 63),Z1076,Z1076⟩,⟨Z2076,Z5547,Z2076,Z2076⟩,⟨Z2863,Z6991,Z2863,Z2863⟩,(R Z4744 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4780 u12 12),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u7 Z1146 7),(R Z5197 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u58 58),(R Z5653 u100 100),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z2904 u64 64),Z7077,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4882 u12 12) u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1490,Z5289,Z1490,Z1490⟩,⟨Z2336,Z5733,Z2336,Z2336⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7346,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4969,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1790,(R Z5384 u26 26),Z1790,Z1790⟩,⟨(R u57 Z2518 57),Z5828,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z7704,Z3620,Z3620⟩⟩,⟨⟨(R u82 (R (R Z914 u66 66) u81 81) 82),(R (R (R Z5076 u20 20) u26 26) u100 100),(R u82 (R (R Z914 u66 66) u81 81) 82),(R u82 (R (R Z914 u66 66) u81 81) 82)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5477 u27 27),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2717 u100 100) u124 124),Z6878,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4801 u12 12) u27 27) u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u32 Z1197 32),(R Z5215 u27 27),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2213,(R (R Z5671 u63 63) u100 100),Z2213,Z2213⟩,⟨(R u57 Z2942 57),Z7158,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z478,(R (R Z4906 u20 20) u27 27),Z478,Z478⟩,⟨Z1592,(R (R Z5316 u26 26) u27 27),Z1592,Z1592⟩,⟨(R u62 Z2368 62),Z5756,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,Z7440,Z3372,Z3372⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5001 u63 63) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1828,(R Z5403 u26 26),Z1828,Z1828⟩,⟨Z2613,(R Z5859 u63 63),Z2613,Z2613⟩,⟨Z3677,Z7730,Z3677,Z3677⟩⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R Z5094 u20 20) u27 27),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u7 Z1997 7),(R (R Z5498 u27 27) u63 63),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2771 u125 125),Z6899,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3874⟩⟩,⟨⟨⟨Z287,(R (R Z4838 u12 12) u100 100),Z287,Z287⟩,⟨(R u57 Z1253 57),(R Z5249 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2239,(R Z5689 u100 100),Z2239,Z2239⟩,⟨(R u57 Z3032 57),Z7241,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z538,Z4931,Z538,Z538⟩,⟨(R u32 (R u28 Z1618 28) 32),(R Z5336 u26 26),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2439,Z5776,Z2439,Z2439⟩,⟨Z3430,Z7471,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),Z5022,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1885,(R Z5427 u27 27),Z1885,Z1885⟩,⟨Z2652,Z6615,Z2652,Z2652⟩,⟨Z3737,Z7808,Z3737,Z3737⟩⟩,⟨⟨Z1041,(R (R (R Z5137 u20 20) u63 63) u100 100),Z1041,Z1041⟩,⟨Z2046,(R (R Z5531 u63 63) u100 100),Z2046,Z2046⟩,⟨Z2832,Z6942,Z2832,Z2832⟩,(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4861 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1389 u92 92),Z5269,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2281,Z5711,Z2281,Z2281⟩,⟨(R u62 Z3183 62),Z7274,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4949 u26 26),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1724,(R Z5366 u26 26),Z1724,Z1724⟩,⟨Z2472,Z5802,Z2472,Z2472⟩,⟨Z3524,Z7636,Z3524,Z3524⟩⟩,⟨⟨Z797,Z5048,Z797,Z797⟩,⟨Z1925,(R Z5458 u27 27),Z1925,Z1925⟩,⟨(R u60 Z2671 60),Z6825,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3778,Z7828,Z3778,Z3778⟩⟩,⟨⟨(R Z1098 u18 18),(R Z5165 u20 20),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2081 u100 100),Z5556,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2868,Z7015,Z2868,Z2868⟩,(R (R (R Z4752 u12 12) u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4785 u12 12) u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),(R Z5201 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),(R Z5657 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u128 Z2912 128),Z7111,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4888 u12 12) u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5295,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5739,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3319,Z7376,Z3319,Z3319⟩⟩,⟨⟨Z657,Z4975,Z657,Z657⟩,⟨(R u97 Z1805 97),(R (R Z5389 u26 26) u63 63),(R u97 Z1805 97),(R u97 Z1805 97)⟩,⟨(R u121 (R u97 Z2541 97) 121),(R Z5836 u63 63),(R u121 (R u97 Z2541 97) 121),(R u121 (R u97 Z2541 97) 121)⟩,⟨Z3642,Z7710,Z3642,Z3642⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5080 u20 20) u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5482 u27 27),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2735,Z6885,Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R Z4806 u12 12) u27 27),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1212,(R (R Z5221 u27 27) u63 63),Z1212,Z1212⟩,⟨Z2221,(R Z5675 u100 100),Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z7191,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z4912 u20 20),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1598,(R (R Z5320 u26 26) u27 27),Z1598,Z1598⟩,⟨Z2406,Z5761,Z2406,Z2406⟩,⟨Z3382,Z7456,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z5007,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1832,(R Z5408 u26 26),Z1832,Z1832⟩,⟨Z2632,Z6031,Z2632,Z2632⟩,⟨Z3692,Z7777,Z3692,Z3692⟩⟩,⟨⟨Z1002,(R (R Z5098 u20 20) u27 27),Z1002,Z1002⟩,⟨(R u71 Z2013 71),(R Z5503 u27 27),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2781 62),Z6909,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4842 u12 12) u100 100),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u121 Z1274 121),(R Z5253 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,(R Z5694 u100 100),Z2244,Z2244⟩,⟨(R u121 Z3058 121),Z7247,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z573,(R Z4936 u63 63),Z573,Z573⟩,⟨(R u97 (R u65 Z1689 65) 97),(R (R Z5353 u26 26) u100 100),(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨Z2444,(R Z5782 u63 63),Z2444,Z2444⟩,⟨Z3456,Z7479,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z748 71),Z5031,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1897 u33 33),(R (R Z5445 u27 27) u100 100),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2658,Z6639,Z2658,Z2658⟩,⟨Z3750,Z7813,Z3750,Z3750⟩⟩,⟨⟨Z1053,(R Z5142 u20 20),Z1053,Z1053⟩,⟨Z2053,Z5538,Z2053,Z2053⟩,⟨Z2852,Z6971,Z2852,Z2852⟩,Z4595⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4865 u12 12),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1393,Z5273,Z1393,Z1393⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5716 u63 63),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R u62 (R Z3194 u58 58) 62) u64 64),Z7283,(R (R u62 (R Z3194 u58 58) 62) u64 64),(R (R u62 (R Z3194 u58 58) 62) u64 64)⟩⟩,⟨⟨Z599,(R Z4955 u27 27),Z599,Z599⟩,⟨Z1732,(R Z5370 u26 26),Z1732,Z1732⟩,⟨(R Z2480 u64 64),Z5807,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,Z7665,Z3534,Z3534⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z5057 u20 20) u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1930,(R (R Z5463 u27 27) u63 63),Z1930,Z1930⟩,⟨Z2678,Z6835,Z2678,Z2678⟩,⟨Z3784,Z7834,Z3784,Z3784⟩⟩,⟨⟨(R u82 Z1103 82),(R Z5174 u20 20),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u57 Z2089 57),(R Z5565 u63 63),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2874,Z7028,Z2874,Z2874⟩,(R (R Z4760 u12 12) u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4790 u12 12) u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5205 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R (R Z5662 u63 63) u100 100),Z2194,Z2194⟩,⟨(R u128 Z2922 128),Z7121,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4893 u12 12) u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5300,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u62 Z2354 62),Z5744,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3328,Z7392,Z3328,Z3328⟩⟩,⟨⟨Z677,(R Z4992 u100 100),Z677,Z677⟩,⟨Z1820,(R Z5393 u26 26),Z1820,Z1820⟩,⟨Z2560,(R Z5846 u63 63),Z2560,Z2560⟩,⟨Z3649,Z7715,Z3649,Z3649⟩⟩,⟨⟨Z948,(R (R Z5084 u20 20) u26 26),Z948,Z948⟩,⟨(R u7 Z1984 7),(R Z5488 u27 27),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2744,Z6890,Z2744,Z2744⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4810 u12 12) u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1227,Z5228,Z1227,Z1227⟩,⟨Z2226,(R Z5680 u100 100),Z2226,Z2226⟩,⟨(R u121 Z2957 121),Z7198,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R (R Z4920 u20 20) u63 63),Z493,Z493⟩,⟨(R Z1604 u96 96),(R (R Z5324 u26 26) u27 27),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2427 u63 63),Z5765,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3388,Z7461,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z5012,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,(R (R Z5414 u26 26) u63 63),Z1836,Z1836⟩,⟨Z2640,Z6219,Z2640,Z2640⟩,⟨Z3708,Z7792,Z3708,Z3708⟩⟩,⟨⟨(R u82 Z1009 82),(R (R Z5127 u20 20) u100 100),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u71 Z2021 71),(R Z5522 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),Z6916,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4297 u26 26)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R (R Z4848 u12 12) u63 63) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1378,Z5258,Z1378,Z1378⟩,⟨(R u60 Z2250 60),(R Z5699 u100 100),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3079 60),Z7264,(R u60 Z3079 60),(R u60 Z3079 60)⟩⟩,⟨⟨Z579,(R Z4941 u26 26),Z579,Z579⟩,⟨(R u97 (R u65 Z1698 65) 97),(R (R Z5357 u26 26) u100 100),(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨Z2450,Z5789,Z2450,Z2450⟩,⟨Z3472,Z7483,Z3472,Z3472⟩⟩,⟨⟨(R u32 Z768 32),Z5036,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u97 Z1902 97),(R (R Z5449 u27 27) u100 100),(R u97 Z1902 97),(R u97 Z1902 97)⟩,⟨Z2662,Z6675,Z2662,Z2662⟩,⟨Z3757,Z7818,Z3757,Z3757⟩⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z5150 u20 20),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2059,Z5543,Z2059,Z2059⟩,⟨Z2856,Z6985,Z2856,Z2856⟩,(R (R Z4736 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4870 u12 12),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z5278,Z1461,Z1461⟩,⟨Z2304,(R Z5724 u63 63),Z2304,Z2304⟩,⟨(R u128 Z3246 128),Z7287,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z625,(R Z4959 u27 27),Z625,Z625⟩,⟨(R u97 Z1746 97),(R Z5375 u26 26),(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨Z2489,(R Z5815 u63 63),Z2489,Z2489⟩,⟨Z3591,Z7672,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),(R Z5064 u20 20),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1937,(R Z5467 u27 27),Z1937,Z1937⟩,⟨Z2693,Z6859,Z2693,Z2693⟩,⟨Z3803,Z7845,Z3803,Z3803⟩⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R (R Z5182 u20 20) u63 63),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z5573,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,Z7032,Z2878,Z2878⟩,(R (R Z4768 u12 12) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4775 u12 12),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),(R (R Z5193 u26 26) u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2147,(R Z5580 u63 63),Z2147,Z2147⟩,⟨(R Z2900 u64 64),Z7061,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4876 u12 12),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1472,Z5285,Z1472,Z1472⟩,⟨Z2320,Z5729,Z2320,Z2320⟩,⟨(R Z3263 u125 125),Z7302,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z4965 u27 27) u63 63),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R Z1787 u33 33),(R (R Z5381 u26 26) u63 63),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2507,Z5823,Z2507,Z2507⟩,⟨Z3615,Z7700,Z3615,Z3615⟩⟩,⟨⟨(R u82 Z908 82),(R (R Z5072 u20 20) u63 63),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1951,(R Z5474 u27 27),Z1951,Z1951⟩,⟨(R Z2714 u124 124),Z6872,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3821⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4795 u12 12) u26 26),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1177,(R Z5212 u27 27),Z1177,Z1177⟩,⟨Z2207,(R Z5667 u100 100),Z2207,Z2207⟩,⟨(R u57 Z2939 57),Z7151,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4902 u12 12) u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5309 u63 63),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u62 Z2364 62),Z5753,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3355,Z7435,Z3355,Z3355⟩⟩,⟨⟨(R Z699 u94 94),(R Z4997 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1825,(R Z5399 u26 26),Z1825,Z1825⟩,⟨(R (R Z2586 u18 18) u58 58),Z5854,(R (R Z2586 u18 18) u58 58),(R (R Z2586 u18 18) u58 58)⟩,⟨Z3663,Z7727,Z3663,Z3663⟩⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R (R Z5091 u20 20) u27 27),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u7 Z1993 7),(R Z5494 u27 27),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6896,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨Z268,(R Z4819 u12 12),Z268,Z268⟩,⟨(R Z1233 u96 96),(R Z5234 u63 63),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2236,(R (R Z5686 u63 63) u100 100),Z2236,Z2236⟩,⟨Z3018,Z7237,Z3018,Z3018⟩⟩,⟨⟨Z525,Z4926,Z525,Z525⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5333 u26 26),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2433,Z5771,Z2433,Z2433⟩,⟨Z3425,Z7467,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),Z5017,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,(R Z5423 u27 27),Z1871,Z1871⟩,⟨Z2647,Z6583,Z2647,Z2647⟩,⟨Z3716,Z7802,Z3716,Z3716⟩⟩,⟨⟨Z1025,(R (R Z5133 u20 20) u100 100),Z1025,Z1025⟩,⟨Z2041,(R Z5527 u100 100),Z2041,Z2041⟩,⟨Z2828,Z6938,Z2828,Z2828⟩,(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4855 u12 12),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1386,Z5265,Z1386,Z1386⟩,⟨Z2269,Z5708,Z2269,Z2269⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7271,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z590,(R Z4946 u26 26),Z590,Z590⟩,⟨(R u97 Z1706 97),(R Z5363 u26 26),(R u97 Z1706 97),(R u97 Z1706 97)⟩,⟨Z2459,Z5798,Z2459,Z2459⟩,⟨Z3505,Z7628,Z3505,Z3505⟩⟩,⟨⟨Z788,Z5042,Z788,Z788⟩,⟨(R u97 Z1914 97),(R Z5455 u27 27),(R u97 Z1914 97),(R u97 Z1914 97)⟩,⟨Z2667,Z6699,Z2667,Z2667⟩,⟨Z3763,Z7825,Z3763,Z3763⟩⟩,⟨⟨Z1078,(R Z5157 u20 20),Z1078,Z1078⟩,⟨(R Z2077 u100 100),Z5548,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2864,Z7009,Z2864,Z2864⟩,(R Z4745 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4781 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),(R Z5198 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u58 58),(R Z5654 u100 100),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u128 Z2909 128),Z7080,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4883 u12 12),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5291 u63 63),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2339,Z5734,Z2339,Z2339⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),Z7349,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨Z652,Z4971,Z652,Z652⟩,⟨(R Z1791 u33 33),(R Z5385 u26 26),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u57 Z2522 57),(R Z5831 u63 63),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3632,Z7705,Z3632,Z3632⟩⟩,⟨⟨(R u82 (R (R Z915 u66 66) u81 81) 82),(R (R Z5077 u20 20) u26 26),(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,⟨(R Z1972 u110 110),(R Z5478 u27 27),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2718 u100 100) u124 124),Z6879,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩,Z3827⟩⟩,⟨⟨⟨Z184,(R (R Z4803 u12 12) u27 27),Z184,Z184⟩,⟨(R u32 Z1202 32),(R Z5216 u27 27),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2216,(R Z5672 u100 100),Z2216,Z2216⟩,⟨(R u57 Z2943 57),Z7166,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z479,(R Z4907 u20 20),Z479,Z479⟩,⟨Z1594,(R (R Z5317 u26 26) u27 27),Z1594,Z1594⟩,⟨Z2401,Z5757,Z2401,Z2401⟩,⟨Z3373,Z7443,Z3373,Z3373⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5002,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1829,(R Z5404 u26 26),Z1829,Z1829⟩,⟨Z2619,(R Z5861 u63 63),Z2619,Z2619⟩,⟨Z3689,Z7769,Z3689,Z3689⟩⟩,⟨⟨(R u82 Z997 82),(R (R Z5095 u20 20) u27 27),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u71 Z2007 71),(R Z5499 u27 27),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2774 62),Z6900,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3875⟩⟩,⟨⟨⟨Z288,(R (R Z4839 u12 12) u100 100),Z288,Z288⟩,⟨(R u57 Z1254 57),(R Z5250 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2240,(R Z5690 u100 100),Z2240,Z2240⟩,⟨(R u121 Z3055 121),Z7243,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4932,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u32 Z1620 32),(R Z5337 u26 26),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2440,(R Z5778 u63 63),Z2440,Z2440⟩,⟨Z3445,Z7472,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),Z5026,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1893 u33 33),(R (R Z5430 u27 27) u63 63),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2655,Z6619,Z2655,Z2655⟩,⟨Z3738,Z7810,Z3738,Z3738⟩⟩,⟨⟨Z1046,(R Z5138 u20 20),Z1046,Z1046⟩,⟨Z2047,Z5532,Z2047,Z2047⟩,⟨Z2848,Z6943,Z2848,Z2848⟩,(R Z4499 u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4862 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1390 u92 92),Z5270,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5712,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u62 Z3191 62),Z7277,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4951 u26 26) u63 63),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1726,(R Z5367 u26 26),Z1726,Z1726⟩,⟨(R Z2475 u64 64),Z5803,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,Z7638,Z3528,Z3528⟩⟩,⟨⟨Z799,(R Z5050 u63 63),Z799,Z799⟩,⟨Z1926,(R Z5459 u27 27),Z1926,Z1926⟩,⟨Z2672,Z6827,Z2672,Z2672⟩,⟨Z3780,Z7829,Z3780,Z3780⟩⟩,⟨⟨Z1100,(R Z5168 u20 20),Z1100,Z1100⟩,⟨(R Z2082 u100 100),Z5559,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2869,Z7017,Z2869,Z2869⟩,(R (R (R Z4753 u12 12) u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z4787 u12 12) u26 26) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),(R Z5202 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5658 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u128 Z2913 128),Z7117,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4889 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5297 u63 63),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5740,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3322,Z7377,Z3322,Z3322⟩⟩,⟨⟨Z663,Z4976,Z663,Z663⟩,⟨Z1808,(R Z5390 u26 26),Z1808,Z1808⟩,⟨(R u121 Z2544 121),Z5838,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,Z7712,Z3644,Z3644⟩⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R (R Z5081 u20 20) u26 26),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5484 u27 27),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2740,Z6886,Z2740,Z2740⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z4807 u12 12) u27 27),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1215,(R Z5223 u100 100),Z1215,Z1215⟩,⟨Z2222,(R Z5676 u100 100),Z2222,Z2222⟩,⟨(R (R u57 Z2948 57) u58 58),Z7194,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4913 u20 20),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R Z1601 u96 96),(R (R Z5321 u26 26) u27 27),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2414,Z5762,Z2414,Z2414⟩,⟨Z3384,Z7457,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),Z5008,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1833,(R Z5409 u26 26),Z1833,Z1833⟩,⟨Z2634,Z6071,Z2634,Z2634⟩,⟨Z3694,Z7778,Z3694,Z3694⟩⟩,⟨⟨Z1003,(R (R Z5099 u20 20) u27 27),Z1003,Z1003⟩,⟨(R u71 Z2016 71),(R (R Z5505 u27 27) u63 63),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2783 62),Z6910,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4843 u12 12) u100 100),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z5254 u100 100),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u60 Z2245 60),(R Z5695 u100 100),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u121 Z3059 121),Z7257,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z574,(R (R Z4937 u26 26) u27 27),Z574,Z574⟩,⟨(R u97 (R u65 Z1692 65) 97),(R (R Z5354 u26 26) u100 100),(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨Z2446,Z5783,Z2446,Z2446⟩,⟨Z3458,Z7480,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z749 71),Z5032,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u97 Z1898 97),(R (R Z5446 u27 27) u100 100),(R u97 Z1898 97),(R u97 Z1898 97)⟩,⟨Z2659,Z6647,Z2659,Z2659⟩,⟨Z3753,Z7814,Z3753,Z3753⟩⟩,⟨⟨Z1058,(R Z5145 u20 20),Z1058,Z1058⟩,⟨Z2054,Z5539,Z2054,Z2054⟩,⟨Z2853,Z6981,Z2853,Z2853⟩,(R (R Z4733 u12 12) u20 20)⟩⟩,⟨⟨⟨Z334,(R (R Z4867 u12 12) u63 63),Z334,Z334⟩,⟨Z1447,Z5274,Z1447,Z1447⟩,⟨(R (R Z2293 u100 100) u124 124),Z5717,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u128 Z3242 128),Z7284,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z609,(R Z4956 u27 27),Z609,Z609⟩,⟨(R Z1735 u33 33),(R (R Z5372 u26 26) u63 63),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2485,(R Z5810 u63 63),Z2485,Z2485⟩,⟨Z3546,Z7668,Z3546,Z3546⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5058 u20 20) u27 27),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1931,(R Z5464 u27 27),Z1931,Z1931⟩,⟨(R u60 Z2680 60),Z6852,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3789,Z7838,Z3789,Z3789⟩⟩,⟨⟨Z1105,(R Z5175 u20 20),Z1105,Z1105⟩,⟨(R u57 Z2093 57),Z5566,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2875,Z7029,Z2875,Z2875⟩,(R (R Z4761 u12 12) u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4791 u12 12) u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5207 u26 26) u63 63),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z5663 u100 100),Z2196,Z2196⟩,⟨Z2923,Z7123,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z370 71),(R Z4894 u12 12),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5302 u63 63),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u62 Z2356 62),(R Z5746 u63 63),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3335,Z7421,Z3335,Z3335⟩⟩,⟨⟨Z679,(R Z4993 u100 100),Z679,Z679⟩,⟨Z1821,(R Z5394 u26 26),Z1821,Z1821⟩,⟨(R Z2581 u58 58),Z5847,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3651,Z7717,Z3651,Z3651⟩⟩,⟨⟨Z950,(R (R Z5085 u20 20) u26 26),Z950,Z950⟩,⟨(R u7 Z1986 7),(R Z5489 u27 27),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2758,Z6892,Z2758,Z2758⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4812 u12 12) u27 27) u63 63),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u96 96),Z5229,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2230,(R Z5681 u100 100),Z2230,Z2230⟩,⟨(R u121 Z2961 121),Z7200,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4921 u26 26),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1605,(R (R (R Z5326 u26 26) u27 27) u63 63),Z1605,Z1605⟩,⟨Z2428,(R Z5767 u63 63),Z2428,Z2428⟩,⟨Z3390,Z7463,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z5013,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1837,(R (R Z5416 u26 26) u63 63),Z1837,Z1837⟩,⟨Z2643,Z6279,Z2643,Z2643⟩,⟨Z3710,Z7793,Z3710,Z3710⟩⟩,⟨⟨(R u82 Z1012 82),(R (R Z5128 u20 20) u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u71 Z2022 71),(R Z5523 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),Z6925,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4299 u26 26)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4849 u12 12),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1379,Z5260,Z1379,Z1379⟩,⟨Z2253,(R (R Z5701 u63 63) u100 100),Z2253,Z2253⟩,⟨(R u60 (R u28 Z3091 28) 60),Z7265,(R u60 (R u28 Z3091 28) 60),(R u60 (R u28 Z3091 28) 60)⟩⟩,⟨⟨Z581,(R Z4942 u26 26),Z581,Z581⟩,⟨(R u97 (R u65 Z1700 65) 97),(R (R Z5358 u26 26) u100 100),(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,⟨Z2451,Z5790,Z2451,Z2451⟩,⟨Z3498,Z7484,Z3498,Z3498⟩⟩,⟨⟨(R u32 Z774 32),Z5037,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u97 Z1903 97),(R (R Z5450 u27 27) u100 100),(R u97 Z1903 97),(R u97 Z1903 97)⟩,⟨Z2663,Z6679,Z2663,Z2663⟩,⟨Z3758,Z7820,Z3758,Z3758⟩⟩,⟨⟨(R Z1073 u69 69),(R Z5151 u20 20),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2070,Z5544,Z2070,Z2070⟩,⟨Z2857,Z6987,Z2857,Z2857⟩,(R (R Z4739 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4871 u12 12),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1464,Z5279,Z1464,Z1464⟩,⟨Z2310,Z5725,Z2310,Z2310⟩,⟨(R u128 Z3247 128),Z7288,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z628,(R Z4960 u27 27),Z628,Z628⟩,⟨Z1755,(R Z5376 u26 26),Z1755,Z1755⟩,⟨(R u128 Z2497 128),Z5818,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3596,Z7682,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z827 1),(R Z5065 u20 20),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1945,(R Z5468 u27 27),Z1945,Z1945⟩,⟨Z2696,Z6861,Z2696,Z2696⟩,⟨Z3805,Z7846,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z1132 7),(R Z5184 u20 20),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u97 Z2117 97) 121),Z5574,(R u121 (R u97 Z2117 97) 121),(R u121 (R u97 Z2117 97) 121)⟩,⟨Z2884,Z7042,Z2884,Z2884⟩,(R (R Z4769 u12 12) u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35842 ok35842)
