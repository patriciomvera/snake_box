import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s28520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223506504) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 8412616117599299239990) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489704943750) (lf 882795696045457444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876169) (lf 8191327236412815376420) (lf 1876169) (lf 1876169))) (node (node (lf 95117487743109) (lf 918820092333621276) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583343) (lf 900825486644019264) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 6124985642184786214924) (lf 6376005711) (lf 6376005711)) (lf 1040481)) (node (node (lf 117110136283269) (lf 1053952271081603112) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974287311026) (lf 112158642733132) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 48934106488855) (lf 7674539170375017906196) (lf 48934106488855) (lf 48934106488855)) (lf 3391803)) (node (node (lf 4228112407) (lf 981879283209945132) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 765688911594078220) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825498701911) (lf 1071961172301299734) (lf 69825498701911) (lf 69825498701911)) (lf 3457383))) (node (node (node (lf 1335435) (lf 9329115232) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 8486466144289054965814) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399365) (lf 792727002032767018) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 8781478932684030279718) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 1035913684256079900) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 1053947873974894656) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 882782497342144524) (lf 16040845519) (lf 16040845519)) (lf 3326221)) (node (node (lf 5972959253) (lf 119854821228584) (lf 5972959253) (lf 5972959253)) (node (lf 3825639465) (lf 1053958869493825620) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348821) (lf 8781388850795878055956) (lf 53332287348821) (lf 53332287348821)) (lf 3342663)) (node (node (lf 106113677893777) (lf 7084369478396991160372) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 792714907404861460) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 6272640667264605274138) (lf 53332689952801) (lf 53332689952801)) (lf 3506547))) (node (node (node (lf 11074117765) (lf 85769960357916) (lf 11074117765) (lf 11074117765)) (node (lf 11068262641749675245580) (lf 100064014827574) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129207314784459) (lf 891813890416492600) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 8781623053369664536624) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 94566456066088) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 981894678385999944) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 7674566187574735667212) (lf 14027399313) (lf 14027399313)) (lf 3277089)) (node (node (lf 6862900449933387776138) (lf 810742498980167724) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 119854821277786) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288969) (lf 8191264177221939052564) (lf 6510288969) (lf 6510288969)) (lf 3260753)) (node (node (lf 15235080355) (lf 918833288486420532) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 101164197019670) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442819) (lf 7674755349754201849888) (lf 15772442819) (lf 15772442819)) (lf 85770967449628))) (node (node (node (lf 109960357789828) (lf 7379517370382741323804) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228259887) (lf 963872582892437562) (lf 4228259887) (lf 4228259887)) (node (lf 1495237412451287052) (lf 909835985507401798) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800679) (lf 7969930296323065118788) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 102261024309288) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 963882478899740748) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 7969786150348663422988) (lf 1744981) (lf 1744981)) (lf 3457325)) (node (node (lf 86322065875085) (lf 900814491527741484) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251522628260181950494) (lf 128651317035104) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14967070923) (lf 1071946878649925654) (lf 14967070923) (lf 14967070923)) (lf 3473755)) (node (node (lf 125905692565637) (lf 7379535399074901999670) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 738678308946083872) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 7231952429390097743908) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 819754097288069172)))) (node (node (node (node (lf 286739) (lf 116557293027412) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 7822338321638029361206) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 972867688593031204) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 7010528451209908797478) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552835717) (lf 8412670146501176623132) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055115281) (lf 7896161332227578953792) (lf 26941055115281) (lf 26941055115281)) (node (lf 6375989319) (lf 7010429357724455305228) (lf 6375989319) (lf 6375989319)) (lf 794689)) (node (node (lf 954862087049461892) (lf 112156629106728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 963886876946251860) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 6272613642368306118676) (lf 119311441748167) (lf 119311441748167)) (lf 3309887)) (node (node (lf 12819112095) (lf 1053936877919010860) (lf 12819112095) (lf 12819112095)) (node (lf 106115624272032) (lf 882782501905924108) (lf 106115624272032) (lf 106115624272032)) (node (lf 122610245099727) (lf 972888576092618774) (lf 122610245099727) (lf 122610245099727)) (lf 3441003))) (node (node (node (lf 1597603) (lf 125353654681700) (lf 1597603) (lf 1597603)) (node (lf 129205167055019) (lf 981884782378696758) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564335817) (lf 936842190108885034) (lf 14564335817) (lf 14564335817)) (node (lf 16040943847) (lf 7969876236634862157862) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433735) (lf 819749693805658152) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 8633995070778330677320) (lf 3959857203) (lf 3959857203)) (node (lf 53331750395977) (lf 999876089398607884) (lf 53331750395977) (lf 53331750395977)) (lf 3293455)) (node (node (lf 1261056277933637652) (lf 128649974775848) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 66524816023593) (lf 981902374564741206) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287348809) (lf 7231889370199221420052) (lf 53332287348809) (lf 53332287348809)) (lf 3162443)) (node (node (lf 864779649745649808) (lf 819754096684089396) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235375299) (lf 891794099207192596) (lf 15235375299) (lf 15235375299)) (node (lf 6510223393) (lf 7010591495007622332442) (lf 6510223393) (lf 6510223393)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 6862963500321660567580) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 8486367067296275890234) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8043708269824413548682) (lf 999900281473581112) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 7674701319752812838968) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 98962489376808) (lf 14026940557) (lf 14026940557)) (node (lf 1387137825643986964) (lf 109959619280968) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107603027) (lf 6789140486433576091660) (lf 6107603027) (lf 6107603027)) (lf 3227943)) (node (node (lf 8043618172539877081226) (lf 819749698234925100) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 1035947769116541018) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441764553) (lf 738675003700232214) (lf 119311441764553) (lf 119311441764553)) (lf 3391829)) (node (node (lf 1351717) (lf 954862085102796852) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 111059801817110) (lf 125908377215173) (lf 125908377215173)) (node (lf 195719848542276) (lf 6789149506826970382372) (lf 195719848542276) (lf 195719848542276)) (lf 98965106622504))) (node (node (node (lf 352267) (lf 819740902141902876) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1026922976333529146) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 936859782294929482) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 8191264204709729747014) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 102263037575208) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1035940071327137868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522401300) (lf 7674674273965792755724) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244337)) (node (node (lf 10805813397) (lf 8412634126500250615852) (lf 10805813397) (lf 10805813397)) (node (lf 106115691372719) (lf 1053967665184194660) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 972868784883023894) (lf 122610245001371) (lf 122610245001371)) (lf 3318163)) (node (node (lf 1026915284114751620) (lf 8412553067204515938358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 828750301493657632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 8781478931584518651940) (lf 16577847527) (lf 16577847527)) (lf 100064887291958)))) (node (node (node (node (lf 1138821) (lf 117656804655190) (lf 1138821) (lf 1138821)) (node (lf 1333096278779019300) (lf 918834387595395126) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 114912455614661) (lf 828753600028540966) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962059) (lf 6789194543922755797030) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980976582794) (lf 963856090218020892) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215908654132681310224) (lf 963875881427320896) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027448519) (lf 7674512144379207122956) (lf 14027448519) (lf 14027448519)) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 112158642372648) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543159) (lf 116556286394452) (lf 4362543159) (lf 4362543159)) (node (lf 122609976631495) (lf 6125057704176870785044) (lf 122609976631495) (lf 122609976631495)) (lf 3178821)) (node (node (lf 14966841503) (lf 1026915281094344748) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 972854494453497868) (lf 1597507) (lf 1597507)) (node (lf 122610177982622) (lf 7010483408616565243930) (lf 122610177982622) (lf 122610177982622)) (lf 3260783))) (node (node (node (lf 2483134469) (lf 9060728952) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810634) (lf 100063611977782) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7969930299079227113608) (lf 882802293115224112) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1076488969238724782) (lf 7969822195638356869162) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 954857684640038952) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 954873080219074632) (lf 12148170915) (lf 12148170915)) (node (lf 12396644407632502292496) (lf 6789095450437302304780) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3522841)) (node (node (lf 85231410240267290920763402) (lf 125352782102568) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565532897460) (lf 117656200675414) (lf 105565532897460) (lf 105565532897460)) (node (lf 8120901719) (lf 7674674278363839266836) (lf 8120901719) (lf 8120901719)) (lf 3391821)) (node (node (lf 2885984291) (lf 864790092555223092) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 999880490264281108) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 6272631663363885400096) (lf 7181492323) (lf 7181492323)) (lf 3506553))) (node (node (node (lf 319495) (lf 774704905868115996) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 900822188511789114) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 936853185225162814) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 8191237175415384080440) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 900819985864507432) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 1035937873914544200) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916739) (lf 8191093036038052151308) (lf 14295916739) (lf 14295916739)) (lf 3408169)) (node (node (lf 15944730714125) (lf 837764097147093036) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 1035953265466703968) (lf 102816283967642) (lf 102816283967642)) (node (lf 119311374647496) (lf 999883785980035094) (lf 119311374647496) (lf 119311374647496)) (lf 3539285)) (node (node (lf 55528894341157) (lf 1053941275965521972) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 130851011411990) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848296484) (lf 8781397866791225835556) (lf 195719848296484) (lf 195719848296484)) (lf 109955994943499))) (node (node (node (lf 1400971) (lf 7896071240443822080028) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1026922978078392378) (lf 11879702695) (lf 11879702695)) (node (lf 14027432133) (lf 999913475613114448) (lf 14027432133) (lf 14027432133)) (node (lf 16577650871) (lf 8781587038866296668234) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704491029) (lf 1035933474257109032) (lf 5704491029) (lf 5704491029)) (node (lf 105015777091763) (lf 8486529206778466173004) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368581) (lf 8781532961585907662860) (lf 14564368581) (lf 14564368581)) (lf 3424565)) (node (node (lf 1302559) (lf 7896161321232462676012) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 126452293894246) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1794205) (lf 972870983906312214) (lf 1794205) (lf 1794205)) (lf 3391845)) (node (node (lf 1368103) (lf 7896071254737473241142) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 936836692550746144) (lf 118211393151171) (lf 118211393151171)) (node (lf 16577781927) (lf 7674728330355460833316) (lf 16577781927) (lf 16577781927)) (lf 102263910498362)))) (node (node (node (node (lf 1204359) (lf 125353386082400) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 8486457137089800208438) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 936839991085629478) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857656139978) (lf 7453313359374526644262) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1187975) (lf 85769960816668) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 105561572769856) (lf 12953460911) (lf 12953460911)) (node (lf 14966972619) (lf 693631310174011404) (lf 14966972619) (lf 14966972619)) (lf 3195149)) (node (node (lf 3825475607) (lf 116556688949288) (lf 3825475607) (lf 3825475607)) (node (lf 8120639543) (lf 1026937271729553492) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270019068102) (lf 7305649324896429572116) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162439)) (node (node (lf 6509830173) (lf 1035922480751755308) (lf 6509830173) (lf 6509830173)) (node (lf 13356277955) (lf 720657313366802452) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 6125057707475405668378) (lf 53332690018385) (lf 53332690018385)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 810733698323644444) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 1035927977907241014) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 972874285662797872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15973613744) (lf 7453313364872084783152) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288473613) (lf 1026915279751708712) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 963880279473832008) (lf 12282388627) (lf 12282388627)) (node (lf 14027448521) (lf 8191048000041778364428) (lf 14027448521) (lf 14027448521)) (lf 3440925)) (node (node (lf 120409073885339) (lf 8456699944) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 1035945570495938646) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 8781532965983954173972) (lf 66526426865737) (lf 66526426865737)) (lf 3539277)) (node (node (lf 12013838499) (lf 900818889574252596) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 90169080578070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 6789149504627947126816) (lf 15369789603) (lf 15369789603)) (lf 3416479))) (node (node (node (lf 1630343) (lf 8633886960198017777692) (lf 1630343) (lf 1630343)) (node (lf 96768634421388) (lf 954865382027067450) (lf 96768634421388) (lf 96768634421388)) (node (lf 42336231399437) (lf 936856483760046148) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 8191327247407931654200) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 100064014286888) (lf 1204243) (lf 1204243)) (node (lf 99517749035156) (lf 954875279242330188) (lf 99517749035156) (lf 99517749035156)) (node (lf 14430134419) (lf 7453232280287582666764) (lf 14430134419) (lf 14430134419)) (lf 3260715)) (node (node (lf 1279039888305586188) (lf 7527172396562072010796) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956087) (lf 1053968763756265568) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909840411) (lf 828752495148040214) (lf 52232909840411) (lf 52232909840411)) (lf 3178841)) (node (node (lf 125905692565667) (lf 1026919679543509044) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 882790198487318554) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909249589412) (lf 7969759141945038684196) (lf 125909249589412) (lf 125909249589412)) (lf 9329164328))) (node (node (node (lf 80999653353768227677749252) (lf 8043681221830785957916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 1053944575842664506) (lf 12819226795) (lf 12819226795)) (node (lf 936861435992506508) (lf 666609712141336588) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523735103)) (node (node (lf 117110136283283) (lf 954873077803057192) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 1035940072535146572) (lf 135802102669479) (lf 135802102669479)) (node (lf 972894631594852500) (lf 747678904554274836) (lf 972894631594852500) (lf 972894631594852500)) (lf 3359031)) (node (node (lf 6375612447) (lf 954857687056285740) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 693631317556019212) (lf 1581121) (lf 1581121)) (node (lf 119860996178076) (lf 972878680487821334) (lf 119860996178076) (lf 119860996178076)) (lf 3539301)) (node (node (lf 88859811120685952352403462) (lf 7527172402059630149686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7896134315035445444742) (lf 747687707224096804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941383) (lf 8191246171619522560036) (lf 135805726941383) (lf 135805726941383)) (lf 963880280480464968))))) (node (node (node (node (node (lf 155659) (lf 112159514951756) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 8486403093894271664182) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 891802895300214820) (lf 1646665) (lf 1646665)) (node (lf 15436906696) (lf 8781623046772594769956) (lf 15436906696) (lf 15436906696))) (node (node (lf 95118293082253) (lf 918820093944234012) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 918839883542921280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747535) (lf 6272559594774731063308) (lf 7449747535) (lf 7449747535)) (lf 1040449)) (node (node (lf 810733704834072708) (lf 109959216431144) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107986675685277862) (lf 963886874932985940) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232641372183) (lf 7969687075554907602964) (lf 52232641372183) (lf 52232641372183)) (lf 3506491)) (node (node (lf 6375596055) (lf 981879284820557868) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 792710509358350348) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451415) (lf 909834881834975254) (lf 69825364451415) (lf 69825364451415)) (lf 3539303))) (node (node (node (lf 1597579) (lf 9060728928) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 963870383869182006) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270277) (lf 828755799051796522) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324327) (lf 7453340380972290916390) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433739) (lf 1053928082765594652) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 1053947874377547840) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 909804095509020684) (lf 1712209) (lf 1712209)) (lf 3162383)) (node (node (lf 5973155861) (lf 119855223881768) (lf 5973155861) (lf 5973155861)) (node (lf 66524279119913) (lf 116556689244244) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 6789149498030877360148) (lf 48934106603593) (lf 48934106603593)) (lf 3408201)) (node (node (lf 864779649745649808) (lf 819754094670823476) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161600707) (lf 828743704423890964) (lf 14161600707) (lf 14161600707)) (node (lf 6510338081) (lf 6789149501329412243482) (lf 6510338081) (lf 6510338081)) (lf 3539315))) (node (node (node (lf 13221601413) (lf 85770363011100) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 7822284280641524072506) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509461699) (lf 909828288926007352) (lf 129206509461699) (lf 129206509461699)) (node (lf 811059) (lf 7231979461982978293816) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 819754091852234792) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112869924) (lf 1026930672914923592) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 941365585509941392) (lf 7969714092754625363980) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195173)) (node (node (lf 8043492070650799079562) (lf 810742499382820908) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 119855223930970) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 7969930269934786052116) (lf 8120967257) (lf 8120967257)) (lf 3293521)) (node (node (lf 12013887651) (lf 954862083492184116) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 104462731952150) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 7969903254934091546656) (lf 15772442787) (lf 15772442787)) (lf 85771235885084))) (node (node (node (lf 109960827576454) (lf 7527091322972686172188) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449485359) (lf 963872583295090746) (lf 7449485359) (lf 7449485359)) (node (lf 1495239061920055308) (lf 936857583271673926) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523800663) (lf 8781587035567761784900) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 1035930175722176552) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 981896877006602316) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522516036) (lf 7010591487311040937996) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522861)) (node (node (lf 10537361557) (lf 900814491930394668) (lf 10537361557) (lf 10537361557)) (node (lf 106115691405495) (lf 8456700000) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070875) (lf 765703198936973334) (lf 14967070875) (lf 14967070875)) (lf 3490139)) (node (node (lf 125906229436549) (lf 7822257256844736544822) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 747685508200841248) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911075) (lf 7305739405685070168100) (lf 16040911075) (lf 16040911075)) (lf 837769595577647158)))) (node (node (node (node (lf 548899) (lf 116557561462868) (lf 548899) (lf 548899)) (node (lf 31339370061863) (lf 918834385984782390) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933703852101) (lf 999889286357303332) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 7231889380094826070054) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 8634031075386093895708) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 954868680561950784) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7449731143) (lf 7231790286609372577804) (lf 7449731143) (lf 7449731143)) (lf 3187075)) (node (node (lf 7822230220957683957892) (lf 1026932871938015272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813353) (lf 981901275053113428) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881991) (lf 7010483405318030360596) (lf 122610110881991) (lf 122610110881991)) (lf 3326271)) (node (node (lf 14966595743) (lf 94566053838892) (lf 14966595743) (lf 14966595743)) (node (lf 106115624206496) (lf 891789701160681484) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245099679) (lf 999917870841004054) (lf 122610245099679) (lf 122610245099679)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 125353654730852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022243) (lf 1026920777310273590) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311039013001) (lf 972870987127914538) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943823) (lf 8191327237512327004198) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695879) (lf 837764092583575592) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 918844283200045128) (lf 3959873587) (lf 3959873587)) (node (lf 53331750363153) (lf 6051225687487578062860) (lf 53331750363153) (lf 53331750363153)) (lf 3326223)) (node (node (lf 1261056277933719572) (lf 8053850152) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 8120705081) (lf 1026938369496318038) (lf 8120705081) (lf 8120705081)) (node (lf 6510288983) (lf 7969759133148945661972) (lf 6510288983) (lf 6510288983)) (lf 3195211)) (node (node (lf 105563922088080) (lf 837768494790950964) (lf 105563922088080) (lf 105563922088080)) (node (lf 8338874188302428700867) (lf 909808497716707348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 8191183115727181119514) (lf 1859683) (lf 1859683)) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 7822194192156302082076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 864793391090106426) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 1071957875511640120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023635) (lf 7969849224932702535736) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 98964099989544) (lf 10805715081) (lf 10805715081)) (node (lf 1387139475112755220) (lf 1026930674257133640) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6107619411) (lf 7305649320498383061004) (lf 6107619411) (lf 6107619411)) (lf 3260711)) (node (node (lf 1286173) (lf 819749698637578284) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 1053962167626055770) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311374647496) (lf 765696601867108374) (lf 119311374647496) (lf 119311374647496)) (lf 3424597)) (node (node (lf 29140078370853) (lf 954862085505450036) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 114358336749590) (lf 117111478853765) (lf 117111478853765)) (node (lf 195719848542244) (lf 7231871364596804927524) (lf 195719848542244) (lf 195719848542244)) (lf 100064618266664))) (node (node (node (lf 614411) (lf 819740902544556060) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 102262635233338) (lf 7449468967) (lf 7449468967)) (node (lf 13758980293) (lf 972888579313958986) (lf 13758980293) (lf 13758980293)) (node (lf 7986667575) (lf 8191327255104513048646) (lf 7986667575) (lf 7986667575))) (node (node (lf 945853788618653843) (lf 918839882200645672) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 93696104730989123407855638) (lf 1053954470105055308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368595) (lf 8191183108030599725068) (lf 14564368595) (lf 14564368595)) (lf 3309873)) (node (node (lf 10805813389) (lf 8633995055385167888428) (lf 10805813389) (lf 10805813389)) (node (lf 106115691372703) (lf 1053967665586847844) (lf 106115691372703) (lf 106115691372703)) (node (lf 999919527894007962) (lf 999890383049900054) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342687)) (node (node (lf 1026919682161262724) (lf 8486340043499488362550) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118210990497987) (lf 882793497022201888) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911047) (lf 7969849213937586257956) (lf 16040911047) (lf 16040911047)) (lf 918836587893719098)))) (node (node (node (node (lf 1204357) (lf 119856096346202) (lf 1204357) (lf 1204357)) (node (lf 1333096279248805924) (lf 918834387998048310) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 119310502125765) (lf 882796795557085222) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411962027) (lf 7010591501604692099110) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046286980775231620) (lf 1026906483659112476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132547092496) (lf 963875881829974080) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14966989007) (lf 7969660049559096819724) (lf 14966989007) (lf 14966989007)) (lf 3547567)) (node (node (lf 2214780949) (lf 116554675683368) (lf 2214780949) (lf 2214780949)) (node (lf 66524816023607) (lf 116556689047636) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061571270) (lf 6789140490831622602772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195205)) (node (node (lf 1318945) (lf 1026915281496997932) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 999876092217769996) (lf 4765294659) (lf 4765294659)) (node (lf 122610177917086) (lf 7674566195271317061658) (lf 122610177917086) (lf 122610177917086)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 8456699915) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 100064014630966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 891809492369981488) (lf 1663051) (lf 1663051)) (node (lf 1958097) (lf 7453340383171314171946) (lf 1958097) (lf 1958097))) (node (node (lf 7600842271574581133446) (lf 963864884028997672) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170899) (lf 954873080621727816) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502259728) (lf 7010456379322219577356) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 126451891093544) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416630964) (lf 1026938370838528086) (lf 12416630964) (lf 12416630964)) (node (lf 53332287332425) (lf 7969822183543728963604) (lf 53332287332425) (lf 53332287332425)) (lf 3440973)) (node (node (lf 2886000675) (lf 864790092957876276) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1071938084302340116) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 7010501426313609642016) (lf 15504023779) (lf 15504023779)) (lf 3539321))) (node (node (node (lf 581639) (lf 774704906270769180) (lf 581639) (lf 581639)) (node (lf 96768634470564) (lf 7822338323837052616762) (lf 96768634470564) (lf 96768634470564)) (node (lf 1679437) (lf 972881982244192318) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 8191246182614638837816) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 918834384642424872) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 109959619477576) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 8781388846397831544844) (lf 14295916691) (lf 14295916691)) (lf 3457321)) (node (node (lf 18143888187405) (lf 864785692898099244) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1053967664244621408) (lf 1564735) (lf 1564735)) (node (lf 14564376776) (lf 855771894291628054) (lf 14564376776) (lf 14564376776)) (lf 3359063)) (node (node (lf 88253503491431971867082756) (lf 98964100350004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182341) (lf 720660611901685786) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789637) (lf 6789167521225479897124) (lf 15369789637) (lf 15369789637)) (lf 112159514787880))) (node (node (node (lf 1663115) (lf 864776898415689756) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1035930176930496570) (lf 12819243183) (lf 12819243183)) (node (lf 114912724033677) (lf 1071971069651173456) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805122822326) (lf 8781623067663315697738) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5704687637) (lf 105561169854504) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957927) (lf 8634103159368411021388) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368533) (lf 7969885229540465754124) (lf 14564368533) (lf 14564368533)) (lf 3473717)) (node (node (lf 2214846491) (lf 954857685445673004) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299262110) (lf 128651317149802) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1745101) (lf 855785088431357974) (lf 1745101) (lf 1745101)) (lf 3424613)) (node (node (lf 56628540153895) (lf 8412580088802280210486) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486173379) (lf 972865489569775648) (lf 127007486173379) (lf 127007486173379)) (node (lf 15503777959) (lf 7969876235535350530084) (lf 15503777959) (lf 15503777959)) (lf 102263910547514)))) (node (node (node (node (lf 1335431) (lf 128652189450336) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 954863184614424630) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270279) (lf 972868788104658982) (lf 14564270279) (lf 14564270279)) (node (lf 130857656139946) (lf 7674674288259443916838) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302673) (lf 85770363469852) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 1026926276210622528) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 738667307118805004) (lf 16040714443) (lf 16040714443)) (lf 3244301)) (node (node (lf 5972959255) (lf 117654187327528) (lf 5972959255) (lf 5972959255)) (node (lf 35737953542185) (lf 1035944470581657684) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568621101254) (lf 7453223277486374420500) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3211591)) (node (node (lf 6510092321) (lf 1053936878858616876) (lf 6510092321) (lf 6510092321)) (node (lf 13624713411) (lf 738671711876317204) (lf 13624713411) (lf 13624713411)) (node (lf 6510338137) (lf 6272631660065350516762) (lf 6510338137) (lf 6510338137)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 819740897712603164) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 1035927978309894198) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385788735498) (lf 1071953477465129008) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 8781478938181588418608) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1035922479140667432) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 963880279876485192) (lf 12550824099) (lf 12550824099)) (node (lf 14027432137) (lf 6125039685380314759180) (lf 14027432137) (lf 14027432137)) (lf 3473693)) (node (node (lf 120407194820755) (lf 6715425585324827770924) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576050203) (lf 1053959968602800214) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 7969885233938512265236) (lf 5973385289) (lf 5973385289)) (lf 3178833)) (node (node (lf 15235063971) (lf 900818889976905780) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943859833552900) (lf 91268592222230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772475619) (lf 7010591498306157215776) (lf 15772475619) (lf 15772475619)) (lf 3383707))) (node (node (node (lf 79174032212100) (lf 810733702887145500) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 954865383637680186) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 972885280779075652) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 7969876249829001691198) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 900822184887795752) (lf 1543675923) (lf 1543675923)) (node (lf 101167217803412) (lf 954875279644983372) (lf 101167217803412) (lf 101167217803412)) (node (lf 14698569923) (lf 8781397853597086302220) (lf 14698569923) (lf 14698569923)) (lf 3309867)) (node (node (lf 88521223397525) (lf 7822320301741961707564) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216705591) (lf 126451891093600) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275530) (lf 855774093314916374) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359067)) (node (node (lf 125906229436579) (lf 1035926878798266420) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 891797397742075930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 7305703376888051138596) (lf 1892455) (lf 1892455)) (lf 837764098019508268))) (node (node (node (lf 81000833945388945089052676) (lf 900805693824106524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 102263038083130) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 5682263784414951669772) (lf 1695823) (lf 1695823)) (lf 8523604031)) (node (node (lf 99516339626117) (lf 963880277192015912) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841255) (lf 1035940072937799756) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 6125012668180596998164) (lf 1761367) (lf 1761367)) (lf 3408183)) (node (node (lf 2080595991) (lf 954857687458938924) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 720652915320291340) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 1071957873766367254) (lf 1826911) (lf 1826911)) (lf 3359079)) (node (node (lf 127005875298467) (lf 7822320307239519846454) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 765702105733611556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 7969903257133114802212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 109960223260744))))) (node (node (node (node (node (lf 286731) (lf 112159515148364) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 900819989085880374) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 909817293809729572) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 8781650068370359042084) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 918820094346887196) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 918839885153534016) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 6493920523659648335884) (lf 5302214727) (lf 5302214727)) (lf 991329)) (node (node (lf 954848892909928580) (lf 109959619084328) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107989974287311014) (lf 8486466160781729382484) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151174) (lf 6051252713483388846100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244351)) (node (node (lf 6375858207) (lf 1026915279752134700) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 828739306377379852) (lf 106115288670369) (lf 106115288670369)) (node (lf 105784551419033653416149022) (lf 936856480001851414) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359083))) (node (node (node (lf 1335443) (lf 8456503307) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 963870384271835190) (lf 129204227498147) (lf 129204227498147)) (node (lf 119310502109321) (lf 855777396816068650) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503516619794991923246) (lf 8781505954281794551846) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695883) (lf 1053928083168247836) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 105561572966464) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 936825693675896844) (lf 53331750412365) (lf 53331750412365)) (lf 3211535)) (node (node (lf 5973155873) (lf 125351037239336) (lf 5973155873) (lf 5973155873)) (node (lf 8120639541) (lf 981902372954128470) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882133) (lf 7231871355800711905300) (lf 66526426882133) (lf 66526426882133)) (lf 3457353)) (node (node (lf 88521290514576) (lf 8486322028001467220020) (lf 88521290514576) (lf 88521290514576)) (node (lf 15235342531) (lf 855765302188163092) (lf 15235342531) (lf 15235342531)) (node (lf 6510288977) (lf 6789167515727921758234) (lf 6510288977) (lf 6510288977)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 6641602571436743295004) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 7896071256936496496698) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314800843) (lf 936849886690279480) (lf 129207314800843) (lf 129207314800843)) (node (lf 679987) (lf 7305766438277950718008) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 900818886352863272) (lf 10805715085) (lf 10805715085)) (node (lf 1387139475112869908) (lf 1035937872303882312) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1728595) (lf 6125057699778824273932) (lf 1728595) (lf 1728595)) (lf 3227941)) (node (node (lf 8043618172539944263818) (lf 7379517379178834346028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 1026940569861783642) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901705) (lf 8191327227616722354196) (lf 8120901705) (lf 8120901705)) (lf 3342673)) (node (node (lf 15235113123) (lf 8412670159695316156468) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 107761266884630) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 8191327234213792120864) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1026906486276390940))) (node (node (node (lf 106507) (lf 819740900531290140) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 981886981401952314) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 972886380290703430) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800631) (lf 8781650085962545086532) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 1053944574500093992) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 981896877409255500) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 7231952416195958210572) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178801)) (node (node (lf 10537361549) (lf 7822338316140471222316) (lf 10537361549) (lf 10537361549)) (node (lf 106115691405487) (lf 1035953266674679908) (lf 106115691405487) (lf 106115691405487)) (node (lf 14698569931) (lf 828753594659684374) (lf 14698569931) (lf 14698569931)) (lf 3539291)) (node (node (lf 810742502000967812) (lf 7896044233139708969014) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98530627489893313900199942) (lf 765699906710356000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007367) (lf 7453313358275015016484) (lf 15504007367) (lf 15504007367)) (lf 100064887046198)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557293224020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 8412634131997808754742) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101460473106039095364) (lf 765703205245239334) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630361895557480490) (lf 7305676356389798494246) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7526974222789667537028) (lf 954848890963263516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215841098488869093392) (lf 954868682172563520) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7449862223) (lf 7305577262904345001996) (lf 7449862223) (lf 7449862223)) (lf 3195139)) (node (node (lf 954862087519248516) (lf 1053954470104891432) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3825655861) (lf 1026937269984690260) (lf 3825655861) (lf 3825655861)) (node (lf 135804653084887) (lf 7674566191972782178324) (lf 135804653084887) (lf 135804653084887)) (lf 3350935)) (node (node (lf 12819095707) (lf 94566456492076) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 909804099670196236) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 122610177982670) (lf 6125039693076896153626) (lf 122610177982670) (lf 122610177982670)) (lf 3506539))) (node (node (node (lf 1089541) (lf 126453166309478) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 1035927976699232310) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399305) (lf 1071950178930245674) (lf 14027399305) (lf 14027399305)) (node (lf 16040943791) (lf 6789194546121779052586) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433759) (lf 900814488306286632) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 918844283602698312) (lf 12282405043) (lf 12282405043)) (node (lf 101553310987325458780586000) (lf 6125012663782550487052) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927)) (node (node (lf 1269787) (lf 8456503336) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 1053959967663194198) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882121) (lf 7231916391796985692180) (lf 66526426882121) (lf 66526426882121)) (lf 3244363)) (node (node (lf 105563922071696) (lf 837768495193604148) (lf 105563922071696) (lf 105563922071696)) (node (lf 1613893) (lf 936830095480979476) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 8191210137324945391642) (lf 6913040483) (lf 6913040483)) (lf 3449251))) (node (node (node (lf 1105927) (lf 7895981168451274506268) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 7527172404258653405242) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478226456714) (lf 882809989696618558) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023603) (lf 7453367412465659838520) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 98964502642728) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740197) (lf 1026930674659786824) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 7674584201973245181964) (lf 14430150867) (lf 14430150867)) (lf 3309863)) (node (node (lf 18143888236565) (lf 837764095133827116) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 1053962168028708954) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311374647496) (lf 828746997589819414) (lf 119311374647496) (lf 119311374647496)) (lf 3473749)) (node (node (lf 55528357437477) (lf 981883683269722164) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571875973) (lf 118756383326230) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603336999258325028) (lf 7969741127546529169444) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 102263909990440))) (node (node (node (lf 1155211) (lf 837755300651417628) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 102263037886522) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 999910177078231114) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781975) (lf 8781623065464292442182) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 954868679756480552) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 112158239883340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916741) (lf 7453367388276404027404) (lf 14295916741) (lf 14295916741)) (lf 3375413)) (node (node (lf 10537312397) (lf 918828890037256236) (lf 10537312397) (lf 10537312397)) (node (lf 7084410014100092207262) (lf 125352782266468) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1794261) (lf 1071947978161569814) (lf 1794261) (lf 1794261)) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 837769594302578742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393167559) (lf 891800696276959264) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 8191210142822503530532) (lf 16040911015) (lf 16040911015)) (lf 1026922978950807610)))) (node (node (node (node (lf 1335429) (lf 1026940571136852058) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7896161326730020814902) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 891803994811842598) (lf 13490512069) (lf 13490512069)) (node (lf 131407411765419) (lf 7231952430489609371686) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 1035913683048071196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 1026926274868412480) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730831) (lf 8191020978444014092300) (lf 16040730831) (lf 16040730831)) (lf 3383707)) (node (node (lf 3825393685) (lf 1026937269984591912) (lf 3825393685) (lf 3825393685)) (node (lf 3825655849) (lf 8634103163766457532500) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962176198) (lf 7010501419716539875348) (lf 999917878962176198) (lf 999917878962176198)) (lf 3227973)) (node (node (lf 2214846493) (lf 8634112148975479734316) (lf 2214846493) (lf 2214846493)) (node (lf 5033730115) (lf 81372987441172) (lf 5033730115) (lf 5033730115)) (node (lf 122609909481630) (lf 7969714100451206758426) (lf 122609909481630) (lf 122609909481630)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 9329164408) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 1026920778652483638) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979623499) (lf 909823890879496240) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958065) (lf 8781505956480817807402) (lf 1958065) (lf 1958065))) (node (node (lf 1187857) (lf 981879282806915112) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 8043744296414825070664) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 7674539165976971395084) (lf 114912858317001) (lf 114912858317001)) (lf 3277083)) (node (node (lf 102815008792731) (lf 128650914381864) (lf 102815008792731) (lf 102815008792731)) (node (lf 12886417590) (lf 1026938371241181270) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769429) (lf 7231979442191768993812) (lf 66526963769429) (lf 66526963769429)) (lf 3457357)) (node (node (lf 11208532131) (lf 7822320306140008218676) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 84671522357270) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 8191093047033168429088) (lf 15772459235) (lf 15772459235)) (lf 3187075))) (node (node (node (lf 1122439) (lf 7379508363183486566428) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 918836586618650682) (lf 96768634470540) (lf 96768634470540)) (node (lf 44535388921925) (lf 891820487486259268) (lf 44535388921925) (lf 44535388921925)) (node (lf 135255098540210) (lf 7674755362948341383224) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027202705) (lf 100062001020968) (lf 14027202705) (lf 14027202705)) (node (lf 101167217918116) (lf 954875277631717452) (lf 101167217918116) (lf 101167217918116)) (node (lf 14698602707) (lf 6789149493632830849036) (lf 14698602707) (lf 14698602707)) (lf 3522857)) (node (node (lf 1279039888305635348) (lf 864785694508711980) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 125352379449440) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564360392) (lf 747687700647411734) (lf 14564360392) (lf 14564360392)) (lf 3408215)) (node (node (lf 88255274414894044026257412) (lf 98964503003188) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 765696608175472666) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789605) (lf 7010528450110397169700) (lf 15369789605) (lf 15369789605)) (lf 119856096297000))) (node (node (node (lf 1155085) (lf 864776898818342940) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1035930177333149754) (lf 16040468655) (lf 16040468655)) (node (lf 14027432077) (lf 999917873659625560) (lf 14027432077) (lf 14027432077)) (lf 1693419988264353848)) (node (node (lf 46732801187861) (lf 105561572507688) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 1026932873280389196) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 8191264172823892541452) (lf 119311307415701) (lf 119311307415701)) (lf 3506485)) (node (node (lf 2214846487) (lf 8412670155297269645356) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 666609719791747084) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1745053) (lf 909828284765110294) (lf 1745053) (lf 1745053)) (lf 3457381)) (node (node (lf 88858040197222780681601030) (lf 8486367065097252634678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 999887087334047776) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 8191237164420267802660) (lf 131407143526599) (lf 131407143526599)) (lf 918839882200645639)))) (node (node (node (node (lf 1597575) (lf 9060679776) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 954863185017077814) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502125705) (lf 999890385868931110) (lf 119310502125705) (lf 119310502125705)) (node (lf 130857655943338) (lf 7969822193439333613606) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433745) (lf 1026906485001322524) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 1026926276613275712) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 747674506507763724) (lf 14966972615) (lf 14966972615)) (lf 3260685)) (node (node (lf 5973155863) (lf 117655797940264) (lf 5973155863) (lf 5973155863)) (node (lf 4362543157) (lf 1035944470984310868) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951430) (lf 7969732111551181389844) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227975)) (node (node (lf 87046201075363972919820304) (lf 1053936879261270060) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 747678911131074580) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 7010501423015074758682) (lf 53332690018337) (lf 53332690018337)) (lf 3391859))) (node (node (node (lf 13221568645) (lf 85768349745180) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1053942376416755766) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 855785093397463096) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 7969876242132420296752) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1053936877918584872) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 981894676372734024) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 6272613637970259607564) (lf 114912724066449) (lf 114912724066449)) (lf 3490077)) (node (node (lf 120409073901723) (lf 7822230229749414133804) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629418) (lf 117656200872022) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901717) (lf 7674755343157132083220) (lf 8120901717) (lf 8120901717)) (lf 3211601)) (node (node (lf 11476983971) (lf 918833286473154612) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 93467615510550) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 7674674284960909033504) (lf 15504007363) (lf 15504007363)) (lf 85771235426332))) (node (node (node (lf 900799099506311300) (lf 810733703289798684) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 954865384040333370) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104516) (lf 999906878543347780) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147479) (lf 8191264200311683235902) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 918836583665713192) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 963882476886474828) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 7231889365801174908940) (lf 14698569875) (lf 14698569875)) (lf 3326251)) (node (node (lf 88521223397517) (lf 900814489917128748) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 126452293746784) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224275482) (lf 882795691481792534) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391835)) (node (node (lf 99517413499013) (lf 1053941277307781172) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 909811796251590682) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 7969786163542802956324) (lf 61029808136231) (lf 61029808136231)) (lf 94567329103916))) (node (node (node (lf 81000834017446539126980612) (lf 900805695434719260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 7527172407557188288576) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 5903624713299868942348) (lf 5436465227) (lf 5436465227)) (lf 69826438225983)) (node (node (lf 117108525670533) (lf 109957605818408) (lf 117108525670533) (lf 117108525670533)) (node (lf 855785096552530086) (lf 1053954471044661324) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232775721031) (lf 6272586620770541846548) (lf 52232775721031) (lf 52232775721031)) (lf 3522871)) (node (node (lf 4228112411) (lf 963864884700430380) (lf 4228112411) (lf 4228112411)) (node (lf 35737953509409) (lf 738667313829806092) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690034775) (lf 909831583300042774) (lf 53332690034775) (lf 53332690034775)) (lf 3408231)) (node (node (lf 819750800901554310) (lf 7896107283534492270646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 792723703497883684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 8781559996377811468324) (lf 1892581) (lf 1892581)) (lf 109960223457352))))) (node (node (node (node (node (lf 548875) (lf 963886877550231636) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 900819989488533558) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 936838891574001700) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 6789167522324991524902) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 954848889352650780) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 918839885556187200) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989323) (lf 6789068428839538032652) (lf 6375989323) (lf 6375989323)) (lf 991297)) (node (node (lf 954862087519248530) (lf 954875276826345512) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107989974220161190) (lf 963886876543598676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038939215151126) (lf 6125039689778361270292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277119)) (node (node (lf 10805829787) (lf 1035922479141093420) (lf 10805829787) (lf 10805829787)) (node (lf 106115624272048) (lf 855760904141651980) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658228184424395685918) (lf 936859778536783894) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391851))) (node (node (node (lf 1597587) (lf 9329164384) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 981884780768084022) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 882798994580340778) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538449985582) (lf 7674728331454972461094) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302663) (lf 85770363666460) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 918844281589432392) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 972854491231731724) (lf 53331750412361) (lf 53331750412361)) (lf 3244303)) (node (node (lf 10330573028833030750228) (lf 126450683084840) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 4362543145) (lf 8412697199984778100822) (lf 4362543145) (lf 4362543145)) (node (lf 5973401685) (lf 7969741118750436147220) (lf 5973401685) (lf 5973401685)) (lf 3490121)) (node (node (lf 105563922088092) (lf 819754096281436212) (lf 105563922088092) (lf 105563922088092)) (node (lf 14161633475) (lf 882786899952435220) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 7674611231267590848538) (lf 53332287299617) (lf 53332287299617)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 6715389547731715719196) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 8412580091001303466042) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314768067) (lf 972878683709308984) (lf 129207314768067) (lf 129207314768067)) (node (lf 1666396739890462770) (lf 7453340390867895566392) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 918833285130780712) (lf 11879456909) (lf 11879456909)) (node (lf 11363446580124630417428) (lf 109959216627784) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5839167571) (lf 6272631652368769122316) (lf 5839167571) (lf 5839167571)) (lf 3162407)) (node (node (lf 8043618171440365453450) (lf 819749696624312364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 1026940570264436826) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297584173128) (lf 720660604922314774) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 8634031088580233429044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342661) (lf 108860778528790) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 6272640672762163413028) (lf 1876069) (lf 1876069)) (lf 85771236081692))) (node (node (node (lf 221195) (lf 8486322014807327686684) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 981886981804605498) (lf 4228243499) (lf 4228243499)) (node (lf 14027432139) (lf 999907978054975558) (lf 14027432139) (lf 14027432139)) (node (lf 7986798679) (lf 7674755370644922777670) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 102262634922024) (lf 12013756563) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 1026932871938179148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531270608053633044) (lf 7453313345080875483148) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211569)) (node (node (lf 88521223348365) (lf 918828888426643500) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 1035953267077333092) (lf 106115691405471) (lf 106115691405471)) (node (lf 14698504347) (lf 909818389160312854) (lf 14698504347) (lf 14698504347)) (lf 3162463)) (node (node (lf 1026919682631049378) (lf 837769592691966006) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217785703672605851654) (lf 792721504474628128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007335) (lf 7969822192339821985828) (lf 15504007335) (lf 15504007335)) (lf 1026920779927552054)))) (node (node (node (node (lf 1106053) (lf 116557561659476) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145828) (lf 8633995060882726027318) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1477229061188665412) (lf 792724803009511462) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 13355938164155175485482) (lf 7453250308979743342630) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046280383705464964) (lf 954848891365916700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 954868682575216704) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 7453151215494289850380) (lf 14027448523) (lf 14027448523)) (lf 3318163)) (node (node (lf 5838921751) (lf 112158239719464) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 1053958868151566420) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415303) (lf 7969714097152671875092) (lf 135804250415303) (lf 135804250415303)) (lf 3547567)) (node (node (lf 14966579355) (lf 8634103141776224976940) (lf 14966579355) (lf 14966579355)) (node (lf 106115221553312) (lf 936825697434468364) (lf 106115221553312) (lf 106115221553312)) (node (lf 1004422578034032798) (lf 6272613645666841002010) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539307))) (node (node (node (lf 1409392645) (lf 128652189565034) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 1053942375477149750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270217) (lf 828759097586679856) (lf 14564270217) (lf 14564270217)) (node (lf 16040911023) (lf 7969786166841337839658) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 918828887084204072) (lf 1695903) (lf 1695903)) (node (lf 12550840499) (lf 954873078608461896) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 6272586616372495335436) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277079)) (node (node (lf 50031738724379) (lf 125352379449384) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 117655798022230) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 7969786154746709934100) (lf 5973401673) (lf 5973401673)) (lf 3375437)) (node (node (lf 2617548835) (lf 864790090944610356) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 972858892500008980) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 8191327230915257237530) (lf 7181475939) (lf 7181475939)) (lf 3473785))) (node (node (node (lf 188423) (lf 8412490002516081475612) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 900822188109135930) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058123378647646346) (lf 891817188951375934) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859795) (lf 7674728341350577111096) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 864791188308672552) (lf 14026940553) (lf 14026940553)) (node (lf 101716973740181) (lf 1035937873511891016) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698586323) (lf 7969732107153134878732) (lf 14698586323) (lf 14698586323)) (lf 3326247)) (node (node (lf 18143888236557) (lf 837764096744439852) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 119855224127578) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564376788) (lf 855768595756695574) (lf 14564376788) (lf 14564376788)) (lf 3490133)) (node (node (lf 55528894308389) (lf 1026919677798645812) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377247941) (lf 122054918258710) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 8191102056431446442020) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 109960223064104))) (node (node (node (lf 1269899) (lf 837755301054070812) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 1026922977675739194) (lf 11879702699) (lf 11879702699)) (node (lf 13758980237) (lf 972891877848842320) (lf 13758980237) (lf 13758980237)) (node (lf 16577781943) (lf 8191291228506517274698) (lf 16577781943) (lf 16577781943))) (node (node (lf 3557007381) (lf 1026926274868150312) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407757334) (lf 112158642536524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916693) (lf 7969876222341210996748) (lf 14295916693) (lf 14295916693)) (lf 3391797)) (node (node (lf 720662262378037388) (lf 918828890439909420) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299327662) (lf 1053968764695822438) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1794253) (lf 909820588183601174) (lf 1794253) (lf 1794253)) (lf 3375461)) (node (node (lf 1026919682631049348) (lf 7822284278442500816950) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127008023060679) (lf 909815094786474016) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 8781505953182282924068) (lf 16577781959) (lf 16577781959)) (lf 1035930178205564986)))) (node (node (node (node (lf 1597573) (lf 119856096542810) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 954863183003811894) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399367) (lf 909818393321357350) (lf 14027399367) (lf 14027399367)) (node (lf 129207851638955) (lf 7305739406784581795878) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 1053928081825988636) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 105561170116672) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 8781316788803793485836) (lf 13893198023) (lf 13893198023)) (lf 3178765)) (node (node (lf 5972877333) (lf 116556286296104) (lf 5972877333) (lf 5972877333)) (node (lf 66524279136297) (lf 1026937271326900308) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568621101266) (lf 7231862348601457147924) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3342661)) (node (node (lf 4362346525) (lf 1035922480349102124) (lf 4362346525) (lf 4362346525)) (node (lf 5033746499) (lf 693635715602530324) (lf 5033746499) (lf 5033746499)) (node (lf 1004422578034032798) (lf 8191075029336124031002) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 774704900767809564) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1026920779055136822) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 936845488643768368) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1712305) (lf 7010591507102250238000) (lf 1712305) (lf 1712305))) (node (node (lf 2214731789) (lf 94564442800168) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 963880277863219272) (lf 12282388643) (lf 12282388643)) (node (lf 14027448525) (lf 7969687071156861091852) (lf 14027448525) (lf 14027448525)) (lf 3375389)) (node (node (lf 102814874558611) (lf 128651317035048) (lf 102814874558611) (lf 102814874558611)) (node (lf 12886417588) (lf 1035945570093285462) (lf 12886417588) (lf 12886417588)) (node (lf 6510288981) (lf 8191237155624174780436) (lf 6510288981) (lf 6510288981)) (lf 3490125)) (node (node (lf 11476967587) (lf 900818887963639860) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 87970057289750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 8781388857392947822624) (lf 15369789635) (lf 15369789635)) (lf 3219847))) (node (node (node (lf 1368199) (lf 8412526031313100505116) (lf 1368199) (lf 1368199)) (node (lf 95119165653132) (lf 918836587021303866) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535388921869) (lf 909834885995774020) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 8191291218610912624696) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 100063611633704) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101167217918100) (lf 8634031101774372962380) (lf 101167217918100) (lf 101167217918100)) (node (lf 14430134467) (lf 7231871351402665394188) (lf 14430134467) (lf 14430134467)) (lf 3195179)) (node (node (lf 1279038238836817932) (lf 864785694911365164) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 125352782102624) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794139) (lf 765702099425329174) (lf 1794139) (lf 1794139)) (lf 3424599)) (node (node (lf 99517413499043) (lf 1026919679140855860) (lf 99517413499043) (lf 99517413499043)) (node (lf 7822338331541218279556) (lf 828747002958774298) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 7231889378995314442276) (lf 15369543845) (lf 15369543845)) (lf 9329115176))) (node (node (node (lf 42334217805837) (lf 7822320292945868685340) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 1053944575440011322) (lf 11745452199) (lf 11745452199)) (node (lf 13758931085) (lf 1071975467697684568) (lf 13758931085) (lf 13758931085)) (lf 8523735135)) (node (node (lf 99516339626131) (lf 918844280247222312) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505339063) (lf 1026932873683042380) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295802005) (lf 8191327223218675843084) (lf 14295802005) (lf 14295802005)) (lf 3522869)) (node (node (lf 4228128799) (lf 8634031084182186917932) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 76974940930060) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1679517) (lf 936849882931986454) (lf 1679517) (lf 1679517)) (lf 3506533)) (node (node (lf 88859811084653856798556166) (lf 864791192066850870) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 1071944681372106784) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 8781532974780047196196) (lf 127008828350631) (lf 127008828350631)) (lf 105562445381696)))) (node (node (node (node (lf 1204363) (lf 8053850123) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 963870382258569270) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512009) (lf 1071947979906990118) (lf 13490512009) (lf 13490512009)) (node (lf 129207784521898) (lf 8191183122324250886182) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695889) (lf 1026906485403975708) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 1035933475868033088) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 828739301008392204) (lf 16040714439) (lf 16040714439)) (lf 3293453)) (node (node (lf 3825475605) (lf 119853210615848) (lf 3825475605) (lf 3825475605)) (node (lf 66524816023605) (lf 1053958869091172436) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777753) (lf 8191093040436098662420) (lf 1777753) (lf 1777753)) (lf 3293511)) (node (node (lf 106113677910173) (lf 94566456688684) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 765693309640589332) (lf 15235326147) (lf 15235326147)) (node (lf 6510338129) (lf 7969732114849716273178) (lf 6510338129) (lf 6510338129)) (lf 3424627))) (node (node (node (lf 10000375941) (lf 1026906483658653724) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1053942376819408950) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 882806691161735224) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 8191327243009885143088) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 94566053412904) (lf 5436088337) (lf 5436088337)) (node (lf 6863008549520194945170) (lf 981894677983346760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027432081) (lf 7010483400919983849484) (lf 14027432081) (lf 14027432081)) (lf 3522845)) (node (node (lf 120409073868947) (lf 810742497369554988) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 1026940568519573594) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 7969903248337021779988) (lf 66526963769417) (lf 66526963769417)) (lf 3244369)) (node (node (lf 12013854883) (lf 918833288083767348) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853827) (lf 96766150443030) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 8781532972581023940640) (lf 15504007331) (lf 15504007331)) (lf 819740903416971292))) (node (node (node (lf 900799099506311300) (lf 7084369465202851627036) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 963872581281824826) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104460) (lf 1071964472581406788) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147447) (lf 7674755369545411149892) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 963872580610506792) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 963882478497087564) (lf 34638441930791) (lf 34638441930791)) (node (lf 8043744303020015894674) (lf 7969759128750899150860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3391789)) (node (node (lf 10805813403) (lf 8412616112101741101100) (lf 10805813403) (lf 10805813403)) (node (lf 96114251527134608588390430) (lf 128650914381920) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1558295504352788506) (lf 999889283538255894) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440987)) (node (node (lf 125906229502117) (lf 98964503199796) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167501956) (lf 972862191034892314) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012121219142) (lf 7010591500505180471332) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 94567329153068))) (node (node (node (lf 81000834017453136398098442) (lf 900805695837372444) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 900825485033406528) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 6051198665889813790732) (lf 5436465223) (lf 5436465223)) (lf 1040505)) (node (node (lf 117110136348821) (lf 1026930672914726952) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 1053954471447314508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 7010456383720266088468) (lf 52232775720983) (lf 52232775720983)) (lf 3359035)) (node (node (lf 6375596059) (lf 963864886311043116) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 747674513084563468) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701915) (lf 999903577189629974) (lf 69825498701915) (lf 69825498701915)) (lf 3424615)) (node (node (lf 1035923583015338118) (lf 900819987475267638) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489772093574) (lf 828752500516913188) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892553) (lf 8191291207615796346916) (lf 1892553) (lf 1892553)) (lf 109960491892808))))))
set_option maxRecDepth 524288 in
private def p28520 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b02389c7b70e251b0e3db86c28c8f1e8c32347a18f42191a3cdc79b0c8d3cde02b8f369d7b01c475e4ebf80e23afa757c0451d5d11260398448812701b4049408f80da023a0fec05703f9112e039844a889f01cc227420180ae08020ffc05703fd080e02b8202846b01c411a422d80e208b2117c071045d08c60388230846701c411943fb80b20fea031c05500c50236036808c811701b4045409180da024202fc05500bd39de0378e76828701bc0a1414180de05020a3c06f028d0ff602c83fc87ff01641ff43f980b20fe274bc3a11d2d3a2e0678e8a8b0f00f42c3420580ae08127bcc5c1005535d637986e18f321b8210ec06902fa0cec10e81308db31cec25846b584c20a3a200c0590801087610e86d90d691c263b487088e0b082c61a46c98d921e943824d679aea359c1708e189aeb0b9416f8d749eef1a5c359c7b50d653dd601383dc9ee706d47b8c27f0d17015c3454f6f836a07a236bc6d7043939f60388e7c9edb09ec3184f6b80aa00ec02f46cb806e01543654f6980763a3275ac03b1d693d9e24980b280b7006c00a805a8d473c4403e468b8bda07fa04ac0950d161a8a2cbc4fb0b2d3d963ce877c9ec71c6c395c7b70e553d86038826f01651136039844c9ebf0a7c0594f5d81a20692228c07308a13d6e02b827101653d660be806701be3d5e1728f0a9eab128c31c46ab8d5602521b0c67d06c13a1e2d08e869ea71a8c04a4efd9dfa07da3cec7b90f3a191a7a8c29d07153d3e1bd82909ddb02b40538eec9e07168425947078cfa0d7a346c7930e0d003600680951e061a3236dc7690db53c160388f049e8716847a147158f4a1c527a6c1eb1e9706dc12a47218e1a1c827a4c67f10fd3b9e7738f2e9e233c4404a4f478082093c7a2c1b703c91a9635280949e871204743c09509663a1c3514f4185ea0e2a10cc33b04313cfe3428ac89e7b132c2be855c9e7715f45ab4f3580ae3cd279cc06904311c063dc87008db31e4c36c4f198bfa07aa78bc7450e1a1a824e3c6db0ed21a7a128c06d018e094478b488b86ae3c6242cc88b138e03c442c488b81de03cc4454f3784e207f2369c7990da53cae7958b729e6b09c477649d18d0227423aec7b90eb91eae3d687aa8d531aa404a47498f721d22799c2a905893cc6154833e9e5f0aa41614f2d831a0dda795c68516c13ca63438b729e4f0e3c77bc0c51ded3c9624a80b29e4712842c94f0f81863c3a790c8530cfe214278fc2d303c93c661548f188daf025478186d69d6700ec7594f1d80aa033c21680629e371e943644f0b809e025478581109e330b0c770833e8dff1eec37f4aa3815e0dda550caa10cfe2a8a34cc7b70d311b96372828c9e03191c780876e9e2f01040454f158f6e1b5a789c173029e025403d8f118d461ed434b4f0f80da00dc04546a78d4e025238ec7a50e391b3636687690e3d3a2e01d8e8a851701e414586990f6e1b9a786c48f01651ab63d286ac9e171ab43d286a68dd70254354828f0d1f1a3c3754f099d0a18e277bc06d02ce3bda783c7930d693c160db82348d171a2c39d84ae8e331ed438c4f038f6e1a920a2c06f02891b2e061805a8d5f1abc3c986ca9e031eec3cd41ef80e207ba77fc68f0d991e1e3dc87869dfb1b3404a868f0d5107be13c823083cf079c00a81ee9df710940304ef985161b9604a86e50f6a1a8a77bc03f01153bd645f867f11813bce04d8ef1813a0dda777c05704fa3bb60da81fc80c301540304eeb80ae09f40da81fe8dfb19fc4b14371802e00a40f2414980de05221b7c371015a0dba349c6930df93b8677086fe838306fc0e086549ad3043c0f98d689dd304bc0aa4ee78f521bbe3dc86ee9dcb0ab416b4ee39d3200aa37cc7bb0df13b863dd86ec9dbf132427242eb821e0baa76ec1f305d11e7e3cf86469db712fc31c4ed98d721d2e3d6874a8eb71d6c3dd86b69daf14bc5e646958d2a1d6c2ad4ed5808a07a23b1c55d067e1c0e3b1876d0e053b4e3a38ed18f761d6a348c7570ab61a443af47538f761d4a767c0ef05893b3635c86f18f5a1bc2765c38b1d930a8414c80b29d8f132c2ae4ec58c6a0e2a761c66b0a563b0608785069d7f09e41164ebd84ee08ba75dc4c709c538f6009802707ad33be677823f1c7906e60dc81b706a13ae61a683511d6f01c40db8279045d3ad602a80cd00b53ace02a842f00c13ac60d381a503120e1a757c2d101c6040a28dc3a10a353ab6039849707421142755c5e50ca93aa6081802503d51b1e14686c70f6a1b92753c09b013e164a752c09f015e0692751c05907f619b41fc405d80aa032c02e4ea180b2125c1fd85e50bde195274fc2af05a93a760c585929d370294055802a9d3306e40dd86549d2f016424b83f89d2b12840594e938c92193c28b4e9189263a3e0c5858e9d1b032c3b3c05500b5161e0658055084a01720d6c4810962161c39d87b50ecd069e0d6809b034d3a2e02a842d00bd3a2602a842700bd3a1e3da873a8a3701cc24b84488a2b146c32585148b23062c0d2446580e60e6c232458d8b2202bc2c64e8583163a0e249859288330154248841907f51196232848f08913a0626b84d90ca60b5473fc1e303b600aa73ec27b046139ee3d487718f721dc273cc4350abd39de07481429ceb1344269802a840b06f413b82048a5315f4265855a881b14a425483e30819) (q (ReplayFast.packedGroup 6 0x200c0a781511a11200e67e806d00e2320c0a68cbc8fcb01b40388cc7029e36c23d8c7b10aee200a3d8c333014600840fe823700da01bc2ba857110161ec40b7838120e21a1403980710fca204c6b7881aa0e301cc008807100423e6430f81e90ca20b623d8c30901da1a143f288130a7a197c26484e50e9e1ec433a480b8d0a202a401c6851005371e21a86089aaf37546ab82e51b8d41be29b8ede8fd31f9434087e89c67025c05081a485d719ac1754e0f898e149c272401f803e00440824d6f842e10d47198d6f05ca383a836c5af042e10d4306506b899214dc079906989ca419e16290658dee1d42831c2d306654186036807104ad417e2658e789b3336641728d48a0bb0b945da505b90421a0441a50598bc6195282bc7750b91363e0e6901099fb01b4038806f195e363c0a98cfca0a316bc2e54d0b80da01c414e825499ff1a1440d4cbf80da01bc67f90511a16054465f4cff99fe364282ac6930f65414e2bf855c996b054c0a68cb499ff33fc0a98cb2a0a305340a78c88a09f0544661504d84ee06f40ff491584e24122483c043011d23e648a8907076223e219ec6ff0679070e0e181c50ca9412e32a81c506a141260da81fe88773d8c21d4fb787323eda823c0d1070a0a8a822c0b9017a2dea2cec59d0b4e31c2821c18d068e0502820c189016540fe068818b016540f624f83fea07709bc30c822ea07309bc1259037836e08b281ac027205239d408250338b5e173a818d02d016601bc1a8502f88ae115464542ef80b21452173c2e70c7e0bba084c04502113c1e783869d00f540b60388279016540ae30d8eaca05316f4364c66f0ca90d7e13381b305ca07e4364835ea04f0a6c0428254a04b09740d882390435408e058809f03fe005402f50218a16407e24e83fea013125c804436d831a0d1c13c836ca03b0d1c75f501b818e023a80cc1690711405e0b58254a02b0d8c15a834aa02709cc1bb50118b5a172a807c4c70a421392806c77b0edd04363b885ca820f04340098106a01709e41ba500987420fea1efc76d0f110f561ea801707bd401e064808ea00b010c236839b07ad400e37b82c2a00319442ec4fff8e6a11827fec2af06a13fee3a487710b9219042714ff983be0b627fbc2af05b13fd6338851c9fe719c41804ff1899a13e27f7c3cf0bb13fb67708f329fd7089c1a84fe98b6a18627f3c27906e53f96389873c9fc716e42db802a9ebf0a5c7af46b78dfe1ada7f0c2270c353f7e113834a9fbb0a7431c4e4785520d02711c1b7045d35f63d587889acf35f46b38e471c453f6e2d7860c9fb313242af4fd784f20d1c79646bb88be1cd435d4fd580da03140594fd380260792209c39908260fe27b2cf650bc13f46021808c9f9f0b4c02281ea9aff3f3c0bd8d7e9f9f3f3c6a781831b593f3e0c0817d030a35426bfc17f02fa35fa7e6c6990e353d9e0c580d31ecd3f2e2dd86188e131aa4384835c9f9300dc0464d7d9ace35f2723c2e505c6391a7e3c0e7055e05027e2c0cd1d1300f47444f798bae15b41ee4e6f81c2061c0ad81409cd3079c0f482b105ad399e05d803308b601f2215c42b00c51b5e2e18f788bf317e424084891ccd17e6737847f1cd117d601380e301ca10042fa85f90ca90e8e2e2865486770e941d18654801701a4133833b0d56002c39083e4867701a4133833b0dad3f0e23a816b01193f0624883fa9f7f1dfc3af855a9f7b13242ad4fbb8c6a18727dcc2ad05a93ede20a83fa9f6b12043944fb380221d9a7d8c27505453ebe05884c29f1b00fc7c64fad86ea3eae15a83509f530d9c0594e9583223a527d3c105021a038c16a4fa58b4e12b27d1c39307c93e8631580b29f3f1b3c7cec70d0c493e6e1cf83da9d2b0a0474a4f998b6a187a7cbc2a906793e5622d807a9f27033c3b34f9189220fe27c7c49109853e36064816d08ea02327c5c02907b13e262ea81e89f0f15cc2aa4f859d3207a27c1c02503d93e060dc81e49eff026c1bb4f7d893e0e641fd4f7b83120e040d546d98e521b627acc39307cd3d4e2eb83da9e9f1a4c3234f1f819211cc0474f1381a606921cfc39f073a1952781c6f90dd93bf601c8766860b0544182428b84be081c05c8031047e0a2a758c0d309853aa626483af09c53a8601d87668f7715d408147b9811e15dc045430581ba087217ec2fd0c9a0c12366c6cd07cd0a2e032828a8d47019435147b780a23bf23dac0b71e251eb61d08ea0843b099c10e421980d208623d2c4811e051e8e1308f4e8f3f09a47ac479b8aee3ac23ccc5751d611e5e0228ea88f2b011478f413180ce04c20fac05103e901f6032807c843701a410d413380ce04ca1f3c05307cd01e60328078887301ac21c43e580a60f921f4c05307d107e602881f883ef01440fb4111809e044221bc06b086d01ee032807a80ff019403f443b80d610ea3bfc7ad0f3d1dce3d6877e8eaf1eb43ab476d8f5a1dca398c7b90e611b7e3dc86de8d8b1e9436247298f6a3d4a387c7b50e511bde38786f68dc71c3c37146d58e1e1b5235fc70f0d7d1ac638786b08e9f1db43a747378eda1cda393c76d0e4d1af63b686bc8f171e643c547818f321e0239ac7990e691c963cc87248eeb1e643ba47938f761e6a3c2c7bb0f091dee3dd877a8e1b1c343cb476b8e1a1daa3a2c70d0e891c5e38687168ed31da43ca46c18f26) (ReplayFast.packedGroup 6 0x100c2558e0f00aa2eba255c40320fa41ec84284ab0b3a15ec25582ef0806015440887f9081213f4203880709ee3162849c4031c1d421602c8055210a2ea2408c57b05de01545f98c6f179a168428188108b3b15ec177805900aa2fb4632859d178e13fc408509183a2423e165908d8f861742845cc41188e102462247b7840e1eda844cc6908b22e3a83dd07b1047207433f8822a10f19d43c987a6a10b2ebc2048baca0f70154253854120f62eb45d79083880602ac04c8f87098542060d9821ca0fb02ac04c907ca0ff193c3248518a0f702ac04c840320f641f626185730032003c2bb8104a0f7129c02a90790a8231ba83cc40320e941de2b48592a0eb13cc2aa507380ce1ed2838c68110611fee37782ca8357029c04c81aa894f016402a87fb094e3102255c0a7013205a40d244a78a8201643fd805518ca015c60a8bc7094e12ac20180a70132154c27d85a917da06940d58381189e060417282690f3e2f6c0ae815b17162ea403280db1e151fee20280ab014e01543fd8c5d20060154202840918b6100c2aa505b872e10da3fdc40320b615543fd505d814e00642bb81428ff70074007840320b60f5c20480ab014e1fec2b78592a0b7102427887fb0156029c801c56d0b252e5e7dd8b9916ea053c5cb4fbb9f762dec0a88bd29f77054c0a68b789f6707442e84f9f8b5a17227cec29d071d3dde02c80551eeb2ea42028ba69df703cc27447fb80aa31d23fcc7fb0a4214cc3fc47fb8ff6148c4084ecf8f861722719c7d92021389e15381cf0b5a40443348f009c1f383c40885410ff1383e295852f0ff5375e5db811d17d137565d1811917291abe0898bc0822307e435781109b972f2c0898bac9b6331245e7811917e9369e2bb81a49b4b15d42bb83d68fc3077c3e5d00105a91f263e5830d062a1f223e5c7cb06421f826d0c5670891367621780628f6f097c3db4d9b8c9e194c0e34d99846a331e15a834c82ff02ec0bf81510ab23e547bb8cc69b0b0e4c20383e49b0306bc6bdc26b03ed1b7601b86dc9adb00f477d4d5d802e007401180291cea13e2396c7150e59356624f83fa9aaf17cc8244d09813e0274318446d88da33fe1cd8448998f03740a88132997b07040fe4361830a09b41b04cb382f6037c0884cb187020d2a652c4d719430ea432a4c9981c6005415881028f63060408846dd8186017a10dc0530bba01ac30381b304363e7c0fb421b8f62086c7ce86dc8f630a243d88624984b0c9c18e88ca97ab0f4c02285d88c23126c30883a9089527163c5876091131bdc3d98674905f20bc07780f3111120be42b80f113891fa603b87e8905b1334415c6710ca920a601c806090370ecc40bc5af0b91205631e863f20d1203e1d885c88fff062481647f187663fea3f7c7370eed1fb615980f905b11fae2d7876f0f0a18223f4c1591db2139a3f2c0131ee91f8e02180928fbb16bc3edc5cb0fb3400c3bc47d780da01c40ef82568f9b342c3b1c01f0ec61fc43ed87e30146004401081fd0f9a0c5c3eb81f30fde17f43f681e9039a35643f180a301420b941bb8dde8faf1f6c039806d002201c40108e0719aa386411d823d1c22372431b81e90bae11e470d8e1508aa1faa3eacd811af60b7c6b647c781e2383a3b1c7d5003e1fa43b185730ada205c3ee87d70aea1f1a3ebc80501460284036806f00ee04bc64c8cb105c20ddc65947638faa203c3f287ff10421f743f4801f01460284039806d002201c4010806f0fb215bc2bb88170f8e04bc3b1882f1f3220a40f4837703fa1f5c0e68d991aad1d8e155807100de085c6d38da51a96167c17087628fb312ec3ec47ff899215bc40b47d98fba028c0398071004218cc30e882f042e07f404b801100e21f5c02f87d90bfa20b40f98c0c8fb31f5c3ff880f0fba008c0088071004220a41ed87d88fcb007c3ea87e9102a1f9430087d7100a203c3ee80230022008441483dd03d20ed40e68802902b20144078821014a028c04b8023002200843ff83d7098607f425483af1c4e36141718e4e900737846ae82e31b951fce0e685d08fcf1f9c652845519411f9e22b84591b091f96051802103f91f7e0d283888fb307a41d981cd1bad1f56342867f104d1f4e1da87a18f421d3c271401fa0b6007c685867f0fbd1f162e587c38eea1bca3dfc2a71d9d1ef615382c4803f416c00f867f0fe51ec63b486a8803f416c036807100de1ec467f87c50f7e1ef43e18803003e15b42b987d50fa604bc03b8cae8f871ef40088e8d198e04bc40d87d48f7f008411b80a1012e1efc3ca81a510061a143e147bf8f7e025c00880710fb22fea3dfc0a3004207f411b80710fca1f9c60680a300da01c465e8bbd17020dfc8238c2517ca0b940a787be8fcf025c7d947e5812e0044038806f17aa1f66300805e8f8b08dc010801103d233fc82d87b10146028403887d90f8a19fc1bb882b039a37523e2c237004200440f480a303fa025c038806f06a61f940e687c50fce1d9c40d8815025e41746d0481b8142025c2b6801f034a200a3f2c0a3004207f4008807100de366c6ab87bf0fca3a3440d47d98cfe1f6267fd05b00e601c410b8d091f7633fa6cccdb1047a36646ce4db1993232b41728cb29a13416c3d880a3014238cc67ec3770715331e038806f17a932f61038c20903701c45fd4813839a4142401c07119fa))) (q (q (ReplayFast.packedGroup 6 0xd1c87b8a31054e19943bf84c7165e19b4652511d8d022db45808fdb076a1e2469b874b0b3613a288dc9df0d02274a88cc223043e085421986850cfe275444d8b5701ea3f6c3c486f10ace439c87b8a32a22f07cc1d78d24a1d7123c8755115839e4042889c48f08954446254845c87bf0ed41ef510f8742125c225401b8036443c8854fad82863eb2887c29d08de095200dc56f003543fe33685fa964f160459350fd8026005c0a180af08a143be3c4876d102d43b63818340803743bc87f910b21fa4404039829d1fba43b423484510036442412c50efa1de442e885910d8d0a1a1c33f8a98a217442c341868916c5442e5528681152d43f605680af21f9442600b81eaa20f00940a444bd897a02ca882c4d70055183e2d886610c1d440e3a78776a203126c13d90fca1ff43fc058826f08ce433a87fc235038a06dc23585d8a1fb08d40148450a1f7193c3248512a1f31ea43778749058a191427250f786c636623fcc7f909c91dce3c4874b0ee6139c27284070bbd43d65988ac914663b5e0878ed6a1e7136432a4ed389923f6476984e287bf16bc1ef85c89cd72d3c5b88ad3167a0f8c2be8e6a90eb19fc43a50f196be15fc5a550ef853a43b4228801708de0964233829d0446433c0f550ed896e43ae24d8638a1d31a043428a7aa1a70a6c12c4f5f93961a044e14ee19c8e3b8479743df87be183200dc01b036e3d7c12c460fa1c216c4311860e9e5306dc2ec49afa1a6275434189ae95432a843418f28a1cf0c3c3de50e587a2438e0f085d8a1c31dfc3c450df830e02ca86ecb570cfe2d5286dca6d0cfe29aa86cc4170852145286bc3df0b9543563fc84e8a1a71a2434089b2a1a3038408545218a6614d42908ab8a19f18e413d85fd0c614336588867f1625432e44c90c98cfe226a863c9d3218b19fc4ea4d439a1e350c2d08d44a18714cc29a89b88437097410d4f7980923de22b0c0bd0ac14306065806285230304148435f83020d7a2fac49f0be912ae0c384aaa10b00c4842509b80a2426a612c32b18493e5605d8f948433099c10c47a5817e1e923d1c0bd0f4542860df90a0886f11f421b47c1831e1f0285fc18f1c1d06ae01781aa9f8703147e150bd855e0d2a0aec5e702b942ee85a808f2173005400b90b7845e02c422550b5813a027c1178029089542ce2508c3584f602ca602cc05040e30d2858c49d0a16104a857c2470e721182856c34707151ce63718738a157074412350a9836a07f217fc2b505fd429e1388202a14b073410890110ee21b42851c025002607aa850c2f30401427e0da8200a133194c1815093855e0d32841c0c9012141f625090778322164a827c045021536561da9032988331048278d94a0bb199c32e866316e1048e0918b949fcb0d441258eb89f930ed41d988f69d7b2c6c1da8af89b4f06bc13481f49af7030c7e44857836e07a241fc5bf005520e61cc8f90886f0e5422a8436903b0d441bb48118bd63562404c1bd1d79201e0658d9c8f83126483b47b58b8210fc30c47138e261ed442281cf109d1ed60e581cd10ad1c4e41b883f03a220e2255c15f0349129e113825282bb192432781c104e207fa098c40b08b600cc05d847f072604c46c2871b0e3a1c4c39f83b70a6e12b2098c40b08b600cc05d85270a560edc7f284ac801b019c06f817b001902a6293852b0a622c42053c0cd1b3902662ee8d7a80af026400787b8809b0574053804d00aa2f3420388091789013602a80a702ba100c0268bb71b4e201c84c404d814e057420180ab01320074007804d098641f484c404d8956029c02a87c116ee054c017806500ae2eec0ae80a9009a006c22981ab0d2e1acc3878577094e2f2c238856f08ce2f1482e8bc907262ed4242843901ba05cc3da81310c0a18dc84a833904691f06053815d080620443e090989023100c055809908ea130a2b0c1530ac1029e408881d0956044c053507b880a31c2053c4030156029c04c85550aea15cc0d284c3213d400e26484e28f6f06bc3db481190222072707c5690285369617b82f10ca933660f285d8996f01940358cd898c3137c32a4c4182a6053465b4809a126100c05580a700b2007400785151012400c1eb481d8956045c62048098ae6202429985391039310602a815d0956100c0898bf31882316c2028da718dd310602a84ab02262fcc20180a7013200740078da503492f6e3258653060d1f0600e800f08ee41f22b0c23f00f1129e25387c082bb015402c8bc709563104707815d20f5129e2d084a68357054c05b807a82bb016402a8bc701b6100c0558099210605746318577098505760d5805500b22f1c1c08c4f0302015c60a83851866097c172908301821584785879f00ca2f6c0ae8b8a8ac3015402c80ab014e120423e8c6718c215842c95083814e02640d2480d8ce20c1a404c8090a7e20320bfc03502fd41ee0898bec9eef1ebc33a4e0f89f6015402c84031c1e154c63244ab8956420c7bb5079988230fc2028c449eef41ec7bb90790955427e02c8055213b2fac5f8840517d9426e032825f01721aaa84ac25f2129426602a8bc5212f10145e54f7780aa3ddc5d6509584ca30826d3c0ab0132130c0538da6a10b08fc03e507d89e20f5a83dc4ab1023100c403c4f10aa91fe63a886f705951676329864d0a3913f66208407187d12ae83d857b05de) (ReplayFast.packedGroup 6 0xed426487f3054e197c780401b80361fe614e910a8ee72db43418a9a8037168c875801b0899166e1da8ffa87bf0ed440b874d09c50ea61d483df0cfe44721efcf2b0753168c2198cd901ea0f7c1d4859b161a114487585fd050a18044b387f90d022d6c5a08ac70b62188c3308a3f09921dca3fccb4f16c624e456984c9039614cc272874d0e8e1d443708ed10dee090c7ec82c9042a43322cdc3a907be33642cd84330d02259c89581d121920ecc56385af0bfe2d6c7ff85ca8b37168c1d483df19b203d42198b4f12ce44ac5b181d10b5e172c264876f0eee3b443a7855b0b361392151c09f01620a8a1d4c3df19b2052c2d1801b089a113c05880af091e126c875802707520e6c7ee8fad0496176468c86831a6e23cc3fc8a9a9a3334dc49c8b6d0ff30ed40e790c887bf336407a85a30cfe1a141ef910b131a2d0c2648d190c0224b456481cb064614e43fc4d198d0a19fc4c6843316ae16bc0e88f5516ae26340e890c907662b2407a814b1d5a3b3c2ff9015225241345ae90fd21a2079c6888d210bba34621efc14b0b4610cc00d844d089e02c4057848f093643ac01383a907363f747d68215049617641ef50d781e21392867c68513a9433609682a506a13eb60a18fad069d3f6e10a8fdaa0cf419c27447b78f6e3202864c0f5222e40ca862c215202942ee86787769183073c46050b9876a17224d2c65b1349168e2b785a2a16f0a9c16150b58f860b2a857c66f06053ffe3b78785147d0bfe40482fe86370c6c49c4f558c42435c3044ecf8b5e03d43e290e705960c8c46c4127821e1d44358812699b708f47ed48178eea205a652c46119431fbc40b45a38b4634d257fc6210c71277602080928fb70c3c3ed45a38ae2168c4a5c5a519491f663ec8d948eff0a9c18782c28b47168c88c45a9874e32822d1c14b0b461dfc66c80f50b522c34225809f093602442fe8aff21d6405430090a70ace0d3c1bf894b0d76259c03b89dd0d0228c45ad892b0c4607cc66d49dd95a6290449c8b630a660ebc0e5830b21a9259e4cf86811315252e342867f146624b44c68aef16ba0c3c0f9807719a916a666c85a30efe10cc4ee894b0b521a044b380771eaa2d524b3c68115d916a64a584330efe168c66c89dd01ea159c1a882a5056a2c0403b8f5516ae28dc4b382c50de61bd439a86bd08be16a40ac4967861624c24a5c4330efe168c66c80f512ce159c1a882a5056a252c3408985128e3b3c16286f30eea36547afc1cf116d3b3e18588b69297264c4c6894b076a3b3c16286f30dea1cd43a791209d9f0c2c460496792de1a044b349dd81ea1a14343867f1d9e277403b8b571eab07441da90cc93bb2a1c57b90150b5e07443e289dc9d9f19fc34380f512ae264c4b790150b5e0ed44a58ecf21cd3366440911a961b00a400b8cd895ff02c404f9126947f16c43118608912f01dc23048818d0a43123c7c2851ea9168e2d1878f0ae2223c34088868f1f168c3bf90b7224a22043c78b210d022c3a3c7c2150866225c7ed878f0dc626240e8824700ee26f656d868115a926264bd868112e5225e58c8681161922062d18f5e8f1b19fc4e545a38efe42dc89282150866168c2b8878d114a1a0444b478d8ae21e347ed87890eda20643898d949033221434088808f1b227c34088928b4b1a1486445a3a2161dfc85b9125217242ec85a82150866052c08589bd01ea16942b385a3225220641da878d0d0226240e88077215d1e364ce878d00ee3ffc379481995d61a0457f478d933a206451f45a581ea085421985672252168c7ed87890f1a1bc43b6874b0e6e44bc1da8d9508ba13a40e781d10b4a22da897c9dd0d02282c40c896693bb25bc509881983a20a9c16446bb95da1a0458045a380e610cc4ee85a30d0220644c28077192a19ec33b8c89192e0d941b3849b0165168e5ab899300ee32542d1859f0d760562895cb6d0d022d524eecae713a31a0457b49bd937a27444ee49bd886644ac7ed878d0e6e26f41da846100ee44b64a18681127d26f64e08681137944ae4ec8681139d44a615a83630699449e15190eaa16f009401390b6a24b42e4892802919b30ea41cd8cd8a24b112c74d81c5036e447e2ec860107ad3c66020808c8eff15bc3bf85711e313c0e1748f030f793c6678c910a9a7334e443ac68710e9445e3bb87790dee1d3c88b82c89e330a74875825304aa112c0208029011a02740648fdd1e3218c288bc64509cd43de064808ca19f1d3c27450cd9b2a1fbc230477f8efe34d68668aa18d021a14591477f8446087c2b785710efe17f42b38d3515420a7487b90eb040a112c3008027002e0e6c0859117223d34d63bf85670ade088c2fe821f042a15c4219910b053a43dc87582050896433c3008027002e0ea41cd84c30216176406981c9071e0c2488b911b1a6a0b2c37986f50f161d3c30686410b6213945ad8533159d445e342867f146627545ae889b15de24b456480f5222d448e18588f2a24313a42d2845c8eff1dfc88cd119223f2dcc88ec68116bd4466342867f16c134e6453868310e534de542868316010f7e33f8687150e0f7c54e477f8446087c2b7857122160a74875844b004e005c085911922361dfc69ac0f5194b229c34088988eff112c1cd910b042a10cc88e8b5515da2d8c2d78fdb076a1e2469b867b0cee34d469c83431eda)) (q (ReplayFast.packedGroup 6 0x19fc557504ba23a00aa7ecc31911a92abe2ba8cdb13862c4c2bb85710a7a2aba714c04907b2365601481e899b715d4323431b86362a9218ec31d136330944d849c38aea1a14323474b8aee2442323c7352256270c4c5874b13a607445af85af16c634d488585711cda191c5189129025a336a323c2a70cca191c37b82c3061624aa4e1c967221634d43a58cd922321a040e885710cee36545209129025a15dc35d89c31fb136562b886770e9633648708d348ec30a14121474b9a6a44644b385af1b2a15dc57683b50ae245b421a874b025a1d848294d95855e446469a86810ae22d3c2bb904b1601336e2bb8aed20a6270e7148d948f133c5c25647618ebe1d843b68cda8e970abc7368b5f06a23ae410a82d90c1a03b43c4874b138543be8819002a1cf43bc30550698182098c3724d69965e28c44958b5b1ad214f42938b2e8a77132429d4fdba0ca139a76bd1550dd92abe7ed8b609183074446047a1898e16bc3d0453b81e614ec83445078a9a2c0c5578ed7142d0b1616290e70a0d3f6e5a18aef1fb62c4a8b8c76f20a13e0e0228f82918323044a1516f83920b62825c5371fb5182e2d7860a9f67412c6f84f5f83a23ecc12386e30ef13cf60f985e0897b043c33584cb0afa3cf47af8506896b12d425e5147938a1822870c2a7061a41aa7edc435076a400c769874d025a1e2c7ed8350a193132c2be90c91e7938a6768876e902f205c69f4dc3876a400c6c4d1030ba1205e6c481131b851cd62ba85770e6a205c8858d3522320abc2b890e1025a058c16b82d9065e18042aa916d0bfa175c84f8e290cfe2bb45639145228d38a65b1892d146626845ae853d03e638a28b6cb430cfe19da8b5c5170a3212742c94a838d0e2a0a8b4c2a7099241a239ac8170aea34d48b486850aee1aec33b86010e6945a615785770aea04e48705167813e16528b2c5411561458e05784c2a2c3458412150e18c0243828b0c2152179457e26b83eb075545760f98d6aa2b71264226515989ae19528abc48f08994556768855ca2a303ec0f182d887530a9c0e583a8a29b132c2be8ec2a2932024899c2f50695402e1a8900b0699205e2b88816a223126422550e186a20d3413c914c902f180440b4a27836e44ca40bccd90aee452440b8685144e19da51fc13522a1289e4c0873589921a04342911915a614cc1d791110e6a138a4c0c6850d75205e8a48577102e15d44c08a311cda2d045af82a715da10d45b186650bfa2d6c8708a3e9303455455e8a27130214e4153865f061e19d43d486ef0586072c48f5155899219fc88c8a3315922684153865f0a72400c3a387930b62454e2fe8b5ca2a3057c765514f899210d429983af0952138c22e87358e6a1d3240bccd90aee453c2ba91512216446433b86bb225213240968e79228a1d7c3a58816a0a72bb47368b411cf22d7a7ecd0531fb22c0421a8b72a2a32a84588514f8aee442c894812d229219fc88c868516862684577853d086a3b4a8a6c5a3045e452e00a802907ad45262ba8d34a28f10d46fb46c98b661b22829c4c920a5268657783af15910f0e1e185d886530c6446183291341286632f865b1431451629b853b158d2ace589853f1565450e2a18b12a24719b42c98511094217ea861ca310a662812736cb4109922c424e1c4e7162126de4db89b913a614cc4e449b7936e430c29f89b4936f26dc29c89c28a5b285c29c89fe8a472b1c5b18b5f165e2d6c1f186231cd9148629185210a8602a458345238a5a448c291452d96062c442968aaea247149429c8ab6863b0c9418e91228a472b1c2918b2ea283196432f865b147544fe4d98329119944f61a6834f00e244da89dc0c7120d44e62988545156d163e04f858ea26f0aec15e802aa26b3ab428e5123a24627da899c26f045d43862d890e0a2232c045698435222144c60d0838aa25f072c1615127893e0fe2892ce9903c90bfe80a836305fd439e3778754a1931d7c3ab8ec29ebf1d5c3af4ccd807e022a00dc01b22312c9e0cc81548fb715fc593468983a23d7a0f6c6891255006e66c90c921ce113424d848f00363f74885401b803615d40f6467796821a045a741eda192439c2278017161a00a40f6844d013e023c24d848f0fb644ac35d894b12ce01dc0e88cd119a619dc6665121804e005c081511d8cde16fc32a511b807e031c04551178b0615fc59747db8fb633626f8c351069a09e411747dba192006c88585750ae63ca4226848f09363f742278029016208bc01380af028644a41a882a50cfe1a146f8898d146616bc0e887daa1fb02bc0a150e78ae6006a868c58316554336328834aa19315b400d50b58bfe2d6a7ffc67f10b93fee4c681cb1259255e543807712ad3eb633686549eab42d48194f2b8f8a0b2a51fcb63147e2d6a2d1c5a3045d3ca6226844f091e126c7ee8b0c8037006c69a4ecf8c420a1431c4df7875e3b4a6faced316812a5634286871529336e39a878b1b2a336c2304df196da34de3428b56902f03cc27245a38b723ca200dc01b22310ea618582c280370ea42d1881700362c3422785771295205e1d485a30036252c2bb88169a332b4c3408ac6902f3364885844d089e02c4247849b0052005c1cd81ed045e405440b89670d7644ac1da81d11be237dc6fa86778b3e19dc5b148178cfe1a145ab8b43125a28cc4c68aef0b5e) (ReplayFast.packedGroup 6 0xc7c58042e78f521e9c3a486f9236a350c6938edd1e3e0b9c5688e610e9607cc57d4ad195a207cc4824f1f940e39845094edd963a246450e81f305cd37ee5e68d2782262fca533c5550cfe451462d89e714a3461c63a49e796222bb41d78ac6857f442c15f857702d6279c7ce838f227647222fcc4870bf1279e15f910b02ca44a419949cd96e62b4c580914f169d241e7368aed16b62d04307c4350c1d1ff66938d0f1a5e34fc6a2805104be05e405e806b0dd5148e33f86810a450afe2ba82be867b233433f88ca857f442c36e82bf06120cf42b8857702d63e741c780c7120e023c2ec8015002e16d431a8233089e15546d285130ffa1a048d58c2a8ffb2d7c6cf8dfa8a2719fc1cec68523950cf615f8309221601042bb816b1f3a406c1c742bfa216052c3fe85fd0ae215dc0b6816b02ca144c1d68043200a0f5c71e8029003a16dc1cc839d1d52020c14e825313f60e2c10a8fe906a618ac83e902d06d646fc15f86550cae0cf453387010e9229447cb89cc867b19fc3408b111cda29ac4e989e709c60cf43a34ea99e3e44fc483861f1bd7031c8cf45138bfa1b742ec85b70b7216d44fd85130aaa2c2e6d28c4693f70a74129838b102f09e411a4513889e192432786dd046627ec1bf88170a3e148458586390192124c7c78512961741f46ac8512902f0dfc119844f0dba2c2c31c80c9092615546158c751bd631dc40b86070cfe43c2585c44f238a0a042aa8b0b239e472a585c67f161527ee1c5863502ba27ec6d2cab30cfe45124fdc55513f630ac2aa8da51bd7472c34291aa9adf37346b7899e9b9b450433a87a90e921a148da4da58cfe1a046cf47cf922e1f3c49a4d9f931624ac0e589d293f737646e68dfb1a3a367c8408dea8ffb175c2fe910b0ffa15c42bb816b13f60a747ce838b0baa36941994a678df61ea433a8a7b13be24e45b88a4105523b72528ca5d14ce29447548a569e2f2c4457689d3158e2d0453583af1e2e3cba7a3c4c31fb927ee02081e50b7227ea3fec5fd2216193c2bb857102d627ec0418f9d1e8e46f479485fd0c9e27ec14e838b0dba01b4199855506d20dac3fe8ab32396473c7ee84931f1e47328e7cab30aaa18c483e849f239b145434289b2a397464c63551bd8c9e186c7cc862b232f0e9c22447fd8aaa17f433f87fd228a02cc5858fdd09263e3c63a8515232d2c2e31984a1093e31d428a911716162d024fdcf470082079404790070052031c31c91bd0c3e3422296c52d0a7e27ea6fbcad316462c046fb8b4ea393191c2da85d9008207940b281b88b1f026c2c751c784fa07fa8e2c2810c61470e24e83faa35746ac4cf51c194f60d5452051bf8a3e145429051bd811e027c22451bb8b6a3fa430f81b7234d46e6156882aa36f111c7f4508181ba42028dacb431626268480149b38b1a26ca8d9d0eb08991f3e4908903229e243a026c04d17fe1f3a8d8c68111f927ee4fd89ff0a6a28128c6c903122e14cc4954d6f948229ec5b98b011ade2d3a525d18d149546be1cc91a0939b272c80189cca27f08cc8d38fe897ff44fc5ff51398a8644e28d6c1cb1e5d46ae5b9821714f546a633890f2a34f187c316822ca34b03dc01551a3866a0b528d0c2b1056600aa8cec2b72339467e68486389e3f010c78f432792c2262c299897886370c6c33f8326a307460c8a2513fa27e30ba24ac4950985467615c802a8927124c261519b84fe07fa31ec63d09c546660f98e129497292c1ad89f6a32f445c29191658b022ca28a2d14522ca2c428cac7ed05b20ac4015519396c2464657784351685463e53b862314e544fe1038c10951b03fc16d4a8995122a32612c67109b20ae432a4ab3984a290e5218ab29cd741f4406858c936739ac5b1431f95a60ebc591431b93660c7c18d89de93672a9419289b2863f0c7c89f49e586ae0d644f250c3a186286a612cad3164614cc5b14a438a7214d456449b18ce61952193c9b1184a0c84479431194860c4419388d6948727dc18a88f293df290c1ad89eea31b0d641ab89ec90031ff4026867f1001462e07180e50ca9437632c90dca31305240b749e785520a9c4f351878afe2c2e5858abf15c639862548e60967324ac0f98b5a8653196c59c431d86520c72730c3af0a6639828c2d18522150ca61928328a30b15c42bb82270b6a187c30d849b00e6112400e822715223ea41a7813501660a540b282549f530d947d44a9181060a6c12a4a8d95222a32544c53d0a622a22548c5271521460e29e854512b525c629e853112e1460671190bca2ff25e4293897ea2fb0a9c0e8908da11a0b0a8bdc31913511a4633584cb086a160c3488ec0a2f316bc4074e0383a2073c45f4dfb9bb237ec3038e029ba7374c6f486071bc945de1cc83fc8ffb01343fe4ec18b063b028bad1410ce945ce0878d78a2b71ea433a4ec189963b02557c3b5155d3c5e832900299430ec4650845c89633c5c2584df395a61a0c5404cef99de37ca8aac1cd127143763318665144539e626383de955f0ecc55549c587621fca4e1c53116551cd64e28e788c8f191c39a89c321b91f66322912e8c8f44642ba91550c8e270c55782b5054a19fc69a898d146615dc0e8830f0fb22bba8aacaaf055e336289ad15b2269440e764838ea1c30ccc1c35053864224aa41fc66d0caa16f62de883e99b714f469a4aaf99b6)))) (q (q (q (ReplayFast.packedGroup 6 0x241e0db8ad0905719b4879480180de01c41a847cfa20e08b2283c0730a0d1ee62c987c10a2706441a6439d873a38bc670823d1bb90e761ce8239047e337a1cecccf04763762193ce0119ee08fc71f427589aa20aa137c26f04ea186a173c26f0459015e01e8060809b026c8b1400fa21615d4007401d80663e5200cc1b70465003e02680570ae215dc00c81a1033e05a47b48555001e0074685829d03b2095419382351ad20b9c2c980b300b246fc0554327816209ec7a342e7853a342c1108d69100202ca00ec00f009a00647b48169033e06842bb85710a2617f4173801d070e3b944838376803b175c2fe855506120e041978763003a36946e6867f0d02279c5188a6b06b6396a00ed1bb1ad21124261801d0c7218b405942e785ce0c9c8d9839c85cf46ec6b482e68a2700640268f6902d20e146d2855505dd0e9e82989d2863f19fc3a5400f809a00647b4815f02d215dc2b88057225234ec6b7800f230a0a748d98255042a17f46d28555063e27341d387cf188e0c5419089a6863f1554289400f803205a40af8d3b1ade01340dc819f034215dc2b8864703ca0c7c008800f0f7208a46b480b29adf0abc16b4d698c5643ac7f44d3ba2520e0484983328f7315547b4838507060d34329864d22d61484177cc4701572ebc08a8bcc803315dc2b8804d00ae02ac3dc81df03c20a740ec8f9d04aa0e2c13c82350b6a1554199806105ee0bc41b586551a7618ac83e863301ae40b400c801d05de137a69dcfdd1fd2123c8cb47b99b4a1ee2483c0b1050226823dcc0ab0aee15c402687b903c6018469d838f120e35a44e685550bae1a044f38c5a9ad3155433f81e300c2311c69fc685065a24b269dc55514a30b4c53349a1898618e2483d0390ffb16d431a861a8f9306340a447b9809a110c084804d088602ac2b8805702de052404d8f6b0a4715545334443804a3f4a055c04d0156077c14e8f9d07160d8c19943a793a62d7c51882a7120d02ae6d28647009a015c2aa852303c601840558fe914ce0b4c31a838e815715542da85770ae217f41d382d301ee0e241c7836506ce0a84221801d01561122221c073055e39fc2219030874f15c42bb851b055e05bc16b81370f820cbc28a86730caa0e9c26f45238c8e16d42bb8571009a015c18f8f45036e0124022803b02de04b41a3838b0c6e18d481d84330f82148c3dc86851bed1ee65898b4313423b4a291c5550cfe29445888b4113ce3b4a283c39b0055013602b82bf0bfa15c42bb85230342067c0b4855500c601343dc82d905b6194c326865105620ab4850830907020e142ec916b0a4214ec69f913f1ade155433f86811ad2141a29dc39b21d61122026c52302be06842bb857100ae013429d474b864a0cb4466453b857e14ec69d8d3f0bfa367a026c057057e15c42bb85230342057c29d8063033e17f43239129063e01c48268229009a3fa428d8b0d089212648df85551fd2146c5868449093214542fe87fd0e950136031862b0c6a02cc3e4804c8ffb17f418f904d0aaa3fa428d8b0d0892126428a8681188e141c6b4860f865a3f6229dc5fd066644a469d8d3f1b4a018c1cec60f0aaa0e72291c5770ae2015c15f85fd0a761ee43fe89b71bca1f2c16a8fb905b60e241c785d31f8a194c32680fb0532155431a911f06ee0e640c8851d237e148c1cec39d1399379615f87b90ffa17f4184832f1bf615542b88577136e17f46d28de51b9b37344e64de58d0219fc5af8aed16b62d0421a86231ce526de22785b7073617623fec5770ae216d469f85d9073638f488f844901f637d23dcc5770ae217f41578e9f0c8e454416c832f0b6a447c2aa81630bb20e7c1cd8399212619cc3dc8fe88a7715dc2b88057057e17f429d8389071e1ff469d8d3f1b3d0c9e5598327136d367e30789cd0d0a27544968ffb23260c8c6f2460f8d0219fc5af8a6b1316183c4e94d3f9b3e3fa23fec5770ae2191c2da831f0bb208ac1a38635207605bc5868047223d14ee2bb857100ae0afc2fe87fd1a7614ec5598d3f1b3e18d41c591c520fa127c8df4d3f936e0afc2b885771a7617f47f483278d0219fc1938b5f14d6183e7368aed16b62d0410b82a90c1d14ee02b82bf0ae215dc3fe8d3b061234fc7308d9f0a75398615f85710aee34ec1848fe90a77273434289d514da2c4c5648b43055214ea4e6cb23139a2d8a6fdc635071647141408aa29beb02bc8c44d9f8b6a469c6a1c0150052447a69fc057057e15c42bb87fd06121a0433f8d9f1e2d34ee7948b0d0b6a0c7c88f8449002a2b46058822c8ffb15c402b82bf0c8e16d42ec83ad066644a41b1812d071618d47f484331b4a1ff2533cdfb175d1ff63fe8a670d0a2c4c7698b4294cf2c8c7698b4e9367189c386870a8ffb1a0433f8df516211ee683e8514863f16d430d861f0c560b9e5868448857f0a7412c40578aea0b9c15f910b063e05ac0ef804100da15dc02b808f013a026c04f80c722060e2c1978376863f05ac18f474b93661a1487a431f8bfa0b9c15f910b06f21b742b8857702da0b6416d86530c9a194415890a10bb21554021900507ae3aa41cc8237053a1464290858d1bf634fc69d84850ff90b9e15f910b0dba0abc2bb91510ae215d40b6816b02ca155416c82d72252424c0ef830906a60d9c3dc9007013e164c2fe85d714ce2acc62d82e722ea) (ReplayFast.packedGroup 6 0x325421785910aea153236dc03d1d191aa611c82070519167e1038c7f16ea001c7458c90800f177424580c116ea3acc7b48c9318fa484c204873f0e3a0f9c04a80068b0f100c03043978c4a114c302844a812b05d463c4007872e323c1c98c8b000e0e4413180c108fe014c35586a9012a1d1438686db08a612cc2cf86250bb617746408587192a2e547bc8c7f204a41346414587818212cc2cc87a5192631f42c38b748b3f114c1cb8c8f07221814888859f19293dee64480d11ef53ce600b8f929baf17741c9848b07d1074e0d8823903a63ce47f68f309a5b17a482c4d29882a204268bcc5b080a31ba54ec045020929d652d853714d506b62d081ac94e334d4523ccd901ea252a51dcd171a5208e469649f593ea29d41aa8a3a93e728dc54e835514e127a64f489f306b6291a4f4c35906ae27a24f5c9f506b20d5c4f545098a1e142432a4aa59bae2fca525ca4b1549486e4b392198cfe24f6342898c909719c428b4845927a212c0798844927b03bc078893c8ab7132c2ad5217a42e34f422c8c90a42f116c22a8c8ea42b3af45b2521388fe169c20484b2a4231a14492520f80920f72906c03f0215482e023810aa28f01b48a38256a41304f4849520786a206341a55205831e158c0a2520381e603c442e4a938ca20b3c16682b105660eac025802a951f039c0a04a63943a29741aa8a8e8d5f298c5128355152514162658504823f1abc08f8b99022a2eda900c0cd00c5371e2d88dc6a3ff13347d650d7898e14942724cfb8992435a620cc4119f547f668588010c8e19448fc5147802200840f5455b886a451c2ad446380ee118a8fdc06d00e209527d5c07100de3eaa65dc15119752fee5fd91fb16fa08e45c151fb847608f45fe51f980e601c430f4c1f981a181c60f51f789ea0f6a8fac71d07cd3ff6038806f1ff92fee5c08bfb047e30828f9c4d50ad542b68568254a3e316d40138227057a3f847cc8351093604fc22451ef80e201cc7cc50e387a6438a8f6c227094e47ae12b91e9818e02328ebce9f1ade01148eb51e7a09a057430d51e58cfe26ea8f1ceb5071d273e4e789c8a3c3032c7b549a38d0a268a4e7c3b5137d261633f8918927f23244e781cd127d1a263448985039624923f7c4630fde17426d3c68114811e0e32182c28d271a4c3c146c784d21b1c6d351df844e40522e4cf010b914776042825888e711cc7e851db81ea26fa8ecc89901ea2c42446c88d01e6216a1a0c2a9042e0d028ebc227045607a279ec6691e7947560c38f5ca3a7073c18582a70fb947462fd91cd05f619520dfc27d1dde07f40df82d4a39f142c74b51cd84fa32f27c5c0151f15472e01f8092a3930ac416a51c181960692717ce2f0055144e0c78512a32f13548cb51bf83e60aac17451bd809e014c5e34fcf82f605cc5db4df78b420672396c1b51f9d0ee61ca84390e5a0ee201bc0371bed46d622c823d12d5401e0209006939b16ec4e646c7847e02e43634edd8c523f2a656c07104f63b7254fc153029a32b2524cb370a4e2c6a4faca9f14920d6c4fa51a984fa07f2687c27b0469341e24883fe860b0c146404cfb9926340c0a78d0e860b33ec0a78d068133322c6408c8d091606bc1c98407013106ce0d98304a32724bc46581d1117d275e0e581cd13ad4626169838ea30f0b4c3cb4125824a046c08c8c46824b2f040928bcc85f3080c0ff82f9038145fe0e1822c972b126467f468b82362e520dec1bd0d153be62ab81429a9f070c75f483982ee353a208c411107127f632f865d13f937560098ef8867f0aac19f411f823e37526facdf5174132be0348067195d45d656f810f14213be601383d89c4b044c08c8c869c1301a412e82391df121ee70486071c491c5e38b86a08857033c215487990fe21ec2bf8878912b219441e81f3112909de0de827703f9459624b83a10801458e0f38f6f22b30ab4197804505ad45460ae89150bb13e962048fa4a29f09fc101514581ea1ef289dc0f109d103fe07f8ee4a20f126422451018ca6193428b497192e245fa87ad0eb0c561862879c4d90a3143c61978ee49fb30cbc7dc478b8b5e1dd43c58fd90b951c0e02485068abb1c0c2ae4e71890e12042468e709e1b061c03780d31e19434e0c38140a1870304257508582c2050a840c1c1040141c623f85011b094176038827701650f96242839707c90716118822d038a1862829c5b50c3540d630a844aa05340a48388822a0531a14411501b8ca219241814ffb8ee21e1c8088fd98c16072410a82529fa7089c85e4f979fc2089c8664561805e1582148c263052117e62bd85f89f2b18548804f4781724212366c0292069002e0be800a85370aec1a540998bba1b3404c429585360a540594f258cba19d2444c8891e653c7e0238e3d02093c5e0778f329dbb034c7924ed99dd23b347994ed3899203c42728ed91dd13aa612c8257052a08d2739c08321a5398628c8e5ba386145a717d19d235137ee17b86549bef030c0474df582262efa3fbc6830fed379624784c28a5b14b48614ddd8afe28c26ecd11722ca2d02552d1c1154937360c4816e9a8716e46a14d9f89ae0eaa6b4c04d0b2533de3389158865341741944ce184ae096414b823499bf0cb4467c319119d333e156902884df18b4137863895a3085c12149e7808a0792357cbe90d5e2e8a4e6c6290c35)) (q (ReplayFast.packedGroup 6 0x196c19181cb0cea1ea43d786df0dde0f9c12391ad1466117e10a901514d901d68858ca116ae17f45ae80750cb616c44c6807708be1ccc39787ab0f0a19d43068309042e29b44968d6f0646275203acca116ae209c411871f13aa0a742fe8b5d0cb616c403a87a90cea0c8c49640758e621e1c22f860d00ea085412a471f83be06f60de900105b11b464f289f088db187c12b849b08d91aa66ec8b6285df073c17782ca8d4f2f845f3820717c5167e01980b7029e3c1c0994599804a004c0f44597844e095a1f3c7810da607cc79e8ecf041d0e960f18ff6872f18b47d0410d821a1b421bed1a105b10db68ac8fd885eb03ec16c42ef8f861732146c0a9051a14f42a18b02851b02a459780a90a6e2c1a13fcbcb175a0454622409985de02645e0811717450906752859484730a741c341f598ea31dc33e8c5283a7345c63241c1824a2a920dec3c507a613dc8ca4123848235d4161411d844e187a055c4410c3d029e0ee810105b10266055811d02450256140904080d303848424067831a373202dc0bf1f69000e0018b74805b17ac81e400d8ac6050a004c9151e6a17f48b1400780b202cc01183fa800b07040ff40038006325c0028c8d083e204400b8060800b000c64b802d190a016c78e8c910f6e003463e8c7902ea013c23f811b192610bc02b8eb3191631fc20280050d4e1c741f3828d1902081c04a400580d21f4464182070471000e0168c85001a31f463c80030012323478e8c91014e32042cf800680073c746488483005a321402d87b7001a31f463c8175083e074c0fa8c81013201a403580671906323c63d8e97201213ec2ed8003000a322416e8fd68133107c78e8c91090600b46428c79013232542cc81bd1925026678e8c910f6e120c63c804f005a321402d800d18fa05d4355876b083e168436c845304fe323c74b80990a3509fe78e8c9100ae40ba0fac41f0be6165c81190a104fe0e941ff8cf70401074e006836d18f900b606680631f8a322c78e8c91001a31f420f8c8d03ea00b464a81d3191d0a4601d8060851b11fc2028f58814f10bc0068c7d005a323c23f80a700c635b403083e7190a027404f8c8b002a005c38f871d04c610140ff87690e7e430c2ed8396800f3234131800d18fa11fc3db82f51902001c2ee8c7f1b021b3c78d870d0dd21894148828d0f461aa4302837906fa08dc6448c8303de321c1a182d9066d0bd621782f50dd21c741f3c47f00c635b4030809d19160054202839303fe176c1f342f5801a31f414887a306f20df46448c8705ea0cd23d2c5b50bb11b961cc8d288d8718546874599801a3a1a2c3c34d04690fb626c80ea84ff161c014801507da09fc1fd43ed813e0fb42cc4587805209fc1fe443982f23d0a13fc41f16e909ce20b8f90847332042f6904c83eb3234201842f192607d43d241d3991632341c9847f00a601cc20187b70872126431a8c970d8631f45ba8055019a161c7ad8f6104e632046418c890bba05dc8fa81d2813313ec2ab8584812b1edc028800d18fa10bc6b68c8b012a101464a87d11e8502560068c7d005a323c24c80730872025464280cd1eb618d464085dd192d02562ed80951d6631fc1038c8100c6018404e8098812b003463e80951d1a016c2ed800d18fa00b4647847f0f6e014c02a82390dca320c13f8c970bba4134640427f8c2a342211cc49900e611fc3db8053087202cc11c8c810bba325c74a827b1912320c1bd8e08847310e482e827f1906325c034823920d11b9603482390dc93bfe0678062837b003463e80bd012a06f4746ceb318fd10e621c8b749d0f046c63e47b7817e1eda712c4051f4536160e182348f6f31f4361c00d16e910e663c800d18fa026c08d8063085e324a1cac49f080107e623e83950871026600a81fe801b1b0c6468099192e07e40068c788d87107c86041f98c6a3212088c2811022127c01180b28013046c64940058302013c17280030d4e3c2c78d800903f1000e00180050221166602f8b7488333ce420c4597883e17cc81183fa8b0f015406680b286db389463c42678cfe445a12dc17704c21ca20e9c06904ce1a9a016c02d017e014c23e806b04b6321402d81d3012a1a9a12dcfc5205e322c05f847d014e324c7d281f58e7e1c748388c7883a711f405f805300d6016c0e98c9502f23a1a0e9c09500b6014c035847d017e1a9439587290e761c740e980bf08fa324c7d2902f084e015a0e9c47d00d610bc7598c7f037a32346b680631916026c04f8405086e0f942ab8596837b40842ed85f30f6d016e12d825d04be098c6418c81037a325a016c405191600f42c3400d80b6320412f80cb00a6201c7448c9319160e4c08e8c871ed23a340318c7f005a10b40d78207192211fc0609071001a1c6c38f8c7b1e2a1b0c77f81f505ba0b9464481d307020db4641405b8132325c065827f0bda016c0ff409998f202642cc8c8481333f14645848b1ef2201c6498d850e3e3bfc0658eb500c61d9c63f8015013209c42ff81fe81330f84640809904d617740d7820903f2321c1728f7a8b33032c3b380cb1d12322c7bc848b00aa005c01d8c7f1f26320440380631926100c2168d8519221c6c38e80c11e2a1cfc25784b308a6485c2cc8c9503161264888905d0c0a40946414f93840e375c2ee871f1dfe36027bccc7909f6032c28085031926) (ReplayFast.packedGroup 6 0x89c866811c9597024c3f180410f492abe5588aaf15953f262e986549f6b1b5c32a4ec1857a0abc08146d7a0521b5a732cec11cc9271e1a38144843300c411e81b100f2271c10c4ee78a063b9a7d6d02901f646927d2c90b17112f5e0ef825882ff2e8c5eb8b85187e310c0bf8c489f4714f40788e86980b301460b4fa1820a0b627c9cbcd05ca314a67cc0f119f13dee0b48f9c849301dc12442c5821e0a9c16241338ca6146206fc0df02653de62ab84488267155c0994f4f9e9e0bb27bbc20718353d8e32982d697fb082c5fe4de982322faa6f1cde31b9217746f44f6184560d427adc4cf1ced0d2632a834922fd39a633f80749a6f01247344d0d84f235f249fc67f1a6d1a26344893e998333040a8814f1a193306001814d198138e63038e389eb301bc86f4ad18dc62b427a6c497232e3a5a0a4c16f0c8e05224f9c4e901ea27ca1b9c0a11ffa0dca717c6710a3241fc3298cf6944b19745124cc3817602fc6614d878cfe24b267bccf71c5d328e2b5857891f3195426ec4dd09b600aa3f3c7e711f2328c22d8d869b23120c2594d53a09e482c2ec4d4788ee3f425e9c11d09363f825dac19910d920e67e78bd302ea2ed20bec5c3044a186a0bdc17d02f605d40c08d9082fb20e40b9817d1aa520e641c8d469e8730f408a8ba49e73089c12a4f2b893640d2783c4dd01d53b9e35f8fcd1ccd3b8e03890b2868b06341a28a8e96af43445ab4abb8afe15f455d4ecf9dce19d22aec55d1d253b0e46088cd039a073c4a14a15942a149c29e8a22942b28542988a1a9bf72c8c29b8b629b7b0dbc89b900a9aef46746fd4d319a623b0c6de81131aed1f260b785710f913b0e13f8f6905b53b0627d91390a562b1a75dc80f1ec60f92746c22720a53a1e1da90bb2171399689c8ab90a822cba731c5b50c05397e0cc85371da503a60a3814501d2009c05783fb0a3938960c781449c13126c2244dcd8d061a1c520447d88fa1e7a4d6d203111e03bc4e5410b804e005c085455da38641fa19fc55d067d21be4d6886f01ea29724e4ce3d24151a8e22b847d0d45223644680f101de27226dfce651b7e16847314dc18ca217ea6c1c9390d0224aa4f9d065059127a64f489f29afb19343298d849aeb039c0a34a258cbe19645124d41965e34f63408b3c9a5343743358a408e0f37645a74185830a1c1a644c661191101d62ba8074995f120c861480f890a416a0fcc45503f1015602a880e8d7f11fc7124609853a094a0b3c1670c11056e0ad86be8d9b01946574473819211ca011c0230d99349e26a91228017014c00547b989321ee2560c6631d81230616088c08437122c10d4abd822e349a194c65906512ad615b911c8b032ad45608581157930d630c861f093e30d268bc0c51fa1333e0228ee28e0f09b4383428b983630245c8828b187132860c6902c801b063c07081630019315613d86151c45101e325909883a7074c68b8409080e31620e9c1d318aa102c631460d8c9219443064c8d84fa080a292c5ad0a4a323264bc669237d325620d881099270a745e582be991b323475d424183160902175c2ab05d532462d68f3c991f14c48b94c8da0ae1d323f4c3b5098e03c43f444e981ea13a2645c2b501ce434a644c5b10c461782643d1970ca93216300800e961314f45844c83808e47da640c443209d31fe2d98fac98fb07cc08782ec98f709dc63cc20304fa0d2a634c22b038d0016180830304fa001235bc12f032e0d5477486b7067d258e4ae868112c52f86155879c8e2f11fc25743b780660edc38b807a8f0707443b886ef0f06172a5e5cf4d03cd2f0636b861e96eb15c483e4b03855242322f6c5ed229d016602c91ae9217316422b8c5691f31f9c6c14831906223e44854aa586760fe247fc015004a041247cc8f910620ebc47f49f181f603dc2de410985a60422418cfc911f1209e22d847f20e5208e062809088a315bc228847887d3122428183e8901f032c3ff47d18a3610c43dbc48f08911eae20b8f8e8353025c05081a88f4703948824693a37e1a4c79e47699eda47141a54765855a333c82547579fc6077c2ec473381c2050a398c03f21ed1afe070818702851826062842b807e023203ac56d0ae601d43048b01085610d45a7442b8ae601d435f8b01129613c4279856d167a20d44188b630a922b4c254842b1d4a11347588d3d1cbe03bc1d889df16da06f41488c6888572d8c0cc842b0e621132215cb63033237042158bee8e6302bc04f844f091e009c00b8d0d0286023402f8fba8d7f01d42b98b010ada13ec2c6860900ea252c2798b4f086a132c5b1857d0a521d7c3b281990eae1afc761910b148243c466c80ef1dd2350400d8a7a8e5f3a94758460d86760ff2304cb7300eb44642b6857300ea1a148c84075929613cc2b6851f00ea1a14885916d15921524306860913aa0c94077860116ae24b438fc1cf1e5518263068b31099619748788a330632182433a87a90ee21e7482886df854a45ba306c5af0c1318045ab40758ae601d41f3c68515dd01d6279851f0d0a01d425183e716ae16bc1d8880f0ede1ddc3c287370c12118431080770c721fe44c643e780ea128c41388230bfa2d7432d85b107ce263438f89d522163f744968621064618246be867487cf196c413882300ee442c496860d13aa43c40de8a3303920c5c1f38f768c1b))) (q (q (ReplayFast.packedGroup 6 0x1fae3f590509843304c2028c148e0b1c1461d8607184149c61ea847704a949be5c48b8f080a2e2a936cc2b18ee181c635526b986210146194c1f983e305a62fcc2718be181c62b4de99bd22f12934c04700920b6a297c52f1239007e1978ffd003d499e2a0852f165d4996197904f1fee007a931c82905220b6a930c8290522015c92fc2d90ca613e264ccf351e6e0b5464c82daa4bb19441d5525ba0e20b5a91ec10f1239451e0878a34960f2c1c0878a1aa177243c21a8920957303c440dc3b32176206a558c521157221f45588ac7140a06643e380f1024d43965b18199114d2246597819911212d360878a30954702c455145f78bee0c0a53cd23d05b522964528a791da62d327f1c5ad1d0d312e7f1904b10592d6633f89109517150c29e8a8a8faf176432784f88c83190427343c3a0222d621bec1df05b20df432883c286fb077c3eb82d906fa19448724c2380e2451a3f0c24f08f10f366218c4b0c0e308a1e0c1df0fae1f8416a83c1079a415a92cc1d706f917262d785c8a4af1cc412c52558576088c929c351240e1cca928c64714b1493e0e790b6a49b0b0c31f8674a49716cc8ff52498aaa1462923c64d248b15540995123a2460abc74f8d6f1be2078c82e5243878a415a920c2ab18f947f607782ca97c313245f0511d8c9a04cc1f590569bef03c407988548eaf1fb43ab85d90ca2029a6c8c5b3223934a60608d909a4f19746944009853a002205fc0bf1bed343649f912a8f7f0c343df49c7831a271a582c3431a1911b6236861a8d2719a43494a938ca62a4a38fc3230e3d28fe3278d2684b747f451f40bd817a096a02dc17900b50be613882f894932c145244df782f237da3abc7d70ead48fe0c38fd490eb19fc43a523d808e3e9a91dc5eb0a29478e336865123c6415a91cc39f246f011c1ee43ef8cda0fbc26685490a3148d61d98a0894a70ecc1d88a52a467131c1559086a45f3ff41578d6f01f233a21b9c0a306e5478e1fa85fa95130d6c175431395120c4c50a4f699ed2478a4e1c5431385448e0ed9058991f0c646474d8d8a8648ba65dc5491fe12d5e73484f88fb71f6c5ab4a9f83ba020412c49f5a24618224f5c9eb13e90c161828a9f19763632918c3870712067c76449a58cbe2692510c65b144148be29e8a16a45b2c7429a8b5c9f4300a4013801703d23e82915c2d7150f0f2c1df905691870c9418c88c286ab284c543835514ad48a61c481910a39489e51985351439489616a82db01f6415a911c1910a29488604e809b013e06841bb8eca953b0b5416b85991539221e29e8886a43f02b4117921ea0b30ac482c521f86ce42f290ec6410b9d485e03b8cc8a427041c6894a218cba197c510520b8d0a2d62901d12304a5419e07a9066a3ef031412a51f587a60f1401551bf825e3b828d8c0c91e31233e19588cea35f46c44825181815a0d9c8c051ad8cfe46963428a32a34319fc8cec6851259465633f88d8a323154c27c49538d0e1a144a95173818e10aa8b7d04d22dd39868c5810489b31364730516f83fe09c412949579c9e23da43ac68712ae21d28b3c5510131456e2a4856d226e145a8acc5b51849453e826919b0c3544f63158cfea26f06448b54e618ce23982891cf1904a944762db855ca22f12fc25b80b2960b14f42988b04a22300a400b81e8a0934134824825295e3393c57851058cfe440e3428b5ca1db133428e4b5796ae2cfa86fc19f071143460e2861ca19b026c8b350c39d72191c7ad50c18972130405950b38b32137a011c017004523d633f868711e941c60809070a0b7094c82d8254961314c458450998a62150c5984e31842e38c2846c2b506c60c02844c32f01fd421647f8e2e9c9b3934799507181f200aa834c36b0165419626b883ea0bb03840824fed9e7e3462778c1891de2069279fc67f1e7d2ade2c0857f0b062ada561c68115853f2e7f68fca9daf0aac10b8ed6a0b701040f54edb85423b6a39ac12f09961cd27d2c2a71c653b5e21a84cb025e43b42af488981de222239ac73520d912f609784bc9c9b04bc76b460b8ede1e143054ce9899a20fa14ac13505290b16335830d0589339e6748ce599ce115c22a8ce499cf393422d8ce69cab3a640f54e4f9f4a422422a845b171933a66748e5508b2393a69bc2cd1a6d416647f82d8a053031c0484ee3a0523b8a7acd0291eb138be8148e2e91f340a447c44dda052137267bd02919ed333e8148cce9aef40a46bb4dbda05236f261ad029186932868148ca0978340a45e0437da0520df23abd0290ead1e8e81487a28b7b40a42de483fa05220fa4f8d02913e106f681481bc8ecb40a43b24ecba0523b2a1cbd029072d044681481108e0740a43814095a05202527f1d0291fc52a4e8148a92995b40a46564295a0520a52786d0291e19141e81485069f5340a47d45057a0524682827d0292329412e814919c896b40a425a5041a052440a81fd029226d40d6814913c947f40a451f47ffa0521ffa011d029004540c6814903ea05b40a4816502fa05240c27ead0291fa93d9e8148f669d2b40a474a4ec9a0523b2273fd0291cfd3a068148e80816740a4059402ba05200aa73ad0291ce93cf63be8f3c9e030aac7805023a106024406386389fdb3a5c2fd4fe18b5e2f822cdc59b22b529fe343868514fd3f3e76e860295a3414456887789f9b) (ReplayFast.packedGroup 6 0x180c76e8e970ace3e42424cf9d071e0b5474f863505ce21322fac009185a17d4197801f059a0e142a885210d4618ac3198629207a180c33981db03c6175c2ea88f903a63a3c71646a38c72034c41b8acd1fd2180a2facc2d001217d48788d6f05ae1944351838703123c4c13783768d4717d46b780090c6a40e445545f5985a002447f8045020a009c424838703123c4c31c8629233617d42a686a31ea6074a424c29d109122ae4e690530c052136328861a909323fc02281e9020a17f42ea87fd01c2462c81c91290ce520de3148edd159a18e23eac85702f50df61be8d1717ad1f2e5ac890e8d47148450044aba2262ab2248cc5d20f6319a175d235141905ee30d861d00e61b5a072c1f30609002600480e50dba0afc82c8fd924c620a4031830905b23fdc04d82a1019615442908fc704660e2c620839d06a62144423884d1092197c33a905505d50396004905901ca05ec24882af1d3e3fdc82e8df1243e32c414580e11e2608bc40485510a42041405885e9002e0fe40e991ae892305ec072800920b23f64119854d0a4212ac18483850ba617a435185fd09220e7477b80c505b2351c80046a38a423fb43e5839d018a208c0458475002e010c7528e9a8ba733c40fe44ab8012153429080e520b208cc0bd8fd905b63bdc255839d070e46a44f088bf1152323c45944ab85b63e9c00b8ef705aa194c53c82a1053218dc2c88ee682f7039400490591fb212ac2a8852102f60abc7fb8df101c2041401f819505160e2c2f4834715850a2e14c837f045e0d2a0cacf3723520e2a0bdc1950aa21484072800920b23f64119828b0bfa08040bd863913fa19cc2e985e911a2236c48088fb115a085c0878d708ba7074c2e9860d94ce12760238e6082f715442908a6709561544290828b054200247ec80e5032a416411985fd0c6a0dfc3068d4722ee08040238f1f020a11ac070817b237a306c71a849d1811124624888bd0b6222ea24ec49d181231bc5c88c6b198600c4351460d8a4215442ec86510c1a0b640e989631812333424ecb91047a30aa145c1950956154429080e50c063fb4145849d0716154429080091fb2074c2f78aa3106e2a92145c4ab0aa21484072828b093b299c16780471f420f6a145c4ab06fe1544290800920b23f6479b86351fda0394119819506f2299c301855103a617bc29085db059e2a9424e835e832b154429080e5001241647ec8637071646a414581951fee41741b28f8d0b461a9e1ce8ef50bd330e47bb8c08832b0a2c0048fd920b218dc1c591a909561544290830901ca08cc0ca84711e3e299a0cac5fd1a0e154429086370c663f641bc85d9183616ac32885b705b21f547c6839d032a124645f88b3115622a44588a2124650a2e0048fd920b218dc1c591a909561544290801f061203941bc86a7055e3fdc6f8921f06ca12447d08f8d068e445c1ce828b156225644af85e912b51a9e25585510a4203943538491106f0b3c53346a78c0600247ec90590c6e0e2c8d486330d4e19346e046a780123f647f680e520b208cc31b838b23521544290837905b23e847c6828b8c6e0e743ea863318361f2c0cac6a718ee065414547cb917222f441b8ab9116112ae0048fd9071e0e2416a8e9f05b629e431a8c990c9a19447d387cb002e180c2fd8aa307f1039600490590c120afc07280c51d2a0e0471d8fdd1a1e12ac8494e3b9c763c4a74ac60904722c1416a40e580120afc3048d0b20b227ec7a882af1fee0d1c7c6803f0aa214847ee81050bea03946968d09238a3a546a3849b0ad63e460e98e2d8b0231d2004c291001112467c8849107fe17f47d049fd8bfa40f22f4c9fd0b35002693880090bd230b431c8ea519e218c22f4d271001218e471682cd0a9a17a42fe85eb1a5a16647d084df0ade3fb41ea81d2a4e330b47168381065e15342f48521001218cc0698f130b2202b40b88eed159a388c9388d07183631de6358c39185631dc10d8c64a4e318cc29083790bb60d7a889c67f155538b6616854d0bd200241c381891e2618e41408e2d21e23e6e6b783769c5b148402288ff020a09ac0f485f503a617f47758a008bd315340048c2d03be075c0ee86030f363f742f485e30bd6398471682cd1f3643de0e98fec9c5b0e1c6b78e2c8f373f0c0698f131d4a33c412a84c3030e08d469d879a801330b414e83850706002417e854d0132011447f81e90bfa17543398e609dcf3a947ac84510896328a71dc475009938e6620894a9c5b3fb440b927104aa38b40e985eb1fb938b623a90f6985b30b4290855114cd30b61698551038130363408938959b119c6f24ac3873a3bd2382c0451d32195466785b703d109ae2eb8d9484cb09941358c2c879b1c1410583cc8e0b1c147168e391c7521ee6098b7f183a306460a8bbb181a08ec77347d588ce444a303cac315990b8643d82e10faa181c6b14a01a35e27866238c1b041630e24a2c94514022b444f04e3584ca09ac1348e34914b229459052799c9e2432507ce4f141d36566ca83daa4ef3cd47778386a4eb009c00b8104a0bb0abc7fb8df1008e4172939c5ef15490d7e6158c1b179a314c0fa835e99e3027405681a499db19fc5564cdd99ba33b43038cf0944f092c5134e9b87f2074a61dc2ad215d30862f581d2957717bc19d8e9b15492ade6108c188b032adc2c08abb1591)) (q (ReplayFast.packedGroup 6 0x18c36e8ff70026068406686a78f920e2a2f8ca410bdf1a0451845ed8c8e08ac85e454d86320cb446944ed865e458c61d44df8aea15dc1ea41af835e00242ba8577001e0f520d7c0090aea15340d7800f001106be276809909da06bc00485710aea03dc07d8169071e3e7431b911103d2137c74c85ed0bde0ff22f6c58d03a616046d844ed835e00242b88575059a180c2768fed03a617942f785eb0caa0cec7ee90b289db0cbc00485770c6e18cc30181af05a615d429084ed0bda075c0ee85f10d4e44c41c584c31f8602c411a82548d4f15dc40b8a911546130a2f8c2d314ce057c69d45ed8aee01342ed85750a4215c41bc8599200e191c0a4801907023ac474880b121520d7a276c6a314cd06be00481af05b605a40e041af801215d42908603035e3fb427681d30bd618e42e9c38514cd13b616c86510c9a194c30186330c6e13b48e883f322622b32276c5770aea17cc208c5e91062316a1f9c6510c9a194c00f8a9323a205ac1c541af8c06007c7ec80090aea15c407b89f1059e06bc7f681d30bde0cec63041af82da0afc0b486030aea14842bb85710c6618dc1c581af0c8e455c139c1ef12b106be4e682770bd220c46778ef4801300240d7855324c106562e98194835f0fcc00f8009035e0b4c208884d04e510460ed85d703c61c0a139c3f3035e0b34169800904e6012430185730ada13b42788dd51c523e2c696829d0a0e3f7476e8473009a1e6c0a18e3884e73fb430183f3035e0b4c19780090aa6357427c864b0c9e16f413981d3224e3f741f981af05a600242a9832f09f2134c6ae864b0c9e16f42b68411059a17b40a385f08b7b3bb40da81951e2616f22f8c55304e6074c89383f90c723a941288e3884e718cc13985fa8bdb460486144118c9e192c4e682770ec9056e1c5815b212506be0d78fec87d30a4c47d41af909a06bc00484f1035e0fcc19780090ae610441f4829d057e345c7e884f70716027404d8ff706ed104600a802909ee49921f4c1af00121fb41f9801f23ea0fcc30180090ae606bc3f1832f09ee0b647fb864d0ca217b420885bd0eca08cc1f483f91d4a299a208c41103ed17b63f1839907363b7411981f707d216f679b85ed0c710fa62fd86350d4d07de319804d0bf63c4c0ca41af909a00241f981af002a00a493284f3035e07dc149c5b90bb107de0d7801500120fcc014926505620c2427786030b7e15cc2b680290caa195c2f885ef03a618dc3db85e91dba24dc6c141af909a0fcc004801f11f6180c26887ed035e0afc2a984f902020b3c7c68abb03a506be1f98009003e23ec30185db09a21fb41bc855309f215b42b98101059e41c40498abb1a5a16f41c881d3075619542c68637159a17c405a85e9183630240d781f70d9e3c6c39086e905260fa46324293852630e21f4c32707d22f32500d23d141d24de33a87a90ee224da47dc5d90ca216dc47d41f79b0207dc12f8e4092b3316c615926d18d62e448da8c08926f19fc498893722f22442268c65309a223ee83882d89093313c2028c508e0739d48c843f3a4c60fcc00487031fb20b5416d86530c9a194455284f70f4a180c3b2c6291f951c0e1f980090eca012427b90f11ade0b5c3e682b30562415c38183c51f9d1d9600483f30ae623ec2a98849020203e416884ef0eca25644af8705140217f43394a018c06215c4e649598aa62124080884d0ada28042fe89591d2e40f47f44a019ede28023b2c1df1a162aa43b2860295530a747ce823919e21e640c480c51e720dda53cc2770bda414a170c47914f22aa46b382e305c12aa623c8e4f14212a9664c91cd070d29e63f3888314aa25b45718217025e352a480c9011789283e8ca88d6941b393c2554a019876180a4afcffd0ec5245618a8a0e90f73bac48a838687ff094479343f380120ffc16d84f707fe3a7c7ec887b05aa0ac4119895f0ca200242ec8fed0ae60b6c0808763115a23ec0e9884d0ada0de430185db07e617ac2f986391d9216340e0818906bd27f672788d292bf002427982da92b7260c4a4894f131625fc25e8850823342746f481191203425c5e343ff801224042eb85730ada17f447d8553109a25641ff8ea5038125662c68f90920300242b9887b2222240402483d89203180c43d80090aa615cc47d8849020207a42778e990bde43da47dc637009a3c4c1c748d19c9e2aa245dcffd0f9921364268e6490f721ec74a48b984122eec08c8be28a5f1514297487b90f60a747ce8239031222c60d280d3233d22b682b925a90f707740eb8009053a342c7ce82391cea06246788ea5034a3f5406982550c722c14696484da272499a424cf6309f118b662d8b9108b631ba306c87b181d17d66aa8d63047a327224ec7a50a0e3e621becc190816304a004c009001b0a4441480631fb23fdc04e809b0542032c67e4009801217d47ec9059001a18342a885210d4618b431485ed0c0619cc2f485b50f4a12741be8ff7045a469c8028ac28c1b00342fa905900120a741c286351d3e0b9c455400d8bea3f6400485510a42003431486730c0616d430687a4801b00242fa9059109200341c585510a423f640ca85e9003e18e44558a6704f214842a88f8d057e3afc1b38ef5222e3c7c3d2883119dd003600485f520b221242908551053a18d431b837f11560b9c7fb909301c2003408280470f4a) (ReplayFast.packedGroup 6 0x56e045800b06fe0e1400f8009059e056c82c81b30aaa369414e86370c6a1d946c883d108ee11ac082903b01c206b20d9c009003e022c167815b0aaa06ca10ed0bb1269086657c8a1115fa07d60f98c1e8367022c004801f059e056c78f8764835b2f7c6298c6f172230ac6048bf31986053c10c415ba4960fa2045c00b06fe0e1400f832f0012180c336829d053218d4150808b05b23fdc32982b105ce3fb465e91e30772056a0aecbaf17be314c9368c2b18122fcc06e81b1029a08720adc603139a19b432885fb0122443c02583d50ada13c46ba8b9702b615042a2889882b749b40d9408b801618d431b837f0c0600243368385003e0cbc27d82cf02ba022c22985730aaa369482c815b0c9e1e8c2fd803f07ee1444764817118de07d45f98c75198606b20aecf3702ba47fc47f408b8c06002400f90750115086e2f2850881170b3c04581e382b613542bc415b8cda3aac28c408b859e1fb40808ce88017002400f815b059a0d7c00585730bae077c0ed81e304363e1c2b785231d4a161c2de8591011516f67c3809b018a164c2de41b3975e2f7c60d8c2b172206cc62945879d4a33c41c081931b4a12fc23386331d0a3d643518d3b0b0e49b40fa88a4877315cc6d283b88117022c2dec479201214521dccf8714cd0d7e005860302b60b3419780090ae615542de852306be18e41dc85eb0a2a062c51f435f8c06148c1c0800b1d4a33c4197815b0b7a15cc6d285550bb6007c1bc84bf0c663d9c41b8f591a760d7c0eb81dd0f350d7e00c835e8a47002c2b985228c5b16d461a460d9c9e317c48645f98bd618e2243cfa9102d086e2d984888017002c0ad82cd003e002410d8cf11d4a3ac424385551b4a17e40f181db0baa122428645f982b6121c16982cd003e0cbc00486030bf2075c0ee8fdd0bc612222fcc3d521520e04411860c890f0b3400484870baa47fc286c6310c71121e00484cd059a180c1dccd2d0c71086e0ad82d30956056c31681df03c6024c2eb85d503b6171c00582d3059a0cbc00484fb099a3fc42b6850900ea0e2c0ca86551d6e14348d985f9043618cc33f8e4f1555086e10d8c13183a305c5bf8c1f173a00d42438459077117e64ac863304362eec3908be28437086c5db8bcf02f217e210dc72117ea060c10d472182ea1c82316c15b05a612ac00484cd02b6180c33682cd0ada47fc69685e50c72013474190ec84372f9c5f68bef17ee086c5f245f9978e2efc5e48bd104362ef221ccb971295002e0ad832f0bf233c48548ea51d620e040058da50aaa0b4c16680090872078c0ef85d70126183660d862d175e3e4c43180f1141117e6005852382b60b4c255cda50a4512264159065005510e6301866d1dba16ec87a8c86851340246ac8fe880170024266815b059a234c2da865503be078c04981db065e11c484f84e10c0a0b4c27d85d721ea3fc42b685090a1a17e48dd8449004e0e440a38439070233c47588d7f206e1b3424491af0956258c3068aa5051221e45c38b8b16f22e0423f800a90f301dc22d887918b92a96618845b1705183661b8b8f047630a2244c901156e12449378a9301b6122455280b9017630da244c4890902318a21cd1bd07163afc30d86cd0c6625644b1860d212a10e45f28be704762dea21ccdf51b96411421c8c5d17622e4c22d8fbb076d2566480909d02262a4a2fcd09f12b20e046788eb10d4634ec6588f59030e050c62a80b501b228344808ab7092249bc2fc818300ca2a96552926b04be3c2c172884990923132552cc3718a209847ab4a939eea2eb24acc38b06ca0d9c81780d70c6622ac7eb88390e422f9c5fb8beb17c62fb44ac8b7a8e4337d45498113179e2f1c5dd8bc517a22ddc24487209527000c5ce8bb3174e2ea44acc48b0e43375c390909a91a7056c00482cd0c0611c62dd91fe87b72e6c1038b9c83ef01dc21a8ca482b707dc0ad856f0ae615540048d910bb21c0c23886390a2a41f4791818b0715056e004815b05b219340fb85730aaa04cc1ed870388e21b9431c43db83ee007c0ad82d90ae615546d2832f056206542f48ff7001215bc1ed838b19e22a4a1edcda50aaa234a0adc15b008e1c0c082802707b5056e197895919e20e0438185551b4a41640ca85e903ee15bc0ad8a939fda180c54984750c66119c15f81c5158525661c587030aaa36941979059032a07dc00f80090ade234e2f4860311a63fb44ac8a93984218e24acc475097e0afc41b81ef1585234e336836506ce45ac88b8a3f247618e2381c57303ef007c004870305b219344698555037a07dc7528eb10ada18e430185eb21da24de0c58f2283ef1c0c00f88d30aaa06f4469855509e207da47dcd87125507de46985550e060b642b6832f07160ac40ca86510c9a00243018937009607dc31c85eb11f507de0fb80c90f5524de16c801f24ca19348f183f511f741f487648d38e060b641588ff7065e00244698da511f624dc6788ea5032a44042f4818b1faa2f5c1168ac2926f1c0c4698da507160e0453348fb9b4a0f540ca841091a7002438182d90c9a194c2b688d3071644040c5916a91a71934329913722011c0e83a832f0e0641640ca8da51e3e002420887659b221762381c1010fda002426682cf003e20fc1f446cf8a8a150449543e98c0613dc1f441af9fb23a7c1bb4009835e0024148882900c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5763668e4f1b6239c445c8be9182231145c280b700a2099436c415b923223a449689231cbe210a00fc01f001600240ad8fd921e20db40bf81df1a1615cc301867102ba084a0bfc00902b60db4878801f001619c42b9817f05c239820bfc2ad1539056e00f815b043205fc381800b071e06fc80481c5070e06240888639096e3f043da911704fa40b412841c5897e031423c41bf803e002c0ad83870ade0e3c0c4817f037e07146b782d706ee194404e862f04f220dc81582518436094488c421ba342360a10ccffd23f61d8a0e2c0090016007c0ad838f043215540e280450ade0e1c336821b1d263982128c3cd183d07161c3838f0ade0b5410d910082b705fc00f800b053a257c0e2900902b60b6c16b825100b218dc23c415b838a0a7400f817f0432446c0ad80450c6e4024135847882b707140bf80090432002c0ad41c5853a257c14c817f0432002c004866d07ee3b2413882d7038a194c1c485552062145a138c00b053a257c0bf80090cda086400f911b04e60b44138427380120fd41fb866d053a257c14c8e9f05aa194c02c917f139a18dc228415b85aa194c326815a84e30b8c54e417f8432007c00580090ade05fc1c783870416086e83e8f0882ff0864005800902fe09c20f1c29903c63b220bfc00b043222ec139821b0c920b4400482a10aaa082c2c8838924463b24809849902fd086e00582191176086c00482730c060b8e1688e810caa0b862aa8d9084e7002492382d484e3491c16b421b80120864005827105ae0b5402288ff043509c6004866d2489086e33687a3249108662b9801e82bb0ab42fb8e6082b715547d380171cb5007e0058009003e0a740ad8fd921e20db4156867102ba155454e8d911cc1084e2aa908482bb19c415684cd105a3a647c4415b803e0a84005815d015e1f7c0ae80af02b6007c150829d12be002c8098213092e0abc54e862d2245084e005801f001205740579013053206bc0ad82131ade0abc2aa820b20fe05fa109c00902ba056c24c820b8aaa14520aec15b003e0a744af82a10532002c00480b302ba0b5c0e283890aaa40c488041c583221554880415d803e002c14e82990542257c059815b001205740e283890aaa23fc0c390312202424c54e82e71d02084c65141c582ba007c14c82a1053a257c059815b00123ea40c8818d038a47cc2bc41c5a32e0e841098ea31a9d057600f829d12be056c005800902ba0a641c48555206214520aec009053a0a644af82a101661554911415b803e002414e895f0532002c266815b015e3a941c49013035e0abc6b7804501f21c14324815d07e215b44568733037105760ae820b02ff02bc25085890e6618647f2415d8932082a0adc01f0016326400484cd02b60a8414e895f20520a6405981c505b635bc16b90390c9a19440f182130c3e15b46ba80591fe2142c10c863502ba35bc0bf8915065a0b8210cc383023d016693480588427443c4e6900883c748a4818851c838b007c005829d05320a844af80b3193200240ad9029020203e40f18389030e40c4849856d0426082c0e284f3046213348808517107e3a8c3188399141a057472782190a8a153462342138a36082e279851483c7007c005838309e607020e2cedd17820fec01482e682b7007c150804d034a007c150804d0012002c1c490131ade41d40ad414986fa306a00fc01f0aaa05240dac4f321e105fe0bf8d308293002c1c381491de20e3a0d9c6851415057672787ca8293002c00f855509e635ba00fc00b070e0e3c0c481a5012e33c4004801f1fb20db41568671060606d46ab8e2e803f002c1c3838f031233c41bb800b070e0e3c0c481a5012e3a947588cf11faa00241578e9f003e3a045eb81bf0bae18e40d9815d038a078c727814883c704cc1be820b188a102c61f41c58d9e255a0aec9e102ba1f2a0d9c1890f5a315428a881d0ad23a720aec9fd0fce306c1718c46803f002c1c78ea51d62007a0a4caab0a862a9a099cc39186e102c618401f9d3e35bc02280090c72180c2f1866d245e3982005c01f0aee002a00fc00b001e002c26f8149001615d42aa8da5003e0b4c2e9401f82920cbc004800b0aea15546d28299053a0dfc1c2801f03663fdc16c86530c9a32f4099917f0c0618d445591e3221e012c0b2815c83670b3c004800b0aea15540a4837f003e0a7414c81b2837b058c1a641b381f603dc30186370c6a27c441f84890bda3fb40e98f4d0be607146cd41498016003c00584df001605240d6c5750aa905260a486030bf243da0a4c00b00120524898815b9f1e124c28a41498702056c026800b0012180c31985711dba06b42f987ab0bca03240d982cd05a620ac0b787c9215a05220d9c00b0aea369420841ad9dba002c197800907e606b4777907f21fd06b600585751b4a0b647c682590c8e09ca0adc00b0012123c8cb86030ae219b428d8518811709c465e400b8016002404582cd02b60b4c1c28309035a1754284851f0c6e175c0e482850aaa133432a865712b246bc10986d50f6619d468c41ad81160b4c004815b0bae3fc400583850955056e005832f01160b4c166838500120ee414e86350c0619b479a8251070a38a40ad821b0bf616fc2dd828b0aaa16642b681470871056e7f881e28117022c0ad801f037a15540ad82d90116002432681330bfa1d941cc91c32201) (ReplayFast.packedGroup 6 0x103a393c6cb1d6a0952390c32b19bd17ee2fd87208e4717941174721923a14ac49547079082243c03b88be8e0b30541038c328c170fcc7fb4607887a02ca1cad165072917263059050872b0e5430e45bd845202ca1d1ce99074516c646b890f125e247448b893505560ed42de4509a4b200aa25bc4b71422286c51a8a3d1cf2288a25bc60d055612dc5b78b65242a2cdc2e48b1a896f0c54155860d03e614242d884b70c0e07cc18a90a4896f2c5c59984b7098e3d3a284cafd16d22cec2848b1e8e0714f452c45f7922614f42fb45298b321fb213ec5fb0d521ea43ae878704fa22f445b88af116a10d4459852911691b6647888ed11d623bc467865b0b351b5691b920f05b11b462a188868d9f10cc7cc4297813a0a5c13c920304aa11d431c43df94b629541ef8a6e8d9b278416685e88d6f239c4208921140204bc6a646af8bfe001a354c5f30ce91a8e100909f23911a0e2d78ffb1e7918be3428ae8896b12d423c42ed8c1a2c5c497889d16ca2ccc51a81f305561f1c18a84b70e8e1be417640a7814e0b540eb88ac8c5b43047ee460d8c1a288c3338a388c1b19a43358b368c0f25e44b68949132e25fc4cd83b50cd2172626385c88bbf24ac48788bf123a245c420892f03321fa2291c6750f521e9c3ae86f90a46177a2facb1f16de3f8c57e45f38d0a183a298ca7313da17d453042e396ca2ccc51a82e303e6043c6b145238a461a144c3897d128e49044a645238cea1ea43b881cd1b1e4144905445188a22d14537812f11390f0e4ad85230be607341e1408b8116270c0e685430a6225f22fdc5430a62246a2efc6850bbd09f6908868512522424470906d123d080e853820304fa1792288c1cd0a22363c90a45f5821e07cc2fa45f38be622fa2fcc6850bef2494484859b122517ce49089351082247446b88e71dae243a2f6c5990fa91796678838a8bc7180400345e183e6043c67c44bd8bc6262a045c9c30d0a12f4828876f0f0a022c298897d14be41b459244bd8a622cb21e1c3c312b6148c2f185e1097a45c437c85e514522d245328b29055619a463e45e58f0a1d4c2f2906d1422453456f45e593da453453044bd94ee2cec51e88a3097a2d2a2f1cb2f14d62d045af88990e6a2bb21e1ca210cea1ea434287710eba177c82883c28bbf2b9c5958b53167e29a42ef88928bc3248448e88d7108212f447345df825e417a2dfcb11076a2bb22dec66b0f4116465a68b2e827704ec78341e383c62aba2c3c0af0289153603b87ee8a831524266922b09f10b8e1718b688a472bd45b48a6f113a28d45a289911dae2cca288c5cf206616b45b745098b5a131c3e944bf95da284456f90c915c512de8a38b328927227454d8a35168a1adc537445196aa2d1459990c9146910464aa894f1292214435b8982881f026c0a043f78c3618742e0844887e747b401f859687d337d45f343d5872e186a1e6c02b088e2f021dcc5ad0bc10eae29e84c9210d066e0cb83ab033622621d5c19710e50e26056822f240d071e2da81c709390dd61a5920706e90df61df907086bf40247be861886772cf40878a4085d70f4c92142e394de085c4c842e1963e2c6c3118b2285af463c53d42738b5a177c80685ca84e3192c32483aa84d7194c92e425184a21aba132c61504650946368835b13ca29120fad1eb04a5078e0f181f5162d086669c868312aa01dc542421394c627bc1ab835913c507d61d783b315e9078e1d883b315b1065e0cc8197152d071632791f91ce906fe8d38618831b19440b8905682ff3cec5a34171887e187a0b4c6bb02bb19fc1f341198d022d6a08ac13501f70d9c849408f9bb21aa4383857d1679022e298854315b9016632686530019007e33f9098801b145c20d851c800f0034003400b9de60e2a004c33b0a31001e00f800f0016007c00390f11ef600240038671055a0db47ec800b1ede0c0a003c01f0016001c14e8f9d047205a40b58255033e09e47cd4007803e003c003800b070e257c00f838f00b2068455180950aee268202cc1691add001e003895f2222007c005808b05ae3eb40dd805901f63654004863720320e0c7f681c10a120462045c0070016007c4af82d12222415c020815d015e00241578aa31a6e194c14c864d22fe194402c81c9050a18dc31a85770c3615c489a916b0a3e022c727808e811704541f0808b02e2393c4e8417182e217443bb8727081d05c6418817f0425022e0e2808b037e1fc4391840e822b41e448081151525057676480672461023e47b8a4d13f22ab41ad83151e8635ca045d25112e62b4458740598aea007a003c28512be007c0058009151a3a7c16d82d5244a03b407d86530c9a194415882e705320a8404581e300b20fc41fa83a1000e48c430f8171033e06448e2818d2202147c2bb8f8f011e05744b1895711a207d40e6860683eb374c18a894482bb05740fa8dbf043209444c9898f0c462bc2128c25119ba206c485896484a326544bb8fe312d5086610c8af104a23374311890b15ed09463408b6a843318340e68c0083eb20c40fa82131c9e25a2109c3b1076625920fac17f15e2084c0fa8e4f05d5084e58a83af15e505fe52983b1076607345688ad682bb07140bf81bf1006057493c881b1225078e0f18aa32031071623c8e4f15cd06fe1d883b315a905fe50b8a2b103628ba08cc11920f1)) (q (ReplayFast.packedGroup 6 0x16d420687a5078a47bc1e9904b105a0f2402b85530a4915462b6840c8a471d2c33a440d8eca180418b8523190a1032291c5fd0f4a015c2aa914b0b6a453c29182e70a4b17a48d04523990a15e456583170b6a1e948a5914f00ae155416e83632252159c7f486350bd2306c61c8c0918a61b1c5c8440d8b6a1e9415f8d1700863e747a8911f05e20bdc1cf432b91be238446e88db081a238a18bcc85062e0864461832d062f0c5c19585230cfe2872291c32b062e26148868523057e35ec14e85fd062e350c10082190a49148e2d8832b062e15442fe8d43040219fc17585228b63154419585fd062e350c100910d0f4a11443f1867f0a47246456d888f12f6148c58e45ab80ee07cc662455184320c5c195878c89c71a144b9432b89c614e4195867f0c02281a271c551062e0cac2fe8d430402443410c84e3053a0afc6bd84e90a4a20ea274c0f509d1138e2a8832b0bfa138c30084e901ea218c1d7886089d3205487c867489c7138c3d486750c7e196c833886689c71bbc3a484e909c620ec3ec88468aa308644d1832b84320cac7ff831704320cac2fe8d43040244342a887a508a21f8c33f85ab1199154610c832b0cbe154433a87a90e9218042d888c7118a0ebc89d45b18432443419583171a8617f410085b1053a0afc6bd85248b630bac33f85ab9382250c4ed807703e60ccc66a4551843214e430091e488a30a7420782bf0c1208847e88d17013633f2195c219062e1804195867f0cbe19d43d486ef228a1d2443f8885075e1142298c0f51fb64512291c1f3039601dc66243178c0217cc18b4511819a096218bc317221a086415f829d0a46147c288852b86660e3a291d10d062e182413b82bf0dba0a7434282190a46149446a45238432443418b82bf0dba182413b829d0a4a1a142fe85230cea1ea43778219221a0c5c15f86dd0a561efc41e452b8c1209dc14e88c90a4b0ccc5ff45119a2e059c3eb44bd89e21e9218bc511062e0c8c1879194862f086425e83171345144629286850a2215144ae45118a22468433f8685235a072c1d486f30da617f410881f316b9149690c85fd2342144434285230cea1ea437783a92359148e32d865f1459144610c8880897b1a1446444b7865a230a249c9d5061e28ca236c32522f5114642e8efb111d1046113846c881f47b4021859687bf001c88643c383ea10ac04e823486ab4134899432b8cfe290a176cfd922150bae0488d09204504a67ec910c811719fc18c8219221a001c33f91a101163434094896f14262b6c32f853d0cea1ea42ff87711b1e2bea094cd0d0cfe0bac32f81291a690bae4358a1d04fb3e8c29e863b0b3509462cd86751cf60caa045c08b043246b4886800707de19fc8d086851a1a26345ae81cd032b16b40f9810d042104a629e859a81170944094827d01160ac488580070d0234344b381950b2228c449581cd1aaa07cc85a42e785ce1ff2171cad900ee25e2128c27d05d6178c1b783350622292c30085510a42392a094c27d12720bb40948251081e15b417142ed84fa24e41758129967a2c8c52088a706760c5407887c70a4e1d44358812885d7022c32882eb0bb109f60458219221a09f435785f305d90c66196831911b10bb6158820105da03b41e142ed944a0bb433f8b090cea1ea43b887490656166c44287c715c10c4e6c7896e85db19fc58c8b6712622cd444f85e1146d09f60458219056615b40a3867f0d0a34348d6894b234229b45a1898d166204bc18942198bc64432045c08b04fa0f7c00982d90432001c2f185ff01260d54176867301da39842d5828d1a6a3a1c35d421986220cd41b78a4b1ae60cec00980930432338a137c027004a06fc30d87b704de08b21efd1a3000e17fc13e82d923460b542f180ed06120f0e512867f161219d434287a90ee21d2419590d716610cae58e8b190f46246213ec7ed0117022c16c827d0656041402385fd0d5e0dbc19a8a4b06221dcc7218d7322ea0ed4583432b81161abc8864251914e2c044cf833b04a20caa13ec56d04f90d564f6886d14de29844a78a5511ce043c0e6832b80ee326a171ca7b114e2d3c19d8251025e352213ec08b05b2051c13e86af05c50c4e0e6810f1a910b8e076836f066a0b8c52583110822124c6ef81cd0d6d0b8e39085ff066a472c4148875170909f62fe808a84a32db48aa899e8427414c7f4822d016233fa045c67301160b6407691cb0ada1e8410982d520b249d418482010466171432a84c504a209f4171831305c618345248971142a16b42988f010a210c4e2fa84b707bd09f648e891711ce149c2d842518cfe289458486750f521d242728a5d16322c847f08a1c84270b64339808b0ada1e8491c8213000e41640829275040200e4128854f051a09f42ef4251a0b2080416a8309000e28942a7828d04a209f62f482e70c6e0e542184251851a17e2109c2d9011615b43d0836f020a0cd401c821314960c4461e421384260cac19683130db1084e19a836f187a27a410982510cfe0ed41aa425193d227ac12885250425022e2bc87a105b219cc08082d506121e9c13e85fb0116114425e852b1a7909f61e18a250a4609f23d3c4ef1f691e8e6c7897a8f43178c8d1479b8c66074a3c3c5e710591d963008da48ec71754416475da3de39fc3d24747897610c239ad1b104a9103e04980910026) (ReplayFast.packedGroup 6 0x6562e38195221506ce11c85ff1f3a342c0d941958be606520d9c18919e23a9486086311fb906560d98007011619fc2ff81c90d0a46b4496819516b90ca615782271fd609f4903802702850c3e6b791d7055e494a0d9c4e7065213bc273808b039206cc153830f1c6618bc28686850fba2baa286c9cd1dba18a40f382270442092c8758fdd0bfe3ac402683771ea106ce27381b289df139c33f89c089cf19fc236867f011622040e48685235a0a9c85b8e330de62d743ba85ff0ba20ec456444d185761342195c32b19c1138e2c1855a89b30ed4273408b81164432249c685129634d424984e88117022c0368fd9063d0b6e03b8ca68117022c0368309057e3e740b382db096d022e0368309096e257c74f808a89a3170c63444a7802a496222fc30b249d114601384d8881b077c3ab43e789f6349a0b8c5c102e10eae266915a873b194c8614313853a27d20b9c1730b3d094633f89ac843f03bc72641378a7213a2036c1370aea01b433f815d073a080e8ce83e7039e34d488c83b501e63d5209bc06d0cfe0574101826f233a04dc49f81cf06260aa43ee9118826f09bc49f86852232182415f91d3043e0944519406d8cfe0574101839d026e01b42ba829587ce467414a8312826f19fc1ce815d04060a7430484a7042a04dc2b68313233a073c77086850b4a04bc8b643138d0a29b209bc3e7026e467414ac1cf16060ed469a4137858223a44378a5d039e0ed4847406d894e165c739806d010e0a547d48bd30ca21b5c09b8fea84fb04745e9844884a30d8c8948f511d4a48fa0aec881000e05742ba8fd90cfe080c13783130ae224fc13e853d04a2284c52b8ae50cbe0aac1d585ff0b5a2bea13ec68516250576440820302ba09f42288d0b057e18247ec840d04f6343c22f801500524962228c20302ba220413e8fd9000e138c1ce8d0b057e182414e867f08a2088411284d109121884314845f09f2147c35491030f5e1e048d68c912341117e0b3842b1efe3d4213ec2af1fee182c22f415d873a057469a827d0b49138e8a083ef144912f67ee86210f15103615f829d0c7212f4206816d05b112f615f80c90c121cc40468ff705b200546be8cf113f5122631c8f8d085213e214ac2271f9a0d3c7cb849b0529117e30482bf0e6210ac2778fdd013e34b47b6440d86260afc158816b13f50c4e15f816d1fed080e33f83e70cfe0e741018fd9062615d4206839d040619fc460893d0d0a467444d807709121de437186f721563cbc22f44898d0a230480889c516ba17fc79f440d84063f644404313862623042068adb09121de437b80f30595122680885d115f60ecc2ff8aac881b0c4c49e8d35076a03cc84843f58a7a13a2189c8cd1396250c4e083b50fe61ddc3a7853d076a18f42cd420384061abc8d0826f04060c4c49f867f127a1a144ea8aef14660ea48e986f316c21b844e682150aea42ac03b889a862719fc1ce8d350a7a0f9c128c6850b36197c5194203a3420944137867f0626257c2ba808b1fee472c49f893d2206073434291ad0b4a080c2d58aee862724fc34291ad19b22d744608fa484a34504137867f04a217dc4988919122214d42cd425199b619fc13791411a1a19d43d4877104a20c4c57d43c389d227620dec2af03790e76137893e86ab0f8c679432b807e0f0a194c68515050c5e8f787a522b207ba137c26f22190be62da861f227a414a175c70518050a6680a8293a09a0bf2137c60100f301e4118c5451e7d07be1e983c5189501e600785fd00f20a7403c81ef04de0c5c10c8231044619fc3a58299052508c618482310526196414cc65b22050a4e33f868519b216944448a6c84630e141508063053240542d184f109ee299a111c363202a202417e41ef80f20c5c0f782230bb2454480d422383de0c5c2ec864900f20dfc32782f90ca20c1a0f7c31700f2452c0f785550432272414c805703fe299c1c182fc83df08644e4807900ae15542e941d5a2960a4a03cc5fd00f102e6244802b0ca60fd428e4079990a09bc18b807903aa096405c89fb002a0a4c0468473233d075612c82230c921764239919f1fa101e603c826f01720e3a03cc26f017201e41c540b999e23a94758850c80f309bc18b81d503de01e41758219061208c42a98329073a02e2118c36b05ee15b42668e6922d507be0f785e5046107561b191290716061c45840b98cea1ea4377867f10a6254478b894280f3003c137831700f2094c05c825883630d8c40b40b983620d8c11186490bb2345c7a84079862e02e403c8363070d02e6137831701720ad41b1901506aa0c1c32485d922961c8a0d8cd4313f633c411a40798aaa08641378d4304660c7c03c40b98aaa0c241378d43046601e6137837905d6086408385c7073a21140018d1d1a5634bc01881b104ba02e414786e90dce1b1434c81d500f213a42714223a02a088c1b182b522de0c1a137c31723de1e942da840d07920f141e9904b105a44e42fe83170b6a10343d283c523de0f4c825882d0792154c10c83170f4a10341e485b5078a47bc1e9904b105a0ca429187af0e4a1ea43808551190a14947e2829d0c6a479c25e826f0b62414c10a83ad188e2204191832b1c8e19fc491812f1085148e33f85228b630e142a9810314cd12f63d28fc506c612f427b85d305f914963d285b50aa214ec30f904d062e))) (q (q (ReplayFast.packedGroup 6 0x97c4134465863a175c30080d323c211821acc16f0baa175c0e4827d0c02003c2fe900900e63dac78c835906e21edc2279107089202c4057849b07aa08547a29037008a0d341528465061218e414290470e722e5c55b8869114207cc420446588ca0e1c142874b0eae2adc42484910db20b7c6ee8a408eaf2814481830b13711d2e83c873992c226e4555887d00ee048a232c31d08c341e46f9435982de18047b585d70bfa402417c8331063a118483c8a0515a6240c5408acf06b24662230c6011bc90be6300800f1e520c4c14e8f510c2a43ac758863882df1804007826f136e1e9467f809f1d123f440b7840f057e0cc418e8245949630f20b7c9b70f4a18040078cff013e3f4474482f9042a11941d6826f0bfa4024219874b02de350c380846104120a14278824488c31c0446b88cb0e0e0c345c242459296259c3ab807708c21ce41224757937e2aac508830b21151d2e4db87a50c0233fc04f8e8907362e5413e85fd201240d402383d3069a194c32687010a3a459a13ec601001e17f48048731136e16d43d28cff172a0e6c17c80b1015e09f40a18e771c7a0d2433984f10a291cc62ea872504fa009c0a1814701363c642c390bf0035161e74682270c6a095213ec44f089209f42c3472586e2110c87e84488e471804426472183c2076401547179b1a286c29b8a308e0b0d6c0be8a748e070a546fd4701866a001c19946d58bc23d42280c0c51e310c462fe860120110a8e35087450a01099618087210621090e68a81131ab508261048bfe842701240218ce082ff41e453f416f84ca084a00cc5770ae2006436a82a303ce215c022803b002e06dc0b7822d207215d405680b104f611242c98639037e105c21490fb221643c41468c75011e021c0bf416f80321b540f38857008201148eb824302de424c1c0910a84871b5415181e70bfe215c02281b70392085480e857502be442c878838b050a343404387010ef21b8c12189668e03404475e85d08db32d2451481f3124105fe0bf87db16691b5630082a38ae200642bb800f0c0644440f385bb1dba001c22482a321e9006632380188d8f3fac328811c88d30a7412a86091fba187423491b08cb3073446b4501880a1c5a0bfc7db02fd0e7e1cf86d4840f196436382070e0a14045dd46c7980614045dc412194ce1a2c55e8121176d1a2e3458b988d8b380471f82071c55196632c8501177d1aee6298ba5022e2f0a2d4c5a908911446365851100c51ade1c481431be11a9e04e8fae8cdf39d427c46598e0a376a27ec4fd188d18fe2c6808f1cb118f63cc838e8b63185431841fb800e16c41814023855a43c485781fb004518be3008d0c860318b430083008c5b167c297c00722150d564818933123a1c1c29783548c1b069c0e0430186023432305c4d71b3e147424c85928c0f33046c98cc1196a34022fcd04d238e0d2a1e8d04b19ed022600a81e107a202243d28ea88bef16e40ec85d88beb193c8718e748be744846ae4325864a0e9a2f0d1f72405177e340807487db0ae41f64523920a0c8c4dd4325864a148a132ce7d0c26099489f43018b3e171c180802100220c242748fb903d220d468587f683db07b44794023855a008c8384301a216167c1848fd9000e16c418183008b6317fc43d43ff85420f52181c2ad0ce20c0a180c59f000e17fc184859f1fb23da4274830101fe153c14685710b1a023c63a43019fb221ec7b481c921e2001c15683ff1f3a0a7411c81d70ab633c475281891faa095418090c11fba188436185b10a9e0a344f08d828b63195c2b980a706fa09c41f082731c9e2be21ffcfd91ed243c4003836d055a171c0f4885722222a741ff81bb0ae6252c4b386bb00ee16c488c856d0cee1634047844f0ba710d467a45b18c3e15b427984f70fa116ae766815885330a64337908c8b4703d448b459f99b213a41908d828ab7423480a83630cde0a4a180c301238e0c0a106c551071e0e1c0d083690ab508261048bfd17f108261068209181d166e0978f308b2f33640798d348abb095412c81b70361156e059839721d643422a8c36b21bd14f62e0855c8a732c041da8b228a6b070c0fa411982322dc2292c3d5072e08a430386188a470cb446444b5877a05c421f824f044212d2286c3970c5913a633f8d3e89cf02b40578630896f15dc086415da21a021e2f9810d0aea336c0438007058204342bb815d039217fc33f91410d521ea43b890112205124e52881c0852b14f48a14087896e021a107ce751f69021e0868577010d080e1998238832b00a4884417d8a861c0a043c10d0aea021c33f8203219d021e2e3810d032a308c14e806d21c214341078603010e18ac33f8fa9052a433a043d0a318460a747ee817d097207ac82d8fa9010e01143ff86a6841f48841138a90832b171c0f3806c821b19fc18c910d0cfe043432f91a4821b06540868493000e19fc34291ad0ade24b45a1829d09763f7431085ff16ba16b43418c9122321df42b9820f1a6a2f84536420f800e12ec7ee862b1a16089c2738fd2821b124c003867f032a1a148d685ff131a24b45ae84bb039a16b46c781f3021a1dbc107877b050a2bfc64844bd853a12ec25e4493832a15cc440867f032a15bc27486851a6a124c8b68ab3099217fc4968e27245913a6435922709d22872277c2271fbe2f4c273d0271f51) (ReplayFast.packedGroup 6 0x1c3c02d81f904ba18147b68e0680bb100c710805d1c3e01ac70a8d65009e060c60883751c36120c05a80cd0186032c7088cd51b72098c0328f11078501ae02e8e1f06ea386c24180b51822033406180cb1c2233546dc845b081e1684258405d86ea386c2418411080602d404f90b1239e142c70a8e1907f201ac22a80171822017406680c31b72384466a8d65081e098c02781751e21104620183751c36304470b840500ae38521ecc39b1e56112c1ec8e070c0a175c8128dc8878700f4207845308ae38641cd83c307ae13d4691440f9e8e3acc6e443c3878615842eb8dc88813052c0a78da301c2383a1e6c1751ac90f0e1ec8c8308a606ac6914375819e30421b0c55d070d0d7683e87b90c390d567528768867304fc1e6432781de1efc0cc85aa8647173c3a78640861b0854367855e8533191c0af8f5085270cbc14942758602233418688d884db19a43308a4084b70abc1ba42438486215407889b4848737dc0778876840f21a407a8a1a830b081c2f44181921e26fc0e5896c82ef193c32880ea82df155c2c6413580a2191a05bc5551b4a34ca028d129202a08a411591df06c60de4180840900e6079c0288615026a05bc3e0818105423d640bb806d0ae602dc389867f078502de08381e7030a02dc1288d14830b36dc6b081131a4105de0b79015045244a41b180510c2a060415a88011d9204f43e081350c2e477c204807303ce08ac1bc832302ee02dc7028185105a023a0c2c107111a34820bbc3011bbe159c1c28db3030a15cc0838176830b11248908242830318e4786838a816f0ce430282dd016e09b424683610cfa26ca05bc26d0672181416e85671abe06041ae870b0e1a02dc24584831bf237fc233851a816f09b415a8625016e176c8b285f9101905be09a901500a2185430b91df081201cc0f3822b22520d8c15a860506f20c0416e80af08f643d424b8499087a111473b806d05320c8c1c28ff5011e38140b78dec826b4054028861523be102403981e7045208ac15a880122520d8c302837906020b7409a857500f211ec24b8499087a01b4191815f02c605dc0b785971a4105de2cb8d1482df0ce413680b70f221a341ae818502ee36d205bc26d0c4e189433e85db1bf217e42ee8dce80f33b2c0d080b280a30ad4400912906c601e409a80510c560e5c764913080a3405411582b51dba17e41b180790aea44a48ef840900e6079c19c837906020b742bb806d02ca058c12d815f064611ec0b78dd11bfa37bc6698db700a209a403580b682df11ec1bc85971a2a346c68880031a0a09b40358051016f05dc05b870880f3405411582b51dba17e41b180790c920c1a03cd015056a477c204807303ce08a4400912906c60c0430c862b00f204f42b68ec901660e2c06581070ade01b4191888d173501e680a822b056a3b742fc91df081201cc114912906c60c04183867100f20d8c3159015045244a47ac8ec480f318ac76e81e701360a842c781430716009c0698fd50196100403c847900da023c1918c0a80f3180c0f3842302de17a403c91a1011d05be14685fb0ae6081c0458d4080f317a41938ef480e7102480a822904560ad48ef912906c616d464280731dba18642fc862b0c0218cc31a838b030e3d647ea80cb081e17647db80790b26050c612872306b217a477a83270b0205bc5c8823f187101e62b7856d04ea01e46d285550bd20d52207c37103ca110c0248d59028615b423c85550f362832039d0150c2a477c2048b0d2252159c039809f1db61122039d1290ace477c2048b0d202a08ac15a880106c601cc05784490c02018c2fe82890ae6119c235855521ed01ce2da82b51cee149436485f900e5102680a8007065e18048eb4323a3260c8c4eb8e0312810f0e761870307862c621acc6010aa50c8e49789d713210c760c8902c85f3132c2c18fbe815716d48c282270f4a1044055840e85bf1c0411c427d81de066476c417f844e0a743048f3920b6428c0ca804103760aec0dc8bc117a613bc6d0416f9812301c2048c02824701cc300816f02463ac47a8910a824701cc0b7844d06b2048c300800f0e62175c2fe817f0daa18547ee417f998e0724180900902fe0a4419b907915022afc56989b910fa293c097888a82ff40241808291066e05fa122c6150c7105be09180730c02175c2fe9009013e123c17c809f1ed6091453f830102dd09161808df302df0cdc83c4073824618040078073161a113c22485b50162027c05783d502de1c94663903682df048c58687b7089e112417e849b015e027c0588601001e1e94744816f198e1ccc0a18e3d0c72411c278812082df2c34224809f089e1e94744812305fa16d403980af07aa02c4300800f15961f3c1168d430a76411c27b84388247180400785fd201201cc13e816f0392175c2ea8245063a0dc43db844f220e1124058809f015e3dac1ea8215206e0d34152870102461bf483c8ab710920b7c45483231275048e804846108ca3d24091828521d5048e67680770cfe048c4dd44658cfe148a230d0791092124433d846c863b1804380831c86b318d41259052863b091411c910c848b05bc2eb827d0bfa18048048359013e11242268b0d053e1c0411c831d08ca11843198e8b1f2e0912230c239063a180400784611af6161c5258e431b52384c7248e4519c638dc6dd803300a2)) (q (ReplayFast.packedGroup 6 0x23c885807b22322904265805114f615d410f894a8307336488581b5148105e616e86810aae1524047858d067617fc49c81190ce607cc27590811ad505ce03b83268047006c2ab85490a3e2cbc5af84cb004628c40b989d3165e023c162857502eb03bc44c41738a922cbc00d8b5f004628c4335860116aa132c28f85ff16c62d6c56085ad0eaa13cc3b8879d0dbe172a011c02313a606d488540238602152459784cb0aae023c885857500a2226410f8a6a8037152428f817315da2cbc0ba81791462008c4e98435165e18142ab8b63011e1634885866305f2138c154867914d60d8c00d8e5c804720845978b632216138c19790890c46008c08c41798d222d8a0bac5af0c022d520b9c6810c0a01d20b0cfef04dd054e1558f6482a30144043414f992240347cf414d84ee3bbc129413185c601dc8ed411d8bfa3dcc6a1919a8237175c135872081cf0ad418340e38cba3b3a06fc6610cce2cf206ec5b70bb1036605180a50c61034601f80411fed033676189311326072c4ec40c79f520d2a05fc659146901fe6c1831500fe0c042f7407f80fe0c5449c40bd8392172203fc3010632290203dc30113520c8413a406b8b6a04740ec81e123e2111c01540658522144202ec1892381016e32d826c80a73a9c28a404f8942471201ec347102d00c625080b2800330440008063006210b470d403180621b2c6084031806238540008e89182100c66088cd50002018c217841f1c3a04c470b401d82c201a42b7842a800310f40298e1f018e36e41ba8e1b0b42120402e80b500ca01ac256873d0e761d0434c86c1003a02fc03d80010062016c6e48c111d6a3844143807e803b007469180c71b7200f404d814b029e013a035c3751c36116c0358e14803b0dd470d80531c3e031c6dc85a10902017405a802f02a6007470a806b0f1201ea035c03d06ea386c04f845308ae33fc70c403d86ea386c05e806b1b4615bc0668cd5029e05446dc8d2301960344708803d008a011c1048dc904b2385411f845b115d00f601e80bd00d6368c0668cd502a2348c2b6814b0ca2193473040cd80a600f4329806b0ade15b42b58da3017a052c04b80c51b72053469180e3007e472c90682d1055e415c1588447065501ae21e803d017a052c073809b028230440658db902a601ac69140bd82f2104c66a83751c36014c70f848100ba02d42d08d65003a38540898d231822046c06c8e1c803b116c3c4801c80a7304405e80c71b7200f404d80c319aa014c0a781531b46348c547806b80723b02029c06b1c2a0dd470d80c319aa02f401e8053018e36e41e6801d0d2e1acc06683450b1e359406f8da2819b033470880bd00a6031c6dc8e13071a0dec43882fd1aca043c42f40bd80d638540638db9079a01741ba8e1b016a052c05e8da3182203340618e1119aa00cc22d801d0aee1a7435086c10e8a32bc7108b751c260e341bd82610fea067453e90730b4e11fc70e841d1c2d02f6608814b00d638540638db900ba0dd470d80b5019a030c7088cd508b6007405e869f0d421a3c3a28caf1c422dd4709837b0d6903662128828817b00f4328864d0ca6027411b823b0179014e60880cb1b72014c70b850b02ea3872029c06b1c2a030c66a803306ea386c22d84fb0d7e1c6c395869900a502f61a48e0680d705e460881751ada387201ecc11007a0f0c70e4053818633540658db90356348c05a809b00f601ac0a5814f0aae013e3998da2807b00f40278e170826335460881831c2a0dd470d845b019a384402e80531c4232bc39e8699081d014e02983751c3611fc22d80bd1c26036483e40bd819636e40668e1100ca02f434b840e81b30dd470d845b072611fc029805d0aae03646d185691c323aec27d90cc81b300cc1ba8e1b08b6032c6dc80cd1c22017405a814f20e605cc1db826101b203742708e131a462dd401c8104830735b4608406b816a026c0d5807b101e01aa027c03d013e142c20d9273203d00f601e83751c36387c2d08178807b387c0278e170826335401e81799b72031e0658c10807b031c032805306ea386c240805d016a027c0bc818300b61a9439d8f15095a3044229845708b6033470c8e151c2200f421383d88307031c1ba8e1b0902017460880cd1c22098412e8e131c0e104439f873d0e3a1a640c18e1907ca140c6b2418386ea386c05a809d0c2a060c7a38dc9036e388c3618237068e0fe403f418388a6116c795839b1c29031e710840900ca014c1ba8e1b0902017405a82631a521cec39481831ac9013e70f804f018e38641d08c11019a3844131825d1c42381c79586150ade3ab21fcc14f1b45031e1ba8e1b0902031c39e872b0d320fe4204ce11019a30421fcc3751c360984131825d1c263884703841319aa0fe421b801d0aae15640a589c71b45031e02e83751c3602d4256845708aa335470a80c71c22098c204404f809e10f666a841381863042208c05d06ea386c05a84b2809f0dd470d8e1f0902017405a809f00ca359402781830e521aac39d876b095a114c22d84571c2a386428d85570b0a13ec27f84131c3910263728e2087f31b9470a405d80ba387460883c3819636e40bac11b1ac901ae69184091c310176208840306ea386c04f805d0dca00b42f58e150a1630448048d651c3e033406180cb1c32339465b804f1c2233546dc840f0d2e) (ReplayFast.packedGroup 6 0x10c1f98376808709646f5842a80670c6c198811919ce243c4df830b1421004601485c3002100be0f581bb0023089403e4009853a1b52002c033002200bc00280390a9219c426683ef00120e8a01cc0b9006600140088671099a3a6401c8043002607742b680410aea442c0558147053a157482d8f5119e23662021c52f099a00143388e55006500e60178786806715d407380330a9215cc002802f002219c4266856d105a00e492a83ef00121712019c573000a00bc0088671099a00cc65d882d0aea0f2c1e1906119d2010a073c0e70ff2094a073c0b9005e20b42f384cd156a00bc0088671060e06c4885403d8ce20fb401e830681730014301403980720caa02ec0e7198d001601784cd18fe20b402e80b91ff200142dc80110ce20cdc8b78609015609d205cc02f105a18042798d9080bb00bc3b14005805e133463f86710009010e2e283a30073005429a402f805e442c7ce82f11ea100be00882b5056e00bc2b980430a9219448718179053a00e2021c57504263fc4757832a805f00bc2ba81a6805f15cc15b82b5055a0044017857519e235f40f581f480730adc15a82ad002219c4266857520b633c46c2402f805e15cc15c82b50ca200442ba81ef0bb2140401c838519e20e9a01cc651005e0ae40f785d90ae615d42808011053a0d82017cd0b005d00c60f59060805f15d40d44011805e09b415c83cd0f760042017c5730022011407e808b06020f3401f8039057e0f62008c56d002209b432885730a361864372801104da194401785730a36186400b8c951fe10046136802f0ca2438c2b980170ada01f4008824b009232ec7e790f5089100461368651005e005c26685730ada01f411082b50aea00441e68301011601740408d7b008632ec1ea824d0172186424a8671060241e4178851d006242741c5819a8173441c2ce407d8c36382430f405d805e096402e8cbb2402012a02ec671099a13c428c402f84da0adc15c802f20c200ac02e850700660c5c7e7405d84da0adc15c802f20c200ac0198573062e19441e6856d0cde15d402e80b90c05017618082b501160f5415c82b720c200ac328850b0ce201846cf84990c1635a40c58958805f09b415b865123f20f440178033877e32ea017c26d0ca20adc15c83cd0ce200ac2b9802f0ada00cc337850b1b3e126402e82910c1641dc0c5811f05e6048a02ec2b703d500ce13682b705720f340f781ea805f15d41d580e904da0adc15c802b0ae619441e68671099a13ec11b84e1109614741cc83a107e230d430c861f016a092c127805d0c0a00bc758838b221500be05a83911ee63acc0ca85c71c9e00bc5e28c4d1826316462b847d17b100be03e8033005e000a03ec3bb0e221c54387869b00fa2e3c0fc8b8c80bb0ad4180823705f60bc47f3805d00020de48208eb119ce2e8c617802f04be0a3c373869900fa2e121d5c56d04da0adc15c802b0ae6072415a8651079a133404d8ff500be3c641cc83a10c3e085402683010756393c52a89bf15da220c13e8ae287570c0433f85a519b21a1486d91bf1685050616190c681d309b415c82b7056a194433884cd00de05040c7884b017215242b6857501d1050613682b9056a15d40a0426d84da15241f3426d875613347f8882d0b6a0f34338826d07860f2c6118fb487cf11c4731882c87b7022c1ecc1a7066e066c5f443d5957e26e45278ac704fa21f21d5c82d0b6a170c238867109e609b41ea867107550f567f983070e5a45ba1e6c3cd099a46e42e085c3055a41c48308d0b06e60b4c7f943cda1e2442a1e1c4230ce2105487943b79e5e436a1d3cd7d04a90e760cf838a87373d041c7405d870e01741c7439382d60e3a018c18b00610e3686e83e716790d367d4834c822735146c581131b89090e1218bae864708148508c788643175c0248c9303cd0b1e0e783b5058e1bcc37a8775064502fe1908645017d0dee3658ea104b10dd64088fc11fb90d2e12c803b17950d1e1ad8692868b31742058c70861707cc1858000864f1a2434080cc86430ed46c484d8863304344f4428b9aba13e432984d310021c8435b839d036e481a111c2b50516088a18acf3321b50bae2f482eb030a151c3ac871907ca301217fc3db17410be681c91d7144d0b8e0f9828681cb2d4444980e514550b460248f84858b0a9c78142b1804200440f242978b5a117c0e787c4850f1a8c0004275902e0c1a035d1ef00d5031e40080c684470144111426d8b7614f2135d1f907a9098e02882fe81bf196c06f42618042129a05cc66d017108fe14082968013135c00440e99c4a03a211dc0972441087e29b90b9076a43ba0d6cb391461067630085fd035a0e9c5188119125607cc380819c841b175c6a382be836b04dc69a41ad8c1e0a748638333047217f43008c8d033a01940da8a2d158a249c32f85450d5227843d481ad0dde1efc44a41b58cb618042fe81b511aa23f42a286a90f521bbc3df8c85112906d60f989ff0a8a27842aa84f3035a2e8c07788648357427c1028608833b08e4646800083073f641978ee506da00642a8820d01ee1b5c1ff40e786c6442a055c36301cd01ae03580aa82f306b40d340bf839e17443e182c6806b1be43b7402f805e00d45c4407b94c2043c4f6401b803615b433b4023817e252200dc5730a92006c011868102f2060c1608557167a)))) (q (q (q (ReplayFast.packedGroup 6 0x15b47ce80db047e15bc0cd81d50c5601542aa8292826715c406d85e30ada0e040328107095504760748d0b03c2076426e85fd009f036c7eb8571047e15bc14e804f0ad643ac30a91c4809f013c0c8806b06ed03a62b78fdd009a03a47ce811d1fba15c406d823f0ade342c2da806b236e3fa41bb82650aca07846bb411d8ade15b40748f9d0ae2036c11f85e303aa066c19940e98ade3f7402685711e25036e2b785710012180406d827b0d4e3f7206dc601023a15bc2b880091ea20a742fe872f0c72036c273858b030e18548f940db853a15b42b8856f1ea20474300872f001217f4826855509f6178c1bc8237029616242b180e91faa02d416f80cb057e0c8416e8da5020e09040a48c5302662f34134828f0dd21ab43d88cb301b6340a120c1070485052e2b6811d0c02155426a884b05bd0476300856f0ae200247a885e30ada0a7417c85210a9601940838ea519e2090475886390bfa047481e814b05f6031415f83210f36090a17dcf5917b615aa17cc60105bd099615f847304c90bce14e87350c11075640b8f0503a90ae61e280dc8067443401942b7866641e214cc8811d9e0a62151c67f01990a5614880570bb1007e33f86870d0a2a6433f801f052a1a144c680e31a1a15143008fec852b1a14180867f003e26340718d0d0cea196c8a9401f803e1a14180867f000a34d414a86750cb62d7435782a3218d0a560028294803f1a14180867f003d0a8e079881485331a1486d418383061baa149c3011615085e57e896d042e295213ac553000a15520f6c8f503d909c62bb83f6817f0ed40e7821d017d09b637f8ed1025e0c3472342658bee1e9440b424d9f3a0a7404a87ff1fba12ec2f0421384260e1a10ec32d00fd084e74f82f9217908162bf8583143d07e636e834a832f065c5a741a78c2a11e20cbc6851685042608482d31f05052e30a8f6c822f43c46b78ef281fb168c46540bb9ca233ac7298e571cce116c05d82a28017155c005808f0aae002c2c6814b032e069c0cb8193025e01fc6d5800b065e0e046d68d5106760d6c51180fd022e006c6d74197825e01fc6d5814b0016365c0cc8197065e224451884cb067e0d6c5b141f5844e0ce47f541ef86660e4a0f5cd8f0232273431482150ec218e2068c0d1012507064df885b00ee25020ddc2f32291060e0c1867f03061a1441241b18ae6022a0d4ca2701ca388a0cdd12900e60d8c14c82b5053a3d440c38ea51e2618e42fe8768830720cc340881e82ab441408c414fa02a0d8c149410d86020572071c10d129615d4885867f010e043411b80e3026a252a071c14f1612055404383010d0a336486d8b3103a2038a0aac0870602053c08682370b8e3f64197836d03d2215c01090150cfe2c2434285a50306436c5b0854f1c61053e11b85c702ba44340cd810d129619fc0ae8237221a04d4180888103a21e0c34287a921b6053c1548ab31c6617fc5ae410d8d0a19fc0a5810d060208dc2e3892d221605545b088130eea1ebc0d4819b003f007c7928b3083531a1433f892d029605545b085af046e171c86381e70e3e022c07a81a38ae634d20cdcfd9065e059e8b1830282ab1a1433f892d039a442c0a5810d060208dc2e3815121b605545ae865b1b1e1de43ba86f70f5e3cbc33a90c71fb20cbc8b1830321310556342910b02a2436c33f892d039a052c0868301046e171c4e685ff042a001c86381e71dc2022c097856f22d9053e1808675249a18ec3e2412381a63c4c7ac80fb034d03f60aa875b1d8d03a614e86391dc60c4a03cc39d00f103961b285e481570da483440a7862a431a021cdcb17e100c60188575000a442c021800b07960efc2b980ab014e00ac0db833301ab0a742f08f9c8157001488585750016010c2b9829d04b2345c29540a7804a010c1e4800b079607aa018c00b00860f2c1e480210061014e7a582588017010c1e58549000a15d400580971ffa1d9c3e680970142068c055400b8bfe002c0eb8043077e41c42a085490ada0724029857507920eb42b98005213e029c19a829d0c72188468484e71fa20c4c0d28215017242b406a80e5043a24d43f5892e81cb021c90840d581aa021c33f80e5113e150c62040d582323434873814f147902e612588170bca08d2053c00b000a075c02183bf20e2150419a80531fba029c0058043099a2a1c0e483c9075a001431086130caa195c073912b023216b42e6876f0ef60ee40d68da703e63032053c0430ada0efc2b9807d0a92105483f400b80860f2c1df9061209e418402183bf20e215d402183cb0ae6001401080d5014e47a421581670ada495419a80050015029e01080d5000a0afc19a40538842010e2a48573000a133465d85750ada010c75780b923f603a4132833501fa103405383eb0a3209c402984311f1a455c79c836f187a0c64525405380a63a8207ec575008632ec300879681d332ec02185750c021e5c05c91fb0aea32ec0218eaf0a920b4c8c480a71ed218f41f580d30861039e0438d0c81730a742ba854900863ad400281a701570cd40e04043800a0fbc2b98cbb0aea010c8b98257040a02ac83085490ada0cd405c80d58a92040488e82d48173448405c851b220e145205cc26522e6022c01983db01aa3bf2055c29d008715d42b98cbb000a0fbc2a482591af63e342158167013a026c0e083350716) (ReplayFast.packedGroup 6 0x17b43149011133109060a58087003e1ea43b885c720a207247ec82a2847f15b40a6414b8b8e052a118c1371fd908361d78fec833707240368d0d139e073c0cd411985ba08741718118805300a4130412781e21f1c2938126831f006c2a9412b8aee15bc095818e841710fc3f0817082570c240a688a70ae61c0c59180f121ca33ec3a886b10255063e0a68b63114e001c2b98b2307822db43818e5f19f629ec3a68e9f061e1dd40e4818e81f715bc07d420583ae416207dc14d01f6081453d40fb81f60d9c0c38f50840b229c2b98b231cbe2d8a0e9c1d1059506d60e984311fd906a64ef82a914f5031e11480c6831f41445b94143976a436a073c2ad065e42ba03ec20b0a5e039c7f6807d001e04de66c81b50b49034e2b7814c819f039c2fe852f019e1e9403e800f03923fb42a2820b026e19d43d486ef0d0a431c3bf81b510c9033e7f680e700fa151410585fd001e14bc09b86750f521d241d680d30ade033a069c14d200634d2067c0e700fa14bc13780cf00920f5c0168370819f039c137852f00fa00b410580cf0aaa3d1401d85fd06e20a247f6833309f9033e07385fd04de16d4297807d005a0dc41448fed20a60a542aa879a80fb039c105852f1fda08342fe80cf0b6a05841b882890ae6175c1b885b50ada01f47a2803b056e18cc3db8fe8819f15cc11880e7041a003c297910d04de07242fe914104160a640d480e7221a14bc105820d001e17f48a0826f039215b414c85d7213e110c1b880cf1ed6050c1a7836501a5050e0a68fed0286063c0579207009a0d9c1fd884903a62adc2ce8901092201d4172820481a74434297820b01ce083400785fd228209bc0e4856d0532175c22183710562033c7b585d5069e3e041b38bd501a60a2c31b83831fda0adc1fe84cd0a1e333c199811e81a7039c067800f034a039c106800f0a5e09bc221856d0bae0dc41588241047e194c6678b56819f4434073820d0bfa003c2978097013a026c1508d090c723b6c84180d3019e09bc1b884431c4615b40a18241047e194c66784388483193411fd10d028620741c5420d805a039a105c52f063d039e0ae80e7152907ee1e283d3209507d67ec832f03f500be0ca802e83c30ecc7f641df984a33dc112805308de2f020cbc3b5243a13620a6c6770cfe065a034c6af029d007600e81d703ba0abc1a890bd240e3ff40039015053a0d9486082550bfe3f740b280691e3217846bd8d09231207d4021832902421844211835104aa05946bd812d0af20d74018808f18ba12fc22a8c6c80d30abc1a8829d04aa05947fe90bd06ca481c00390c11fba17fc201814d202a0de400e81df046e114c2b7902708ee01a40a18e77018e0e5c01383a308f63a9424f87270ce6010c1f484fb018212bc39f87430e3a1a3c147825d04be383435f8e0a803b0abc1a892071fee094c12b829f00390766300852e83ab121421d83e4834f16b4177419d81a61ffa0cdc917076a243a0c8c5bd04d505361b1814c82eb0aec7b0414b92a6038c54a414982ea431a0a0c6ef0d0a050209bc65f0cb628644d28867026e280a08dc3b7218d044649c81cd16d902e62338638811318cc0d34055934e07cc465404f853e4772016d10b00230a7402780550bfa18046428007017218e404480110af2083413a85f306ea0442008c089053a02e431c80550c0232140278579000a00b4008811180ca09d43cd8fec802317f414e80b90c7234242da8c850112013c2bc90e31a1600442fa809b013a044402a85d7078a0afc8258fd50caa3d4417b8f9c81130a7405c863900aa066c0278089204e02147ca82bf0bae11e2044c0551a161804003819b011215cc088829d017218e4642804f0156017c1068f510bee24dc2aa8f711b4a2f6c4258241005a1e6a088c29d017218e402a8601000e066c642809f0c56127c07485730112017c10682751b4a1e6c12040e9a406343c064c015011a014a05cc0550c02066c642829d0c6604442fb80b90d4e032404f90eb24063fa411a40c98c023ac40648f9c817304442fb863300aa066c642829d08ce11d47f482bf01720952064c6330c020154027829d1d62130c7a880c905ee0bc42ae85a91fd1015630082df01d23f7402a86010236089c7f48ef31599046e02a8279009e32140748fdd0236180414e8d0b1e0a0d9c88b8579023b047406987011f3904ce34086851271047600383330c79046e0748fdd022232143008007033a013c15f87a50bb2193c23a8f8d0af2177c27c4111990a175c23982be81d31804380829d00aa17f4035827b190a013c11c8f9d138e06241bb83430d8e0d52035c27b21d616c202ac601190a015438080d480ab182430085d70bfa06ac14e82550dba001c0ce804f0ae6409c23a863908de3e642738f2300aa04442aa8fed029201ac6298bcd05ca036e8d685f080d714fc55983450afe1b6202ac04f053a180412a84750c7217f42378f9909ce321402a81430c12342c16f811b0502207202ac29d0c02095423a8639009e17f42378f9909ce3c8c2b986090baa3214013837505be0a041bb82bd06a239dc32a820b0ce5013e300857101b608fc2b7829d1a16013c304825501aa0c4c17981e103b217542fe809b1bd613740358f9906ee111c6bb404f8ade15c407481331f3a17f402a811d009e0afc3278d170bb1015607481330ae2)) (q (ReplayFast.packedGroup 6 0x5542d684530ae615bc8138085009e05341128089039212d403f83ad078e108c01585cd19260acc3b787770ef61d3c021832f001a0a34147404382aa016c1dc81ad054614dc80140298022343414e8029097618e43108043204e02c402740438022343414e80290bfe055425d86390c423fec3be84bd0e9a1bcc2bb8573008602bc029856f029a02341c78309017a0ccc1bd8a71020e0d8c34580a71dbe2a8205ec155065e016c09583b90d0206b2046c029008615dc75240538aee06947a840438bfe00a425d8577053a18e430291c51ea2139c0d240298c0a342c14e80431fba12e426080c1017a014c90180290ada08142438f51034a33c490482348053010c7ee84c100a617fc25c808d018202f40d58429085a105c3028403029a086c0149157053a480c7a88e8519e215e428a812309c23c1414a8185053d014e02180c1017a17fc0aa829d1fba12e4260808d0356004468685af0c0a342c2ba8571029a086c0148f5100f205ac14182bf042a072402985c880530c240aa80111a1a1814685829d06a63ea41c080c90ede40440e482bf13f63e3401440c982aa181437c87850192188c1348c9702a103263418dc7048503067ee84c10972342c14e82391f3a09340ce9016817b17fc0218fdd09721304199808d8c0a342c14e830101563d4411c832f011a480c0d28cf1030e03246cc408d9ea205540088d0d0b5e181414e85750ae205ac0a68255042a057c029c62304ee056c10f817c808717fc302829d00220de411b8621056e014c14080bd071e0c242738d090c620dec23d849f011a0cbc2ae8363237a03a42ba816d02ca010c1f480c102be097441c818282bf34342e4819b21cd02360088d0d06660ddc157801d042a17240e482d9057e00fc0b6808c817b014c1c0829d0c0a18840088d0d036605ac12a82bf0163085405e40538c0a17fc68482391ea20a7430285ff04f602c405781a502d6057c12a80531a7608d213dcf511a160a7416b807902d609ec12a42d79eda480a15bc29d097247147a882b71eda178215bc39d02d632b412a42a98d020542151c9810ae62a8200fc01f23b1046600f8118831f007c0c7412b803e04aa07dc01f01f50a8600f85908353007c0d44143803e050a00ec01f00390a7e00f8d3c80ab007c02a4111803e044214dc01f2319052600f8148842f007c10b41c1803e0702005c01f001507ae00f81ea81fb007c07e4299803e0e3214ac01f05d5008e00f8022835b007c0d6407b803e01ea00dc01f003504c600f813080ff007c03f4207803e081a0c0c01f03010a4e00f8706851f007c31f428b803e14e213cc01f0b7d078e00f81e2811f007c0474277803e0b82137c01f067509a600f82d684cb007c5004261803e46aa12fc01f1cd9095e00f880484a3007c410424b803e2cba121c01f1421090600f8aec8463007c4204219803e26aa105c01f134d080600f89f683ff007c50d41df803e24e20e7c01f131506c600f899e8347007c518417d803e2c020b0c01f14f5057600f8b3c82b7007c5b14151803e29020a5c01f1645050600f8a54826f007c4a74129803e27b2086c01f13bd033e00f89488173007c47340a3803e229a050c01f12fd022e00f8868810f167c13e407d899e0532039c2b50ca9007e00f8c85014101b613b8201191a0a6a00fc0a1005a0434440810d234201cc0f3807d010e072c08684e900da041c41782cb1a261bdc19987b3003d021e03e807309d201b442783f512e901f6086807303ce06c2039c073234201f40e580b9021a13a430080cf0146007a039d10b017201cc043407d8252022c0e48953021a02e4274860100fa007c02880a38f521bbc05141298ae604343008fed09d204da082c6012221038e2b7830e818f02c406340b9814217f405c857501c615b405c40e3820a0434071801f0f521bbc05084e9025209bc0e480a2825315cc05c4105a21a02840088104821b0864050410581c602e488680a1029e0ad480a83630ab64524183864902c2110c0db86b681c7021c05040b98142086405084e9190a180411840a38d0a046a050c06d1a19021e300807c80db04340ae910d003e1ea43b8808700da0284043806d003e1ea43b881c90b96190c0a040a183921abc8088154810f028416080871fda15cc2bb8136810f15dc2b980a1096e007c3d48087221a05442b780a30ff6073c33f815a81470b041284087897615cc05082c1096e007c3d486ef0f5e021c886829d0c7212f42ff8d0909ce21640d287fb1e663d440e7836311c9028644084b7003e1ea43b880a120a2072409440a1a232028c050888107be12ec04385730a9e038c10580b881c70bb425b40b98bfe038c25d8105049e11e403580b8820b0e54393843081c73ad41258747139a0e52051c881096e07d4885400d8bfe19c425d81df0c72193c2e1919b1cd60032050c88107be021c2b984b70b8e0eb407185ff03ea15bc0a68105004202840518fab06e647ec83081ff05fa15dc7ae814b02fa461c3688cbf0e060d5c545414b803e1ea43a49003101504161de83c70ae615dc1e181050a11038e2b9828d0ade12dc1d6801f0f521d240a690030345021e33f8086819b15c40a640878482052c043801f0f521bbc18085c701c626740a88951048603347978942848709040a580e3133a021c00f87a90ee2171c7ec836d0392) (ReplayFast.packedGroup 6 0x23c8f7802d0c9a0aec81f82af03ca037415c835f2491009e8f785b5011e00b4013864d05760af481f82af03ca02b424e8fe904520d240298396804f017c8f7802701020d3405880b280bf18ac05a8fe8804f16d4047807314f247bc013805f014e02c40c840a7811e0d440db8229005602cc05685130175017e04791ef0f4a13440e38507045202cc0588053814e02ea013c60100be16d4047807303da29e48f7802d02aa009c14480d508860c6c4d7833100a608247d88de281ab027c01390931b7a488c11f855480e719c403940cb880a3fb2064c3e31fd9031e2998fec818b155c2bc40c38aae113a060c557028902f62ab8146817715ac0a640b98882053205ac445029902c609e814c815b111c0a640ab8ace0532053c58b0299027e09f814c812b04e40a6408f89aa0532046c3010235022610e82c6810b01441114083843a0842040c09d018d01e610e912e80d708dc0984067805a0b9a032c0a3156627ca02cc3b11fd9014e0e5830b019d013e2cf83330aa621346f340499b9a0802021c5ff02a900e621a823e805f12a47f6402983be05f408680bf0295004688580098016002400385551b4a01940088a71020e2eba008c00b001236942aa8065002215dc26f81e318b5002e2b68009001600e42c6808f000e004414e81f904ea00764268c748017002414e8011001618e430185eb000e07e4006cfed0c5a1c0484584f120f1002e004829d0239002601491190bfe0554004800d044e088402480af003a4134021802f0ada15d4018814d0b1a023c0278f511eb2002c05c812900f64572027cca10016010687490da8017002c4a5402f80524464004800d0442012400e8043005e007414e80292232002400682210092010402185ff02aa016c11380111a1a16b402784bb0ade03ec31c86210d02097c86d81a3035a054a020c02922320024006822100920074021804100a612ec0b4405380524464004800d044201247a882390612064c68580af053a01e400e8043008217fc0aa8227002234342d686390c42014c2b780fb029a016438b87050d0223ec34990da80b31a0469a90cb1da6436a020c01108a600a488c85ff001a007482680090442012405782251a160a740178579009e3d4411c8f5903160dec02090d90a9e0a34339821b0bd21b340ee9187027613747da404f805244642bc801d001200341108049015e17fc14e8011063a32840c4837b008243642a7828d0242124c92b40418c7218542b591f30c96194c26d854f08020e7c0da402f803a00a488c8009001a088402480af053a0e740cf837b063a0e3c017825902da0b6409080590a9d00be127906300cd00760149119001200341108049015e342c14e802f073a02ac00e81ef057d00be00e82bf00524464004800d0442012405782270bfe0a740208f5104723d640c58309005e18e4824833306f618545ed856b029a01ac2b9810714e20bfc027833c80d7351c21585790062063c27c404f91f602e413e8230805f007415f8029223200240068221008208e46a385ff02aa004414e904906662f6c23a8633091200ba020c029223200340048221009202bc685806b049900760149119001200341108049053a093c00e8045009e0102035c0ab0665013e033839c8093342c2864041853a00a488c800d049e007402480410bfe00ec022815500223434027856d00620534047858d19b205a410d801b1726317488a84f908b21dbc2628694809f004401491190bfe007414e800d049e0124020802f02a9007e340801e805f34342cf8a71043600bc086828b034d010625d80890c7100be538821b0d02431c13c81a6803b003412780111925003600480292232342c14e801104aa094c020800d003a480c2b8802e803b010423790a317810036006801d00870dac1978238803b0a74014911904a6075c00e800d015e02b412a80410012342c02784bb02e2063423786390056187c32780431ea208e47ac82d301d5010e04a8f2d2312010a027c029223217fc0aa801d001a02bc14e82530392095400480111a1a16b490185750ae20e4c0b5816d029a09c4184837b0c42048428f80531b8634d2021c1770dad003600480292232342c1cb826b08d23f7430e85c10ae215dc25c8448801300a488c800d00862a4400480d500d60074027406b853a09540408a9101aa00241298d0b002205fc82d8195005e428c77985c31aee15945e04043813a026c0149119044e010c0358377040501ae01491190086004414e8d0b010a13042ff800d044a18e43098083057e324c03580491c9e05a2041c083018a02041c7838b05ee0bc432a88f9038a15e2042c0c30695013e1978ef2808700a488c8d0b053a130431c807f153e17fc0358613044a089c00686210136027405a80111a1a05542d6840300860cbc1bb805b04763d4406580c5057e072416982cd009e15e42ab88f90ce613ec02985cb04e61dbc3bb8e4f0ef61cdc1d683dd0fca108c1dc839121a61aec0d681d508ba12945ee879f1791014e12187cb02fa0d1c0a0404f806207144d8404380524464685829d098218e404f807f0bfe027404d904d00d60894113800d0c4205540088d0d046e08e47ce81af1de6045c06281a1039207d4737859501be101c139856b07c215e4047837d0175003614e84c10c72188404d8d0b005244640088d0d0bfe))) (q (q (ReplayFast.packedGroup 6 0x1642a6403399b20744016c0092435001602f857500fe00146868031129600b40778cd8805b486c66c808b02d100360c38ef8800b0014018803f001a015c38084f1013100362fe802d0062003c01f8573000a3fc4380804100660134006829100c648043d2919e809b3c740264033800a00c401f8573005a17f47f884cd00821c04316800f2042143c1889081000206b40198419009b3c4c08f4033847e1c04316804d0dba201c9319201071e00ca026c11f189209fc411857f19ca05f2020c701013602bc0268d9d001a047c1fd81790572001c1b8403f89e600c40028d9109ee1764279823f0aea00b401f802513ce1e5400392630c19009601282bb037206dc9038ef8807f13dc2ec85750ae600b40e4823f01da00fc0ed804080c3011c0da404199b2486c0b4894b003201dc37a86bd02ae04bc020403f8a5e279a018c6010bfe00fc0188d0d0097086c0e6921a807f442c01f857502aa15cc0188d0d000a14a44af821b243605a44a58d8f00ee1ddc3bc86bd0e6e1b8c12382150096225c219806107962f0401c911880c315247f8823f020207dc5e09118809715242ba807901da040411f815902ae4474096812f06a2050a01fc155000a00f66868cd9005300a4340821b052e068a00cc2cb059208741538a0e802f481c77c8350800b442c01e8005002e00fc00c83c9079e015c025806f00e2025c05285fd04a2095c06c9129098605540178094809700f433884cd03f63f2200cc4cd000a19c401e81d9002e15d4892803f2216176406e85b90b6602140258cbb1fe2018400c404b8aea005c01e81d9020613cc3008450807f00f40ec8671000a13348928316802f15d401e8601007a0f4c00b801522160764002808500ce1e940258f0f007e00647f84067807a0f4c00280152216021400b81d90522279c11f85731fe200642da81bf1ef2019c87540198ae608fc11980c300ea00643408148803344645cf80191755012e1e980150f4a08cc0258eff0c6e2fec90d404b83b20f4c00a87a5046602042fe8155002e021c025808f0c6a025688c8c731852188c130408f810e18e46ac84f3036902063d285fd094615cc0408087a402467c0314081810230046138b89030208f401781ce81031e9425180cb01022df45c58181221e393a040c45b02d100f63388005099a00f404081011f0a0bb202ec111036100f6885803d004a005426680050ae615d404986711d32070c11f9015017a017201ec00503ce021c11f85750ce20014266910b010a481405e851701c213c401e4085a02a014404280e5045d00f62ba823f010e442c0478573000a32ec04a91d5030e322c1c380c11df2405402881bb00790256686838b24020c9c600805902d1023e1b1836b0181021e2b980050aea021c78788232052472c885894b0736086c66c80ef05fd017690d894b064e0172043c5751296023c686808703a23362043c573000a15d411f921b00bb3434043805d0602086486d819901de01cc76681d2810f04bc65581c100ee021c120408f800a486a040c671000a1334156852f19760b4416c4079875a32ec02c406d86824462035c3b51a19006621a821680233214885857700da3434047806b0032004409a86470aea033469a802705520a9c03c84331dba055414b821a80f33ef43af821b0de201e2036cd0d011e01ac1608011026a068c2ba8279064a45f2035c57519b2006400881350c8e0abc08a80810a9e0a340358175212620740fe91d71a760dfc066816f004e362c089826505a61b12035c019051a004409a854f012a05bc0138d8b00ab09bc34082a08053054414b81de803315dc008813500521c0419985751ffa0abc32385ff019a01b400c82f51fee134402a81bd01ee3eb428386d707d618642118b750a29006615780811ffa04548608599020a006408490bd1962207403581650c7218ac1cb8f7901ae00ec5e040558c8e0abc0408ffd022a430417a8ff709a206f40b180f71f5a0dfc1a886d7048a457a014c07f002204d432385751a6a029c0f38327005217fc26f81e31bc100a603f8d0d02aa01b400081ad00aa03cc3408028814f0abc08a8d6f23ae084c0408163103900ae015822b02f6187c04fc49b1ef1023e008921a80e73ba40398158811701648484073826e01dc0a0406ba1e2404c1bf8d6e80bf002c8854049853e092a023c48f1ef1009e133815b0afa0572009c08f02aa16d4039802d190a18040138013008e08fc0698d5315960124118829301fa000a024cacb0b6a004c6a98a7900be1e940e4803b19b2012402989bd048620640f980f51739014e1068d348093087402481f31a4a014c66b405f843a0eb42eb805f00d63c8489689892306419c15380ce80d7072c66c405f843a01240f98d11198a014e422806b1295012610582070a5a43540ff4047802e004c1d280470eb9009e30085b5011e01cc53c91ef005a0554013809d0136014c02f80b9015a022c0f6900b013e00ac115825b135e0cc418580488117001c11f80ab1f02447a02fc053004e026c30085b5011e01cc016823f01a6017c71e809f0f4a402c003844280bf47bc2da808f00e600b46428fe91f32034c565823f045618d4319860114f20554015910b000e3d1408587a521c2410c10d805f0db60e04104405f80be090c04581a3005e181a02fc1f3060a252a029c6010b6a) (ReplayFast.packedGroup 6 0x360008007047e000c1b88c850ae6030c4ee9119000200140b78027007e174c0b44007800e000c01e8154800f0554000800300160c9c68685ad000215d418080031a1a172c3bc86f719b247f44a540038002001c2b986011a1a000c7ec90f1065e0db403480ff039203e40048019222207a442b8155004216b47b4800d047e030c88c80ed00fe00042b985cb0eee006c35e8125188601cc01c8818801b00145e0823f09ee13cc1ca8060800700240038001000a1abc33980290c02008c0089111001a000c75c91811eb60e8a001c001005215cc00889dd0005003600080290ae600444ee80030022008c00080070c0200143578673003e00a445d8013002a083c01d823f004a003400b40258002001c6b78d3b002f006c0904015804a01f474c4013a2223b54667802500f90046011801f0002001435786731176001c16c82d502020054191801109a2083a008c001000a00a42b982d923961804008807d004e05bc01f801280230004002867300523ecc00880171df2070c1c44015800200a42b991cb0007000400f8029129600540014023800e000400286af003e00a40aa807f0c0215cc1578015006200d48e582cf193e0a1c664826503e6008a01ac001000e15cc00f8029055e22ec54380150062006c92f4031929600044ee8003800608fa014c5750001007e00080070c0200242944015800215cc01f40139a1a00040028ca919a2099401181cd021e0282008c23f0001000e0008005004e05bc05e8ca9197204bc03d40019a6a0044079800119b2000c69a821b002605a405f8030802715dc001c001020e000a008c00119b1000e0008a711296000466c8d352216002490d80110612086c0e582cb0dea1d3c0018cfb002a004c14640159a6a000c264800119b200444a58309002a15ec01a8e4d21b5000e0698002802b252c69a80112216000466c83090012486c10d81cb05961bb437f800300521a0400a90db1a3e079c00f80d2805306a40ad906b01a50056340867b21b6166c069400380520104021800122160024008830919b200fc00a8003006e40a44ee838b06a60d8c14c80db058a07c417f821a80530004538910b0012004c00ad10b0012486c69a8169007e000c3f19029012602444ee8015013a08b451d802900d5010e88580091046010401f800280830004538403fa436252c03b81688023000488580090022079c000910b001200fc0088c8114e2167c30080b6807f442c0048011000232140f34035a0d61a040d440118002004466c40298c020832008c21b2216002400881cb243500460088577043608740008d35148e484a008c21b043a000400885971a25004610e910b001203b490d8d3502d202fc6868c852396485c4a540018022000410d8035051a08748858fd9006a153c02a8d788003086c008910b008249dc10e8001007e00a2020c035051a00d488590f101da00240218d35039e23ec12581d9098e34348b1804109c9010e5508035221643c407680090d0206c40ef815d03b2403c686916300831d343ba8d8f01ce055201ac1d92216002401a81671fb100a601481ac806b01fc88580070bfe0a1c0d681330053046415440119a6a442c1978029006a092c054854f05420044013816f1b15004601a815b22160cbc150854f049602a40d180090612034c00890db15121bec3a480cd0f8e252a008c241039e004406882db219500d60ad910b065e001c2ff815500b6002400983090c0234340aa81cf21b6068c0d688fb06b60aac17480351b1d00a629b802901e21a0488580a3001215dc64280cd02fa343402e8dc28053442c00385ff22160cbc1848029008206643408151024e0572020d10b00820552014c155221600a4020c6810012028c0d881df019a41bc3a687751b1e00c66428d0c8053442c004801302aa001c0cc86810362077c0b08e5f01a605f403b81590d721db46c7862e803f1bfc264812f04da01b200cc4ed1fb1004e0088029000a00c402080db0086007c01882c1005200140628013008234d43008d0d064e006437986f50eea1d3c0cb8168808706c4051815b02e605f2009c0051a6a00a401880050082036c153921b1296086c0b480f5043a072c1d4805301121bcc86a80651a1a1e0406385fd02aa004c0d68c89223100a601880050082036c069804d009600a455080c700fe45a2014c6011a1a00a4021404b854e0b040e7815b219634d419288fb0cca13243de91690a62072c37986ed0eea1b4c37087930096180425d8d0d03d616bc88c404d8582007c4d6404b83c2460c063829b1a1a072c04185fd0359010633882b522160144131836303760c1a00bc2af002d00c666c8031007f1abc885403199b200148858007006218040aa821b1a1a486c6c787770d7a252c157803f1fee41640768df1243e04b40708ef9164e055c0698077048100fe0aa821b1a1a486c6c787790dc61ddc39b876f0ef6012c4a58d35055e053c63d91110b323ae48c08ef901a603440b4920f00ee0ed40208cd70c4200fa018ccd902aa00140038601006218846868007043634d490d894b0096363c3bb87790e6e1b8c02081690976038c31c837f050a4582020c3b504921e3c231403199b2055468685ad029e016c018876f0ef60ee401fc155043606b464882a88063012c2e54005806214bc2b980048067486c0b480331296)) (q (ReplayFast.packedGroup 3 0x1600480010016000c19381e7000a013a004c5fd000f00240038003001a003c2218045190a040a007c0010ae6001c0008601001e001415c83fd001a05548e580490192000c90d821b19b2072c01f8cca801b000411f800d000e000400887d700220004002800702de009c300805700390046000800506b2001a006c003000e18040008155000a07241b882b10886175c2ea83fd047e0034008857300a200ac339803b002a06d40098cd8802b18cc0238fe880270004002802701be147c2758655054a004c16186ed0ea6012406485048027000c2cf4011801a0004003823f0c02000c1b891bb0ae6027c7bc89071155) (ReplayFast.packedGroup 1 0x88580010ae6001c2ff80010aea05a40048d0d000600040058327000a00b402c85d10ef2336401f80330dee3d7c01790c50119))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28520 : (runProg 6 (evenMask 217) (s28520,get4 s28520 0) p28520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h75 h76 h84 h94 h110 h112 h116 h120 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have good : Claims4 f s28520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4510 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),Z5448,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1817,(R Z6798 u4 4),Z1817,Z1817⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7561,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z285,(R Z5005 u112 112),Z285,Z285⟩,⟨(R u71 Z1175 71),(R Z5596 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),Z6888,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z486,(R Z5134 u84 84),Z486,Z486⟩,⟨(R Z1390 u75 75),(R (R Z5752 u124 124) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2198,Z7063,Z2198,Z2198⟩,Z3591⟩,⟨⟨(R u7 Z722 7),(R Z5285 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R Z6719 u4 4),Z1638,Z1638⟩,⟨Z2407,(R Z7264 u75 75),Z2407,Z2407⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4668 u112 112) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1053,Z5476,Z1053,Z1053⟩,⟨(R u116 Z1856 116),(R Z6818 u4 4),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2825,Z7596,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z5049 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),(R Z5648 u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2023 71),(R Z6909 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3380⟩,⟨⟨(R u12 Z559 12),(R (R Z5170 u84 84) u124 124),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u12 Z1408 12),(R Z5785 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2243,Z7094,Z2243,Z2243⟩,Z3651⟩,⟨⟨Z798,Z5314,Z798,Z798⟩,⟨(R u65 Z1698 65),(R Z6737 u4 4),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z7320,Z2463,Z2463⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4919 u84 84) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1097 u30 30),(R (R Z5508 u124 124) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1905,(R Z6841 u4 4),Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z7729,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5072 u84 84) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,(R Z5686 u127 127),Z1288,Z1288⟩,⟨(R u120 Z2075 120),Z6941,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3472⟩,⟨⟨Z646,(R Z5206 u124 124),Z646,Z646⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5821 u112 112) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2260 12),Z7160,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3692⟩,⟨⟨(R u65 Z853 65),(R Z5372 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,(R (R Z6754 u4 4) u75 75),Z1741,Z1741⟩,⟨(R u121 Z2550 121),Z7474,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4954,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5557 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6863 u4 4),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),Z7808,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5108 u84 84) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1347,(R Z5724 u127 127),Z1347,Z1347⟩,⟨Z2136,Z6988,Z2136,Z2136⟩,Z3531⟩,⟨⟨Z683,(R Z5256 u124 124),Z683,Z683⟩,⟨Z1579,(R (R Z5849 u112 112) u127 127),Z1579,Z1579⟩,⟨(R u110 Z2323 110),(R Z7214 u75 75),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3738⟩,⟨⟨Z909,Z5419,Z909,Z909⟩,⟨Z1765,(R Z6779 u4 4),Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z7523,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4562 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z5454,Z972,Z972⟩,⟨Z1823,(R Z6802 u4 4),Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),Z7569,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z5015,Z292,Z292⟩,⟨Z1194,Z5608,Z1194,Z1194⟩,⟨(R u7 Z1995 7),Z6892,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R Z490 u76 76),(R (R Z5141 u84 84) u112 112),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1394,(R Z5760 u127 127),Z1394,Z1394⟩,⟨Z2217,Z7070,Z2217,Z2217⟩,Z3611⟩,⟨⟨(R u71 Z739 71),(R Z5294 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6723 u4 4),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2438,(R Z7279 u75 75),Z2438,Z2438⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4688 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1064,(R Z5486 u124 124),Z1064,Z1064⟩,⟨(R u116 Z1861 116),(R Z6824 u4 4),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 Z2852 120),Z7608,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5058 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),Z5659,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2041,(R Z6914 u75 75),Z2041,Z2041⟩,Z3388⟩,⟨⟨(R u12 (R Z570 u4 4) 12),(R (R Z5174 u84 84) u112 112),(R u12 (R Z570 u4 4) 12),(R u12 (R Z570 u4 4) 12)⟩,⟨Z1412,(R Z5794 u124 124),Z1412,Z1412⟩,⟨Z2247,Z7110,Z2247,Z2247⟩,Z3661⟩,⟨⟨(R Z808 u112 112),(R Z5326 u127 127),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1704 65),(R Z6741 u4 4),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2474 64),Z7353,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4923,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5516,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1919,(R Z6845 u4 4),Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z7736,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5081 u84 84) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5692 u112 112) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z6949,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3501⟩,⟨⟨Z651,(R Z5220 u124 124),Z651,Z651⟩,⟨Z1490,(R Z5830 u124 124),Z1490,Z1490⟩,⟨Z2270,(R Z7174 u75 75),Z2270,Z2270⟩,Z3708⟩,⟨⟨Z864,(R Z5380 u124 124),Z864,Z864⟩,⟨Z1752,(R (R Z6758 u4 4) u75 75),Z1752,Z1752⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7491,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4964 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5566 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,(R Z6869 u4 4),Z1954,Z1954⟩,⟨(R u57 Z3033 57),Z7820,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5114 u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R Z5733 u112 112),Z1363,Z1363⟩,⟨(R (R Z2162 u46 46) u58 58),Z6996,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3547⟩,⟨⟨(R u110 Z691 110),Z5262,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1584,(R Z5858 u124 124),Z1584,Z1584⟩,⟨Z2336,(R Z7223 u75 75),Z2336,Z2336⟩,Z3756⟩,⟨⟨(R Z913 u84 84),Z5425,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1791,(R Z6783 u4 4),Z1791,Z1791⟩,⟨(R u116 Z2644 116),Z7530,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4594 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z994 u4 4) u52 52),(R Z5462 u124 124),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨Z1845,(R Z6808 u4 4),Z1845,Z1845⟩,⟨Z2757,Z7578,Z2757,Z2757⟩⟩,⟨⟨Z297,(R Z5027 u124 124),Z297,Z297⟩,⟨(R Z1207 u56 56),(R Z5623 u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u71 Z2010 71),Z6896,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3333⟩,⟨⟨Z519,(R (R Z5147 u84 84) u127 127),Z519,Z519⟩,⟨(R u12 Z1400 12),(R (R Z5772 u112 112) u124 124),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2226,Z7082,Z2226,Z2226⟩,Z3632⟩,⟨⟨(R u71 Z751 71),(R Z5301 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z6727 u4 4),Z1659,Z1659⟩,⟨(R (R Z2450 u112 112) u127 127),Z7298,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4730 u124 124) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1073,(R (R Z5492 u112 112) u124 124),Z1073,Z1073⟩,⟨Z1866,(R Z6831 u4 4),Z1866,Z1866⟩,⟨(R Z2877 u127 127),Z7648,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5063 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),(R Z5670 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2054 u56 56),Z6922,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3439⟩,⟨⟨Z620,(R (R Z5182 u84 84) u127 127),Z620,Z620⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5801 u112 112) u127 127),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u12 Z2252 12),Z7132,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3672⟩,⟨⟨(R u1 Z817 1),(R Z5350 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z6745 u4 4),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z7399,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5531 u127 127),Z1114,Z1114⟩,⟨Z1923,(R Z6851 u4 4),Z1923,Z1923⟩,⟨(R u121 Z2962 121),Z7745,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5090 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,(R Z5701 u127 127),Z1322,Z1322⟩,⟨(R u121 Z2117 121),Z6956,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3509⟩,⟨⟨Z657,(R Z5234 u127 127),Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5838 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z7185 u75 75),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3715⟩,⟨⟨Z882,(R Z5399 u112 112),Z882,Z882⟩,⟨Z1757,(R (R Z6763 u4 4) u75 75),Z1757,Z1757⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7500,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4982,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5576 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u110 Z1961 110),(R Z6875 u4 4),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z3060 121),Z7836,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5122 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1368,Z5738,Z1368,Z1368⟩,⟨(R u110 Z2173 110),Z7015,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3566⟩,⟨⟨Z705,Z5268,Z705,Z705⟩,⟨(R Z1602 u127 127),(R (R Z5868 u124 124) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7234 u75 75),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3776⟩,⟨⟨Z917,Z5434,Z917,Z917⟩,⟨Z1802,(R Z6788 u4 4),Z1802,Z1802⟩,⟨(R u116 Z2648 116),Z7541,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4416 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4650 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,Z5468,Z1044,Z1044⟩,⟨Z1851,(R Z6813 u4 4),Z1851,Z1851⟩,⟨(R (R Z2766 u118 118) u125 125),Z7591,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5040 u112 112) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R (R Z5637 u112 112) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2018 71),(R Z6901 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3373⟩,⟨⟨(R u12 Z552 12),(R (R Z5156 u84 84) u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1404 12),(R Z5778 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2239 u75 75),Z7088,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3642⟩,⟨⟨(R u12 Z771 12),(R Z5306 u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1689 65),(R Z6733 u4 4),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z7307,Z2459,Z2459⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4905 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R Z5501 u124 124),Z1077,Z1077⟩,⟨Z1894,(R Z6835 u4 4),Z1894,Z1894⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7691,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5067 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5678 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2062 120),Z6929,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3454⟩,⟨⟨Z635,(R (R (R Z5192 u84 84) u124 124) u127 127),Z635,Z635⟩,⟨Z1447,(R Z5810 u127 127),Z1447,Z1447⟩,⟨Z2256,Z7151,Z2256,Z2256⟩,Z3679⟩,⟨⟨(R u65 Z845 65),(R Z5361 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R (R Z6750 u4 4) u75 75),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z7413,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5544 u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1931,(R Z6858 u4 4),Z1931,Z1931⟩,⟨(R u57 Z3019 57),Z7763,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R (R Z5101 u84 84) u127 127),Z387,Z387⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5715 u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z6965,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3522⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5247,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1560,(R Z5843 u112 112),Z1560,Z1560⟩,⟨Z2310,(R Z7205 u75 75),Z2310,Z2310⟩,Z3725⟩,⟨⟨Z897,(R Z5407 u127 127),Z897,Z897⟩,⟨Z1761,(R Z6771 u4 4),Z1761,Z1761⟩,⟨(R (R Z2611 u118 118) u122 122),Z7508,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨⟨Z268,Z4994,Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5583 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1973 u118 118),(R Z6884 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u64 Z3220 64)⟩,⟨⟨Z476,(R Z5128 u84 84),Z476,Z476⟩,⟨Z1376,(R Z5745 u124 124),Z1376,Z1376⟩,⟨(R Z2186 u122 122),(R Z7040 u75 75),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3572⟩,⟨⟨(R u7 Z714 7),(R Z5275 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z6715 u4 4),Z1606,Z1606⟩,⟨(R (R u110 Z2396 110) u112 112),(R Z7253 u75 75),(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3783⟩,⟨⟨Z943,Z5443,Z943,Z943⟩,⟨Z1813,(R Z6793 u4 4),Z1813,Z1813⟩,⟨Z2656,Z7549,Z2656,Z2656⟩,Z4478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4528 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),Z5449,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1818,(R Z6799 u4 4),Z1818,Z1818⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),Z7563,(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩⟩,⟨⟨Z287,(R Z5010 u124 124),Z287,Z287⟩,⟨Z1177,(R Z5601 u112 112),Z1177,Z1177⟩,⟨(R u7 Z1987 7),Z6889,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R Z487 u76 76),(R (R Z5136 u84 84) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1391 u75 75),(R Z5754 u112 112),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2207,Z7064,Z2207,Z2207⟩,Z3595⟩,⟨⟨(R u7 Z723 7),(R Z5290 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,(R Z6720 u4 4),Z1640,Z1640⟩,⟨Z2413,(R Z7266 u75 75),Z2413,Z2413⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4670 u112 112) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R Z5479 u124 124),Z1054,Z1054⟩,⟨(R u116 Z1858 116),(R Z6819 u4 4),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2836,Z7599,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z325 71),(R Z5052 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z5649 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2030,(R Z6911 u75 75),Z2030,Z2030⟩,Z3382⟩,⟨⟨(R u12 Z562 12),(R (R Z5171 u84 84) u127 127),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1409,(R (R Z5788 u124 124) u127 127),Z1409,Z1409⟩,⟨Z2244,Z7097,Z2244,Z2244⟩,Z3653⟩,⟨⟨(R Z805 u76 76),(R Z5320 u112 112),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1700 65),(R Z6738 u4 4),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2464 64),Z7322,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4920 u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5511,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1909,(R Z6842 u4 4),Z1909,Z1909⟩,⟨(R u57 Z2946 57),Z7733,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5073 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5687 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2078 u112 112),Z6942,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3489⟩,⟨⟨Z647,(R Z5207 u127 127),Z647,Z647⟩,⟨Z1484,(R (R Z5822 u112 112) u127 127),Z1484,Z1484⟩,⟨(R u12 Z2261 12),Z7163,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3694⟩,⟨⟨(R u65 Z854 65),(R Z5375 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R (R Z6755 u4 4) u75 75),Z1744,Z1744⟩,⟨(R u121 Z2551 121),Z7475,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4955,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5558 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6864 u4 4),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),Z7811,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5110 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1349,(R Z5730 u124 124),Z1349,Z1349⟩,⟨(R (R Z2157 u46 46) u58 58),Z6992,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3534⟩,⟨⟨(R u110 Z685 110),(R Z5257 u127 127),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1580,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1580,Z1580⟩,⟨(R u110 Z2325 110),(R Z7215 u75 75),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3739⟩,⟨⟨Z910,Z5421,Z910,Z910⟩,⟨Z1773,(R Z6780 u4 4),Z1773,Z1773⟩,⟨(R u116 Z2640 116),Z7524,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4564 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z975,(R Z5457 u112 112),Z975,Z975⟩,⟨Z1829,(R Z6803 u4 4),Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z7570,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z5017,Z294,Z294⟩,⟨Z1203,(R Z5610 u112 112),Z1203,Z1203⟩,⟨(R u7 Z1996 7),Z6893,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3318⟩,⟨⟨Z491,(R Z5142 u84 84),Z491,Z491⟩,⟨Z1396,(R Z5766 u124 124),Z1396,Z1396⟩,⟨Z2220,Z7073,Z2220,Z2220⟩,Z3612⟩,⟨⟨(R u71 Z740 71),(R (R Z5296 u112 112) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6724 u4 4),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2440,(R Z7287 u75 75),Z2440,Z2440⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4692 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,(R Z5488 u112 112),Z1067,Z1067⟩,⟨Z1862,(R Z6825 u4 4),Z1862,Z1862⟩,⟨(R u120 Z2854 120),Z7627,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5059 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R Z5661 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2048,Z6918,Z2048,Z2048⟩,Z3390⟩,⟨⟨(R u12 (R Z572 u4 4) 12),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u12 (R Z572 u4 4) 12),(R u12 (R Z572 u4 4) 12)⟩,⟨(R u12 Z1413 12),(R Z5796 u112 112),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2249 12),Z7114,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3663⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5338 u124 124),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1706,(R Z6742 u4 4),Z1706,Z1706⟩,⟨Z2507,Z7359,Z2507,Z2507⟩,Z3860⟩⟩,⟨⟨⟨Z87,Z4927,Z87,Z87⟩,⟨Z1103,(R Z5519 u124 124),Z1103,Z1103⟩,⟨Z1920,(R Z6847 u4 4),Z1920,Z1920⟩,⟨(R u121 Z2956 121),Z7737,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5086 u84 84) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5696 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6952,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3503⟩,⟨⟨Z652,(R Z5221 u127 127),Z652,Z652⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5833 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z7176 u75 75),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3710⟩,⟨⟨Z875,(R Z5381 u127 127),Z875,Z875⟩,⟨Z1753,(R (R Z6759 u4 4) u75 75),Z1753,Z1753⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7493,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4965 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5570 u112 112) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u110 Z1955 110),(R Z6870 u4 4),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z3034 57),Z7827,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z436 u75 75),(R Z5116 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1364,(R Z5734 u112 112),Z1364,Z1364⟩,⟨(R u110 Z2163 110),Z6998,(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3550⟩,⟨⟨(R u110 Z693 110),Z5264,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1585,(R Z5859 u127 127),Z1585,Z1585⟩,⟨(R Z2347 u125 125),(R Z7224 u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3757⟩,⟨⟨(R Z914 u84 84),Z5426,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1793,(R Z6785 u4 4),Z1793,Z1793⟩,⟨(R u116 Z2645 116),Z7535,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4624 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u4 4) u52 52),(R Z5463 u127 127),(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨Z1846,(R Z6810 u4 4),Z1846,Z1846⟩,⟨Z2758,Z7588,Z2758,Z2758⟩⟩,⟨⟨Z298,(R Z5036 u112 112),Z298,Z298⟩,⟨(R Z1208 u56 56),(R Z5624 u127 127),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u71 Z2012 71),Z6897,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3339⟩,⟨⟨(R u12 Z547 12),(R (R Z5150 u84 84) u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1401,(R (R Z5773 u112 112) u127 127),Z1401,Z1401⟩,⟨Z2236,Z7085,Z2236,Z2236⟩,Z3633⟩,⟨⟨Z758,(R Z5302 u127 127),Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z6728 u4 4),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7302,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4731 u124 124) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1074,(R (R Z5493 u112 112) u127 127),Z1074,Z1074⟩,⟨Z1871,(R Z6832 u4 4),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7654,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z5064 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1271 121),(R Z5671 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2055 u56 56),Z6923,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3441⟩,⟨⟨Z621,(R (R Z5185 u84 84) u124 124),Z621,Z621⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5805 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2253,Z7133,Z2253,Z2253⟩,Z3674⟩,⟨⟨(R u1 Z823 1),(R Z5351 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z6747 u4 4),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z7402,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4936 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5532,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1924,(R Z6852 u4 4),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z7751,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5091 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1328,(R (R Z5707 u124 124) u127 127),Z1328,Z1328⟩,⟨(R u121 Z2119 121),Z6958,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3512⟩,⟨⟨Z663,(R Z5240 u112 112),Z663,Z663⟩,⟨Z1553,(R Z5839 u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z7193 u75 75),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,Z3716⟩,⟨⟨Z885,(R (R Z5401 u112 112) u124 124),Z885,Z885⟩,⟨Z1758,(R Z6764 u4 4),Z1758,Z1758⟩,⟨(R u116 Z2589 116),Z7502,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4989 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5579 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1963,(R Z6877 u4 4),Z1963,Z1963⟩,⟨(R (R Z3069 u124 124) u127 127),Z7839,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5125 u84 84) u124 124),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1369,Z5739,Z1369,Z1369⟩,⟨(R u110 Z2175 110),Z7018,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3568⟩,⟨⟨(R u7 Z707 7),(R Z5270 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1603 u127 127),(R (R Z5871 u124 124) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7248 u75 75),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3778⟩,⟨⟨Z926,Z5437,Z926,Z926⟩,⟨Z1803,(R Z6789 u4 4),Z1803,Z1803⟩,⟨(R u116 Z2649 116),Z7542,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4660 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5471 u124 124),Z1046,Z1046⟩,⟨(R u116 Z1852 116),(R Z6814 u4 4),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7592,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5041 u112 112) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5641 u124 124),Z1222,Z1222⟩,⟨(R u71 Z2019 71),(R Z6903 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3375⟩,⟨⟨(R u12 Z553 12),(R (R Z5158 u84 84) u112 112),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1405,(R Z5781 u124 124),Z1405,Z1405⟩,⟨(R Z2240 u75 75),Z7089,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3644⟩,⟨⟨(R u12 Z777 12),(R Z5308 u124 124),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1692 65),(R Z6734 u4 4),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2460 64),Z7308,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4906 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z5502 u127 127),Z1079,Z1079⟩,⟨Z1897,(R Z6838 u4 4),Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z7696,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5068 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R Z5679 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2068 120),Z6933,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3455⟩,⟨⟨Z638,Z5193,Z638,Z638⟩,⟨Z1461,(R Z5812 u124 124),Z1461,Z1461⟩,⟨(R u12 Z2257 12),Z7154,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3689⟩,⟨⟨(R u65 Z847 65),(R Z5362 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1737,(R (R Z6751 u4 4) u75 75),Z1737,Z1737⟩,⟨(R u121 Z2544 121),Z7444,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4950 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R Z5549 u124 124),Z1129,Z1129⟩,⟨Z1937,(R Z6859 u4 4),Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z7772,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5103 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5716 u127 127),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z6970,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3524⟩,⟨⟨Z679,Z5248,Z679,Z679⟩,⟨Z1566,(R (R Z5845 u112 112) u124 124),Z1566,Z1566⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7206 u75 75),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3733⟩,⟨⟨Z899,(R Z5411 u127 127),Z899,Z899⟩,⟨Z1762,(R Z6772 u4 4),Z1762,Z1762⟩,⟨Z2613,Z7515,Z2613,Z2613⟩,Z4200⟩⟩,⟨⟨⟨Z269,(R Z4995 u112 112),Z269,Z269⟩,⟨(R u71 Z1171 71),(R (R Z5586 u124 124) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,Z6885,Z1977,Z1977⟩,(R u64 Z3221 64)⟩,⟨⟨Z483,(R Z5129 u84 84),Z483,Z483⟩,⟨Z1378,(R Z5746 u127 127),Z1378,Z1378⟩,⟨Z2189,Z7055,Z2189,Z2189⟩,Z3574⟩,⟨⟨(R u7 Z716 7),(R Z5276 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z6716 u4 4),Z1614,Z1614⟩,⟨Z2401,(R Z7256 u75 75),Z2401,Z2401⟩,Z3784⟩,⟨⟨Z958,Z5444,Z958,Z958⟩,⟨Z1814,(R Z6794 u4 4),Z1814,Z1814⟩,⟨Z2665,Z7553,Z2665,Z2665⟩,(R Z4486 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4548 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R Z5452 u124 124),Z969,Z969⟩,⟨Z1819,(R Z6800 u4 4),Z1819,Z1819⟩,⟨Z2719,Z7565,Z2719,Z2719⟩⟩,⟨⟨Z289,(R Z5011 u127 127),Z289,Z289⟩,⟨Z1182,(R Z5606 u124 124),Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z6890,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R Z488 u76 76),(R (R Z5137 u84 84) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1392 u75 75),Z5756,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2210,Z7068,Z2210,Z2210⟩,Z3609⟩,⟨⟨(R u7 Z725 7),(R Z5292 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,(R Z6721 u4 4),Z1649,Z1649⟩,⟨Z2423,(R Z7267 u75 75),Z2423,Z2423⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4671 u112 112) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,(R Z5480 u127 127),Z1056,Z1056⟩,⟨Z1859,(R Z6820 u4 4),Z1859,Z1859⟩,⟨(R Z2848 u56 56),Z7604,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5053 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R (R Z5652 u124 124) u127 127),Z1235,Z1235⟩,⟨Z2032,(R Z6912 u75 75),Z2032,Z2032⟩,Z3384⟩,⟨⟨(R u12 Z565 12),(R (R Z5172 u84 84) u112 112),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1410 12),(R Z5789 u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2245,Z7099,Z2245,Z2245⟩,Z3656⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5322,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1701 65),(R Z6739 u4 4),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2471 64),Z7333,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4921,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5512,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1911,(R Z6843 u4 4),Z1911,Z1911⟩,⟨(R u57 Z2947 57),Z7734,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5076 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5688 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2083,Z6946,Z2083,Z2083⟩,Z3491⟩,⟨⟨Z649,Z5210,Z649,Z649⟩,⟨Z1485,(R Z5826 u124 124),Z1485,Z1485⟩,⟨(R u12 Z2262 12),Z7167,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3696⟩,⟨⟨(R u65 Z856 65),Z5376,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R (R Z6756 u4 4) u75 75),Z1746,Z1746⟩,⟨Z2556,Z7483,Z2556,Z2556⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4959 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5564 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,(R Z6865 u4 4),Z1951,Z1951⟩,⟨(R u57 Z3031 57),Z7816,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5111 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5731 u127 127),Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),Z6993,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3545⟩,⟨⟨(R u110 Z687 110),Z5258,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1581,(R Z5855 u124 124),Z1581,Z1581⟩,⟨(R u110 Z2326 110),(R Z7217 u75 75),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3741⟩,⟨⟨(R Z911 u84 84),Z5422,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1787,(R Z6781 u4 4),Z1787,Z1787⟩,⟨(R u116 Z2642 116),Z7525,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4344 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4582 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z981,Z5458,Z981,Z981⟩,⟨(R Z1839 u52 52),(R Z6806 u4 4),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7571,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R Z5019 u124 124),Z295,Z295⟩,⟨(R Z1205 u56 56),(R Z5615 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u7 Z1997 7),Z6894,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3319⟩,⟨⟨(R Z492 u76 76),(R Z5144 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u12 Z1397 12),(R Z5768 u112 112),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2221,Z7077,Z2221,Z2221⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R (R Z5297 u112 112) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u128 128),(R Z6725 u4 4),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7294,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3808⟩⟩,⟨⟨⟨Z35,(R Z4704 u124 124),Z35,Z35⟩,⟨Z1070,(R Z5489 u112 112),Z1070,Z1070⟩,⟨(R u116 Z1863 116),(R Z6828 u4 4),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 Z2855 120),Z7633,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5061 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),(R Z5662 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2052,Z6919,Z2052,Z2052⟩,Z3425⟩,⟨⟨Z599,(R (R (R Z5177 u84 84) u112 112) u127 127),Z599,Z599⟩,⟨(R u12 Z1414 12),(R Z5798 u112 112),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2250,Z7120,Z2250,Z2250⟩,Z3665⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5339 u127 127),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1712,(R Z6743 u4 4),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z7367,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4928,Z88,Z88⟩,⟨Z1105,Z5521,Z1105,Z1105⟩,⟨Z1921,(R Z6848 u4 4),Z1921,Z1921⟩,⟨(R u121 Z2957 121),Z7742,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5087 u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1316,(R Z5697 u127 127),Z1316,Z1316⟩,⟨(R u121 Z2112 121),Z6954,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3505⟩,⟨⟨Z653,(R Z5228 u112 112),Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5834 u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7178 u75 75),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3712⟩,⟨⟨Z877,(R Z5396 u127 127),Z877,Z877⟩,⟨Z1754,(R (R Z6760 u4 4) u75 75),Z1754,Z1754⟩,⟨(R (R Z2584 u52 52) u58 58),Z7497,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4977 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5571 u112 112) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,(R Z6871 u4 4),Z1957,Z1957⟩,⟨(R u121 Z3058 121),Z7829,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,(R Z5117 u84 84),Z440,Z440⟩,⟨Z1365,(R (R Z5736 u112 112) u124 124),Z1365,Z1365⟩,⟨(R u110 Z2167 110),Z7010,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3563⟩,⟨⟨(R u110 Z696 110),(R Z5266 u124 124),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1600,(R (R Z5862 u124 124) u127 127),Z1600,Z1600⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7226 u75 75),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3763⟩,⟨⟨Z915,(R Z5429 u124 124),Z915,Z915⟩,⟨Z1796,(R Z6786 u4 4),Z1796,Z1796⟩,⟨(R u116 Z2646 116),Z7536,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4628,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5464,Z1023,Z1023⟩,⟨(R u116 Z1847 116),(R Z6811 u4 4),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2761,Z7589,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R Z5037 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,(R Z5632 u112 112),Z1210,Z1210⟩,⟨(R u71 Z2013 71),Z6898,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3341⟩,⟨⟨(R u12 Z549 12),(R Z5151 u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1402 12),Z5775,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2237 u75 75),Z7086,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3635⟩,⟨⟨(R u12 Z759 12),Z5303,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u1 Z1666 1),(R (R Z6731 u4 4) u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7303,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4732 u124 124) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R Z5497 u124 124),Z1075,Z1075⟩,⟨Z1879,(R Z6833 u4 4),Z1879,Z1879⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7659,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z334,(R Z5065 u84 84),Z334,Z334⟩,⟨(R u121 Z1274 121),Z5672,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,Z6927,Z2057,Z2057⟩,Z3446⟩,⟨⟨Z628,(R (R Z5188 u84 84) u124 124),Z628,Z628⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5806 u127 127),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2254,Z7137,Z2254,Z2254⟩,Z3675⟩,⟨⟨(R u65 Z840 65),Z5353,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R Z6748 u4 4) u75 75),Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z7408,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4940,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5540 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1925,(R Z6856 u4 4),Z1925,Z1925⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7754,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5095 u84 84) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5710 u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u121 Z2121 121),Z6961,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3515⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5245 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R (R Z5841 u112 112) u124 124),Z1554,Z1554⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z7202 u75 75),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,Z3718⟩,⟨⟨Z889,(R (R Z5402 u112 112) u127 127),Z889,Z889⟩,⟨Z1759,(R Z6767 u4 4),Z1759,Z1759⟩,⟨(R u116 Z2590 116),Z7503,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4990 u127 127),Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5580 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u110 Z1965 110),(R Z6878 u4 4),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨Z459,(R (R Z5126 u84 84) u127 127),Z459,Z459⟩,⟨Z1372,(R Z5741 u124 124),Z1372,Z1372⟩,⟨Z2177,Z7024,Z2177,Z2177⟩,Z3569⟩,⟨⟨(R u7 Z710 7),Z5271,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),(R Z6713 u4 4),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7251 u75 75),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3780⟩,⟨⟨Z938,Z5438,Z938,Z938⟩,⟨Z1805,(R Z6790 u4 4),Z1805,Z1805⟩,⟨Z2651,Z7543,Z2651,Z2651⟩,Z4425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4666 u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R Z5472 u127 127),Z1049,Z1049⟩,⟨Z1853,(R Z6815 u4 4),Z1853,Z1853⟩,⟨(R (R Z2769 u118 118) u125 125),Z7593,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5045 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),(R Z5642 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2021 71),(R Z6904 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3376⟩,⟨⟨(R u12 Z556 12),(R (R Z5163 u84 84) u124 124),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u12 Z1406 12),(R Z5782 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2241 u75 75),Z7091,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3645⟩,⟨⟨Z782,(R Z5309 u127 127),Z782,Z782⟩,⟨(R u65 Z1694 65),(R Z6735 u4 4),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z7311,Z2461,Z2461⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4914 u84 84) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5504 u124 124),Z1082,Z1082⟩,⟨Z1900,(R Z6839 u4 4),Z1900,Z1900⟩,⟨(R u57 Z2940 57),Z7708,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5069 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R Z5680 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2069,Z6934,Z2069,Z2069⟩,Z3456⟩,⟨⟨Z641,Z5198,Z641,Z641⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5816 u124 124) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2258 12),Z7158,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3690⟩,⟨⟨(R u65 Z849 65),(R Z5366 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,(R (R Z6752 u4 4) u75 75),Z1739,Z1739⟩,⟨(R u121 Z2547 121),Z7448,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4951 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1132 7),(R Z5550 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6860 u4 4),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z7784,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5104 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5718 u112 112),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3525⟩,⟨⟨Z680,(R Z5251 u112 112),Z680,Z680⟩,⟨Z1574,(R (R Z5846 u112 112) u127 127),Z1574,Z1574⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7207 u75 75),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3735⟩,⟨⟨Z907,(R Z5414 u127 127),Z907,Z907⟩,⟨Z1763,(R Z6773 u4 4),Z1763,Z1763⟩,⟨Z2632,Z7518,Z2632,Z2632⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨Z270,(R Z5000 u124 124),Z270,Z270⟩,⟨(R u71 Z1172 71),Z5587,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z6886,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3231⟩,⟨⟨Z484,(R (R Z5131 u84 84) u112 112),Z484,Z484⟩,⟨(R Z1388 u75 75),(R Z5748 u124 124),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2194,Z7056,Z2194,Z2194⟩,Z3579⟩,⟨⟨(R u7 Z719 7),(R Z5278 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1623,(R Z6717 u4 4),Z1623,Z1623⟩,⟨Z2402,(R Z7259 u75 75),Z2402,Z2402⟩,Z3786⟩,⟨⟨(R Z964 u84 84),Z5445,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1815,(R Z6795 u4 4),Z1815,Z1815⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7556,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R Z4506 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4554,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z5453 u127 127),Z971,Z971⟩,⟨Z1820,(R Z6801 u4 4),Z1820,Z1820⟩,⟨Z2735,Z7568,Z2735,Z2735⟩⟩,⟨⟨Z290,(R Z5014 u112 112),Z290,Z290⟩,⟨Z1184,(R Z5607 u127 127),Z1184,Z1184⟩,⟨(R u7 Z1992 7),Z6891,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z489 u76 76),(R Z5138 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1393 u75 75),(R Z5759 u124 124),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2212,Z7069,Z2212,Z2212⟩,Z3610⟩,⟨⟨(R u71 Z733 71),(R Z5293 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6722 u4 4),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2426,(R Z7278 u75 75),Z2426,Z2426⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4672 u112 112) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,(R Z5481 u112 112),Z1058,Z1058⟩,⟨(R u116 Z1860 116),(R Z6821 u4 4),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2849 u56 56),Z7607,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5056 u124 124) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5656 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2035,(R Z6913 u75 75),Z2035,Z2035⟩,Z3385⟩,⟨⟨(R u12 Z569 12),(R (R Z5173 u84 84) u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1411 12),Z5790,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u12 Z2246 12),Z7103,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3658⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5325 u124 124),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u65 Z1703 65),(R Z6740 u4 4),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z7338,Z2472,Z2472⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4922,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5515,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1914,(R Z6844 u4 4),Z1914,Z1914⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7735,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5077 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u58 58),(R (R Z5691 u112 112) u124 124),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2086 57),Z6947,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3498⟩,⟨⟨Z650,(R Z5215 u112 112),Z650,Z650⟩,⟨Z1487,(R Z5827 u127 127),Z1487,Z1487⟩,⟨Z2263,(R Z7173 u75 75),Z2263,Z2263⟩,Z3707⟩,⟨⟨Z859,Z5378,Z859,Z859⟩,⟨Z1751,(R (R Z6757 u4 4) u75 75),Z1751,Z1751⟩,⟨Z2560,Z7489,Z2560,Z2560⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4961,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5565 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z1952 110),(R Z6866 u4 4),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z3032 57),Z7818,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5113 u84 84) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1362,(R Z5732 u112 112),Z1362,Z1362⟩,⟨(R (R Z2161 u46 46) u58 58),Z6995,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3546⟩,⟨⟨Z689,(R Z5261 u112 112),Z689,Z689⟩,⟨Z1582,(R Z5856 u127 127),Z1582,Z1582⟩,⟨(R u110 Z2330 110),(R Z7221 u75 75),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3750⟩,⟨⟨(R Z912 u84 84),(R Z5424 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1788,(R Z6782 u4 4),Z1788,Z1788⟩,⟨(R u116 Z2643 116),Z7527,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4584 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z992 u52 52),Z5460,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z6807 u4 4),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R Z2745 u61 61),Z7572,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z296,(R Z5020 u127 127),Z296,Z296⟩,⟨(R Z1206 u56 56),(R Z5616 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2007 71),Z6895,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3326⟩,⟨⟨(R u12 Z503 12),(R (R Z5146 u84 84) u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1398,(R Z5770 u112 112),Z1398,Z1398⟩,⟨Z2223,Z7078,Z2223,Z2223⟩,Z3620⟩,⟨⟨(R u71 Z746 71),Z5299,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6726 u4 4),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2449 u112 112),Z7295,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4716 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R Z5490 u112 112),Z1072,Z1072⟩,⟨(R u116 Z1864 116),(R Z6829 u4 4),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 Z2858 120),Z7639,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5062 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1268 121),(R Z5665 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2053 u56 56),Z6920,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3427⟩,⟨⟨Z609,(R (R Z5181 u84 84) u124 124),Z609,Z609⟩,⟨Z1421,(R (R Z5800 u112 112) u124 124),Z1421,Z1421⟩,⟨(R u12 Z2251 12),Z7124,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3671⟩,⟨⟨(R u1 Z814 1),(R Z5345 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R Z6744 u4 4),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z7392,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4931,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5530 u124 124),Z1108,Z1108⟩,⟨Z1922,(R Z6849 u4 4),Z1922,Z1922⟩,⟨(R u121 Z2961 121),Z7743,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5089 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1317,(R Z5700 u124 124),Z1317,Z1317⟩,⟨(R u121 Z2115 121),Z6955,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3506⟩,⟨⟨Z654,(R Z5233 u124 124),Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5837 u124 124) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z7179 u75 75),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3713⟩,⟨⟨Z879,(R Z5397 u112 112),Z879,Z879⟩,⟨Z1755,(R (R Z6761 u4 4) u75 75),Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z7498,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4978 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5575 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z1959 110),(R Z6874 u4 4),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z3059 121),Z7834,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5121 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1366,(R (R Z5737 u112 112) u127 127),Z1366,Z1366⟩,⟨(R u110 Z2169 110),Z7012,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3564⟩,⟨⟨(R Z699 u94 94),(R Z5267 u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1601 u127 127),(R Z5864 u124 124),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7232 u75 75),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3775⟩,⟨⟨(R Z916 u84 84),Z5433,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1799,(R Z6787 u4 4),Z1799,Z1799⟩,⟨(R u116 Z2647 116),Z7538,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4644 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z5466 u112 112),Z1032,Z1032⟩,⟨(R u116 Z1850 116),(R Z6812 u4 4),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2764,Z7590,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R Z5038 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R (R Z5636 u112 112) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2016 71),Z6900,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3372⟩,⟨⟨(R u12 Z550 12),(R (R Z5155 u84 84) u124 124),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1403,(R Z5777 u124 124),Z1403,Z1403⟩,⟨(R Z2238 u75 75),Z7087,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3641⟩,⟨⟨(R u12 Z770 12),(R Z5305 u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u1 Z1672 1),(R Z6732 u4 4),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u127 127),Z7304,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4904 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5498 u127 127),Z1076,Z1076⟩,⟨Z1893,(R Z6834 u4 4),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7688,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5066 u84 84) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5673 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2059 120),Z6928,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3451⟩,⟨⟨Z631,(R (R Z5189 u84 84) u127 127),Z631,Z631⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5809 u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u12 Z2255 12),Z7149,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3677⟩,⟨⟨(R u65 Z843 65),(R Z5356 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R (R Z6749 u4 4) u75 75),Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z7410,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4946,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5541 u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1928,(R Z6857 u4 4),Z1928,Z1928⟩,⟨Z3018,Z7760,Z3018,Z3018⟩⟩,⟨⟨Z386,(R (R Z5100 u84 84) u124 124),Z386,Z386⟩,⟨(R (R Z1337 u94 94) u122 122),Z5713,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z6963,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3519⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5246 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,(R (R Z5842 u112 112) u127 127),Z1557,Z1557⟩,⟨Z2295,(R Z7203 u75 75),Z2295,Z2295⟩,Z3719⟩,⟨⟨Z895,(R Z5406 u124 124),Z895,Z895⟩,⟨Z1760,(R Z6769 u4 4),Z1760,Z1760⟩,⟨(R u116 Z2602 116),Z7504,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨Z267,Z4992,Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5582 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u110 Z1968 110),(R Z6880 u4 4),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u64 Z3219 64)⟩,⟨⟨Z472,(R Z5127 u84 84),Z472,Z472⟩,⟨Z1374,(R Z5742 u127 127),Z1374,Z1374⟩,⟨(R u110 Z2180 110),Z7031,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3570⟩,⟨⟨(R u7 Z713 7),Z5273,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u127 127),(R (R Z6714 u4 4) u75 75),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7252 u75 75),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3782⟩,⟨⟨Z940,(R Z5441 u124 124),Z940,Z940⟩,⟨Z1808,(R Z6792 u4 4),Z1808,Z1808⟩,⟨Z2655,Z7545,Z2655,Z2655⟩,(R Z4464 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4667 u112 112) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,(R Z5474 u112 112),Z1051,Z1051⟩,⟨(R u116 Z1854 116),(R Z6817 u4 4),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7594,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5046 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),(R Z5646 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2022 71),(R Z6907 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3378⟩,⟨⟨(R u12 Z558 12),(R (R Z5165 u84 84) u112 112),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1407,(R Z5784 u124 124),Z1407,Z1407⟩,⟨Z2242,Z7092,Z2242,Z2242⟩,Z3649⟩,⟨⟨Z787,(R (R Z5312 u124 124) u127 127),Z787,Z787⟩,⟨(R u65 Z1695 65),(R Z6736 u4 4),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2462 64),Z7316,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4915 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5505 u127 127),Z1088,Z1088⟩,⟨Z1903,(R Z6840 u4 4),Z1903,Z1903⟩,⟨(R u57 Z2941 57),Z7727,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5071 u84 84) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1282,(R Z5685 u124 124),Z1282,Z1282⟩,⟨(R u120 Z2072 120),Z6937,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3458⟩,⟨⟨Z644,(R Z5201 u112 112),Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5817 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,Z7159,Z2259,Z2259⟩,Z3691⟩,⟨⟨(R u65 Z851 65),(R Z5371 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1740,(R (R Z6753 u4 4) u75 75),Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z7467,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4064⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4953,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),(R Z5552 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6862 u4 4),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z7803,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5106 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R Z5723 u124 124),Z1346,Z1346⟩,⟨Z2131,Z6978,Z2131,Z2131⟩,Z3528⟩,⟨⟨(R u110 Z682 110),Z5252,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1578,(R (R Z5848 u112 112) u124 124),Z1578,Z1578⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7212 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3737⟩,⟨⟨Z908,(R (R Z5417 u124 124) u127 127),Z908,Z908⟩,⟨Z1764,(R Z6775 u4 4),Z1764,Z1764⟩,⟨(R Z2634 u52 52),Z7522,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨Z271,(R Z5001 u127 127),Z271,Z271⟩,⟨(R u71 Z1174 71),(R Z5591 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6887,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z485,(R Z5132 u84 84),Z485,Z485⟩,⟨Z1389,(R Z5749 u127 127),Z1389,Z1389⟩,⟨Z2196,Z7059,Z2196,Z2196⟩,Z3589⟩,⟨⟨(R u7 Z720 7),(R Z5283 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R Z6718 u4 4),Z1637,Z1637⟩,⟨Z2404,(R Z7262 u75 75),Z2404,Z2404⟩,Z3787⟩,⟨⟨(R Z966 u84 84),(R Z5447 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1816,(R Z6796 u4 4),Z1816,Z1816⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7558,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R Z4508 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28520 ok28520)
