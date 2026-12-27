import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 855785093665898508) (lf 57349)) (node (lf 87046201075363972919787536) (lf 136348502523958) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 1026926274868150312) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315872) (lf 8412724216084984234060) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 79791760605864921497911300) (lf 3457357) (lf 999881586957287446) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 900803493189976088) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 8043699245025388494892) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720617126) (lf 134702523662358) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731940489) (lf 3539325) (lf 765702103586127908) (lf 9731940489)) (node (lf 7449600047) (lf 14630469672) (lf 7449600047) (lf 7449600047)) (node (lf 15101173961) (lf 1008926169741606964) (lf 15101173961) (lf 15101173961)) (node (lf 2023669) (lf 134703328460868) (lf 2023669) (lf 2023669))) (node (node (lf 18143619751945) (lf 17046757502) (lf 1071953475720249392) (lf 18143619751945)) (node (lf 105016045559963) (lf 125357748158536) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909905947) (lf 8412616119798322495546) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310388927) (lf 891813890416492552) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335429) (lf 3457325) (lf 828750302298767380) (lf 1335429)) (node (lf 6644080675) (lf 1026930675263766600) (lf 6644080675) (lf 6644080675)) (node (lf 46734412128323) (lf 1008922871206674472) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 9150611997831264501844) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3211615) (lf 792718202718519322) (lf 1400971)) (node (lf 102816082665643) (lf 1008889885857579032) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698520779) (lf 9371954890327439704108) (lf 14698520779) (lf 14698520779)) (node (lf 16040878251) (lf 134700912672800) (lf 16040878251) (lf 16040878251))) (node (node (lf 3422740499) (lf 981868290710913048) (lf 828759099599880230) (lf 3422740499)) (node (lf 91880723694654925561987088) (lf 126455380754476) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794259) (lf 954865381221548086) (lf 1794259) (lf 1794259)) (node (lf 2007269) (lf 630578720528236552) (lf 2007269) (lf 2007269))) (node (node (lf 720660063086346376) (lf 125351036780555) (lf 122058139484248) (lf 720660063086346376)) (node (lf 1564735) (lf 139652204838996) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 9372062984415078187066) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17248821441) (lf 909801898499457032) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 891794095985967124) (lf 4630585349)) (node (lf 29140078370853) (lf 1035944471588290644) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 1144050653250650152) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678058756990325784612) (lf 1103458883646619656) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 253969) (lf 3424615) (lf 7305658338692754096160) (lf 253969)) (node (lf 59926672416805) (lf 9371783742546483036184) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980237) (lf 900822184887795764) (lf 13758980237) (lf 13758980237)) (node (lf 1648378493358686254) (lf 1103489671985922086) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10182836929063844724740) (lf 442379) (lf 909818390100131878) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 12885426230) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 1026930672914726966) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 675614717875765256) (lf 2039929) (lf 2039929))) (node (node (lf 981886983751221386) (lf 3624304651) (lf 999906875724726340) (lf 981886983751221386)) (node (lf 140200686117023) (lf 94561624227880) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 7822338331533634011208) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 666609716570521612) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 738672808166719510) (lf 13221798021)) (node (lf 1368103) (lf 1144050653854679160) (lf 1368103) (lf 1368103)) (node (lf 12027736546106405347334) (lf 7084387488397454164012) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214782563847118798918) (lf 134699570364428) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433739) (lf 3252619) (lf 7305793446681575456800) (lf 1433739)) (node (lf 103915460010125) (lf 9150539907251877609496) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695947) (lf 1008916274136809524) (lf 1695947) (lf 1695947)) (node (lf 2105583) (lf 1103503966308384816) (lf 2105583) (lf 2105583))) (node (node (lf 10256524826167014998022) (lf 14228217940) (lf 93465468403754) (lf 10256524826167014998022)) (node (lf 136902151184537) (lf 125356808634426) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830006422) (lf 1144037459110920246) (lf 135254830006422) (lf 135254830006422)) (node (lf 2105589) (lf 828753600028393480) (lf 2105589) (lf 2105589))) (node (node (lf 14966595743) (lf 136348502523956) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 139646432870440) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070927) (lf 8486511190180933402696) (lf 14967070927) (lf 14967070927)) (node (lf 3326229) (lf 7010483400919983849484) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548869) (lf 3227943) (lf 101164465848332) (lf 548869)) (node (lf 123708011454623) (lf 918836587893719098) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277955) (lf 918844280247222312) (lf 13356277955) (lf 13356277955)) (node (lf 15101321377) (lf 9150611993433217990732) (lf 15101321377) (lf 15101321377))) (node (node (lf 684626317392527492) (lf 3424597) (lf 7010483408616565243930) (lf 684626317392527492)) (node (lf 57727649128487) (lf 1116976278524985368) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 9150503889449974857772) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498665) (lf 134702523695130) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805715081) (lf 3441023) (lf 792723701350400036) (lf 10805715081)) (node (lf 16040468655) (lf 16643981352) (lf 16040468655) (lf 16040468655)) (node (lf 15101173905) (lf 1035951066443415604) (lf 15101173905) (lf 15101173905)) (node (lf 2023651) (lf 134703462809670) (lf 2023651) (lf 2023651))) (node (node (lf 10330573015638421454868) (lf 9060122664) (lf 999903583229689918) (lf 10330573015638421454868)) (node (lf 105015911276699) (lf 116561923440716) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 8265060181606887161914) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061708849987774) (lf 101164197412872) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1597575) (lf 3260721) (lf 738671708655091732) (lf 1597575)) (node (lf 11208532131) (lf 1117002668079775816) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1144030862041055272) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 9372062998708729348180) (lf 1859779) (lf 1859779))) (node (node (lf 9887797105876965343236) (lf 3342687) (lf 101165405372442) (lf 9887797105876965343236)) (node (lf 11745452195) (lf 1143997876691959832) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 9371981911925203976236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973761194) (lf 1103486373316771876) (lf 15973761194) (lf 15973761194))) (node (node (lf 12013707411) (lf 1116976279532273688) (lf 855785095410728998) (lf 12013707411)) (node (lf 11879702701) (lf 12482723892) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 1035930175722176566) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 6124985639985762959368) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635262088) (lf 136348502523944) (lf 130854232637544) (lf 828750302635262088)) (node (lf 69823350956087) (lf 136354072559706) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869909) (lf 9150485886046581620800) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 5534689831825006821388) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 1071938082557329428) (lf 2483200005)) (node (lf 55528894275589) (lf 1026943869403299936) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311429) (lf 918828887084269612) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155788370116) (lf 1103473177297993736) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 385035) (lf 3342697) (lf 828759099197227040) (lf 385035)) (node (lf 11068532859376786292772) (lf 7822320290746845429784) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14832738501) (lf 1008908577555300404) (lf 14832738501) (lf 14832738501)) (node (lf 2089199) (lf 1103478677137915946) (lf 2089199) (lf 2089199))) (node (node (lf 117108257235091) (lf 12482723851) (lf 1071947978162110502) (lf 117108257235091)) (node (lf 102266595197074) (lf 14630469686) (lf 102266595197074) (lf 102266595197074)) (node (lf 1098999269653250196) (lf 1026932871938015286) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1693419988264583256) (lf 693629116385280008) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846487) (lf 109955995041803) (lf 909835982286176326) (lf 2214846487)) (node (lf 1144019871287689390) (lf 1026915279751708712) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825364451407) (lf 9150503904843137646664) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 5682272791614206427148) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3342661) (lf 792716003695263766) (lf 319495)) (node (lf 30239724199971) (lf 10200989720) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893181639) (lf 9150422824656682041388) (lf 13893181639) (lf 13893181639)) (node (lf 108203214782563847118569510) (lf 1103472078591655956) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1695879) (lf 3449251) (lf 909815091565248544) (lf 1695879)) (node (lf 846771849111306380) (lf 9150593950447406153752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198023) (lf 1144024264971190324) (lf 13893198023) (lf 13893198023)) (node (lf 17181819056) (lf 134703329247300) (lf 17181819056) (lf 17181819056))) (node (node (lf 87421443301523) (lf 14630871130) (lf 101166881636400) (lf 87421443301523)) (node (lf 16644513944) (lf 109964048269376) (lf 16644513944) (lf 16644513944)) (node (lf 53332287332377) (lf 1144040757645852726) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007229) (lf 747672311913824264) (lf 2007229) (lf 2007229))) (node (node (lf 12819095703) (lf 102263641554998) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 116553870131240) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202699612319) (lf 9150611991234194735176) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277079) (lf 7010501415318493364236) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3457321) (lf 909804096448970764) (lf 548875)) (node (lf 1008894837821472912) (lf 1008908577555300363) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624729795) (lf 1035937872303685672) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564941984) (lf 8265123246295321624660) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 900803498022609030) (lf 3178841) (lf 6493992588950267789338) (lf 900803498022609030)) (node (lf 57727112224777) (lf 8264916047727113371672) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 8412670155297269645356) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 1103473178908606496) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1319057) (lf 10201653272) (lf 855774096133701668) (lf 1319057)) (node (lf 12819226791) (lf 102266124582956) (lf 12819226791) (lf 12819226791)) (node (lf 1646737) (lf 1117018059967332404) (lf 1646737) (lf 1646737)) (node (lf 1859763) (lf 8255242328) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929289) (lf 102258474024971) (lf 107764488273988) (lf 88520954929289)) (node (lf 855787295844221082) (lf 126457528238156) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733373595) (lf 9150539925943575281722) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105599) (lf 8781505937789120135176) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1335443) (lf 3424565) (lf 765693306419363860) (lf 1335443)) (node (lf 11476983971) (lf 1026932871938015243) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 1026943867054456872) (lf 117111478853827) (lf 117111478853827)) (node (lf 59930162520133) (lf 9372063002007264231514) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 112711552868493) (lf 3490145) (lf 909811793030365210) (lf 112711552868493)) (node (lf 1417261) (lf 1143997876691976216) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 116553870131252) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693645) (lf 1103512761596231716) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 1138728) (lf 101166210547750) (lf 14161207443)) (node (lf 11879686289) (lf 14227767348) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 954868679756480566) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 666607517547266056) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404368998033136959498) (lf 837764092583575563) (lf 909831584239665214) (lf 10404368998033136959498)) (node (lf 69823216705591) (lf 136354475212896) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 8265096213702441074752) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 6124985642184786214924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3277119) (lf 7010456384819777716246) (lf 10000343173)) (node (lf 125905692565667) (lf 1035953267681312868) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 1026915279751774252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1103489669972656136) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 3285391) (lf 891813892027105312) (lf 647215)) (node (lf 103915728511147) (lf 9150485864056349065240) (lf 103915728511147) (lf 103915728511147)) (node (lf 990904631520952460) (lf 1144016568389681204) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 134701583630378) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558434312338) (lf 12886040640) (lf 891813892698193962) (lf 116558434312338)) (node (lf 11363716796102272647188) (lf 16643981366) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16577716423) (lf 1026937269984591926) (lf 16577716423) (lf 16577716423)) (node (lf 136905708437688) (lf 720650714149552136) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228112411) (lf 116553870114827) (lf 1071965570348023878) (lf 4228112411)) (node (lf 1144019321196232862) (lf 3624304680) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913288357382577569822) (lf 8486457146985404858440) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244303) (lf 6051225687487578062860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3260743) (lf 101165136936982) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 116558433779736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 9371810775139363586092) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 1103489670777962516) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7600842271574581133446) (lf 3187075) (lf 6494001601647080685604) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 11543085096) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 1117004865827602484) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 12349038696) (lf 974899) (lf 974899))) (node (node (lf 711652314142883974) (lf 15033524320) (lf 8781505959779352690736) (lf 711652314142883974)) (node (lf 34638576115739) (lf 123158187999296) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769417) (lf 7822284280641524072506) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 765686709349597192) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1318945) (lf 116553870131211) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 136347495350312) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 9372062992111659581512) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 747674509863337996) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 5903633724897170210836) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 1144016568389681163) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8338874188302428700867) (lf 1008918473160097832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13060754226330580041762) (lf 8486511196778003169364) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 352267) (lf 3391835) (lf 828753601236353050) (lf 352267)) (node (lf 25841543503907) (lf 900803493190074392) (lf 25841543503907) (lf 25841543503907)) (node (lf 120410416455883) (lf 8412697176895033917484) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282128667113555558440) (lf 1103486373048336416) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812111379) (lf 83571943850008) (lf 90166933520420) (lf 1812111379)) (node (lf 35737416622125) (lf 116559775957036) (lf 35737416622125) (lf 35737416622125)) (node (lf 1745107) (lf 1144050653250650164) (lf 1745107) (lf 1745107)) (node (lf 958565) (lf 5460866824533992112136) (lf 958565) (lf 958565))) (node (node (lf 101715631349909) (lf 116557561364520) (lf 108864000032838) (lf 101715631349909)) (node (lf 12953559227) (lf 123159530176596) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 9371954898024021098554) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018081) (lf 891787498916200456) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3359031) (lf 891813891221798932) (lf 1089541)) (node (lf 15235113123) (lf 1008922873824018516) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1117018059967332392) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 9371981940512506298464) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 7305649331493499338784) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 7822257240352062128152) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601153036) (lf 126450682740788) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 101166210785318) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 425995) (lf 855775195645329446) (lf 1220629)) (node (lf 3691421747) (lf 15435874356) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 1116998268757737526) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2040055) (lf 7010438362724686807048) (lf 2040055) (lf 2040055))) (node (node (lf 120409073868947) (lf 1026915282100977708) (lf 891820484265033796) (lf 120409073868947)) (node (lf 106115691405487) (lf 139653278580836) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305045) (lf 8486529200181396406336) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 7010429357724455305228) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 7010483406417541988374) (lf 11074117765)) (node (lf 1026915284114751620) (lf 1144039658738401380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 864785690750533676) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1103463281961631756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302673) (lf 3359091) (lf 101165808025632) (lf 1302673)) (node (lf 103915460059277) (lf 9371864807339775852568) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 1008911876090232884) (lf 7449731147) (lf 7449731147)) (node (lf 17114718439) (lf 1103486374122078256) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 13691347020) (lf 882798991359115306) (lf 1237015)) (node (lf 11437512784544503578662) (lf 112162668904506) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104774) (lf 1144034160575987766) (lf 135254830104774) (lf 135254830104774)) (node (lf 1007675) (lf 738665111585325064) (lf 1007675) (lf 1007675))) (node (node (lf 6375858207) (lf 125353386082356) (lf 1071967769371279434) (lf 6375858207)) (node (lf 175926223028256) (lf 123151745187880) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321423) (lf 8412697192288196706376) (lf 15101321423) (lf 15101321423)) (node (lf 3178773) (lf 828747003226963980) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133852209157) (lf 3195211) (lf 882787996242837526) (lf 40133852209157)) (node (lf 1035923583015338118) (lf 136349643374616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 8412616112101741101100) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846534) (lf 1103469879702585366) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473613) (lf 3416479) (lf 6494019616045590200356) (lf 3288473613)) (node (lf 4228243499) (lf 12885426216) (lf 4228243499) (lf 4228243499)) (node (lf 1695949) (lf 1026937269984591924) (lf 1695949) (lf 1695949)) (node (lf 811091) (lf 1103503967247908926) (lf 811091) (lf 811091))) (node (node (lf 48929945346069) (lf 15435874315) (lf 909823887658270768) (lf 48929945346069)) (node (lf 11585104751532957909018) (lf 112163608428616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12691792317210304249880) (lf 9150449853951027707962) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304358953199) (lf 792708307113869320) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 53330676293657) (lf 125353386082358) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595480224) (lf 1026922976333217832) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332555800609) (lf 9150539935839179931724) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178785) (lf 828759097855049740) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 891813890684928012) (lf 90117)) (node (lf 10625756967207516176400) (lf 139647037456438) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5033746499) (lf 1035933474257109032) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401323098144) (lf 9150593979034708475980) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 79791760605869319544422404) (lf 3490125) (lf 82470352125974) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 954846689523728408) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 8265060173910305767468) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 1103489670912180246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 3359103) (lf 828759099465662500) (lf 10805715085)) (node (lf 11879702699) (lf 15033172008) (lf 11879702699) (lf 11879702699)) (node (lf 1679561) (lf 1035947767908483124) (lf 1679561) (lf 1679561)) (node (lf 2007267) (lf 1103503967650562116) (lf 2007267) (lf 2007267))) (node (node (lf 48930482233365) (lf 17046790270) (lf 891817192172601406) (lf 48930482233365)) (node (lf 103916399648923) (lf 126457259802696) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 9150485882748046737466) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 909828288926007304) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597573) (lf 3178801) (lf 7305631310497920057364) (lf 1597573)) (node (lf 2886000675) (lf 1026930675532202056) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 1026937269984591912) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 9371972926716181774420) (lf 1892579) (lf 1892579))) (node (node (lf 1663115) (lf 3244383) (lf 855785094605422618) (lf 1663115)) (node (lf 11745468587) (lf 1026904284635496472) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 8486529189186280128556) (lf 13893198019) (lf 13893198019)) (node (lf 16040681643) (lf 1103473179177041956) (lf 16040681643) (lf 16040681643))) (node (node (lf 5570224147) (lf 1008889888475185176) (lf 7010555472807673069606) (lf 5570224147)) (node (lf 11215841098488869093392) (lf 136350985551916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728707) (lf 981886979388424246) (lf 1728707) (lf 1728707)) (node (lf 2007253) (lf 630578721601978376) (lf 2007253) (lf 2007253))) (node (node (lf 828750302635278484) (lf 125353654517800) (lf 12348883032) (lf 828750302635278484)) (node (lf 35738356244535) (lf 123159932829786) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 7822320312737077985344) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 999873890375893000) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 891794097059708948) (lf 1409392645)) (node (lf 55528357437477) (lf 1117009264881107028) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571875973) (lf 94561624293420) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 1103463281693196296) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 385041) (lf 3457383) (lf 747685504979615776) (lf 385041)) (node (lf 59926672416781) (lf 7527136356769936703512) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793849541) (lf 918836583665713204) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648386740299874350) (lf 134701315194918) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10182981044251920580612) (lf 1138742) (lf 999890383050309670) (lf 10182981044251920580612)) (node (lf 3959840803) (lf 13422362678) (lf 3959840803) (lf 3959840803)) (node (lf 1098999269653364884) (lf 1035937872303685686) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528440295513) (lf 828747002958528520) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8043618172539877081226) (lf 9328574516) (lf 107759119564868) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 918828887084204072) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034767) (lf 8265060189303468556360) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326217) (lf 8191020978444014092300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3195205) (lf 828753600967917590) (lf 1105927)) (node (lf 30239321546787) (lf 10200875032) (lf 30239321546787) (lf 30239321546787)) (node (lf 12027736546106338197510) (lf 7527109346167288709164) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798886) (lf 134699570495500) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695883) (lf 3375481) (lf 882793493800976416) (lf 1695883)) (node (lf 846773498580123812) (lf 9371900836136794882072) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695943) (lf 1026930672914726964) (lf 1695943) (lf 1695943)) (node (lf 17248936113) (lf 134701986414640) (lf 17248936113) (lf 17248936113))) (node (node (lf 10256632912558071889926) (lf 14630469639) (lf 1071950177185234986) (lf 10256632912558071889926)) (node (lf 12886417560) (lf 126456320278586) (lf 12886417560) (lf 12886417560)) (node (lf 1108007568218308758) (lf 1035953265466703926) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105565) (lf 7010510420318724866056) (lf 2105565) (lf 2105565))) (node (node (lf 10671579287) (lf 136348770959412) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 102258474139688) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114587355) (lf 9150593976835685220424) (lf 17114587355) (lf 17114587355)) (node (lf 3162391) (lf 7305631306099873546252) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155655) (lf 3260711) (lf 855760900920426508) (lf 155655)) (node (lf 106113677861009) (lf 954865381221548043) (lf 106113677861009) (lf 106113677861009)) (node (lf 13624713411) (lf 954873077803057192) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 9371972922318135263308) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7379382255801213173892) (lf 3473749) (lf 720660608680460314) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 774702702281457688) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512009) (lf 9371864818334892130348) (lf 13490512009) (lf 13490512009)) (node (lf 66527500755017) (lf 909811795379175450) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456905) (lf 3539327) (lf 101166076330020) (lf 11879456905)) (node (lf 11745452199) (lf 17046683688) (lf 11745452199) (lf 11745452199)) (node (lf 1679505) (lf 1117015860944044084) (lf 1679505) (lf 1679505)) (node (lf 2023635) (lf 134703731114058) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929301) (lf 3489988619) (lf 104465953521726) (lf 88520954929301)) (node (lf 105015911211163) (lf 119860458373196) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 8412634134196832010298) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061708313116862) (lf 7305766411889671651336) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1204363) (lf 3309873) (lf 6494001592850987663380) (lf 1204363)) (node (lf 11476967587) (lf 1144024264971190283) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1008926169741606952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 8486511200076538052698) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 855768597501820954) (lf 81000834017446539126980612)) (node (lf 12550791339) (lf 837753097467379736) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 9372062976718496792620) (lf 1679437) (lf 1679437)) (node (lf 15973564586) (lf 134701180977188) (lf 15973564586) (lf 15973564586))) (node (node (lf 14161191059) (lf 1143997877296545816) (lf 882806693175001126) (lf 14161191059)) (node (lf 12953460911) (lf 12885426228) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 1116994970222805046) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 6493920521460625080328) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 139646432772107) (lf 882809986475393086) (lf 1269787)) (node (lf 69823350956079) (lf 139652607492186) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241869901) (lf 9371846814931498893376) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 5682263784414951669772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 1071938082557460500) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 1035951068658057312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182341) (lf 954857684640104492) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788370084) (lf 1103478674856214536) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 647179) (lf 3178861) (lf 792721501253402656) (lf 647179)) (node (lf 11068532857727317475340) (lf 8265042148516679974936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758931085) (lf 1026922976333217844) (lf 13758931085) (lf 13758931085)) (node (lf 1958095) (lf 134702523826218) (lf 1958095) (lf 1958095))) (node (node (lf 117108257235077) (lf 12483387450) (lf 828759099868315690) (lf 117108257235077)) (node (lf 29140480991253) (lf 15033172022) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967005383) (lf 1117004865827602486) (lf 14967005383) (lf 14967005383)) (node (lf 1693419988130267224) (lf 828750301493461000) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 4228128799) (lf 112159246352436) (lf 909835983359918150) (lf 4228128799)) (node (lf 1144019871287689374) (lf 1035922479140667432) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69825364451359) (lf 8043735289215570313288) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260685) (lf 5903633720499123699724) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3162439) (lf 855785094336987158) (lf 581639)) (node (lf 56628540137507) (lf 102264782405656) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503794375) (lf 9371783753541599313964) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526599) (lf 1103478675661520916) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433759) (lf 3473785) (lf 87967910264864) (lf 1433759)) (node (lf 846773498580074636) (lf 9371954879332323426328) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 981896874993221684) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 134703463465030) (lf 1007735) (lf 1007735))) (node (node (lf 10268893331) (lf 15033171975) (lf 101166881767472) (lf 10268893331)) (node (lf 136352328261784) (lf 112163071557696) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426865737) (lf 1144050653250650166) (lf 66526426865737) (lf 66526426865737)) (node (lf 1810621) (lf 8781397851398063046664) (lf 1810621) (lf 1810621))) (node (node (lf 14966579351) (lf 102258474139659) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 123151745204264) (lf 106115557105825) (lf 106115557105825)) (node (lf 17114587343) (lf 9371972920119112007752) (lf 17114587343) (lf 17114587343)) (node (lf 3293463) (lf 738667310608580620) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3162411) (lf 999876089399148556) (lf 286739)) (node (lf 1008911880453079192) (lf 1026922976333217803) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15235342531) (lf 1117002666804314152) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 8412697198885266473044) (lf 1859683) (lf 1859683))) (node (node (lf 1138699) (lf 3277145) (lf 7010501423015074758682) (lf 1138699)) (node (lf 57727649128457) (lf 8412490000317058220056) (lf 57727649128457) (lf 57727649128457)) (node (lf 99739700883462732043010058) (lf 8486457131592242069548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738601) (lf 1103478676466827296) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1450129) (lf 10201686040) (lf 891802892078989348) (lf 1450129)) (node (lf 16040452263) (lf 105564659515436) (lf 16040452263) (lf 16040452263)) (node (lf 1843345) (lf 1144039658134208564) (lf 1843345) (lf 1843345)) (node (lf 1728691) (lf 134706147213400) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349911) (lf 112155286634507) (lf 107764488405060) (lf 101715631349911)) (node (lf 855787295844155546) (lf 136353133035596) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 8265123232001670463546) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067233) (lf 7305793433487435923464) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597587) (lf 3473717) (lf 792714904183635988) (lf 1597587)) (node (lf 12013854883) (lf 1035940073541779532) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 1035951066443415592) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930162520101) (lf 8486529217773582450784) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 112711552835717) (lf 3514795) (lf 84669375381530) (lf 112711552835717)) (node (lf 26941055131685) (lf 7084387477402337886232) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 119852807667764) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693613) (lf 1071946879522947108) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 11543085067) (lf 999900283486847014) (lf 12013756563)) (node (lf 12953460881) (lf 14630469684) (lf 12953460881) (lf 12953460881)) (node (lf 51132995510293) (lf 1008911876090232886) (lf 51132995510293) (lf 51132995510293)) (node (lf 13798732086666477748278) (lf 666607518621007880) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 85232590957989897410068490) (lf 900814492534374444) (lf 999903577189843006) (lf 85232590957989897410068490)) (node (lf 69823216705567) (lf 139653010145376) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305051) (lf 9150539929242110165056) (lf 15101305051) (lf 15101305051)) (node (lf 3449251) (lf 6272559594774731063308) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 693636811892932630) (lf 11074084997)) (node (lf 125905692565637) (lf 1035953267949748324) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 1116987273641361452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616163) (lf 1103490769484300296) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 909828290536620064) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 9371846792941266337816) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 900825483422728244) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 93466743472170) (lf 16040911023) (lf 16040911023))) (node (node (lf 954846693886673028) (lf 13422878792) (lf 101166478983210) (lf 954846693886673028)) (node (lf 1387172460461588500) (lf 17046683702) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14966907031) (lf 1035944469373550646) (lf 14966907031) (lf 14966907031)) (node (lf 140754200461496) (lf 6125057697579801018376) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6375596059) (lf 119855827861556) (lf 999907975907491910) (lf 6375596059)) (node (lf 1581121) (lf 109955995041832) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 9150539933640156676168) (lf 15101321435) (lf 15101321435)) (node (lf 3260687) (lf 6125012663782550487052) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3293511) (lf 7305766419586253045782) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 119856968712216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964805) (lf 7527172396562072010796) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 1103490770289606676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 3219847) (lf 828753601907441700) (lf 1187857)) (node (lf 4228259887) (lf 426024) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1144026463994478644) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 1103489673596534846) (lf 1007715) (lf 1007715))) (node (node (lf 1253401) (lf 15301640203) (lf 882802289893998640) (lf 1253401)) (node (lf 34638576050203) (lf 125357211287616) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287234073) (lf 8265006138411358617658) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884496544902529118) (lf 828759097586614280) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 35736342749209) (lf 119852807667723) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197630113) (lf 139646432886824) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690051161) (lf 8043735291414593568844) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195163) (lf 828755799320117260) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 828744804740546580) (lf 1106053)) (node (lf 1335331) (lf 1008911878707740736) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1026932871938015272) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 9150593983432754987092) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3440987) (lf 747682206444732442) (lf 614411)) (node (lf 90067113590792198824411146) (lf 918817891967991832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 9150566939844758159404) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757367775272) (lf 1103489671583268896) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3422724115) (lf 837753102634795032) (lf 1071946878650351652) (lf 3422724115)) (node (lf 35737416605737) (lf 119858310889516) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 864793387331960886) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 5903588682303826657288) (lf 958549) (lf 958549))) (node (node (lf 101715094446217) (lf 119852807553035) (lf 1071965575314260038) (lf 101715094446217)) (node (lf 12685107373) (lf 125358553464916) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 8486529196882861523002) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249018049) (lf 891787499989942280) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3408183) (lf 101165002588180) (lf 872488965)) (node (lf 1351717) (lf 1026937272333533268) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1144039658134208552) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930162274341) (lf 9372063005305799114848) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 918828891648401546) (lf 3457381) (lf 738678305724858400) (lf 918828891648401546)) (node (lf 59926403964965) (lf 8264979098121896673304) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939107644646129676) (lf 136347495350324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438291535) (lf 134702523793446) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801122323) (lf 1138740) (lf 882796792335859750) (lf 46732801122323)) (node (lf 3959857203) (lf 16643981364) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400518164) (lf 1144019866924613686) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783975) (lf 7231799291609604079624) (lf 17114783975) (lf 17114783975))) (node (node (lf 837756402512576650) (lf 1026915279751708683) (lf 8191246189211708604484) (lf 837756402512576650)) (node (lf 106115691405471) (lf 136354877866086) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 9371972915721065496640) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 7305631311597431685142) (lf 13221601413)) (node (lf 125355399856260) (lf 1144039658134208523) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027628456416746422278) (lf 918828887084285996) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 56631493189671) (lf 1103472078054785036) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433745) (lf 3391859) (lf 7305766425083811184672) (lf 1433745)) (node (lf 103915728511141) (lf 8265096191712208519192) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 1144019866924613684) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 1103489672657010736) (lf 16040911055) (lf 16040911055))) (node (node (lf 30238247673875) (lf 14227767303) (lf 891806190613872682) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 116560715481146) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122059885166742) (lf 1026943867054456886) (lf 122059885166742) (lf 122059885166742)) (node (lf 1007725) (lf 738665112659066888) (lf 1007725) (lf 1007725))) (node (node (lf 10805829787) (lf 125351036878859) (lf 122052770775128) (lf 10805829787)) (node (lf 106115691421881) (lf 125351036878888) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114603743) (lf 8486484168583169130568) (lf 17114603743) (lf 17114603743)) (node (lf 3195157) (lf 7010456379322219577356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 891795195497594902) (lf 22541666230281)) (node (lf 126455045701766) (lf 139648178307096) (lf 126455045701766) (lf 126455045701766)) (node (lf 48933166964745) (lf 8486403088396713525292) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846502) (lf 1103472078725873686) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731785) (lf 3441021) (lf 828755800930730020) (lf 2214731785)) (node (lf 7449468971) (lf 13422362664) (lf 7449468971) (lf 7449468971)) (node (lf 15101190345) (lf 1035944469373550644) (lf 15101190345) (lf 15101190345)) (node (lf 811059) (lf 134702925938750) (lf 811059) (lf 811059))) (node (node (lf 18143619768329) (lf 16644104312) (lf 999895880608448560) (lf 18143619768329)) (node (lf 11585104751532957843482) (lf 116561655005256) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12691900403601361141784) (lf 7822320309438543102010) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 141304358887647) (lf 792708308187611144) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53330676293649) (lf 125351036895243) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602263833815416992) (lf 1035930175722176552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457348696) (lf 8265123241897275113548) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211553) (lf 7010555458514021908492) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 101164465717260) (lf 155653)) (node (lf 106113677910169) (lf 864793392365174842) (lf 106113677910169) (lf 106113677910169)) (node (lf 5570617411) (lf 1116998268757737512) (lf 5570617411) (lf 5570617411)) (node (lf 15101321437) (lf 9371954907919625748556) (lf 15101321437) (lf 15101321437))) (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 1071939182068957206) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 1008889885857480728) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 8412634126500250615852) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 134700241453078) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 3383707) (lf 7010555471708161441828) (lf 11879456909)) (node (lf 11879702695) (lf 15301640232) (lf 11879702695) (lf 11879702695)) (node (lf 13758963857) (lf 1117012562409111604) (lf 13758963857) (lf 13758963857)) (node (lf 2007251) (lf 134703328591940) (lf 2007251) (lf 2007251))) (node (node (lf 48929945329673) (lf 94560953106443) (lf 909831590682116158) (lf 48929945329673)) (node (lf 103916399583387) (lf 136352864600136) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 9371846811632964010042) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061708850118878) (lf 101164197281800) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1204359) (lf 3211569) (lf 720657310145576980) (lf 1204359)) (node (lf 3422871587) (lf 1035937874518523976) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 1035944469373550632) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 9150621005030519259220) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3277151) (lf 909828290133966874) (lf 1155085)) (node (lf 11611234467) (lf 1035911484024455192) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 9150611975841031946284) (lf 14698537163) (lf 14698537163)) (node (lf 15235375275) (lf 1103478676735262756) (lf 15235375275) (lf 15235375275))) (node (node (lf 10134659219) (lf 1026904286984699928) (lf 792724799788285990) (lf 10134659219)) (node (lf 11215908654132681310224) (lf 139649520484396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728659) (lf 1008908577555300406) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 5534689829625983565832) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 126452897726504) (lf 130854232637528) (lf 828746454143238280)) (node (lf 35738356244527) (lf 125358956118106) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 8265042170506912530496) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 74773770731528) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 909808494495481876) (lf 2483134469)) (node (lf 55528894308389) (lf 1117009265149542484) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377247941) (lf 864785690750517292) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304034852) (lf 1103464381204840456) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 647185) (lf 3539303) (lf 828755800662294560) (lf 647185)) (node (lf 59926403915789) (lf 9150449835259330035736) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 954865381221548084) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 134701315325990) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 83418980840614172431630340) (lf 12482723847) (lf 91266445148198) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 13690830902) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 1117002666804314166) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543863466164312) (lf 7305604282303086018568) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302559) (lf 102258474123275) (lf 1071964470836396100) (lf 1302559)) (node (lf 140200551866527) (lf 954857684640038952) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701915) (lf 8412634141893413404744) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 666609717644263436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73735) (lf 3227973) (lf 7010510428015306260502) (lf 73735)) (node (lf 30239724216359) (lf 94568200896536) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986883) (lf 8043618180232095678508) (lf 113812943986883) (lf 113812943986883)) (node (lf 108202919607636519910162470) (lf 1103464382010146836) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1302663) (lf 3408249) (lf 891800693055733792) (lf 1302663)) (node (lf 792728653582860428) (lf 8412724187497681911832) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1827023) (lf 1035937872303685684) (lf 1827023) (lf 1827023)) (node (lf 1958065) (lf 1071953476592713776) (lf 1958065) (lf 1958065))) (node (node (lf 10256632915856673923078) (lf 14630838362) (lf 855785096081817648) (lf 10256632915856673923078)) (node (lf 16644571321) (lf 136351925076026) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332425) (lf 1144039658134208566) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105533) (lf 7305658325498614562824) (lf 2105533) (lf 2105533))) (node (node (lf 12819095707) (lf 139647037456436) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 105557411676200) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070879) (lf 9371954905720602493000) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 720652912099065868) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 855760901994168332) (lf 155659)) (node (lf 123708011454617) (lf 981886979388424203) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161584323) (lf 1008916274136809512) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 9371981929517390020684) (lf 15101304993) (lf 15101304993))) (node (node (lf 900799099506311300) (lf 3490133) (lf 6125057707475405668378) (lf 900799099506311300)) (node (lf 26940786647049) (lf 7379472332187444281368) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 8043735273822407524396) (lf 13490495625) (lf 13490495625)) (node (lf 66527500754985) (lf 1071941381964808218) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187977) (lf 83571943604235) (lf 101166076461092) (lf 1187977)) (node (lf 12819226795) (lf 11543150636) (lf 12819226795) (lf 12819226795)) (node (lf 1843401) (lf 1144037459110920244) (lf 1843401) (lf 1843401)) (node (lf 2023603) (lf 134705073340504) (lf 2023603) (lf 2023603))) (node (node (lf 84122774184073) (lf 3624206347) (lf 1071961177267748926) (lf 84122774184073)) (node (lf 102816351084699) (lf 123158993305676) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 9371864826031473524794) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148553160883421374) (lf 855758701897170952) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335435) (lf 3375413) (lf 828753600833699860) (lf 1335435)) (node (lf 12013838499) (lf 954875280248963148) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1035947767908483112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3440993) (lf 882790195266093082) (lf 9887797121270128132100)) (node (lf 12550758563) (lf 864774695634255896) (lf 12550758563) (lf 12550758563)) (node (lf 59928551710789) (lf 102258474139700) (lf 59928551710789) (lf 59928551710789)) (node (lf 15168258218) (lf 90168208588836) (lf 15168258218) (lf 15168258218))) (node (node (lf 10403111059) (lf 1105960) (lf 891813892429758502) (lf 10403111059)) (node (lf 106114751766673) (lf 13422362676) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369429) (lf 900825483422728246) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 828743704423596040) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738740763) (lf 94561490010123) (lf 891817185730150462) (lf 50031738740763)) (node (lf 69823350956063) (lf 125359358771296) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 8486421113790339317824) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 5903624713299868942348) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3162431) (lf 5903651740395191353366) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 1117015861950873696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 981879282806980652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099004218327990436) (lf 134702523547656) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385055) (lf 3162479) (lf 855785095008075808) (lf 385055)) (node (lf 11068532859376786243596) (lf 8412616101106624823320) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14832738445) (lf 1035930175722176564) (lf 14832738445) (lf 14832738445)) (node (lf 1958063) (lf 101166479269930) (lf 1958063) (lf 1958063))) (node (node (lf 83572884127876) (lf 12886007872) (lf 792726998811541546) (lf 83572884127876)) (node (lf 1387172460461703204) (lf 15301640246) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967005335) (lf 1144026463994478646) (lf 14967005335) (lf 14967005335)) (node (lf 140754200477940) (lf 7010483398720960593928) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6375612447) (lf 112155286732811) (lf 999907975236354118) (lf 6375612447)) (node (lf 9371810785588751483038) (lf 1116987273641295912) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 12913153249393756454942) (lf 8265096218100487585864) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162383) (lf 6493929530858903093260) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3211591) (lf 891813891356016662) (lf 1122439)) (node (lf 56628540203047) (lf 105563317338136) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503843527) (lf 7379562415175108132908) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526567) (lf 134702523645972) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695903) (lf 3506553) (lf 1071944679627096096) (lf 1695903)) (node (lf 1433647) (lf 9150620972045170425880) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1008918473160097844) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 16443179096) (lf 974947) (lf 974947))) (node (node (lf 10671562903) (lf 15033491552) (lf 855780692129726512) (lf 10671562903)) (node (lf 136352328261784) (lf 116561118134336) (lf 136352328261784) (lf 136352328261784)) (node (lf 48933972287513) (lf 7379562422871689527354) (lf 48933972287513) (lf 48933972287513)) (node (lf 140753864720572) (lf 828755799051681800) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 14966841503) (lf 112159246352438) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 125351036895272) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114587295) (lf 9150620998433449492552) (lf 17114587295) (lf 17114587295)) (node (lf 3326231) (lf 738667311682322444) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3195179) (lf 76972793987084) (lf 548883)) (node (lf 1008911880453079184) (lf 1026922978950807610) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 1144024264971190312) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 9371927890719907987540) (lf 6913040483) (lf 6913040483))) (node (node (lf 106507) (lf 3342681) (lf 738675007189975066) (lf 106507)) (node (lf 10920940888539839889416) (lf 9150359763266782461976) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12175202411205714526218) (lf 9150539918246993887276) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731139051561) (lf 101165808132128) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1204243) (lf 83571943735320) (lf 909817290588504100) (lf 1204243)) (node (lf 16040583343) (lf 109962706092076) (lf 16040583343) (lf 16040583343)) (node (lf 1008919579920498832) (lf 1117019159478976564) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1108019663920054450) (lf 130850138996824) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 101715094462601) (lf 116557292929064) (lf 108863999901766) (lf 101715094462601)) (node (lf 846779546229620890) (lf 139651667968076) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 9371927876426256826426) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067201) (lf 882780299661443080) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1597603) (lf 3506485) (lf 792714905257377812) (lf 1597603)) (node (lf 15235080355) (lf 1117004866834595916) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1117015860944044072) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930430971973) (lf 9150612004428334268512) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 774698310208405636) (lf 3162467) (lf 1071941381092212762) (lf 774698310208405636)) (node (lf 26941055131661) (lf 7379535382582227583000) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 123151745204276) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 1103478676869480486) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161240211) (lf 11543863340) (lf 101166210678822) (lf 14161240211)) (node (lf 864788446912544912) (lf 15033172020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632900) (lf 1026926274868150326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114800375) (lf 5903633718300100444168) (lf 17114800375) (lf 17114800375))) (node (node (lf 120407194820755) (lf 954857684640038923) (lf 104460584681534) (lf 120407194820755)) (node (lf 96111964126363120197550110) (lf 126459138850916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 9150593972437638709312) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 6493974572352735019030) (lf 13221568645)) (node (lf 94569074278532) (lf 1117018060974129252) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670172895966150788) (lf 1144008871808237612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 134699301928968) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187979) (lf 3342703) (lf 101165807894560) (lf 1187979)) (node (lf 103915460059301) (lf 7822338305145354944536) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 918839882200645684) (lf 5302214727) (lf 5302214727)) (node (lf 17114718415) (lf 1071950178057830442) (lf 17114718415) (lf 17114718415))) (node (node (lf 116558232961156) (lf 13422911560) (lf 101166479114282) (lf 116558232961156)) (node (lf 34638307581975) (lf 105565599039546) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716375) (lf 1117009263874179126) (lf 16577716375) (lf 16577716375)) (node (lf 1040507) (lf 6493992579054663139336) (lf 1040507) (lf 1040507))) (node (node (lf 4228112407) (lf 119852807651339) (lf 999910174259609674) (lf 4228112407)) (node (lf 35738356162593) (lf 116553870114856) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 9371900862525073948744) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 6272586616372495335436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3342663) (lf 855766398478565398) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 123155503644696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 7822320301741961707564) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 134700107235348) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 3375485) (lf 747687705076613156) (lf 1140957193)) (node (lf 7449485359) (lf 442408) (lf 7449485359) (lf 7449485359)) (node (lf 13893214409) (lf 981901273039798324) (lf 13893214409) (lf 13893214409)) (node (lf 1007699) (lf 909831586588475454) (lf 1007699) (lf 1007699))) (node (node (lf 18143619768341) (lf 15301959780) (lf 891809489148756016) (lf 18143619768341)) (node (lf 32439015923739) (lf 136352327729216) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769369) (lf 8412580091001303466042) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902529086) (lf 7010555456314998652936) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53330676293663) (lf 123154362794038) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545776) (lf 864793387331960872) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690051105) (lf 8265096220299510841420) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244315) (lf 765688908372852748) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 675621313871790100) (lf 1138821)) (node (lf 2617548835) (lf 1116998270033264704) (lf 2617548835) (lf 2617548835)) (node (lf 42336097181763) (lf 1035940071326973992) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876195) (lf 9371954912317672259668) (lf 1876195) (lf 1876195))) (node (node (lf 1155211) (lf 3490139) (lf 828755800259641370) (lf 1155211)) (node (lf 10994466657705893576714) (lf 954846689523826712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410282221763) (lf 8412724198492798189612) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196222757233557544) (lf 134700912541728) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5570207763) (lf 918817895927611416) (lf 1071946878650482724) (lf 5570207763)) (node (lf 26941055115281) (lf 123156845821996) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295916739) (lf 900822184887795766) (lf 14295916739) (lf 14295916739)) (node (lf 958517) (lf 828739306377019400) (lf 958517) (lf 958517))) (node (node (lf 101715631349897) (lf 123151745089547) (lf 111063023157322) (lf 101715631349897)) (node (lf 12953559213) (lf 126458065109076) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867162) (lf 9371972912422530613306) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105569) (lf 8781541966586139164680) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 101165002719252) (lf 1409359877)) (node (lf 29140078338083) (lf 1026937269984591883) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 1117019159478976552) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280644) (lf 9150621013826612281444) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 918828891447050372) (lf 3506533) (lf 828753601639006240) (lf 918828891447050372)) (node (lf 59926403964941) (lf 8486340027006813945880) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980293) (lf 139646432886836) (lf 13758980293) (lf 13758980293)) (node (lf 69826438291503) (lf 101166210834470) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801155093) (lf 442375) (lf 891803991590617126) (lf 46732801155093)) (node (lf 3557187619) (lf 17046683700) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 954873077803057206) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089207) (lf 7305586267904576503816) (lf 2089207) (lf 2089207))) (node (node (lf 981871590588432522) (lf 1116987274916986924) (lf 891820485338775620) (lf 981871590588432522)) (node (lf 140200686117051) (lf 139653412798566) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 9371981922920320254016) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 7305577262904345001996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 720658409657204758) (lf 11074183301)) (node (lf 1026915284114751620) (lf 1117019160485757030) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1026915279751790636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 1103478675124649996) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 3424627) (lf 855771896036704288) (lf 1695889)) (node (lf 97318390243469) (lf 8412670144302153367576) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 954873077803057204) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 134701986283568) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 14228185172) (lf 909820589123387434) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 119859250413626) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254830104726) (lf 1035951066443415606) (lf 135254830104726) (lf 135254830104726)) (node (lf 893021) (lf 8781388844198808289288) (lf 893021) (lf 893021))) (node (node (lf 10805829783) (lf 125353654517812) (lf 130849266532440) (lf 10805829783)) (node (lf 106115691421873) (lf 126450682724392) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321375) (lf 9150566955237920948296) (lf 15101321375) (lf 15101321375)) (node (lf 3227925) (lf 693631314334793740) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79790579942186610048679940) (lf 3375437) (lf 891795196571336726) (lf 79790579942186610048679940)) (node (lf 126455515504774) (lf 774702701744554008) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729259986953) (lf 9150485875051465343020) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071983720075411622) (lf 1103473178237517846) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288473609) (lf 3473789) (lf 7010528450110397169700) (lf 3288473609)) (node (lf 4228243495) (lf 13690830888) (lf 4228243495) (lf 4228243495)) (node (lf 1695945) (lf 1117009263874179124) (lf 1695945) (lf 1695945)) (node (lf 679987) (lf 1071961173174108222) (lf 679987) (lf 679987))) (node (node (lf 48930482233367) (lf 16643981323) (lf 96764003287088) (lf 48930482233367)) (node (lf 11585104749883086422042) (lf 119860189937736) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12691900407449987383320) (lf 8043681238323460374586) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304358887615) (lf 855785093397463048) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625612834976808763408) (lf 125353654517814) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1597507) (lf 1144016568389681192) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 8412697194487219961932) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 792710506137124876) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 999900281742016524) (lf 286725)) (node (lf 123705863954585) (lf 918836583665713163) (lf 123705863954585) (lf 123705863954585)) (node (lf 6644392003) (lf 1144019866924613672) (lf 6644392003) (lf 6644392003)) (node (lf 17248821471) (lf 8486529206778466173004) (lf 17248821471) (lf 17248821471))) (node (node (lf 110511187435657) (lf 3391829) (lf 828750302701420570) (lf 110511187435657)) (node (lf 26940786663433) (lf 1026904284635398168) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 8486421102795223040044) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 134700241584150) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187981) (lf 3408255) (lf 792723700276658212) (lf 1187981)) (node (lf 12819243183) (lf 15435874344) (lf 12819243183) (lf 12819243183)) (node (lf 1843405) (lf 1026943867054456884) (lf 1843405) (lf 1843405)) (node (lf 2007219) (lf 134703462678598) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233353) (lf 94567328481320) (lf 104465953390654) (lf 48930482233353)) (node (lf 105015911276715) (lf 139651399532616) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961242) (lf 7822338323837052616762) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061708850118846) (lf 999900281473581064) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1335431) (lf 3244337) (lf 828752501322055700) (lf 1335431)) (node (lf 6644097059) (lf 1117002667811340360) (lf 6644097059) (lf 6644097059)) (node (lf 55531042054213) (lf 1117009263874179112) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 9371981933915436531796) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 101165405241370) (lf 9887652990688889487364)) (node (lf 12550774955) (lf 1116976278525083672) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 9371972904725949218860) (lf 14698504387) (lf 14698504387)) (node (lf 15973761226) (lf 134702523777060) (lf 15973761226) (lf 15973761226))) (node (node (lf 10403094675) (lf 1035911486239457304) (lf 792724800862027814) (lf 10403094675)) (node (lf 106114751783085) (lf 442420) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 1026922976333217846) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 5903624711100845686792) (lf 8523817079) (lf 8523817079))) (node (node (lf 828750302635278472) (lf 126453166161960) (lf 122058139566174) (lf 828750302635278472)) (node (lf 69823350956091) (lf 126458467762266) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321755) (lf 8412616123096857378880) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 1071931485487693832) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 81370840498196) (lf 4630618117)) (node (lf 55528894341157) (lf 1026940568519524363) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 900814488306352172) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 1103472077786349576) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253963) (lf 3309929) (lf 765699903489130528) (lf 253963)) (node (lf 11068262641749675245580) (lf 9371810764144247308312) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793849485) (lf 981886979388424244) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958119) (lf 1071947979034574886) (lf 1958119) (lf 1958119))) (node (node (lf 10182981059645284720644) (lf 12483354682) (lf 1071947978161979430) (lf 10182981059645284720644)) (node (lf 12550824083) (lf 14227767350) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 1144024264971190326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583272) (lf 693629115311538184) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214846491) (lf 109960223064116) (lf 999906876395864132) (lf 2214846491)) (node (lf 864796144299262110) (lf 1008900880973791272) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825498701903) (lf 8486421118188385828936) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3260741) (lf 765694405930991638) (lf 188423)) (node (lf 56628540153895) (lf 10200973336) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512067) (lf 8412553061706957799468) (lf 13490512067) (lf 13490512067)) (node (lf 108203214755541699262988326) (lf 1103469879568367636) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433735) (lf 3424633) (lf 891800694129475616) (lf 1433735)) (node (lf 846773498580123788) (lf 8486511163792654336024) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1958095) (lf 1117002666804314164) (lf 1958095) (lf 1958095)) (node (lf 2105521) (lf 134702926594110) (lf 2105521) (lf 2105521))) (node (node (lf 10256632915856606773254) (lf 14630469643) (lf 891813893100847152) (lf 10256632915856606773254)) (node (lf 136352328261784) (lf 139650460008506) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769429) (lf 1117019159478976566) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007261) (lf 747672310840082440) (lf 2007261) (lf 2007261))) (node (node (lf 14966579355) (lf 139646432870411) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 112155286749224) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612367) (lf 8486529204579442917448) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227927) (lf 828752500785184780) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3326247) (lf 891789697939456012) (lf 286731)) (node (lf 864779649745617040) (lf 1008908577555300359) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15235326147) (lf 1026930672914726952) (lf 15235326147) (lf 15235326147)) (node (lf 17248821409) (lf 9372062994310682837068) (lf 17248821409) (lf 17248821409))) (node (node (lf 900803497552822404) (lf 3539285) (lf 6272631660065350516762) (lf 900803497552822404)) (node (lf 57727649128485) (lf 7822194189957278826520) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514207752328) (lf 8265096202707324796972) (lf 110514207752328) (lf 110514207752328)) (node (lf 57731273269289) (lf 1103472079396962336) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11879587985) (lf 123154362793995) (lf 855774095059959844) (lf 11879587985)) (node (lf 16040452267) (lf 11543167020) (lf 16040452267) (lf 16040452267)) (node (lf 15101141137) (lf 1035953265466703924) (lf 15101141137) (lf 15101141137)) (node (lf 1859795) (lf 16442523736) (lf 1859795) (lf 1859795))) (node (node (lf 101715094462613) (lf 9328574504) (lf 891820490707484740) (lf 101715094462613)) (node (lf 855787295844221098) (lf 125358016593996) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350171) (lf 8265096210403906191418) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067257) (lf 855758702970912776) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597579) (lf 3391797) (lf 747678908983590932) (lf 1597579)) (node (lf 15235063971) (lf 1026932874287022156) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 1117012562409111592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430972003) (lf 9150612001129799385178) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 95117487743109) (lf 3473761) (lf 882790196339834906) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 1116976278525100056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 105557411676212) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857051963562) (lf 134701181108260) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12013723795) (lf 327691) (lf 909828290939273254) (lf 12013723795)) (node (lf 12953460909) (lf 13690830900) (lf 12953460909) (lf 12953460909)) (node (lf 51133264076821) (lf 918839882200645686) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800631) (lf 7305577260705321746440) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404224882845061103626) (lf 94561624227851) (lf 891817186803892286) (lf 10404224882845061103626)) (node (lf 34638576148511) (lf 126458870415456) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 9150503900445091135552) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 6051225692985136201750) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 1144037459715145824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 1008900880973856812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134155788124324) (lf 1103486371437723656) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 647199) (lf 3244399) (lf 882806692772347936) (lf 647199)) (node (lf 97318390292645) (lf 8486403077401597247512) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 1116994970222805044) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 1103489672254357546) (lf 17114718439) (lf 17114718439))) (node (node (lf 954846693886673028) (lf 12885426187) (lf 792726999885283370) (lf 954846693886673028)) (node (lf 1387172460461703188) (lf 15435874358) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14161600663) (lf 1008922871206674486) (lf 14161600663) (lf 14161600663)) (node (lf 1153058410315284664) (lf 720650713075810312) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2080595991) (lf 116557292929076) (lf 108858631192646) (lf 2080595991)) (node (lf 1144019871287591070) (lf 1144008871808172072) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12913288357932668928030) (lf 8412670170690432434248) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211535) (lf 675616915825278988) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3227975) (lf 101165136805910) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 112160387203096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 9150449846254446313516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 1103486372243030036) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695919) (lf 3539321) (lf 6272640672762163413028) (lf 1695919)) (node (lf 3288719403) (lf 9372062965723380514840) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 1026932871938015284) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 16443179112) (lf 974931) (lf 974931))) (node (node (lf 10671546515) (lf 15033171979) (lf 855780693203468336) (lf 10671546515)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 7527136375461634375738) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089087) (lf 7305676339897124077576) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104918) (lf 112155286749195) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 126450682740776) (lf 141300197695665) (lf 141300197695665)) (node (lf 9371954918371161129118) (lf 9371981927318366765128) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522841) (lf 828753600296828940) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548899) (lf 3244331) (lf 1071933684510818316) (lf 548899)) (node (lf 8265006124671624741008) (lf 1144016568994218042) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235375299) (lf 954875276826345512) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 8412724220483030745172) (lf 6913024035) (lf 6913024035))) (node (node (lf 221195) (lf 3359067) (lf 738675008263716890) (lf 221195)) (node (lf 1400875) (lf 837753097467363352) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 9371900847131911159852) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500509225) (lf 134702523744288) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1543675923) (lf 83571943833624) (lf 999889283538681892) (lf 1543675923)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1144040757645852724) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 134705073422430) (lf 991349) (lf 991349))) (node (node (lf 88520954912905) (lf 116553870016523) (lf 999907981276201030) (lf 88520954912905)) (node (lf 855786745484361882) (lf 119860995244116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 9150593969139103825978) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105593) (lf 882780300735184904) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 855785094202769428) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1144026463994478603) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1035953265466703912) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971941) (lf 9371972933313251541088) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 918813498284261508) (lf 3391845) (lf 828752502127362080) (lf 918813498284261508)) (node (lf 59926672416811) (lf 7527109335172172431384) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285601153092) (lf 125351036895284) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1639370194458083372) (lf 792724802137096230) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 7748434236364146507923) (lf 1105972) (lf 1071957877524906022) (lf 7748434236364146507923)) (node (lf 1466419) (lf 15301640244) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1035933474257109046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 828744803935240200) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073901723) (lf 981879282806915083) (lf 1071961172301512766) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 136354743648356) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853197) (lf 9371954901322555981888) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 828743704692031500) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 828750302432985110) (lf 10000375941)) (node (lf 125355869642914) (lf 1117018061242564708) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412670172896167501956) (lf 837764092583657516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616103) (lf 134699302060040) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 3482023) (lf 999900283084193824) (lf 1187975)) (node (lf 95119232770189) (lf 9150503878454858579992) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 954868679756480564) (lf 6375989323) (lf 6375989323)) (node (lf 17114718383) (lf 134702523875376) (lf 17114718383) (lf 17114718383))) (node (node (lf 116558434312324) (lf 13690830859) (lf 855777393594843178) (lf 116558434312324)) (node (lf 11437260579116744491030) (lf 109963645616186) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16577519767) (lf 1008926169741606966) (lf 16577519767) (lf 16577519767)) (node (lf 1007707) (lf 828752500516749320) (lf 1007707) (lf 1007707))) (node (node (lf 6375596055) (lf 123154362794036) (lf 111057654448202) (lf 6375596055)) (node (lf 175926223028272) (lf 119852807651368) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862875) (lf 8265123239698251857992) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326223) (lf 6493947545257412608012) (lf 3326223) (lf 3326223)))) (node (node (node (lf 22541129293829) (lf 3162443) (lf 8781505945485701529622) (lf 22541129293829)) (node (lf 95668720124038) (lf 125354526933016) (lf 95668720124038) (lf 95668720124038)) (node (lf 40136939708425) (lf 8265042159511796252716) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 134700107366420) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 3391869) (lf 8781397866791225835556) (lf 2214731789)) (node (lf 3154468903) (lf 12482723880) (lf 3154468903) (lf 3154468903)) (node (lf 15101190349) (lf 1008922871206674484) (lf 15101190349) (lf 15101190349)) (node (lf 1007667) (lf 134702925807678) (lf 1007667) (lf 1007667))) (node (node (lf 13745439023113) (lf 15436144742) (lf 891809490222497840) (lf 13745439023113)) (node (lf 11585104751532957909034) (lf 139650862661696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526426767385) (lf 8486367067296275890234) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544902398014) (lf 7305703361494888349704) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 35736342700049) (lf 123151745204235) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595545760) (lf 918836583665713192) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690018337) (lf 8412670172889455689804) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 765688909446594572) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 693635712381304852) (lf 1204357)) (node (lf 2885984291) (lf 1144019867797536832) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715075) (lf 1117004865827602472) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 8486529211176512684116) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 3162463) (lf 765696604954247194) (lf 1269899)) (node (lf 10994520702000933650442) (lf 981868287690702872) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13758980291) (lf 9150593961442522431532) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 1103503965234642976) (lf 16040878283) (lf 16040878283))) (node (node (lf 1812127763) (lf 954846692946640920) (lf 828755801064947750) (lf 1812127763)) (node (lf 35737416605713) (lf 125355869110316) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 918836583665713206) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 7305541231908302716936) (lf 2040053) (lf 2040053))) (node (node (lf 6789122479188201341064) (lf 125353386082344) (lf 111063023288394) (lf 6789122479188201341064)) (node (lf 105565801365676) (lf 136353669906516) (lf 105565801365676) (lf 105565801365676)) (node (lf 999920078253801626) (lf 9371981919621785370682) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105537) (lf 909801897425715208) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 855765298966937620) (lf 2483101701)) (node (lf 55528894275619) (lf 1026937272601968724) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377215173) (lf 1144040757645852712) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 9371981942711529554020) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 139275) (lf 3539301) (lf 7010510433512864399392) (lf 139275)) (node (lf 26941055082509) (lf 9150422813661565763608) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738507) (lf 864793387331960884) (lf 14832738507) (lf 14832738507)) (node (lf 1648386740300070958) (lf 1103486373450989606) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 46732801122309) (lf 1105974) (lf 891803992664358950) (lf 46732801122309)) (node (lf 3557187603) (lf 12482723894) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 1008916274136809526) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023655) (lf 675614716802023432) (lf 2023655) (lf 2023655))) (node (node (lf 981886983952621706) (lf 9060139060) (lf 909834883848290372) (lf 981886983952621706)) (node (lf 140200686117039) (lf 139654620758136) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008927827197329612) (lf 9372062987713613070400) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 6272631657866327261206) (lf 13221666949)) (node (lf 125355869642884) (lf 1144040758250029158) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027736542807803314182) (lf 1144008871808253996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 65427854647335) (lf 134702523580428) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302667) (lf 3162487) (lf 8781505950983259668512) (lf 1302667)) (node (lf 103915728511117) (lf 8486457120597125791768) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 981894675969933364) (lf 7449862223) (lf 7449862223)) (node (lf 17114718415) (lf 96765278355504) (lf 17114718415) (lf 17114718415))) (node (node (lf 84022336846697872777953286) (lf 14227767307) (lf 999892582073565226) (lf 84022336846697872777953286)) (node (lf 11437512784544503480342) (lf 123157785346106) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135254024700054) (lf 1117015860944044086) (lf 135254024700054) (lf 135254024700054)) (node (lf 1711434936395595868) (lf 6494001586253917896712) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12819112095) (lf 126452897726516) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 136347495333928) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862863) (lf 8412724213885960978504) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277077) (lf 828750301761896460) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760533807327459983364) (lf 3391821) (lf 909809594007109654) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 83566373699608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 7822338316140471222316) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108012517094375590) (lf 1103478675795738646) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288604689) (lf 3506557) (lf 765702102512386084) (lf 3288604689)) (node (lf 7449468967) (lf 14227767336) (lf 7449468967) (lf 7449468967)) (node (lf 1843407) (lf 1144030862041055284) (lf 1843407) (lf 1843407)) (node (lf 111830139851395718072385586) (lf 1103490773510832196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 48929945346057) (lf 16644137080) (lf 1071953475720118320) (lf 48929945346057)) (node (lf 105016045559979) (lf 123158724870216) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 8265042167208377647162) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 882806691161735176) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10625756950164884619280) (lf 126452897726518) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 1008911876090232872) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457348640) (lf 9150566957436944203852) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277089) (lf 792710507210866700) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p38614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eaa3d7c7af08c14d5e3e680d284bf097c1385237a46e0c9246dc8f911b61bfa5f1c3a717c54d561d38b52a6a70194141803f00f94d461b983b4a69f4bcc413534d82f603ec14382f110194b660328041090601fa950c3d50649203603292d9114e20341378013000e4a8296cc0650f821fac96c52c9a59209ca428c8d110a14d2e3f387f4a55f006406992af0f4d48ee02e923a90cb2384432534984560b9a9a3c125260921d6429887485af016416b9345845609523e7c7cf01a54ac606992b1035d4d0e97a81fca6830cbc173533f80ca03d4053807f267b4bcc3e4533b823e057a14dc37305354a1e0389286a6730c1c1e6533781320a6a98dc71726354cd61d383d6a667241c422c8f910894cc63f387fca65f234440c532d831a4cae245855ea6530cbc12a532780ba0532992c1e104294a9604e810505ba4a92991c8e710b14c861828276a63f1d1c98ec75f11ca23e447b481191ae2042943c305250d492e92585fca6371c9c3a3489991f2226298cc72b0e8e0d6414483d6a62f0c5c98ac6b90dd1239e47488e6a4e31f54069488791f2221a91ac71d06760d3a409c813246a0c82421c3d724e2210a989c33b06994c4634291f2a61f0d041d8837892072414481927a8fb71f6c47987baa61b139c078530b89e617ba984c1e507a14c1e1148254a5df1c7497752f780da4bda982c06f03d205c2977c33b25dd4c0e14e930181a64abc40a52ff91e2204a97ec10101114bee1e98324a5f3238440452f7821a022297ac7fd25e723843de529180d20a1c94852f180ce0582965c06725954bbe1a6926106f14bb64828842a5d703b41e852e98e3a0d3493c8746a5cf205496a8322a45301449145291807a01f23e3c8f30f8d47d69488322a3d71bfc3af91f511b11dde8f58776a5bb1c5c8f5927a8f6f1edc4819264a59b23cc40a52c9a59a2022402c06925b91ec607c82bf06451ebe43a80d30f621f5a3d2c805101a1e943d787b910e64b22972c7d101a51eae06987cd0fa21e943d587b910de4b269648080a5c7238443752e1901a229c43952df90560c8a96ec22304e14b6e2018462a5b301f4002815ea5af1f1c96ac8f310494b4e05192d189c203c2967d2cf01a51f9e47087e6a59f1f9c966c8e10fa14b2e06987d10f561f9c0b3482b8f5e20aa964c00908b94a3604e928ca58f23c43f152a980ce4aa2962c067007e03ec0bd92c380fa4a3e069928f0f714b0618892bf80e209da95ec8d10fed4aee2438450a53b4a7440252b9839e057a95bc8f110094ad603680888fe723cc3f9486b91e221aa959c0d325631fcc957c8f30f9d4ab63fc81fea557036419a52a9823e4a9e06987d10f561f9c0b052a580b202d2951c12502e11fa63f488d110154a860af807d253f1f8c94ec8f10f714a6e3fd929991e61f6a94bc48b0ab14a563d7880c84bf203406987af0fa9095e12b802104bd06fe04f81bea527088c137529181a6208c947c8f10f994a3602b80b4a517036406d83d0a51301c41889287845209da047c06d011d4a16011803504a9481602a9204a5071dd48f5c9030f6e23d647a875e8387027c0e143cb8e4e47aa1e4c3cb01d60f22940c7910d9e1e1a420c723087616f42a047b58f6a2102930d261108549fe391874ea4fb08cc11a8714a4f71c9c932525ba4b6210a93cc8e5105f23e441747b391ce1ecc42c83d6a4ef0c5c1eb527582220852933c75f0bfe499c47b474d8e3e1e5c3a65273a43e00da938c7b710a949be3978776a4db0f641ad926b90aa20e64828838a4d317ec443926791f222aa932c7550eed20c641883d90f662162931c90324c32414416525f869e48863af922110611d2638b874891bb237437f488991d2222292ec05d04b1225e4828896a4b7241447152598e3e1d3292bc7b3107a0d6a92ac8e91061494e1fc925186660cac078524f861a0aba926c5fb2497239c47488aca4931cbc1d48358a48f007c019844ea48b08b41158394a48708ac16a82aea4830ef41c8523f8aa6152c09b523d80da042c044520d8822483291dc125029948e60a6803104b548de402923591e2208a919c39b072948c606c80dd0bde1cf42af47518e721d42426c8f1109948be3ca922d873a1db2915c0730e7e11ba914c06d0212065c045522790e2489646887e8a447038c074803691731d7c45c922191d223ea90fc22d045e1c522adc73f0ab601cc274846ea43b1ce43a6521b821207740c8820ea43313cc07852178e121c3c2ae5215821207740c88210a4270424036819d0111227e478889ea423035c10cc0e50429084e10c80d9042531be637839b1af11d4e38f8752a41f01b4085808ca41b028c27484a88ac31584385855a8c1f183c306876ca417181c302876ca41315742ad873f240d47f6051840b23f9481e2718073090e1024237520580da0434246808ca407078430484e50bdd480603684e3091611ba8ffc06d021a123404551fd897a138425451fb8ebe0f5c47b88f910ad47e639585750e9147de2c2875f112e47d648288f4a3e71c5c3a3863f23e3239445bc8f9116d47be164875f1042235c47e51ed8b761db2287c67504fd13ee27d850f01e147ae3a3877523d3238c8f3c9051205479609a81bca3c71c5c34b85710e95478638b872b0e91147e28e851f006d477e3ac834107460dda13fc231061609fa3a2c7170e89) (ReplayFast.packedGroup 6 0xb8405a53dfa44a4bc29eec783062a0f3a973c2ef25cd4f6e45c8642a7b30dbc1e983c6a7af071c01e9342a7ab4b1c0b053d3820e132c05c53d18812114a9b3c29d26ce01f297bc05325ed204e04c82b3043e204a9e7c7c9279b1f9c97853cb822208429e4c0e1078d4f1e177821f25cf4b9c14e53c58ebe21741ec53c38b7608529e0c40f081a1c523bec3150efa0f3a9d4c7930e7a176c3c253a18f724e3696392f0a6ff20e441648039006205a9b5c10926c3065c9acc05125694d5e45885faa69b044428a533f896e220e44188d8a61f202c9128166a5df4be49be52e1824a4b760c7814ca5b705ec95c52c98fce059a962d2e108b94a8608f816690270bbc409425f80d2097a937c06925911dde3aa8776a473026c9ac523785e248da3d2c06b0f4948760e492c48ab7156c2ae490580d24ea214dc0990535240617992a091ff026c9bf48fd89be4d8247dc4d725b523e63aa92dc91ef025499f43cb8eaa0f2a3a8c71f0ea123ce02e923891e301cc9c6416183920582474c1c92699238604a936a91bf1d6497748dd8eb24c3a46bc05d04a923563aa926e81030194040407d80ca01f2041c065010501fe032807e810b019404245898eae16222c2c7570b09190638c86408c871c6432141af812e06ba137c06904dd02ae04a80aa815b0254056429d81320a720d8c097036106ce04b81b288bf01ac22f445d80d61172053c095014d125604d849488b701ac22d446380d6118a230c06b08c109d6034827484e301a4138427380d209ca0b3c06702cd058e033816282cb019c0b2415f80ce057a249c09b092502a604a80a886a31c741a8434f8e3a0d3a1a9c71d06a514ee38d853a8a731c6c29c45378e3614da1a6c71d06990a7e04c829e892f026c24b47478e2e1d1a3b9c7550ee50dde3ac83768b171d5c2c545878eae161a1bec75906f90dee3ac837a86f31d641bc474b8e2e1d2a29ac71b0a691dd63aa87748c8b1c64322463d8e3218f231fc7190c7d234e38f921c811301bc04448d183264e82466c8e911b9230647488c0907b23a441e48cb91f2232a43fc8f910fd207647c881c8f5323843d4480391c2200a3eec8e10fb91cce47887328c3323c430c48b391e24d5a3d1c8f10f4521de47888cc90bf23c443b485d90be2172425c85f109520de42f88368fdf217c3f748b1916622c244ec8b311392236459888c910722cc44148c391ae230a440c8d7110122ee46b88ba8dff241437f485390a62352464c853119122a642988a8912b214c44a486990a621a2453c8a711a5231e45388c6914b2344452489391a2224a3ffc8d10ffd1e9e47987a690c723cc431480191e620023afc9010ebd236647f875e919723dc3af48b591fa1d7a3d6c8fb0ebd1cce46f87328dff236437f46b791961ada30cc8b50c3100663d680188f531ea400c47a78f4e00623d1c7a300314d0e07d806526854df6034937ca573047c03392b8a76f071c9db53bf8202013c95a532180e24c82989c71d262549fe39c927ea49f028492752438142490a254c0a3095102f604e80bc8173027405c464b8e42192a287c0710a1d09ee038827a84f301c413c427d80e209f2157c0a1055d150e391854288df01cc237417180de05c2045c06d011502460368090816f027405b40b5813a02d205dc09d0175192639086488c9f1c84327464d8e4219322a4c7230a91151639185448a831c8c2a045478e46151a046c06d01191d3e38f874ea3cb027c8f241bd813e06f20ddc09f0375070604f81c0a77b063c9a347378e6e1d32907c053241d09fe038827ea7770c54986481390260a729dcc06f03ba064c0b85343a68601f2951c1dd00de062c95153b7812e04640d753b58c5200da3dec7bd11c2209c19248219066235c41053b3850e4a82948c0fd25214ec61ce82e2a5fb0bcc07f83d506414b56027806f25f9205696a8814a6770744034835526754ebe02b814ca75b1f9c42753518bde4cbe29085a0a5271b243c5c7910f151fde99787f690130bf403481d126a2202494953ab8ec61dac1fa53a985fa07441b99293076e202640488e1109d20360ea880c90f7214c43d523d80a648f2044c05101111fc647887f0a74f025407c82bf008a029a9d2c09f03ce4e2a9d1c127006d4e8603881dd02e14e7e114939d86264afa9cdc1dd01e14e6601a84548fa711ac2af40d381a61f4c46888a50b994c06980829ea3ff01548ff539780da014c046539583ba07842ae539387522cfa9c8c7d301a54bf60ca92fca71f014c909538d8226138c078538b82264e2627280f0a70f2cfc1d48b548113063404447df91a21f7a9c2c3d503f94e0e04c92caa70321ac3dc523780ca48da9bfc403092d4b2696480d2a6fb0bdc949537b830e07fa9bcc11326e94dde436887991e621e29bac0a1060603c23e6c06501a61f3447887b90102001c12f52ad866203c2437c30707a11f8e3f188f125591f4606987cd0fa223c447087b910de01fc004845aa6e7044c9b8c071060a03c29b7c35510194db61aa92caa6d700ec05553698326083a3eac0d30faa229c46986c4a6cf4bcc40b535981fa13549ac5237850e48dc9495363a6c6034a9b2c50b01e14d8e3e892f301011f5e3eb80d2a6c31dc42e8535f8ee20eda0b0c06502f605829aec12502a94d6e1d181fc84ef03ac0728276a6b30a4c23e87ab80ca)) (q (ReplayFast.packedGroup 6 0xd041d1926cab5b0e7419783fa91b3236429a55ab8e2e1d1447295a9916e232c379863eab4f23bc3a355a589060a4431c8c0eab470c14ace55a19846305c2128c0a846f08dc11c8714ab3f02641779270ab3b08a413c559b89aa100c2319377092d566608783ed0669565e26c84030cba118aacac65d08c1564e04d84d7116556461499134ab1f0bf40ec92e49e3703e407f8f1aab1b08dc09783870691562e0f2838b037556263968774ab0f043cac2c1df01e1560e087958183c203c2abfc303059e55f611582ae86eb1d641ba88daa7fb04249fe557b9206238aabcc68b23ba451432e91cea3e347c43a3556980de55a2abbd55b01e2027c1ca5575a63a4782ab9d4ad08b555c67e0817f1f5155be3cc956d8e7255ae1b1874eaad301cc2b054bd89e21e121afd4bd08c10d5e1ab86f106bd559e2c18492aacb01740a955638cea09e2ab0c1cf023e06baaafc307078d55761838334a82b012ca0a555b81420c3407855598902555e29885788fb7120429887db00fd555609983890386178c1e45553822e047c7d547db8fb6050aaa8c4010f4e1eeaaa7c85707b155363dd87c7014d4a9e03392a6aa97045caa4c1cf279a1fd40d75547843e0ae499b55458f261e12aa1c5db07915506196839d2a7f02c4173481585de0c8440a9336aa7b137432a845c88af13a422b52cf83924b3c0b2553b83ca0e2c18683c6aa730e2c92748ab8b5a17ec45588ad110e239c29d853708ea1bbc3a240b9820a02e2a9bd25510b154d61d891e123d24992a99d1e70ee554c630a863eaa5f16e43b6552d8b7215020abc127037505460ab801f02a154ae20d8534aa53146c4205527861a0f3aa92c51b0a81548e187924288af1044237444d889a008c22b55218f2e1db2a8fc40b089d547619c88370699236644688d8aa3717142d385fcaa3316d428d8542aa2f221c45b863d0df214d225dc5b1085212eaa8ac51b0a8d544e1d3837aaa2311142a3550f8ae21d22a86c43f2a1714642a2550986720ea41ad440d8e1e192c3248061081a113aa83c5190a855416222864caa071284a4c5501908e495491a54ff854e48caa7ec5c10b3953ee30e86a6a9f30e841c854f78b6e12842cd54f5915617ea44dc88d11da1d22444c89b111214daa79c7270e9153c64728748a9df1e7c3b654ed883618f2a75c6210c3e00da301c1f10c0553a6290859ca55b0ca495654e787361db2a67c5a9299d539636b80f0a9c74c8c1ec54e1854e1aa2a6fd31d0e895376153838ea9b71b243c354d986760df2a6bd31d0e91535644d94d391ce1d22a68c4e50a2603c2a67c5170b154c26186838b26115336034887325c64a54972800f04e1532e04d84d91165532604e810301e1531e00f8254a98b16dc2d054c380b602daa2bc11128ad5306201847d297f1174a5ed381010152ee0f08111271152e603388fb244e059aa5bc72104b552d602080fd0526120c04054b38c461a9aa58c0f9095e011c05554af808211dc22e94ada70201faa55c47708f645caa54c04f016d529e01281bca94b1784a51c5210b3552860f1812d0375527e2ca91e4a877029ca1d81fea93b0f540e59342a93707541aa815ea6cf03f414382f704464d9aa4cc5210b66174c2cd5497835205c2a4ac1272927076c0dd5491837606fc09a859aa5bf4b7c3f553c785664f1a9b4c10f26d14bbe17b822306e60d54977548f807e02029dac62b2769523633586710e29522e087820ea91303ac107530181320be41b99300a67711f432c8083253b4a7413843f386aa4cec3f4826e87d70fcc1f5876ca90f138c23754858a321502977d2ef053d520e0ee820ea90308749a9929d04dd51fe3cf83f6a8fb03641e3547b80de07a4078547987ce1db2a3bc73d0f26176c3c4547580fe51ce99e80a8a8e3182410b52e180ba4b829b4c1dd26d151be0f58170a6d30fb49b4546d8dbe1e12a35c195260a007c95a54698c3a1922a33c3df078d519636486aaa8c7065491e539b80de4e6aa30c8170fce4ceaa2fc6e70ed9517617d92e4a8b703bc28a5459821e183c28a54578c120852a2ac7950f0d514e0f683c6a8a316f43b6544f86e607440d743bb877603c2a21c307288551360f692189007087c14e88030499512e0ff87ff0031512631186aca88f1464420544587fe116aa21c1ed27155106429880ea87f018422753bb83d201bc9dd543d83fe02a4a1dc7c70ff550e601d9342a86f16c43af543585e2195c3605219862a4862a19c61d0d5950c63ee87c8a3ab476426f91d4a85f0cec1bb542da62649841bb542b8b7a150aa14c19306c5509e3dc9425a58e4fb2a11c34d105e215c1eb5421a5e2489400c541f89c61452a0ec2e10ed9506e08384cd016d4f569ea87b8a6634cc4978541984e2505e407887508bd50562988142a5cf03fc9735413a5e24d2c0d8538da71a1f629fbd3f7078d50460b9820ea81f009c12a540d856a4b9aa05c22325fe0a7c1b783c6a6cf0ad401d9366a8134e840425407a43e0972a02c081253a4df2a01c4f1081211baa00c1cf27414fee0ef93faa7ff1c7c1b353fd80a64ad2977d2ef102d4fee1f0820ea7f30f241e3873d27ef0c543c253f58c1e085a9f9c3e106c54fc639e8784a7df04940b853ed839e047c97853eb8c2a47ca9f4c31527cf13c407853e58086029a9f1c255045e1ab29f0c0590206) (q (ReplayFast.packedGroup 6 0x4640d845958b2a070ab00c3bd0bc6070aaffd27d257d57f62c181b2a6bf0764180935ea543073c95055fb87c20fa41c755f98b2e4832afbc2f704e952960ea8166893316dc24c94a4a827073c08f8175282557d6080808c863b01ac32e809b04460c74af9c2712be357c4407431d863a206e14e881b2be3214c360431d863a268e4d186c0abdf07e4af6d4e30e9513eeab484fa92e31e4c4fe8955254625c2af5cb3714ee04f45cd55e98a0e1142af3c937027a25724c4c989133e09044ec4989848e090c4c455e591ca22dc31e55e387321db2af0c6cf0e761e12aefc7290e89577635a84b6a45b1e8491655db80a2023aaecc6fb06a1424637786f12121575e0ef955aabab1c9c3a255d3884e545aa91c61d2866548c35355d189421342ae7c61b0c91547e325864900c2547aae6c61d05461aa2ae5c5a70b8a1612ae4c433088600da166c6b304860c6c16655c787520f62ae1c05b0179512605180a1289156fe38e95bea6833d84895847722594a7630d846b0cfd4a067e882baa2ab49541a65105a53a020215dc2bb12953fce8aa9009056a45aa4c1c3a10f371cec94042bb85761e6c4bf4961857e3fca4acc2430c891e6e3cd89830ea5250e20192ae926b00b495f42bb928624d415d895912c125c628c85db0e7a15724acd5b712e225a49a0872b0e2e1d6405180a10a0e25642d588cb11ca1d1c88289a78d261a144d34961926a0aec4b889612b86141c4ac55c3a6821c5c3ac85b12b8557164468534857724d415d95b70e2e1d644b485a72682570e3af88372b8225d449d82472625570605180a128654d0605180a10d664416a1989748577260c4a1872b0e2e1d6404e80a112c216b42b3893b0e92239441788cb26260b1415d8ff2a1f31ae43ba49a7814602843568623134d43be36386e8a12f16ccae0500d91ca20bc91a498393064032849c34f20bf20dc4778748a01b3f4449a4ffb813a0074050802d04b60ba27f4c09d01420b9a7edc63f1fa722ec4194fd1873a4d027e4c339069d260e4c1894a8fa71cfc3e949fd8b72541a3eac4d90fa9268e453927093070adc4c18931005a0ac400e82551346038401692bf014243bc4fe90f9051244024fec0a101c200b495f83df20bd268e120893a931f1c5c1d883ca93070adcadd897f005a0ac4051809d003a02847e883df28661aac12c86c713060dcc4c789fd13461a144d349fd8d1a1a4c529498fa01a0ae48884983856200b400e825901c24afc04e809f1306263c4fe86930486425a4c1cfc90572260c8494fc99f923f4c1aa8fda9fa344143b5876301c2037c7e883f9214a0f427e8c2b1013a007401683e11fa20dcc7fd82551fd13f46158801d005a3f427fdc2b905663feaadfd2212625441615b91052b7d417e82f8942ab7f1e7cadf4fd791ca20bc9894fd19fae09547e84fd7813a027c15c82b31fad44161ed83e705620074016825501c24afc04e80a1128624c449d82411fa2417c1b98fe99fd20ad488255c18146027c2eb859eab7f028c050876d21fb1c0c356505fa1fa417c1aa90eeab7b145c29b55bb8f36234aadbc0a3013e16d4adb55b9922624ec09e8960a12314dc1a7908f906e223a7e8c09d0142027c7e8908f056a4242adbc51b0b41423600e904f805a09524c1d08d06aa413a1d7c03b00f90ade1d782b71296056404e80a112860d044bf8739126224ec4c1835b107620bc1a6823b048224d4174876524b1260e39c872f13061e3c92c43af856e252c01580df075e05c24a8d4b705d10ebe4a1897f07460ec44a883af06c21d4a15ec8b5117618f215bc94b057a0adaa60c4d52981569e00e802d04b50af64a183b1214a260a15bc2bd12960adc4a1872b0e2e569aad8d0870e8d569e2d2875901460284ad3893528661aac85289750d72260c3599282ab4f1dac9a0c09d01424d02852c0a30142519215bc943057a16943b5871712961d640ac809d01420d04395895106b620ec41e8845119621648ef83d7062e0adc1738934857b3db415e8968a13b1cac84e42bd857a541c4a590a51286056439583410e2e1d6405180a112c2254428b83a306b620ec46d86130d59429606f802b129605c40ac90a50f42083430889550b82250c395834113060ec493d9257a4ae2422852c2bd1296250ca8390a4a87320dcad350a58e560d0438b875912e2258449d85a70a2e159c8f088e5105e221c46d88cb262614d430986330476106c3268974a13b0d6c3a490878f6a23ba15ec94b02b204e415e83a1210e250a4aac5db0c210af67b6896912860af401580df02e2063c4a58159068204e438b87590056007484e8951073a24d40aa893b0a321504ad9834f076256c492a898328ee25c42d385710f5a255435a843b12b142761d19087ab6624ea15ec2bd254600ac06f8171031e04e44a5815907ee250c49d8951074656ca7ecc33b24bd0af615e879d12e13db6051809f265d0ebe4a8879513050af649d80a3013e037c015801d02aa14642d08171031a4a8c0c78139129605cc0ac95b10ae225a419d87170eb2027405085a712861cacad983a3075e0d3c4168837107223bc3af835d0e8e0af41b98ff31eda43141459438857b028c04e80a1013e421c8528fd9213a3d0c25980f7057a56d601d807f267a2382ad9c72b06820d3c9bf835aab63028404f90a722a60dcc8c355af8e56) (ReplayFast.packedGroup 6 0x41b4b3889149e93056c2428123044e2924302879d00e63c243b68f691e9246ba7b4c06f00e641f4038913f1ea30d5449f4f4987b6596c7d083649e830a0ca404f2f852e477a524c79d08e201cc8e69197090246ec52487530c213c8e0ea936e92ef55ec98d47538332598a303c029003614fc1f3c5bb089d056e091956900e601c4037806d0c0e18240ad8f811ec23e140d3963508f2176c3a9892b12521c9c98d856b11c6247c8f396830ee61974493415b824655a4039807100da3cbc1f3815b08f23d9479186e50cfa3e7432b89769e4701b403980711eca3ddc144892c82b7056c03695331e45056e038806d1ed20f9c039806d2b7a3e6c04a860900de01b40318f411ea205f40e480f71e921b947d382ff09ba19740ad4f4980da18247a880f700de3d040be80e5004a3dec2e981bd23fa3d22adec07300da3e5e7cd84731f2d056e953815b002a118a1f3c06d1f4a181403680711ece39540398f990cb20f9c91689770e6e0d921f3c06d0c0e395407380d72b7a0f9c19a8f76ab7b01c40368f6700e63e6432c83170dd21b1c4bb553381ae006c05b52a9a5f209c292cc2812c2d417e28c952c9eef01cc0368f769f431cd492c4f4980e201bc03684791e823da47a88fa11e920bc40e4809b09aa4aa21f3c07300da482c1f38f779ef63ddc23c8f789e5f141c0914a4f8052006c391872108a52926014801b099214fc2274a418b5256f24fad05f2469275e7c484751efd197eb218a4d0cbe19743a2965d11c654cc527499f88fa11dc8e14123844e59bc091847101d2035c28a88ab8b7a5212091c2272cde048cb218a4d115611145248691133d26a6378834e933f048cb218a4d2cba275c527931b13ea2626472882f1f9122ae238881181d2035c28a468183422442113c22700da01cc3408f2e844f59fc11342958e721e6492c422780da089c23c8f32844f01b47984225844e089437f415b90e24b8c91292e5001a4bc2091c15b0be22624039806d02463e620adc5f12c862624039807100da15c4b438a5d1402048c7b282671351048e4c496430246056c2b884792d0e29744f08a0113520d4c133883310220a520adc98908e2590c07480d700e201b47d18f6702b6145423a865909563e5425e8f9f2cce2974455968b088a29020adc98900da3e92091c9892c8601c4036815b0dca048c7b48f7b050224b2091c23b08f25a34142812313521a444cf968f8c36192ab46c07100da3d9a091c6590245056eb21815aad171a2c3488a50ac571c3c384855e82b7056c4bd465bac563da20adc07100e619f403685712af23e947b38123850a2692090c2f100c61f3c93896170f4e4a5432f865b0242048c13786ff02b6238c3a28928ad130e74a7752cf8c2a18f2821c2fd26dd2626b218989259e5a0482196878ae2159452196838e7e58fab40c47101d2035c23b847b2386476c28a84ab097a599c8eb52cf890a11f4821c073239a579c39f963c9313410cb3b8073259e5a0c24289892d0243924c4c0fb0906121423880e901ae01cc038806f20f644f48dc817b0516145425584cb201e00ec03e87bb0f8e2384012801b02aa0ac4039801b004e111412e898922255a0eb2196830ae225eab42c79f2bc55a0e03991cea59f11dc23e847b238611ec23e90432cee4b3c8759681833258c2967c47b08e259dc23e80e901ae1454265901501ea12f48eb84d5013613247878071228a476c037908300c605ec4bb865d259e47748da86e10f06596c3b65043a08659fe23e847b208d59f64178352accf100c26a80e901ca1944af385ef0afe599c231504380e61a068218485208119f634087090cf959ee2de9506acf300ec961567780e659ceb3984852ceb11ec8cc5673a32a11f48d1567180e601c4896828b233159be012801b02a9099604a803b01521f243e292f30fce22cc03e826502bd59b6390876ca04701cc037905b02ee408aa88c5190b7a5442b35c7270ee559a625086a6a59f0d5417e92ceabcf1cecaf35667a6ee124ab32c3a724f5598e012801b029959862018492acbf073c95454a781ca529ab2dc0e701ca596ab2ec73d2c7d596e1ed83ceacb32394b2bc82f069959561229312aca7091c3598644a86302a4a188142a97f005c00394beaca310b4b27c8630f7525663598958ac6f01bc0369636ac9b169c3bb415b82ba056c957564b8f7221ac22d54238672508aa57c3ff295d5926039806f0abd591e7e9834cac8b4d3c191563d81d20394039806f2c7a17bab21c7390e99590639c963f80e601bc28c855eac7b14842af5635ac6a01bc036963b9f0a05f479b5637ac6658dc796806f00da58e60ba8f36ac6f01bcb19963580da3d2ab19d63302f6060480d5633a04205dc82b530fa61e09d2b18c0e501ae0842b17c3a911aa0f5cb16c85d121558ae1408f7a915b495445655e780e601c436786809eab0a247aa5035abce2442795d0351e560a2c8155629a11e48d2836c07300de01b48368f8102f64342b13c2870506440ab12c25f002e118ab11c04108ee23dab10c61b0cfd587e2c884a892a31da44a8561da56a008495f561b88b6002403f56198d461a9433c561785e2097a3d2c7a504e149b60e781d124d958561ff847308b5584e10e961185fe09c2b07c04f0202022ab06d22308dd582e278846eac131e44a365607898a581620584a8ac07)))) (q (q (ReplayFast.packedGroup 6 0x1c5c23e826900e601c4014801b1e2245148eb84d508065a04525865f2af21ca422986e50dc21d14b36917d11de0fa403c885d143607541ec415f88e203a406b8515095602b41f3847b004e05dc23e8117027201c4031874b11da22c40739145271a46e48eb901509aa100c07a815f0c02075c13243f180de01cc2b080e901ca0fc2306c47101d20394039806f0052006c2b0860d089e0fc6a8c965d0bdd0f9e01383e702720fc485c847101d2035c28a860dacf6590c51c85650ad629321f8c17923690f9e1f3806d004e04e403783f10d01182e07f92a687e301b40388f6704d208641f08f511f19086606b90b904310f9e036802701ca035c0b981751e9e0f9c1f890b9042d0fc609c96310c1a152485643e780da009c0ba8f4f02e6039406b821108e2009c134806d02ea3d3c72a83e70c160fc44ebc3e90ed9182e036802702e605d47a780e501ae083a134c02700da09a4305817702f23e12305c0ad00de01b479b847b20dd09a6056806d04d259dc4eb4269804e01b403796771e6e045c0388f611c9a02b483d84ab097a13247c184d5080641f424a87e5293609a47be81d7039e3e1c7a1907928be3e24b338f730cb20a244d2449590f21252134d67700da009c0378a4f1e6d057e0218095022e072430580f70f921f143f387a9116609a40af507da0f612ac013806d2cee46e478e804300de3cdc08b90b91e9607249e7860aa0f7009c09c847101d2035c014801b2375416e0e48a4f822e4bc220ec1d725e102b6013806f015a10740368139034a42e4b1840ad883a02b40138073149e416c8ba848522ed416e860841d004e02b483d811702ee03f409c847101ca01cc0388063271a416c242913f23960bc494887b9258e526c8d783e128ae41f48e9505b82ee03f4072807300e2018c89e905b23920bc494883e10f72515c83e91cca71b00a400d91c3897a47f48e0d519089d46ee28a89fd089d41f60eb9592a0f701cc037907b090a41f28dcc0d70036132c05b50e7857e029a870c1d702bd43060568073024542e63049568a15b083481a505b81fa01cc038806f20f644f48d68f23850e0bc47914a4f949e01cc09c847101d2035c014801b20b6048c28a9459089e114430685430e1e192c16d90aca0b70fb407280d70a0e0852811c1d520853f8e07280d72785293e2388073149e46ea77fc4831dfd1076056802723721074a9980732382439a20ec07300de416c08b8071218204e4811803d08e2018c014801b1fc6025407a91c30f92029c05482b1095642b485c9353043a1eec3d39299083a050c870852b089d470e0398fe301ea01c48608139204600f4979807d0516439a8e0c483099643828dec52b028546ee77f84831e1146e60568027030246d609c806f00da1a02856c01b281d3e4e07d81fe9edf52640de40ad80da01cc01380ad1f013d1604c82230f4d3cf6021860b81ee02a2056c07300da3e64036807300de3cf423880e501ae00a400d8179236a14ac2b285310ad63e4c22791bb015a16ec10a821106c22932056c06d00e6394c056876d07e248443059568815b01b4039806f1e7a045c0388f6501ca00941f490ad25e21f9496680ad1e8a06ec83c836f070a3e2c7b782fd1e3f088c14f40ad80da01cc0378f3d022e4bc43f287c70052006c22784ab015a132c78f40ad8086552c056836f05620e7a8dac06d00e601bc79e8179027246d48dc8f1f01ae006c05b967b12b946ee036807300de3cf40bc81390d0146e6036807300de3cf408b94a71e8a073c9c6918ea36b01cc03795190ac2174cb218a39947215c4521518f8086050a875c7dd0fe941e6072802520f142b6036807300de3cf4072802503aa073c7c58f4520f30e040dd43e78052006c2dc83e6a0db010c07b94309f371c3c2a34f7f8b7a15227b4c07300e21cfc33f48e986aa23a248ac73f0ac509ae15f80aa8243173445487ec80f30bc414380fd08fa018c18e92e502e601e4971812108c6004c13592ca87df0fbca3c48d7906e0d4a3a9c7531f0212048c7475388f611cc7bf4027804e181e2e0956887b71d1c1bfd279069d0c7607e828705e2089e45992a70f72001403e415b88f211fc7c94123824646e424291bc8247120424191ce81cf11dc23e847b2385009e23882270246056c48a847708f60c74073847108ee11ec18e8a4908fa1e743b6875300e201bc01388d7223243ac8a29083007e0a0c07d817b00fa1ee495b86e523ba1974b09431d8c0e18148e040e7844e048c0ad89151ed211ec23b879d01ce0394038806f0ea6184418e90e3232241e489d94ab01f605ec0e4828705e24dbc8d5965b07b60f1c3c1838106fe4714856915909ba197404b8f7b8446097a18ec2270246056c3ce891508f63da43a9861108fa039c072807300e201bcb3990eb228a420c8be80fb02f6072414382f126de46d4b2d83db078e175c3c1837f23fa47748b091d709ba0c723a9c6090ea646827bbcfd30c893da6238847708f629247a4c79d0ed929265278f00922b089c091815b14921e74072807300e201bc3028609122a465483d913d21ca3c1c07d817b0392473c145876d1e9245d4178936f235a0f6c9ee86e89e9301cc01388d7222600fc0398071227a0a2c03e87b9256e1b948e886572c25201617b880491af0b6c46b49158246089c0ad8a490c1201bc0368f49034e) (q (ReplayFast.packedGroup 6 0x5bbe29085588e6b1cd43c256ed862e1ba2b62c7292d895bae02c80bcadd30ce492456e78ace5b02b72c20d0c215b8e12396e186720d3246bc8d70ebd057e01a802302bd5b7e18296dd82260cd2a8ed51d0ebd5b6e27680f082bf105c205815e97135b6c5c485af17315b6e2d885ad17195b6602c80b6adaf041c17356c986725b22b6ac3a927895b2e45e88bf106e2234b658350ada70c5c17156d18ace2d2ab67c567212155e634295dea1234244abc56cd85c60b9c02c940eacff0ea4b3f56cb8dfa14e2b64c23b06995b1e29481b90b395b163428746ad871ac434056c18e3a535ab5fc7050e0215628e6d1cd0f115af691996bb871e07940de56b9917218fab2cc3392cb15ade05982e6ad6b49644a456b38e7e1c52b58d2a30ac130de34b868b186d59c6b388748959b2b346ef857715c92b362b8857515995abe07683cead5b1bbc93253a3814615042a1840b27455aae39e8714a9a7211c39394d2ad53049c0a656a78e2e1c6468856a5a92a1842b51c027144d5a861d49616ad3f07941e654f5913253d2b4ec10d01195a6e09c834ead331414078569786da3a9ab4ac6fd06995a4e39783a90ee91a0e39f8682a4c34984a174fd98eb21c747ec525b874e4c6c92d942ea4f348d493c931aad23105c2058648acdf08e4115864aa9ab1c9c2b394d52cdd5806b008908ad1b1c3c3848558ad17498c3ba568783c604b40de55798e92239441788872af15a06b2c874aacff20c47e455e58eaa5792b3ec8e50e8d26a646587ad11ca49544d48746acef20b41a65673827a29eab38d67d11c959be28b95caaccf00dc1a3965d8a4a1c52b2dc12d0ac1548638f9520ac6b008c12d4f8388d63e0aa6cd4d924c24c4ab18d2ad05d55876abd8748931326248f05617a9c64782b08c44904a61932b00c8e7263557f692a834eabef1c5c38d8cfcabeb076c07855ef80c20baaaf2c8cb11ca4c6aaf0c68b1c6557463aa88cb11ca57524e3c027138d56f62b28567170956b62b285671bd1423e472874492a7009c4a9453b8a76423c1a95595824e0552ac7c1db0429561e9998774aaf314dc37e834eaae71d5439394d6aac74c743a555558e4e1cac65e554d86ca3bb2aa5c5650ace339a553c5670ad22a9aaa4c5752bdd54d63979534a87703dca1d549783d6525a99dc28b26754c060e893008fc703ec3f146818d0a1a02873c0ff21cd182e07b860aaa6701a4ac7537b81f64deaa5fc1ed2aa952e60eb94b887e70bf41f9523781fa48da1f6c10f07d9040604e8100a31f04648c7426b808a09aa7a2c0691e89048e182961c81cf039c09154ab83a657f2a54c5b72ba1529e26e9594a93f0c1cac349558f262552a40c11f2a914f5e0c093d685370be414d490181fe2402a3cc4d9092d516626a88fe91fb076447e48fb80d623ea47bc03b11ed0f2e38b83ca9247079c491426983ce09a21f8c9fd07e1515e3cf95ac9e3703f478d54558626558aa0dc3a911a94f760f693dca81f041c05b53cf83c2515a470c0f511c149061cc9240a3f31c5c8fc459583ce16527d0c78f1f414f0e3c895e0a71b013cafa533183ce527a97ec05728354b6e32e87a4a4b3025c04c94d8a43313cc8edc30f01e1474e3aa88b4a39b1c341c751cb848e0b2a8dcc229257d46d634482430d6654c28d7c30504f945de018801f04b51f463e88003002255ca89fc73d28a90fb61f68214a27b08a413d513b895250ca860c61d0c9542e60bd9042a15b060401e949ca0fb0ffc22f507b820e02ea83cc2b325f91e96a5f87a4a02b13cc0f687830bdd3f8e11195f69f071cf429085e30ab13d9e2f194e89ea31e4c3c44f4380ba0552604c429084e302250dc03b1435165609a8594820301b408092189e771fa40b24f35820252a2788c051024a06340a74a5d8ed60a94174425984560962526c51b0b39292e0f3815694931c549e086278c4e00da51cc3d1079e0e641ca4a1b81ea553403e499f83ca0e2c186812d078e4c240e185212c021cf42ac47e3839e05ec3f192da924713ac2cb85ee924324844918b0d048a2c7a491c24104862cda490caf1160a091c579490f80460532486c73f0cf1225e15382e283674d2c0d94885842248b410747a78d6218f2340c7290c2a57943a3460d867247aa056c6150d0a1d1c47288b711b61d6c31e40638cba5842013c06f004e02b4031860d08f611f4841460d80de01b409c8f3f08e63cec306956900de01b479f81390c12068479a81831221197e2d485170a69185e3b991e90e91182e021943c8c03087492c43e7827227f21a1c6c70cf909a62cb81bc84cb1c143808562844b0724305415f84aa193203cc1ff0392045c998406380f2009c1f38177015a11dc01e847b022e04e4038806f00da018c13281a1121a181c0af89fd0bb6174c48f892b12421c6c28b87550b5214d444288970b0a161c26a8403039e4bc43f287ed0fe61e9c43a84630e5a185c11286ff21860d0c9db4265a17201e20afc0ad08fa11ec8ed40798c0e02b403c83e7004e05dc134813900de01b4b2189290342057cb21847108f611dc524847d01d2035c038851504ca1db48a296810dc2297432e91dc84cb01c47f184c907c244ec8d583551401057e07280d707d2085203cc0ad02be181c0368027027201bc1f38177124606840f8847101d2035c28a847b133e13249c6890f0e82) (ReplayFast.packedGroup 6 0x2f8e5fa8be317c945be8b78f572c4e43cabf6c31b058d45b62b88d7aa21f45b488782b322ad5fae0f68560afd345a488582b322a55f9e35697e38d9a0aba63acc770ace31d2bcec61d0d5a4d1432554d78e2e5cfca6b53d380b64f4a63ecc7d193e159464a516fafce5f8a89cc4e70a29378e27285149b9b45bc7c7828722712fd61d483b117e935e6189827895972b2c56485751b992b2e2b78567159534e6393979c8c2f1c9c30b431d80d20c72568cd79076234e22b9cde315a215cc70d57e7851a0a047b057819f1245ac14391349a471dd46918772ab0f365c6c885651b0537963458bd29bab1704b004db5afce37946ea4d23ad260e9c69285c51a4536ce7c28a1b20090dee1d3958706f53696bc08d549a43159c6904da39b4636a46d985651b69368e6d1856b0ace3692bf3cdf11c52159471d4de58ad6159c6f24d678e5a359a695d6931a561dd2bf2c3a706ed2b061d18ac0afc74484b138f729ae30d249e047d180d61f42698cd71076234c2bf0c3a91a570e9c69557df825204ac38a57dd825e1c52bead7d522420a2c7b95261a6260e9c93057db86760ce469257d99fae4c6abd3d7a72d255f5e097855ea9eb1714a7a530184464c02beac28905263d82be9c26719595806b00966a87771e0438a43b987720eea014c01b005201b40398455091d2a36be9856b0ade2a32be9cc750aee2a3abe8c34b0a715f3e39f867a9eef3ddc1a657cd8abe51bc2ac5763848e5d8abe5c0db01b20f3abe4c4ff0a2655dabe3c5c128355f161d483d6af7b10a4bde57c38bb64f0abe0d017057e446abdfd62d0ee95ef62138dc88a130f0c36b878689ef142427b80f0af771e7c1fc57b98aea2b72bdbc3390a8604e492f5647ac8e18fa313c73f0e2a189431357b58a2e53e647288e31132479ca7c8586aeb71e7c47188ed23ce22c493d85fd074207c4bad561d8e4e5872a03c061280d5ece0b9836aaf631e4436793c328861ba2bd7c85f0f895eb63c88786af5717ac3c254f18d0a1a4c6194c2b8e5653c260ccc190b5630aab81c2472e063152bd4d41b2f4f498cb704a7f848629fab4cc565084e197a331d537069d119613386628833119420c44f589ea5a629f3c07327cd5e9602b8152af470c4caff57a18c925e7e0308254af3b1d248f487748ae715cc6e9579b81da1452bccc5232d555e5e2918467083155ce38b9572a9eb169ca7a8584af2b4a644365269a4d2197abc9d5c90c91549e1ca952707210c7e18f831927215e4646589070ee55e3e47588c30cc55e3619c925eaf17186c3264dfb88d624326f9cdfb1be55e2639e976c911715942118535096e2204445489b8e56226abc3c56b0846226e44d865e9c2349343a44df5804200d42274df39bea16bc2d38df29beb37d42d58e109b8337042d78dcc9c3b3874345868d1815378e6f18ad0af0b159c2b5856f159538766e886971849378e2b4856d1bc5375670e85711ba95e0e70e857515c55e066af85651a895dfe19c872b06b1552e95192089b47368c6d84ce786360f5a670cce119ce342c2b28cfc99c33384aa5857119b93386670856b19ed368e2b88da295c3353c2b58d3e95a32ba4568856515c15df6bb9838e901b41bc8988f8522d240ec8c382fd06aa05dc07e880caef741bc8988f8522d243544749186aac71c5cab157798b5e169c675577787220e4c0509772aeeb027c0508392aee70d141a38036aee30f54874576fa1760f54883525f8e3a497a94dc143253607fabb6c795077a1e22bb5c72721255da639083450c421c52bb3c24106995d96189867eae270904b7056c18e565b02524c7572e251e3e01b834514911cd63c78734abfb57f437586f721255d8e98d9761a3e6239437d9656ac8f1bc4b23575f8b7a1502baec1392a0d5476359951c978f091c1228bc6aa4b16d4a924e2d9c5a16ac2d38e029c5b38b42d78dfeabb34954aec575b86d20fdabacc5c528355476123951caeaf091c1228bccaeab2ec42d38ba8aea733b42d58d00aea32cd42d38b32abfb1c5cafe55758e2e55d46b2574f8e4616f4b42574d8e2e535aba5cb6f0b4e2dc2a6fc71729bd5d26388838ea497492c3a457478b6a146c2a095192e8b102cba1c05f08a15cfe393973eabfb5b043d686f12bf95d062228540ae7f1ca45de573d8476192ab9dc24118615ce639f8a48ae6f2e4c2d78bb0ae6b0ea4b9985f90be60f64b1688d4ae670ea48f096a111c617d48f388d4ae632eb42d78b8eae5f04e4a8c572d8b5e2daab95cbb30b5e2e52b94cb350b5e2cbab93c06100ba151aa7cd27b035653e2a8ec71d2a395c961d491faae13091cb845723ae462e5a3d9c7b30e8d5c8e2d38b98a8470ea4a1157218d66232aae2d5c511795c7e1e29364ae3b229c439571b8d6210a446c57198aca109c29a571780c2114ab8ac7292d815c4e28b88d8a9e30ce446d94f0ae2310a4a8b570f8b5216b45d14dfb8b5216c42d68dfaae1b159c6ad570b8e1a1c4433c57098482308a091c10b02455c1e19c892106995c164638872ae0709145e757018b6222d2b7fc5ad16954c4630a872926211bfe19c87310dfd32e63948cb8adfb159c6845277874249dab7dc7550e4e5b02b7cc56716fd236638d88d8adef140c5c25659acb24782b7ac56b0ace140c5bf47ef8b5a2cd20c4c88f0fde0622b79c73f08d61562b78c50319c1))) (q (ReplayFast.packedGroup 6 0x19faad5c7192b561bb437596b8b0cf1cf43c285e330cb13ac25458638e261c342ae4a91b0c62a442b38a8e993f325464f85691529618e2ba856f191d61862e681b10fe62282c2fc6230cf56176270985b8d961a9ac2cc4a70b35615e292855eb0ab0e641c983f903b65752bddc39d065e5eea958c0612ffd000604b8001000a4ac269fc72f1a7d614e32e86572331495e397925711a96146a5d84e30ab14b460ed809f02224b42026c401009a00629b1c06526c5261e050809d05ca261ac27c03d023203ec0d8982100fd61360eb8a4eb097136cb0a41458fca4a640a25849821a01b40f69388b08f028418580f0b08b1354201845aaed704640e381b0a8eb1204257947484730abc11c86a6aeb717dc0e6937aad4704b4134526383ba064c10847db807a1f6a925c1d702cd48461ff84730a6210aa69ec10709c2130405b80230951296630e86a894ab1b2437449b99372215a528c6c90d5129362da8a4c9233072c48c4a3581fa0202519c7bf00fd200e3198802945f188ca70494d8b5a5b3a1f8c33b2ed503a639c80e9242225b44a6897b0aea159c012801b145e05341f8891e945f01bc0368a2586ca069a510d263246927b61b29186929b2534c2249df874626ca4a6c60712992766386870b0b3a1dac1c8494d81d2253439e87250e92238c8f3893f283626024e5c4910d4d26e642289b2924b5b0c49249b386760de248dc34106b1246607d81fd25ea01fa408c1ab11b90dfe21f864881d31ce448c837f13c21ce4500833912da1cf4530875501d20394b5194472ad20fc451a85ef027216bca92843f14aa1ac492f437f92321cf439f870b12da03a4072891b004e0dfc52f89ff144a1d54a239569146617bc2d795250b6a10fc52886b12f6d0dfe385873f0e7a246448d89b32ebe246439f873d12360dfc40849b386fe1c0407480d70a2a106c01384450b7a288434086b32d1226ca1bfc96d0e7a03a407294472ad20fc42f781392a4a106c21f89cb067226e4517837f2d8926e62da87010e1616bcb618a590eaa5edc35a96891371272e4f696c313f1271e45c87a6923703a407289df2ad217bca92841b138e511c21f89cb2d86276248cc96d308a34f4ab485c10e7a1ce4392924b1232247c49585ad0ace58743a483b112360e64bad524ba49601bc0368025003605540d0524baad207c42e0872512bb25742d68567249534f64b6984501ca035c037806d004a006c0b9857502a6084469e58458e7225eac21c3692c6d610639e807300de14842f18562b07f16d42cd583d86820e8c1ac583b8d9253eac1cc79f065e1ba2a6ec39b29b960dea7082a72e915c8e21f95cea1cf010c873505b82ea416a284c7910a115c3eb879722820307b408048978736225a135c0f904d54f9607b93e4ac7316ccb1c4d958eaa3652b53c71d2d4d183638e860ca79b05e49e653198e2e4c62056c71901591f5604d87d4a4db071c936540b85ee502aa18c043286160d6024847907fe18e4298842ea58b19749628062b067202c3df807d000e09c2b2fc0972cbd60c60299272ae431c64b9055a98e3256a2193c32d064e03c24b8c5b912e160bebd8879aabab044498654e3a9c61d1aa72c6d529c9177e2ef9608ab070c24ac1557b87820efc07846638cc65f82855d03b1f0a05dc837509baaf6575284ac5c511a9410e02a808e9e8f3d1c84a90ab2136414c1419042b05b027405184d0b057027c05185a09f33039c7ca8f991f4960a66708da31b6a5ea457046d188da1b44486582786261ba2bbcc70b0e1a04daba9d7792ea5609630f84390c91608e3458ccc949316a452458218fe61eea339c6730e29607e2e0861095570e9c5554dc383da0f326e0cdc10b5a16c46e14da589c21452570cae11b49607631082510c955f9e0ed81c29b7f5f9c6df4db39f0a442c6d982832261606e88c8fa505064512b45c3a72d164c4ab1cc5d329d158ceb198f4b2c723cb2b9cc5192e71606619d98109b2b1d5c3ac8d94acbb1b1c35446f18de24992b13c297285d452e39f965ca1f7027c050839491170e9cb1348838b5a222c25b86f5110525868a5896121f5605e8a99169056a4012bffc0a32ffd60560f68390b0271d9437450ffa1fe45347fe82b9220d43fe87f82b3057e3fd287fcfeb056a43fa62bc3a9074e315ac08c3a706f1603e06a80e1066960369a8859eb00b03bcc02580b86060c2435458098c3a5a3c363957f0d51601e18182aeaf370364bcd579d8c3a192cbce8e1d80c219226f0ce1d0ace15ac6f0868d18194aae07592aab00b037419a57a18e2208b4bd0580383c604b40b8545b81b6516aa63c031298d60068a08f9f050e45e2bffc40b006d45b627084a89aff45b46bf856b1b1d45b62b3916caba31c5cae84d3d9a7a4094798817b20395ff661082671c315fee19782eaaff3159c55c4d3d9a7a3cfc0c0905c9a7b05d40bb8f4e882b10542544ae195c215c469e483190620d326b3d26511aa359abfbcf8522d20a1c89857f583d606822c0c84511b616041bc55f78e3a57dabf9c31104f1428685083d521155fc6277846eafdf1cbca8457e79b420e8c6b557e1874e0f62b13cce72a6e4c4a9bfc61d29f61ab411597e69f3311d47cc5139823e089269fd6e126fe542269ecd3d1a7e159c6a24d1da2721ba2568d7e115a12fd61d38d1c97cb2fcc5fe83a3180d) (q (ReplayFast.packedGroup 6 0xdc42c34a838052644455a89990e462a0c1228767159e106c5478adf0cf22b242b8842531ae141c56a4a8f8e061c1c3b487230e525b149f592e911c61acc19d91e7151e2ae4a7082a70d721b241c78ae307425622567c723150609145678adf0e520d2c37e92e8959f294c3918a830e0619e4564857115b6643457197d92ec62ae4b2e8a8e956b15ac29685313222294c01487030e46644c5698a8106965f64bb18acf156a2a34b2ec2a72cb9644ec888029322614b4298834b0cf22b9ac89c9990a5e14b4298991114a600a43838769321a643c2e085d314c629ec53997d9263653e4535571dae3a1182c88c7210e4657aac87c7010e0a64042ac4ad393321c8c565990d15a54e069c09844a63b4c74b6258d98d666362c86c76728ee4ea44aa8315272a57521a5c6150e521d1c05688e5069622dc32044fb89f603c2c85d477275225541df83c12ba92bb638f856f15d964263e38f3cb20f123cc82c1073207132ca615901890e3c12522c7210e3e29145db58ff8e421c7c5db58fd83aa293ac7dc615057963e610385dd0c21538e39594e2ac1317acb045851a72a2664380870530a203c2ac3cd7f2b0d63de38f872319c21c8463e82471c6b3884ad68e34aecb15acbb258f59bbe56b46e758f38e065ee605080a30d595d962b88e16ac9301549e855b98e421c8c9e853958e021c149ca44fb8bb213ea572c7212b7214342b7856715ce1a1457255b98e421c8c2868e250d0a5ee470b4e259c3215d456f4d158e3e1c8c5cf4ae78ace15bc5734c0b973e2bb609e8b3a94a71c8cadc4a458e421c8c5cd8567175928ee38387691329266638087052c91265687d82b68053265401489990ad62bec3908b050d0a19e4583499980521c7c5844029932a28ec34486930d2a29140148a530cf31c04381846b0cf21c142ac84f30abe07ac33f86d30a222662529c71f15da04f468a4a3f89e61562014c6890d261a5452287210e3e1c8c27e85110a0600a45dd87030e021c14235855f0cf219fc0b68a3e948b1c7c5c24a438da6575251fc6d3126928ee4ca87210e3e28ec2b58bb694771c8438f8bb70d1a28ec521846b147d290e3908b8094771c845c087050e0215642af81eb0e0614442728a3b2eca28fe390871f0e461434c3c4a3b80de1c843818701133203c433f8a52933301bc49a49958e421c0c380871f0e461c144ca8999147e388451d868d0d2e387c6e798f331e9266638187010e3e1c8c38286890d261a547128a43148a63dc6e949958e421c0c380871f0e461c144ca8c231332309c348868518163094c7bc46b31eb157c33c855903d613cc369851101e163ce39087231b9e11ac70f521180964842941c72f0eaa0ec494157d9848a5f62232c73108c963c6c3691af0dd163be0938268b1db0e8c8ef83d72da70a5cb6958eb87461d648fd542d867650b2c74d7df006d639ea6298e59496166ac6cc2472c8d635ec6b856b31b1638ea8b908eb1c31b6433c5765aeca19e2c61d8c32a0d637e18895feb1bb1b3c39d846b0cf1636e1229646ae8316f4ba058d98a822b6aac1c4f32b05635e2b5851915b5635639e85ed0f1160561d8872b0d1a246c843931aa24f079cc0a50f58e761b6433d4f5b8a42105248dc2671235196e87a865b1eb543d687a82870506442287ad0f5051a449ac69c33d069d634603280fd319f0bbc9c84321b12e0a3419057638e4e1accbb158cd8e4616d43b658cb8b8a59aac64c04301ee029c35a8f3ca537045c0e4929ab18f16cc0de52dd8a32541c96e85409137159c44d58c593fa16e4c61c05f0a8163061d8834106ed62fe1538393071e1c4409982690d5962f6311965cb177130402b80bcb173049c095859cb16f1b1ca5958b581420c3caea4dbda30619648944d7785fa09ca69bcdbd1aee0ec469b52db89ba4b6ab28c041080212bcb2898b381ea0202c58c73104ce60f2421d1df0746210ac57c4250f4d58b6b1695c6b15b0444308504b8cb2197482558ab80460232688cfbb1f623ef426e821d07fe11cc9624c4388e614c45bd4bcd98722f7c1238bcc94af09041218d1093c7278c65b824118b9278e1228243188526f652b89bd048e278a49ac93501e1625e01f9896b1530a4c04258a7807e01fab1dd63b030e05ec83758a5850e60cac51c03b014d628630e980b27154b76092805f25b9627e2759604b13b15fc0de589b881e1142927c237249d0c869a7832087bb0f74a2f505183964142c4cc35502c93d1e93e8f46b12f0a3403e5893b1261efac4ac28b0cb21e92c49c8930af1624601d807eb113007cc44588f86820de2c46c1e70375622e4158900a60f191c9834815843e0acc40a588980661142977cfb91f523eac7d892ef1f6535c601a80331ae1621e0ba8fb6b10b0bbc1924045808a02a2c41c0530c92096ac40c1dd042d61fe5a58b0304ce2ebac3ec23106164afac3dc05102a561e67198e1f0ace38f2c3bc48b011961d632b9613101e232434c425fa99a1174008c011002e097ac39cb77176607e453d571dae3a1b02c38c4a1298961be2d985d70b3961b6189827caec316d47b35647aec21bb4b235761aec21d1a9f5c72927d561ae07e9645010161a6189959c98571c74615539980c24e6412e4c85990a2f0a983c06104b93216b218c890d1a1a4c34b8c87190a31cc235873f0c36573cb478443260e) (ReplayFast.packedGroup 6 0x2be2794c5ef1eaa03c26aecf2b1aba3ccc143902e9cf704cc0dd4d5d9ea60a24794465b8cb63d7c73d8d5ca86314c42398ac8a7d718e46e74bf587522fd27afc65b051e0a441428f5ea72b1ad4165535bb01631ce36686e88f931ac463947c5823e1f243e287cb0fce1fc43ff92b926b606ba99ec0550119494e0858090a1e3547c226458d89861634c4f502b8a325aca4d3d5c1134d386605180a1013e0e4c1cb876b0e2616824d3ce19134e25d27cec5bd088a60b27cdd62d28353e0e21f94849eab038c06f80a3013e60327a9c28b052640aa77dc39921f53a3e95f867a9d0f00ec34e98b311921f0a331c33b0cc539ee1458293052243c24a1c4d51285398e32c8f9c9c33590c4bf4d5f9f5e18e47dd4d5d9eaa3d4a68ac6e50cf92f1e050809f178d33f6050809f07360e4a5e3c39907252f1639d862331c12bb629085a295c700d4019834895bf16f42228f9b2a092b565af85ad16b52b4e0198527298a62342cd4acf87360b4c183839503ca03c255ccb9f0b5a2ec255ac75d15531a4cc6d4aa78b5a2e6a552cb5d0b522d6a550cb5d0b4e2d7a54fc03703725dda54bc5af16bd294e30e8033054e0d1ca709433246613b40dc84a8948b0a9c1cd889714870ba408280b6947f188412895049373178c9f84951874e5efcbf048e1874e26e4bf04683a67a2382101c20319f9199e38387690142027487d82e705750fb6278939a86e308a4a2a4203885233c2056c7070ed200b4050801d013a43ec4a882ba805300a47778683040602b49ca83ec815b080c056819d06e2199c0b980290e3e395c7438ee3007a03f403f87b9258e63f477d83e106c90dc63338683040602b401487030e021d8438f87230e0a11c40138ce1272a157c2ae84ef06e2067472b84811e0a0444c79920714861ba49b8867a86e304e43b481a502124e34448808d1d4e007402a8ee90a6258c41b849198e5650e4b7048c586ca3bba341c66704061c0438286090ab919e626294c28ccf080c056819300523bba101c0290e421c8c3338531040614347828507089913ee5ec8d070486313a101c2030cce1c7c59a856716750d765e3973b1939080e10180ad027213ec0d08a3b0e3e06a41b2866700de00a43b3876106ba19e42b586830c22642c46285c1074225dc2868b868d071a0c5228245160519e638f867931fd1a0e38f85f10ace291433cc24516110d7609c81a102da0ce451d871f03520d9409f853100de05640b98707123217c42b285672b7a2914b2b883b06ba1bb439787310c822efc5dd88bf1f0620dcb43931324822d921aec71f16120f4c39087030e021da43b0870506b60d741d0826104ce0fe433c86831775246619c8139034205640d48a3f0e562464ad88b0306b60e844624a3f867228ec38f836500de05643b3876117621844c8588c50b822a7c5df4919827206840b683390e3e06a41b283d3147604fc037815902e61c8438187010ed21d84382856b0e5656c41ad835d0742098413383f9118a19e45d78a530d07095c2358683147e0c9a101c667015a13ec0148202918b1d843b4871f06ca0fe40b68a3b00de1d9c30885d924a119e67238e8f12323aa2101c71f040617c4462434b8df60d32101c13903521c7c1b281a107a604fc0b987670ec20d2c30885531d42395c78480fb08f601fc97a8202869714b429887210e3e1c8c5708d5b1abe0d2c33c8d5c918b5b445a846678e462d1c01480ad027213ec0d481a1152e199c03781590e061c0438387690e3e1c8c38283651476231467e816d0ab21cac2e0874711c6479c41c8aa1154a33fc93d83b12c02331435c839112461a9a552c7610ed20fe43808a9d0f0d2a86391871f19fa1cac1d0897706b633fc1a083bd198923164628d14953b0c249c548c5867202b409c84fb03421c7c0d4836500520564395874711ca238c417883906b60e84b7097bb06e32314390872306e22f12462c7210e465c22333ca97015a04e427d81a100de05640d480290e421da43b0871f0e46116454e816d06ca28ec5508e1b1c2e33dc6a7872b0672199c23695b106b60e8492946679c325ff430a866706ba1ed44624aa19d4217dc78b4a9f8742495a54ec0ad027213ec2a981a095330fe41b24a97815a04e427d81a10ec21d9c30885f10aa613ec056817300523a8472b8f09007a03ec23d8a8fb12601fa27dc02909f614c49028f04950712242af4a538e3e56f45d8856b16fd13ee0148ea109f602b40148a53032a3bba529c0ad02e600a438087050abe1574245938d1cc63a1c07b810d1bc6045c255943091231c84029825b0456095c3b4938d241e0b9a2c3c86b112113ee01485f10b0e3a8408680ad02e613ec9cb938d011a3a9c72d8039032a03dc94d8e7a8b0f17c4056802900923a8427d938d02e63bbc731819501ee4a6c74344fb815a05cc01484710af23bbc4488195258e416c7434371848a3242056c029015a060c75080ad00520dc42b789990aea294c3b48a83277e4ff408480910b0e2a3c9ca84fb041e03bc54b832705d52a5e3908920951f1c843918e171842091467b4a83805202b40c28e568b0f4ff4757437195da3452056c0ad0e3e29e2056ca5300521c8438387690e3e1c8c5418a9d154e245c5518aa10a6214b4297856b321a2a64554990f0e4e17042e98a9f0cf22a9498d8977015a2394a7c8899152e))))) (q (q (q (ReplayFast.packedGroup 6 0x137423057058caa3eec6af84752a7a5c1434c58e181060a2c1488fb131bf46e47d7481b85f6206ac6dc40308023ef47dd98d789124cf27bdc0991ef562ce7d998a7aa763eaac49c12d2b150986086826108e24e5a130c26101fe3eb4bc2d38f1f6d09867e282ff09ba1974bb3961b119e1b14413825f064a0eb41308fb8aecf0a247e2561b8cba137497192f908ba005c031510581fe073488255f180da0434a57d44d25f7269c7e2469b8d363eccaf888048d3713bc0f6806d2ab604247d681c9295d09861d086570512269c17894350d7e137426f84d90ede3ef47e18fbf03da098400382231f660c34c248f1901021f0441592fb079d098620886570d720a24178826104e21a6c78c92012be7188cbe7469b901e232434d927b1216217497c8827064a0f6440792b711921ee434d98a9030e5872882c65705120bc44d1800f2be5268e178806913451f3632b91050f9952fe7d485531f854416001800f220952be2a98fa8a6df3ea4ab8936ea883510413854ad80ee3eda9fdcfc108f23f129e0cfb726d306547a2cf19133f11ec7e0407780ee3eb49dc8193025a3eac0e981d11f863ee41f093fb2f96176c1094077838e07340e58fab1f863ee4c018173032a154c78c8fc11f7a11ec03b92e325e6586a03bc54d0aaa3964413807731be3ec203bc553133e3ecc7de9803032a3c647e0847b02e601dc7e393dd07a60f7c7da8287064901de03b94a7001252b203bc4dd0cba088c04c82ff00de01a472c92c508ba0a1c141886d25c621d47da8faf0f8601dc972936902e6064ca57807f1f5a3eec01c81c7039a072c7d58fc31f72027c09685550a9a0f7c90f94bf278200da03bc0fb00ee3eb47a2811527714da6c018fab038e4da47d655619f8a0a147d794631f6d54de0ca8fb6aa0319741ff84dd08c5092e10f82b304964cdca8089b2a6974a849a595609b77339ca9b97669597582407845738ae62b2cbc285770ae22b6a53aca7114ea159c53c4d9d851e4f1a645c6b30d62322a6cbc5190ab936462b785751c2d35a66c885691b2d34de1ea90c69a530a4c146911898e334dc6cf83a31ad131866b28dbb0746367262ccc591a6a0ec46ba4c5987520e9c6934c579a6e0ea41d38d28958f2b1c62c8c61076231c2563cc5718be0e8c6354ac18a96154493e4ab195562b045634aab95562ac2c06d0d51e9605fc82b4dbf95a236fa698d1e11ac934865688d31074e34941d48d209a6334c42b38d739a660ec46b957fd995632842b38c96a03305fc0c28187203148ce33a986c993f0e6c9194a919522327abdfc54f2f03155c38a56b382da0692532ca65163204f458655a58f226352765c373053d093607f93c682d309340b48723065e5acc76595a4ae770ffca9e55a5865e1c7caa6c3651cda00a4aa65401ae763bb2765c05102a93a3e02898769cbf3aac0148e68849b0934197871f06c9396e3f292cd0535093672d832f049a397c109850d1d1d397e1268e5f013a0cc4194832f1d964e6c0ee94009d971c8c0b48e5f27aa01d40d24e8f8e421c8c2838eef089a5694774424d9cbe05a4391832f049a5e94bc082d380523bb2126ce5b1d1e05cc74b80fb1cb6397c1698ecb043e00fc19882b100fa1eec400824d2ffa5efc2658ee8affb530c77497bf8c723bbaadcc1c902c93a3e1488eee9cbf1c7c391832f1cbe05cc1b681512b71397e747871f065e0ac41b288f71cbd5a5e0308454ab6b03d4ada55b9af0206147764e5b9cb60b3cadc4e5baf7e396c747832f2d2e05cc15888f6ad2f1c7cb4b57d58d262beabdfc2d32b731c0c37286a8a8eb017c0aa53d580ae0552744c04128e91f3617f828b0f9905a638f832f06ca56e400f802500560cc474492ad02d203d472f84f9016d05a60b481251d0256e419783310e4245dc7538e89004a00ac95694011d2e05ec08a93d52fa9500627f82149d1305a43918e8902e60542744c0ed2b7200940158329006205a4092872122ee3a9c0938e892f7e527c74b80fb1d020454a0097d4af7f3a0477392bf1d760a0c10e83f282d35efc38f832f02d20db439091771d4e5e0439087232bd6299c1228a62af7f56e4197871f02d20db4bc0833102ee060474094831d2d05a6adc80750e0e1c7c382832f2f7e05a409b81db06ca067abdfc3292f7d5f5674798a6af7f009401587010e0a23c49c5816b0ac5553638f954caf031c7c1b68e6cae7700a47364c35848a30d2adcc331003e5cec19795b90652007c046802500561c04382848b09fa03c40b4855eae770cbcb5957099caa00a472156b38e3e0d9472655b9a56a5c22747c32f2d663a3c38f8365118a3bac774847d240a3932747d6b308e21c0c380871f06520cbc37283651dd256e490380211d1d5ace19796b309062312b59c32f118a1c7c197847506ca3bacb598e4cae131c7c1b68e4c918b1c7c46256b388e20cc40468769271a224417480230e061c04372948730fa19eab39c05b2b71597617d86c2ac633d5c886913505063e227abd63105160a147ab5631a1e60a447b0562db0fa62f2919d23303ca0e3a103c2070c2156c6bea9780955b079c2c781be95572aac556556b8f2e55aaa82d673167953e6bd08256a05f041c2668de29ebb0a141458f5c9ebf3cac5314f538e221a8451c48898a2e22242c24d25874e0ea46924f338b5a2bfa795cb0303f2) (ReplayFast.packedGroup 6 0x203c464c8750cf63f140038f1901d63ec406c9205011a232401183f29193001c78c82311f6a21d433d920f11923f147dd8d5f08fe1a6233dcfc5000e3c640758fb108e2122c2468fbd1f76196483e42319f8a001c78c81231f5a03ac7d881c505120bc407f823108e2122c2468fbd1f7619641ff825f282e64c21f9c6510cb248047de423181d63ec47e28289000e3c6406c9205272e3eec6af864f181e11fc7e041efa44a0582003cfc501d63ec4145867b01f63eb40ee81db03be3ea47d58fb906aa48740f783f30fd6489400392950f7e08c43288d768cf73b2c0758fb10516071433d8fbd0cb211f412f82fd1f7242e495c929f010919ee90e867aa173077c0f48fad02f63ea233dc67b1f7e026c7658fc101d63ec414590b91f86121404287b925e64b1ca9992b91f7119ee0758fb105163b2c0e2867b08e2121c7dd8041326a3f1cc9982f1325964ce90e80eb1f6201a40e292c3012e3eac0f181e5326564d614582ff0f9919ee20880eb1f620a2c076845724561944c9a8fbb0082120c04087b9256e20147d986230d4619eac9ac457097a5e6c4fe862321e13b2e0758fb105160314c9a8fc721723f0c26d84d71f7a3efc76584710d8e115a765d9351f8e031476587b9243a021285cc0eb1f6207140f581ed03c23ea485c8fb8b26b031406880eb1f62071426f8fc303d607b4c99d36f1f7164c606880eb1f62196426d82731f8607ac0f68fa932330d547dc4ecba58e4bfc06280eb1f620714c8c8fb91d963f0c0f581e11f5242e685c8facb233077c0f481e51f5a3ea4aa981609d97031406880eb1f62071426b8fbf26de078c7d586a31f66088c765590b81fe03f47d681231e314ae60e281e903ca64cc7d4427785ea0c9211ac0fd312d08c6041848308fa3eec9038fbc83df07740ed8fa925723eaa075c0eb32163c62075d21d046207bc0ee8fad01f601940f58fc303d23ee411a81c501d601f43e092f310564afcc3e82291f663ebc83c99131f6a137c3728fc6846303ac01f98de83df642c7d481ef046108ce2428fc4846303ac95f8fad03be3ee40ed8fab046a08cc11899311f6507be78c823501f605ec13b82291f5e00fc03e87b9258e07bc0e29918b267554c978590b846a03ac95f987d04663eccc8581ed03ce3ee47d59931872e0dcc57b590b81d64afc06c8021256a61dc0b68560aa6f54dc95a423581d64afc01080d93216023424580eb257e08a47d782351f8a0a3cc965919a5e20794aa9423581d64afc11a890d04f9642e7e299191e315fae0f497eab0db3ebc1488fc4a9832294438521da43a3eb40ee9570a43b061c7e041ef9f8a3c640759931243a07bc7e38f1901f63ee40e280eb00ca4a1c7d7803f30da4afcc3e807d0cea086c7d987b925e63ef417c991325fe136c7e181e71d963eaa90ec1ef1f8e03ac7da83219e320a4c7dc83d505e603ec8dc8faf007e0c841598fb30a1e09fc7de86510d4653047df41ef9e3203ec7dc80eb03de3ed41498901104e46e497998971f5d07be78c80fb03de3eac0f3990b01d64874c98c29131bd48767e184df250e3ebc90e992fb0fa02647d9592d8dca3ed20f7d90b038a3c6404b81ef1f7a195426e847d0f56646613b829104523eba0f7c1f102b206ac0f78e59158209dac85c0eb05f63ecc11892bea7d301cc4d380f12ab60bb418883071f663ec47da822327d209c44078853286961d627e9370ae0b0bbc0898fb4a54361f47d952139f760ffcb8241239f6e484c0108fc5240a4e3c6af819d254261f4091827b2f1664321f6c31307d9506624598ab24014a867d88fc502124a847e394191f6a642c91e8091256a3ebc2388055050a61d2a0cd90b28323ef47e28289021202449fe847109123ebcc3acd5f30e94a867d88fc502121b947da94191f7a4a84c85809127fa12246af864f32195066c858fc505123f049028fbb07fe11e432c82f127fa3ebc10e9418af0b11c4241846f08123eea950c4f1021201b405095d7061e3ee4078939b05fa076c7d48fab06aa4a843f592952f0a0874c8c826ea7d3269c32c86571f7a4fa47e35785af0a3eba13ac1d500ce0d5498792e525964be40098274a61f0034007930e8f5f1944238846b1f7a01ac3d7592bb24e0802c94d929021a3c62c94c6751f7a3f14079803f08fa0a4404087c1022620ac7da82ef05660c8ac93c17302f605c47d453d985de0acc19093d9266d64964cf8460b243121407e87b93152061ca33c1111f594b1623880f3022204347d68f191f823f140c398a8a377519c7db424b85fe043496291bb1f7a138c12599213247195c7e2424b80da201c40592cd100248940b292f106aa001408f95531f72027c9cb81e52ab63ebc0788fb3060e092c7da5921ac264e5c7d7591f802a005c97887e904e146ee962810d05fe197426e991d2b2e54042318fbf1f760ff427084bd00aa46eac8ec87110e6489494a92f13237004c13852c588e2122c2468fbd1f760ffc26e9501258a21c400993deb13301b47d481c925f648147dd991b09163f147de8561051254047da887128866262c8dc10d272e3ebcc8cc2851f89626691298991f71645e036810b01e164560e582f31165644e04c82f925c964460c98fb6a6f30bc417b8fb526f23ecac87c6591f8961de086802130ed64367d98faf1f6a0b94159828f1791642e0ce8fb6b1ff)) (q (ReplayFast.packedGroup 6 0x3ec40968fab060e3ee41818fb306e604bc1cb86b9247e1e2c7e18fc50ee2195c6cf4781825a3eac12f866d1f6a0c1c7dc83031f660dcc1828fb104464ae4980466d826204bc0188e590f023ec43368fbd0cde09ea336c7811f62642c3eb8f19185a04b47d5812f02624ae4018866d04f530b61498fc48faf097c06d801f2a6d1e06bb3990b09ea097c0968fab012e4ae43c08fc309be1f5c78c992302463eb4034990b24e220ac7bd8fb3061a24047dc47d789ea1f5c51ccfc510f712147e047d7b26a3f123c0c67700d2642c27a825f025a3eac04b92b924e220ac94a87811f721f5c78c812312023eb23ebc4f500d204b47d5809725724b942a98fbd133e586a3c0c30d1f66088c03192c489eb097c07780db025a3eac95c8025005603040e981c703a23f0c7d68fb9289a048ca4f83111f8e3c647da8fb1050e154c7de899f25b5097e0158025000e1f5c07894670f023f1c33b812d1f56071c3398fb10f023f1cc9186731f624ae40158025000e1f5c07880f309ea3ef412f8fbf147204c40978e591ef63ecc352978089eb1e047e38a390056009400387d701e203cc3398fb1025a3eac04b92b90cba13740888fad038e5334b12425f8f023f1c51c802b004a001c3eb80f101e619cc7d8812d1f564ae426c84f51f7a197412f44f589ea1dbc3c08fc709b200ac01280070fae03c407986731f6201a40968fab012e04bc95c923f1f86074c61644f58f023f1c26c802b004a001c3eb80f101e613d47dc86731f6201a40968fab012e04bc95c811510f63ef491f83d11f860dbc0e992b3295521ee3c08fc70ce63ec432e94168f03001c27a8fb9025a04c40978e590f0221ec7a9871490f71e043eb8e59000e04b4097813109ea3ee443d8fbf147200ac01280f101e63eac95c811507a20f3c1b783d324a23ed419288250fe652ac2aa8fc290f71a7c351887b0e29505e51c802b004a001c3eb80f101e619cc7d8812d1f564ae426a825f84be071ca33425fa7f6097a3c0c02b004a001c3eb80f101e613d47dc86731f6201a40968fab012e04c409792b91cb21dbc3c087830e2a3f0c0e9869f1f7e135c616c583272222942e84a3980561f5c3398fb111ff3d147e2487b8f0228e23ebc7d701ba13d47dc86731f6204b409888fd09ca13842d1887b1f5613847df84e51f86160c2718fc70cfa3ec42718fbd0cba30b243dc0eb1e3251ac7db47d789a64ae4a5684d30ce63ec4034812d1f56025c95c92710fae229c43d88ff1f8e505c2749462a82f04b47d580972572134c3398fb100d21f5c43d88ff1f7e3f1c2698097257201a43eb887b24e2229ca0b85831f8613bca31cfbd0cba1b02a0bc4d3092e100c2718fbc91ff134c27884f309da3ef47e18fbf0b0623fa9bcc80726034b3414f4f45800e0a241458fb5322e3c6227ac4f51e8a23f40968fab0ce63ec4097813126f201a472c85550e2a1a849804f4589ea23f40968fab012e4ae40e886731f6201a4097813126f21f5c43d8f45257a045472c8fc3282e3efc2c194ab06e63ecc3508715092e100c2ab8fbca82f3eac03486a326034c047d953799cb24de47e184db09ae3ef47df93b38d3e5e029bcce590aa63ef49bc84d51f7d4de634f85550e294b162a98fbc9e8b00cc097813109ea1efc0968fab03a2025c95c86731f6201a447e93910056009400384d301e23d147e1882902224e2c0868fad1f6a4ecc78c4f459cb2136c7de8113291a582c9628fb491fb0094015800701e64c3227ac12d1f5619cc7d880250056001c7e384f501e603c427184e509c23ef47e18fbf0b06565ca6088fc89eb3f1c0968fab03a219cc7d88069012e4ae49bc867727224b9445292e302d613d47de9501294e3eec23890431e8913d60968fab0066009401580070aa63f0c47e857f0b063efca4384f524194de639f8131025e39643d5c6230e2919de097812d09be13747e1923f1f7919be33786770e2919b672c866d1f8e137432880971f8a11f4a5687aaa5734ae4176867380624afa336c66d0ce54ae60128fb1256b0bfc7e3800709ce4de290ec7810d421c52909c7850e121a9a03bc0cd00ed28d61438a34a17313c4003830925f6645a36ac31500da001c08583df25f60f3c36a80f0a0970c249864f3b81f6061c03f4ecb91a23eda6bbcfc1021a13940b28fbd02463eb403680071f8a269c23c80f11aee3ed407f8ecb2be20c4c1878fb91f623ecc1ea824b0cb2201497c882731093b2e7da8fc5021a3ef47e39205272e3ebc14792129aef01b4272810d000e3f144d380f11f7a4dc41848fb1209619f41258c1082cb059408698aa82cb13bcbf881651aee3ec2464c00705da0bd44644d779f8a269c0368007021a48149cb984726e25e2c6af990c9193645c7da467b86aa3cec6bb424b850a0a247d7920f1f6905960918fad09de154c7d481c92fe219440368007021a092c7e395f11f8a3ee44d3835501e2059418787eb1f660fce94a8fe28497048c7d68fa903926264125423182fa3f02075c28b1f89001e0758fb101b2001c78c81231f5a3f141188fb507e60a147db8faf272e518c7e0867b1f5221c49128eca87e7001c78c81231f5a3f0446487ed07e63ea4765c17d01d63ec4adc92b932310fce1188fb5000e3c647db8ecb1f8a03ac7d880d903d2518c0ca8fb91f5e4ad417e821d00460fcc1384ecb9f82) (q (ReplayFast.packedGroup 6 0x2fc7e180eb00c63ea4012802b000e52ec2728fad01e207240868f1902f602fc7e181651f5601ec7de80631f524ae408a92a70fa2026c23b8fbf1f76165c8fe40eb804a00ac00380f3271102fe05f8fb100c601ec2e081651f5604d4018891504f502fe0318fa901d60d5405f8fb881d708c47da807b1f7a0f847e3865d09ea018c7d481d7257204540b1930f259502fe05f8fad04623ed403d8fbd07c23f1c32e84f50b8205947d580631f524ae408a801f004a00ac0038fb707be54ec1e78fb30e6a026407580f301f603c478c84fd011903ae0eb97b3254d02fe1188fb500f63ef41f08fc70cba13d40318fa902ca3eac95c800701d6026405f8fb304ea3ee47db83df07160f1a075c2311f6a01ec7de83e11f8e197427a80631f52001c075852502c60d548dd8fb889eb018c7d4811506060c1c7d98fb906aa13d492540eb87c23f1c1188fb500c63ea408a836f01d60c1c7dc835526be4eb492540eb82463c641188fb5021e01ec7de83e11f8e19740318fa903ae05947d592b9004a001c292816306aa4b447dc8fb71f7e0f7c07588fb041e05ccc8e452580f63ef41f08fc70cba08c47da80631f52075c95c8115000e09d49538fb91f6e05cc1ef948a87c308c47da80631f52075c95c8115000e0c2447e866b254e4b2c1f0817306aa3eb47dc83e529150f861188fb5061223f40318fa903ae4ae408a92a7259605ecc4383551e321b547dc423180c63ea40eb92b9022a642c1f08f1902463eb42928fc70cd608c4953466b8132026c7d986a31f7d1496c8580631f52075c03d8fbd2572118e32e976700210f86c8580631f52075c03d8fbd25720a1c12fd90f00235334008846282cb018c0d5977900f6615a0b1c07b1f7a018c7d48115004a00ac00380f301e213942708fc329723efa0aec40308c501ee0b28f1904be19440b180631f524ae4012802b00f63ec41aa8fb91f6e149406081d70392073c0ae8fc31f5a3eac27783e12a76527c7d98fb504460a1c13892b70f72213a292c07b1f6200ac0318fa902c60d547dc92b904be194433981651e321494003866b11e23ed2335c0631f52058c7db83551f72059478c825f0ca24ae408a990b050e19ac1f08fad02f64f7cc19466b84be19b43358671257219cc32881651e32018c7d4816306aa3ee42928033003e00940158031000e3964453466da572642c339825f0ca2059478c82871ef63ecc0318fa902c60d547dc8fc7134619b404b83d3314d19b6c8589a3064a003c95488268a4b0c1c1868fb51f66642c1438f7a80f7059478c867302c6018c7d4806700624c84c3e92bf1f8a3ed47d9831132160a4c7dc81d500f6567c1d1882b3109059612f846b0cda018c019801f02ca023406e922b0a4a1572339ca330ce63ee2519c25f02c6018c7d483552c5a3ec2339c6731e32134c12f8025000e04343ebd55b317919b6031866d1f5119ce03186732ae21f5a453d667078d19ce269802b0062001c33980db1f8a0a4c1458fb526e23ec2339d2bf0ce51f5e3eb80c5109f28e404247d7819e018c7d48115274119de0318fa9004a00ac003884e84bf018c7d481150066138c237848b1e3255c412f80cf018a4bc494f867684bf00cc271846f09163c642438fbb0082018cab88fc508e23ea408a80250056001c3eb8fc303ae4bc412f922501e603f43df80f11f6a020c182828b1f611f5e271816300c63ea4012802b000e1f5c7da884fa886044c7dc937106aa3ec23ebc03309c611bc2458f191f8a018c7d480250056001cc85829304be07240ea8fad1f720444a2693e91f8d19ce0758fb084bf00cc271846f08e2018c7d492b9022a097c97892a7244a000c519425f80c655c20b1c4e3003e19cc0b1969d1e31058e12f8fb53216018c7e0957102c648943df8fc5090a62a23c0c12302ca05f47d6467380c611c433992250f7e122c78c825f1f6a55c4c8598a91f8919de24395711f8a4b647dd467380c63ea433981c91f5a048c78c816380c63ea408a957102c519ce0318fa9022a059a336c12304623eb212fc0631f520454019825f06120c1418383031f8e3ec47dc8fb30cda3f1432b8fe3252a122c3f58f192ae2526a336c46f0ca2529427ac7e91fc5097e015800711e101ee03d8fb504be3ec4182867284bf018c7d483550446075495c81152592205c14f407b80f63eac09a81331cb2097c7d8866f0261097e0318fa903aa4ae408a822306aa4b2440b884f266e0ed418d937d10164894a52407b80c60e8414b81ab00f63ec4bb392ee80f74ae40318fa903aa019c14b81ab00f6567c453803128aa3f1c09886510d8104c6018827a80f700c4a2a8fc709be3f0c3548711247d018e95c81151cb204b409781311f56025c12f84f500c63f1c1848315061e0c4c7da8fb91f663ec4c85837300d201ec7de85531f864ecc7df94ab09ae4aca03dc25f00c63f1c1898fb100f60c3c7d982232572007c06d83091f6a19b4c8782708cdb0a1ca9b8f1880f7097c0318fc706263ec40968fab062a3ee41878fb306e6088c95c937880c7097c3368fb506060c147d98fb10f02201c0318651100a55840758f1880c71e04403825f0cda3ed41828fb100d204b47d583071f720c0c7d98373044604bc1cb84f5012e4ae433b87cf0fae3ef432e80632ac23edc78c80fb00f63eb40c98abc8faf097c3368fb5060a) (ReplayFast.packedGroup 6 0xc3c18a8fb31f72098440243b583863f1c7e289a700da001c189810d261909ce0868272850b014c9a2427383863f1c85c8fb509e23f144d381231f5a01b400380f105da0c4c18783151f623ecc7dc82890446092c328827104c34be4413890083873f140e186510caa3ef4125c10d2831070e7e281c3240a3f041da8fb104963ebc1428d108497070c7de84dd1f8a48147dd847507fe1174439929504960ed47d882ff04e604344d3806d000e09847da84971f662014ab08fa906aa3ee418384fd01e109ce0868fc500da001c1398fe305123ecc7da849789fa4dd21dac3b504fe3ecc7e291af227a3ed41728faf051e0acc5e543b583863f1435c89a700da004433e83b500a608a401b862512190ed635c81c30cfa092c902810d00da001cbc583b509fa611a209c2f525c90ed67e292051abe092c08689a7000e61d4c86424b9f8a070c7de92051f7611d47e084dd07fe117443888a5021a048c7d6809102e635dc7e181cd0bee173c3b88fb91f6e51ac2b041c389c63f144d3806d0022070c1258fb505120a3c7d88faf00a608a401b84090826620a125c1c31f8a269c003810b26e23ec4245824a83873f144d3800703863ec41da8fb502164dc21dac1c31f6261dc1da8fc3021a122c04881731aed0ed67e289a71192048c7d683b525823ee21dac4df0ee2240436288771045070e7e289a71192048c7d681c31f86073424b8fb909ea3ed4c8583b5120113d60e18fc3092e3ee43b884df1f8a269c464806d000e042c9ba8fb3100a203c42986c4892f137c7e289a702463eb400391051f6a0c1cc8b41c39f8a269c46481231f5a070c06781cb0d363ee20e1cfc5134e23240e18fb532160ed427a8fa91f82122c3c043b580d23f144d3806d0022209c41192f9299609c4b098fbf04363ebc2088053006d070e7e289a7119201b4003810b26ea645c7d983071f72070c1aa8fb71f52065411841c3900a202c428880710f2042c0088007076a125c48281c3076d125e4028807259a088c1d3829e876b00440038809076a070e7d5836f038615fc2cb8fbf09b2636c24b44f582463eb400889011f723edc0ca930487e7001c9b943e38f724bfc1f18fb901b656747d787c1105609fc7d9811120f23eb21f1c0db2b3a3ebc079800704f209fc10d93d91f650f86143990b0022001c979808502e605c4ab843ad9f5207549b7432181f60c847d64167aae23ea44d3990b1f6a001c03a81b311e23ef423e80c50182030c0b38fc3271613940388fb11e8a1964c8f991d08b9059eab88fa9134e642c7da800700ea06cc4788fbd08fa03141d6816708c201c432c8fb0875b11f44388875244a1f0c20e800531c106ce78c80fb1f5a06cc190d91104630044003817083673ea4ab8990b1f6a0c147d883071f720a2c1848fc70cae030433d4167800e03cc4d3990b1f6a412c7e388f101e23ef4270816308063efa0b2c86b3089058e23e953c826b001c03898471f661f0441587b910ee01944d380f126e20c4c1888fb51f8e3ee4c85829309b2532c13b83ad2cb904c60e6959281d717dc1ea8200817f001c7e289a700e6137c7e3807b1f6a135c7df80c5090e3eec020847101021efc3ff87b9019e3f04aea8fad030e17dc35182011f660f4c1ea940b1f7101ee089904a80c73eb478c807b00c664b203dd2fb000e2a7403d406380c605ec06280cf0022001c03880731f623ef4474828709aa009c7dc8fbf010a4f743c187bf07a609a41e887ff2aa63eac1b7992b0be202fa03dcfad1e323ed403d8fb101d63c64031817b06423f12075cfad1e3201ec7d880631cb21e0c075813112463efc26a8fbd0cea2b0413c4131800e1e0c03195531f5602fc1b783d081d7001ca68407b80c6001c4748fb71f721e0c9ee83d107c60dbc03d95531f56534405fc0cf202a15fc0d9816080f7001c72c94d1202a163caf1406386260c547d888e91f7100460038e590056009401980631f5201ec7de81651f5604cc09a801109a6137426d84d51f8e3f0c7df859709521a7c38a877f2406248c7d684f70a023f041898309062a05f47d88fb51f7235dc4748f18802305947d580631f524ae408a80250056001c05f8fc302c600447e3866b09e603c408893a5021a3eb47da8f1902f60892008c0bf1f86058c0b28fab004a00449d28fb4802301ec7de81311f62197405f8fc302c603ac0318fa925720094015976700220724a5d8fac82c704c47d8807b1f7a018c7d492b902c6059c1188fc70cba09d47dc8307061a3ed47d99767100a203c43a95972a023efc8fe8fba82cf03bc0988fb1017e3f0c03d8fbd00c63ea408a80c132163ed433b83090606059c7e38fb30fd619741f9423182623ec40318fa92572045418a830f1f723ecc0ea83552705058e0988fb1017e3f0c0b28fab00c63ea495c81150b2e3efc04d816304623f1c18a8fb903aa4db2118c1651f5602fc7e185971f7e15fc0988fb100f63ef432e959a82c703bc05f8fc300c63ea408a80c132163ed433b81670fca21e4118413187c23eb40918f19026219440318fa900ce058c1828fb532164ae41858fb301320c447dc81d525ca4b8c03d99251f790f860b1813106163ecc04c92b9060a3ed4c8580631f52019c1888fb903aa4b943f38115003e4a9c0b081731e321ebc047423182ca3eac03d8fbd0afe165ca2c8fbe82c7)))) (q (q (ReplayFast.packedGroup 6 0x35447f407780ee3ed405fc113001101de0918f19185a002407981231e32019400b8fa91f72075403b92e525f21f9c05f8fb106aa059400994a4817f048c78c80bf026b00fc7d782290012036c95f40bf802e3ea47dc81d502463c64032800901e601dc0088007017e4b0a075c1231e32010407540779f72005c7d4800901b60264001800f1f6601dc7d7822b026a03ac3dc92b702ca46e47d8416586aa09ba09ac00901b6048c78c8287257e3ec2075c00901e6048c78c8011000e01f405fc11102cd01de00b8fa91f72048c78c828d325e3ec41aa898c802f0024089800902463c647da8fc1002e64847e240179f82048c78c823302463c647da80771f620f843fe889f002e3ef42a98fc31f823ed403b8fb105e2048c78c8287001203cc06d806502223eb40c381cd0bee04c41008fbf07a60f547dc97cb0ede173c26f80bf1f8e1b6422b40179f6a01dc7d882f102463c6414380eb0f7221ac95b93fb321e09c400b845e81d7048c78c8fb500ee3ec4143800901e60044003817102e64f0404240778022001c0b8800901b6396403b8fbd0a9e155caff407782e63ed400480f301b6048c78c80770f72625cc6f407782e63ed400480f301b6048c78c886b1f6e4da48dc98451f5e3efc146989707c6194423084dd1f8e64a43518fb2801303ac0048fbd00e6059403b8fb105e2048c78c82873216019400384e3026a3f144d380f1061e3ecc04c81c325ca3dec9798651296a481c7dd41c3826a00247de807309c6001c7e289a701e20c540e141359f8a04d47df809b1f8e00247de84e301d6059403b8fb105e2048c78c828732160194003865727d23ee40e187d5299649bc1d4882304ed070e7dc81d503b252fa09acfc701d600247de816500ee3ec417881231e320a1cc8581351f72070c22b84711f8a0eb43e6855303b23f0a0e1c65100ee00247de81651f8e04d47dc80eb1f620bc40918f19050e642c13a8fa90aa63f047e181d91f8a12143e6413580123ef427180eb02463c640b280771f620a1c00393e91f8903ae0048fbd00e6059403b8fb105e2048c78c82873216001c26980eb075a55c47dc955b1f6604d40e18fc7240e3eec020807d0f723f1495b86571009070e00380091f7a01cc269816500ee3ec4178990b02463c6414380eb075a1f5c7dc4135826a3f0c0b280771f620bc4c8581231e320a1c07583ad1f7200247de8073295d04d60b280771f620bc4c8581231e320a1c07583ad1f7200247de8073000e137c26b8fc71f7e0c5496940eb8022001c0b880cf00123ef40918f1902ca01dc7d8990b02e6154c7e08fc309be3f1c7e292fb090a4eec1f08fb90ffa3edc0c980eb1f59002609a80cf001104d60918f1902ca642c03b8fb105e20a1cc8783b51f89002609a806f038613540048fbe8387059403b8fb105e2048c78c82873216097a004c1231e32001c969899f02ca01dc7d882f102463c64143990b25b63f1c7e2830f0cb23ecc402880f256e21d43dc845f001228d209ac16500ee3ec4178990b026a3f1c26e8462826b059403b8fb105e2048c78c828732163f1432c847d24723efc3518fb3100a4adc3dc9571010901de03b816502463c6409a8c2d05da0c4c7e3830b1f660c447dc847101de642c0918f190022070c11887b9104602144808fb71f5a2344ab842318132642c0918f1900ca001c97f885f10ee22ccc8a86c303b207447d6876f07663f0c7d586090bde0a7c491857f002e51e47df41c385da0c4c7e383111f72048c78c990b09ba137c7de8fc3090e3f147dd94b50f8220ac48083251f5a06ce1e993ce826b01dc1858fb302ca642c0918f191f8a0a4c09a93c71f5d04d60b2807706263f1c7e281231e320a4c1858071002208a409a92b11f76120cc5e8457182219547de4135845205940918f1900ee0c2c18982ed01de038403880111f7e04d4a5a8fbb00c200dc20786ae80ef01c400392d31f7e06cc03b8fbc836701c400384e3036501de038800700ee3f0c27281b3a5f603c203bc0711f8a13540b2990b02463c6400389a701e2139c7e3865505ea48e403b8fb682cb3ed40b28fc480ef01dc0eb8fa882cf649c7d6416582463c644d381670ca2070c0d98fb107e6568c27a8faf007e138c7de865508fa3f1c04084ed0f7205947df41b382ce269c00386570cb23f1c7de830927cd059e0918f1902ce01c47d8828b134a059c03980711a29059e0918f1902ce0a2c1488fb1250e3eba0b3c2611f8e269c0918f19000e059c7d8832126ea03c47d981b3100a4adc3dc8231024621ec78c416788ba09847e389a702463c64008800726e211b47de847d09c23efc201816310ea1f0c9438faf007e0d7c041827302cd11764d38007092e3ec41f983052b463ebc27a835f08b913d60918f19002203ec0b38ecb1f590d7e0918f1908fa00fc269835e892f09847e389a702463c6400382ff06424dd40788fb30366201495b87b9092e3ef426e83b4892f048c78c978502463c64118c08502e608c4ab8432185fe269c0918f19000e03bc2698321076a11764788fbc876b11f43d2432182463c64190816684e705cc0b84261934e001c03d41c382463c6414582911f62568c7d74123821a3f141da81c31f8e269c0368007024601ec7da41239f62070c7e38fc5134e01b4003930d1f8a0a241398fbd0cb2070c7e381231f5a) (q (ReplayFast.packedGroup 6 0x1b4c1848838e36220a855c1172799359e93d8d66a1371acc8e55079abce5ec2825c39d2ff530de3488c3689e31a9c35684f123b5406e08194c29fff121ca0f4ff7ac0643ac8c74fed8a3260fc0de4fe380ba49ca7ebc0f703fd3f1e0a6815100be54927e2c19b2bb53f0e15a98a29f830794aad4fbf88ea5cea13ec31104f93ef620492ba9f7716bc214856731c52b9ebf0932315cd21463ca88509f730e34b5b9772945f0cbc51797fa9f6f052c22085449f6b16c4b884fb38e2e57927d8c4e7017d3ebe4fe85191e5a54b245cc7190d0e185435888b9315d13d639184f49f5b4c8cbf04faba5ba157a13ac39d0f3e09d27d4d7032a613e9e04a806501ea59e27bdc1cd0396426a357c5e91ef6167c2cd81e50e161e322f3c0f10bce1b7c3578f7b8ec6484a357c59f0b365244385870f2eda1e34a9d86ae8db31b64a594f778e321c6c6e74f5d8e3e1ce47ad87149ea710f43244f4581324c0a79bd4c71e853cb6aa586109e33157c09297cc9d9742f4831817b1ec1396688f8373225138961e490cc90a321443c44d9fa4d60d626bbc72b1adf1c5c98f4d5f877a2144bb6463f848a18fa6acc7590682236a6abc5e31a2b1484a7b4831910e1c74be888da8beb1c743aa88cb11f25bec42b85f707b117ce4bb85f30bea57b23dbc72706764c4c54e8831105a17dc3db463f8e3a22d43af88bb106e18fa688c6b3048e22dc417863f869618fa64cc6130dda43e43544c2d81d61c3cc384abd874e55cca79961d11de17d455e4c0986761d543b585430272198c2fc925e95cf15d4a794ac1874e1c9c47092652c3a242c2fc8abd90ba5f82558d257120e242c417884510ba2ac491a48e18b8217d4a7481ab11c12ace39783a906721c743aa88cb0ebe1ddc92f883b10ae212c2e2950915635f84a0998109557511c6b74a9d9fae53ca51cc90b24c928ce2d696e6945f095c9a4825a934b4ed435649a391a60d924cfc5af0bf5250e0e481fe922b1b8c3b6490f83065052486c181309d241614884830c723a1a47fc13d16d923f69898353027a2d6a47dc33b1eed23a628d84a131ce151a464c61d01d6193c16b94a8914f55ecad294e490f71a1439492e890a31e541fb83f52b061e1a0e0c1bb0382079c2cd484f909e214460d4873814a0ad44b0485381b65222428d5a1109e108c607484f9812568240ac7a12bc50a161678284901f136c2fb845b0b0e15e2405d3f70f11202643687bb08b6031403f4807831e4ef4c6a81708fef1fdc6c283a91ad91fde1d183b11b551f6e07f83d506e620523ebc2910c72020cb27842e8fab135c2fb85cc8f9b1204bad92f51e751ef608c87da8f5f135cab347a588ae153c3d547818136250a3bfc22328c20a6a39ac1df042a036c1e346f38f5a1bcc31e46d587360a9c52996bc8d8b0e74c6646c3b1ca4cba35fc057281d1a6e09381db037919ee081867780ae02da33ac6c90ce71cf4bd646718d6a1ac464c466d8d5a0ba427696068cd71284a3246258ace537a2e7c053011d163e153839b05d114963ce91ec89eb1e74a9744978e3a47ea231c463229244741418fa688c73d747b5829121ed117ec5b98bd241a586222ec6c7145d104e366930c87c71bcc8f943df8e56355c1f183df27510fce3b2876b31f10f7e1ef83e38e4e1cac6ac43e18dd6558a1efc7290d9e2e9a1dac033121d0ece5cb813d16650eb6051807106265b6a1afcae71c490c8605184eb2b0100460088fff1fda0acc7fb431da1560c7480d81851e6d0c760bf81791e5909de6bc86a884eb0cbc1fa4273a9f6626c3534261ac76603212fc5192e8108ce1638821069908c69109712844f0ab4ae4946883df4cd4bf080ff0c023dec93041c381fe47d20b3d8c111ba0a743fb81b082c353f4b0e4135854e1ab2091c0370c560ab4075c4a10d5902fe18a958480ef049c0de406381fe104a00bcaab15620ea41d88ab2802300448a782b92211004615f82b52201002611495a304ae5e7cae74007898202ea001c0071f62000c00497052541001e001800901ae4ad2001c0090022044400181230012018c7df8fad00ee3ef400b8fa91e32001c7d880bf0f724b1c95b851108ae1944c8d816080c7005c7d4812309b2135c03140bf9f5a001c7d880171f52048c78c817b017e00247da800300ee3ef4079807d01d600147dd92070ca207bcc5240078012036cc6f80171f52048c78c817b017e3ed400480f301b6001cc4b87b90f824bfc41581671f6641e409a8fb882cf1f0441587b910ee02fc7da800300ee3ef400480f304fe143c3288fc704ee24041e98fb92f961dbc35f4077802e3ea4004812309ba136c08880639f8e018c7e1401182463c6405f8c2d1f69000e03b80031f6200440918f19251261b2008c077002e3ea40918f19002205cc0bd8fb727e63eb2008c25f002104d610f93d8802301dc0018fb10022002407981231e32019409a92c28023004404c809702cd000e00b8fa90012048c78c800302f6519a0b3cfab2b163eca001c167001203cc0e18fb5044e0f4c3de8167001203cc0918f1900fa097c0018230844f01dc00b8fa90012089c119823084bf002400b8fa904670724a33423183863ed400b8fa902460c7478c41c382ce01dc7db83df0386089e04c80973165070e00b8fa90012043c7d681c901e6048c78c8065044d059e00480dd01b6) (ReplayFast.packedGroup 6 0x6aca5088df242e5cf20b0c9b9074620341b18cc302c233b42e992b282c30d8c3b5839b15b23354b2189b9011e1484630850315ce342c670816099ab34342838cf299871dac1cd8ad9167a26e41b18b2f0be2590c04785210ed6140c5738ce10b3a1704a0d890911ce478459d49b987362cfc1cd876b15b22d4c1ce8b4107360d8c0478cc3168a0e9c2f8876b093a14844dc85c12c86140c5a88ae12c39330e5a2876b1696318624e94990ba614042ad4ae7873606ac3b5849d0a420ec446e884b121623542e089b98b36140c2ad480d937212643b5839b15b21484c158d150ba6179451c92ad10192b6629085e324e63d9a4dcc7650ed21dac1cd83630a422b644dc8b9495b30e741b18b6b06c62e3c5a28363165e0ea41588ab72dc218dc56c85c128362424485883d10ba2a6a56cc3630a421dac1cd94e92942157490b8739252a1ae41e58b92956f0ea43978765105a20bc8f388570eea4c5c1eb49b98bc626e49548c6095370ce4b7083a92fde58bc1ec9249069e416c07f8281115b0bc496f480d8eca1ba42858412811f023c3b5839b09421484c7395068bfb1cf43c481e51015023e1cd876b15ce546409c876524de521421888d3011e0d8c1ce87690bfa3d7c406862b18c120361b1839b17262d641b18b2f171e48d441b88ef2d8a20b48f38363073a18ac15286a9101a1ae431b88ad317a3832456c7270eea5a2c1d88d2e8bfb546409c8fc7317217042f18b930bfa33cc66a8a9b198517f63ae85fd115a2adc91a882d23ce59945b54ab7956e15d46c448ad8eba17f439389f516b117f656c8e0530e636342ba85fd115a48d2573c08f07361dacba3906a953733b45738a9aa0d7148436181c13112151a7d5c7391f5649fa406c33b24f20f6c3958d4c811f1dac1cd87652a4a10e4047981d1ebd11b617e82f9223d023e3b2876b07363e0ca9284450896234c1b1839d2a3249bc7e38213024a0d9c537808f04c10d8e1cd876b0eca11b4406981d304a3d7c1b195249ebf1484c15950724de492c7aec0e92c7d0d8e236880d1eba546422587650ed60e6c7c1839d0ed2053493781250252084c30e90c115a6507416d82d5227a0d8caed8fdf2192431485e8f4b04c24d9a7aec44b0ed63e0c1cd839d0eca54640a6926f025218748608ad305b644f41b195db2b623d7a2adc52129d252842ad4d6784fe09e41898a58901b590c236880d20d6359c1cd92b31eba174cac3506ba5663d742e98ce09acf203423692b31eba1784290876b3056178c2e98a390bca4ab41ce839b0eca43bc2f185d31b6a368c1d385c1067615fc95a83a707920d946b3906b120e242c417884510ba48d44d994132fc14ad60ac925715c13d767ae92b38a420e6c3b594e92942485c904864894432884b3252a98d3e166a953c33b167d4a86903962a92070d94ad8480d88da240c3b287690ed60e6c30e8c61101a174c2f085e526b6144494fca391e5133661d3961c901b1d943b4876b07363184290839d29d252842ae873f06ca0f241cd94a10c96192416d8253227a56542b084891019318629085e31ece1cf43c496ab03ca39ea481c46d09560e6c4814a2599923364b328d0c92071874325951f2a4511b6512846d0bc60e741cd85c112053166b328bb89207056435888051206344c6658cb70682495a481c805169a0ce492b8bb8900b3164630446da53e28942f085210ed660ac2f285d30bc620149978903094e4a842af846f317a0b5416c846ca54328e495685c10d621d9439c85510dd212ac226839d08261a8c086810705ca08ecc148f9917014a7e5128f5d8bc214843b5982b0bca174c2f18a39255a14843b5982b0eca4a843744a3981d258f2402ca250bc6174c2e086b107360e740d5892316c21ac451c88049abb1d944694a39966e2dccc5b83a730322ed4425872d1471289648184ab0a421dacc15839b29d2166ca508561242e618c2ae841109d23d7439f922b144a1ac494f839b29421584ab4876b0eca4a840ed92330dca18442b0839d24020684af58367204235747af52a18a22104a94fc39b2942485c94ac7650d520b443744a2587361daca7494a1242e1484c31839d0ac2166c2748f5d2b2a054402894951449240e290839b1206178cbb092738e7a49c6a50855c92071dac1cd95190956148436197470a8249c42e08902a4e31dac1ce839b0eca53a4c5c94a1292a3f1c2b084891346069a937d6390ba65a92935c6c91371240e358839b073a546409c880516c22dcc59b83a7246a590c4168903176d20163588bb888db1b1c236811330260baa236d8bd054612ac23698b7241a5124235807301e2507c2f2879d2c7216cc96886108fd3623c1bb93ed0fd220122f5c5eb297907060e085a090832dfc4208b8ca49705240a580369faf071c7eb4faf8b723eba7dac6b11f693ec60888fb095cf07e4573490d838e2432403c125100d1f3602087cc82cb0bf40b2502b8b5a5c62444c5a911112b4e391902a893b1274569523f873662fa91cc6932fb1488604c98d0808b03dc02251f383c251c283cd0790f3547b61439590a3b71354b3046c58f3e1b12817c79129b51816302902ea1eb188c87a51cb845e4c1a8ddc0f53121453e19793b0a29305e4c26511d80e2611a884c73d2c11441628c98c48b031d642c051018e465ce287bc7552da92036bfb880ca173))) (q (ReplayFast.packedGroup 6 0x6265aa818921ba422c4a5905c83134e4c7c6817b20e900062ee81bf0b8205440c481ad16ba2d544a28aa516b605844ad81f303ee145c29b903f203e22242a9888f0756410441b84d5069e634c000833f0f0106b62fe81ad06c5062686e902503120e9c47f49138c1217d20c4cb5d154a2d6c0b0895b0a2e14dc0ac81888beb1d943b4876b073a0e6c04788fd11b217d4c56861103e222140ee81df122605444ad89650bfb2dbc5b688ff0bf9259624e8363852a0d8a4adcb5502c2407481f901f12970ea49a548fd92b623f44a58b67128e23e24adc96912ca23e45d548fd8676256c2ed88fd174227f409c834f106e23bc4698bbf23c22d4a4add8ad0c22083c0ee81df31aa23f45d089138a324824a9648fdaa0a17f246cc91314d6244446c8a7b11f31cf42ed878511c31e247d8895491b30a545368a790d03127466c85f983e2607a1d9c0ff0bf10d8e5d485e1173e17f45b241ad8e4e1d24472882f11fa06b4552836316b506b6393874911de21744728845105e0cec1d39235101a127466c933506ee34e409e83b3035a07dc2e482f5043e256c7a245fdac5229022fcc37906ee06b410f944a8beb1dac3b48765315a18440ed88848be70ce459f45e1981629e2047c39b011e58e4a5085d3293214842ae85610e7e143422b4499a4de27f2047c39d0736357404785210ed6178439f85f50bf217f43aa88d909321a044708b3f16c60ea4bdb8a970be62d64345944716ad23866048abc8d032b9c2b8854108362ce459686811f062cda24cc8d90bfa0e741cd808f1aba17d42fc8b2b16aa2d043aa85210ed61264bdb8571198523662fe839d073617d447088d916e123862fe839d0736023c6ae85e10bf21cfc6848cc9196a60545ec48d9afb62d2ca8c8ab72d3517f61ce839b0bfa2ecc1ce839b0bfa2ddc3b5839d073615fc290808f1aba17f42f087250bea17e446c86b716cd236659e8b7716ce2d4c3ac833b2f6e5caca238b870ae227d44ef9617282642722fcc5fd177e2ec43b58b3b16ea15fc47c8b6511c22d422fac5e10e7e1c946ae839d0736023c46c85fd0bf21dac4d98a250bea26e44f64a2595722dd45b28ab316a117d63aa85f50b5a159ca6b45f596b62db456085f493db1d545688d2129ad26ce59d8cd50ace2cc246cc39b16be17841cd839d1aba023c2fe87250e7e17e45d88baf1696605458145f997662efc2fc86f18eb22d9a2fccb3d14662e822f0cd5d073a0e6c2fe808f0a421dac378859d0b8217842fc8bbf2bee17f459e8bb316ce2ddc5d087590b5a159c51988cb2b7e558cb8a86ef120e08ec5de88d92d1e31622fcc39d0736023c6ae876b0bc226cc2fe950702722ddc1cd8bb3167a2d9c5a98759246a1adc19d872b24be20bc84985f92a9d26ce2fe8bbe8bc31bc46ae839d0bc226cc5ba48f991f22d924d9c76b0a420e6c6ae859d0b822d942bf88f996762ac45a845e18ed61484378859d0b82023c38b839d073617f43aa88f91366237c46589072cd61ae42f285e1305628e440849b391f20e741cd8b552e5e26cc47c839d13da15c4595833b144a330eb96944716d128963aa808f24bd27b647c839d07e22caa4d9c8f9073a2dc247cc7170eaa1dac29086f10b3a1704997839d073617f404789b311f2289448388cb09425ca247cc9b30eaa1dac29086f10b3a17041cd808f165259941d3890711f227b4b948b31288e2cb42b88abc93671dac1cd89b3198616bc2d68ac116b62d64a238b570ae25ccc59f4cc393661dac29086f10b3a1704661966506763364483882f069e04e429795191731330e1cd8b5e93671c5c3aa876b0a421bc42ce85e50bc217041ce839b0bfa023cc1588cb120e59ac51c8d888de30e6c04785210ed660ac0d58cc30b8217842f28a4b03760094378871713661d5468588cb120e59ac6c4c6b91021342e1ce839b0ed6342c59a8b5f16e2599499998189a17342ca8c88de9a1716b468595191661342e560951915a926ce1cd8cc314960e742fe89b3176616b4a8c8ba093670e6c1ce85fd16ce0e6c1ce85fd16ee0e741cd85fd13662cf262cc63918b126ce3ac808f073a0e6c2fe86f10e2e23d497681ab0d6e26ca378c39b1aba0e742fe8bbf0736330c52585c1035635741ce808f2a321d54afb8ab9119623d448392ed16ca2dd41d386f13021335659d8ae71679330e290839b24e123864708ab293bf330c395874911ca211466a8b6713be2dda66ac8dd2e662d52661cb3f16a620345a04c618746623a573cb29157a2caa408c765102117f63b587650bf927b638d87ef119526e646f83a715a9156e290855a91bf2db42d68b7090234ab4374480da9a660622fec5e30bfa3d9a35bc3a326a912767d694f289331cbc1d8876b2c3a1d242e088e529d221144084363a12205865ad813d14d5023e047836307360e743b582b115b20f2440689b902c22d545ac862d0ed62b642bf849d09323184b21850316522d6c46f96e104765a3c35b8b6716be11bc250885f075256f48d691db2361237e41b8ab711de36846da91e082c326e41cd839d0ed62b641e4808f06c6058446f83b116d63184b21850313d9156e2ad859a93db0d946d1918691bf1dac56c8b7682c326e4406839b073a1dac56c83c9011e0d8c2bf83a302c2237c2e085d315622e5428196431b6a27b2558c3a306822ac4a0d48dfa9d2) (q (ReplayFast.packedGroup 6 0xc14092850d29d657a2182d2a120bd0b863b4968f0c3610e4bef8fe285370e745b6829505350b6ea7582530c9d0b66c0e979285370e74000850d16ea15ac5b44235875e1ff2100c74106c907ce90684150abd06260d69386809b05540d2400180020e6c04783f3037e0134853839d0eca268a090d54327f10136000876b0eca013430881890242064c8b4876500021dac02686110242064c0c8839b056e62b40b981f309fe4e6a0f9c2db05be0ac41828db28243062400087650ed601341039569315a05cc2f8808f0ac2485c1d581210652158490b956909c603c4017802b003a00b449a850d0dca5f3cb064121a2f645e40909068831300043b2876b009a081c1cd839d27f20622090c1d302410626000876b0eca013430881730be2023c1ce82b1031234f416c82e103e60744100833f053608d48af812120cd0a6e88b90610243160c26b812127d908d60b9821f0536205c97987e7046a4fb479f819d20dd0cfe8ae911520fe087c72d93ec8403064c0c8919d05e607447c2806501fa468404b858309ae034a0f9d1b32362455c0e9858309ae173445188a50fce48849f68f8d243641d20c4c0010eca1dac02682072ad21844c5681730be2023c0c491b303a607cc83a8561242e4fb41d587ed236222a42c184d70b9907ce0c99186831351dc00087650ed601341038611315a023c1cd839d031207cc10091a10b0606b45ae42018eca00040f9876b009a18440b9808f05620cfc0c8919d23fa08047c291912c464652100c001009a55a404787690aae0804388920d0a021e92100c7650ed6081cc568200867f1d94000876b009a081cab498ad011e158490b8201875646720f9c0f905e6074418b80010eca1dac02682072ad21844c5681730be2023c0c9819d0ac2485c2718201067e07cc1b183aba5a61044906850105461aa436e948686c7600483f8f9f2046450219fd0811f463c8c8a14201862e4474172822928aa1aa20f9c0970b06135c069965f00ca3cfa0c4c2f302e6404c8028199032606740018fcf1e424fb407e92252cbe1efc26b84df2522404480b83ad1fe101360f9804d200a00040c48609009a0d8c0d381a902d64f52026c1f30c1217642ed85dd012e062400081730be2023c0268065067e08047f290251a7a0b6417082df27aa641487490c72176432c08a90e3043e00fcaa88234840317c400085dd0bb6176430481f3009a0cfc0b9839b073a0ac40e380fb075614dc7e793ed0fca1f9c91292cd0ffa1efc10085f51ffa0b4416d8ff51fd6087c9a9829b1fe2402c18283cc8beb0e6c1ce83d50792402a29bc6090002013403a85db03e617c42ee85d9067e0eac0d085070d7d0ebe3f393ec87570e6c1ce818f0792000c81f82d905c20b7c818902920660a343ed433f80ea05cc047839b073a04e408c803d034201bc2a982b707920eac07d833f0ffa1fec97987f300fe4edc0d6900b235a641423b91aa835b1adc0d68b768757025c87290dd03a23f940328d3d05b20b8416f9905020e03c417690e9218e42ec86590e30802135410f80fd255d0cfe0e38f92809b07cc304800102e617c402683ab244a4fb419f404d8be2000430481f3009a04642ed817307360e743fe87fb0fce1fcc9f683af032a0f247908f8d05b2513c7b843af9e7e0d8c7e743ab8be2000430481f3009a05cc1d5833f875e071c0ff80ff067e06547e782df20d10ebe7a7819520b90eae40c813903e618242ed85dd000205cc2f88159039e06841d5836307360e741588fe503fe03fc7fe82d11fea0a6c99c900a8757073c0b985f107563f940ff80ff1ffa0b4416d8ff5043e3faa1d5c13902b206841b1cf350a024e32026c173011e0d8c9f687e7244a1ff402683ab03363c8416c82e11ee2087c7ac43ab80060b641709031043e40a2026c3ab06c6073c08f8067012e05cc026819b204a03fc0ff404d9e4234f417099051f3e3d640268f9487570cfc0cd800305be40ca19fcf2105be3de20f9c609031200042f8839d067e07ca1b1c363031e066c79f4363a03a0654798433f852a0d920f9c17303e605cc158816b21aa071ca1d80390086055481d4189800205cc1cd839d0ed61da43b282b10a3227f47d7905f029264140c4806f25ba06342aa82b71ae2492c7f1927d1b65062682f87651f5e18244fe8a4b12e217c40c4819b214e417c2f889fd0eca3ebc4b886090312066cc8290050eca27f40cd8faf0c1205cc2f881f3a0de4fb43f387fd1fae43520d6c3b116810626c8285190ed61da43b281a703e606240d641f781ea0eba0c4c51900e6154490384090f5605240b983c903ee492c93e8237031107de0168348831306247e7900b1fea1dfc7f84189831207dc79f905d007650ea0fbd3ed0fce1ff47eb90dd218e1dfc86141f3834e641452585190ed61d94829908b1fba072407b81f30aa2102403983c903ee269c85941f7829205cc3b4924b1fc63d1a0f9c519035b3eac1b2418983a2073c83a400187360e743b58765000224ec49b818911f22cf20c4cb291656062414a8b3a83131dac3b2868080031dac3b2839d0736023c47e876f07920e6c04785f50bba06fc2e087650ed60e7447e88d90be20ac448980010a3254b488289fd23fe04e40a68125031248d44168837105e479c97688ef10ae53cc0d6829516e906b61d3941b30325f847c687e320e9) (ReplayFast.packedGroup 6 0x33dc2e28cf4802f04e43b595070002159c2b5852d166a023c000970f0eb21cac38b8b7f174625bc2e585c90242005c465412187460d0441d885711ca241cbbf93192f8a4c6cb4982f10cae07ba00bc82f108a3564b7091df0c2618cc11d8297175a0fcc3264001811e0e6c1ce876b0eca0ac42f8800105360a540908d95076605841a083a3002e04e44fe95f707561cac1038375060a20bc42296e123be623c10f811924da101c558986101a2059a203c3a3060a2114c478119105e5b848ef821f00921cac1a0852f0c5e3e6c20385808c5f1dac3b281f1030618440a185c10fb2495c2ecd2c720b514be1d18305105e5b8442291df043e1cac3b587650a5e145c2988831080e07c430885c12c5e25dc07f8d9c880f1cac1d1895129c63e6c26f865310350dd63b2876b024204e44fe83ab0a1a17d2103c76b0eca081c59e872b07460c1442291df311e0a5c5988b330ad614bc28b8b2d11960dd4309862f166e19241f9d43314b210cc21e83ad89da12a21d5c13913fa1d943b58121177e17840b995f707460d0439783ab2fc23e6c42b8855108a479c5d491df0b020a5c64c43ab87460d042f881f10c221704b17925701fe072403c401787660a6c0b083a306821d943b5839d073600040908295002e2cec1a7882d105e479c41c92ed10ae477cc479259177e1cbc3318d2b28365fbc99a84df05f605f489c401787660a6c0b0839b0eca1dac1ce800102420ac408f82070a1a005a182c76b0eca215c48383d90bf25992103c72b0746538c3a381f111c618448f385c12cca2cf200bc9a70562000414d83b302c2047c1d1839b073a1d943b5812107920a5400b8769040e0c14349869706ca338c6729037303a573c39f861b00be35c4c7443058562000414d83b302c2047c103872b07460d043b2876b073a0e6c09083050aee0eac5f096650b8218440f897e12b5e215c42c8845107a1fa41ac43ab8682241c4848845107a0d643f4835a860b0ac4000829b0766058408f8bd2840f1a346f2411f8e560e8c1a095b3069e20b441b882f10724bb447788572efe623c98c83d907ae0bc4936811f02fa03fc96f92f082c30ecc1cd87650ed60e740908295002e0a6c15881610efe081c5b389fd0a32417c79683a90b8249ec485885d121220f4483882f2c5e0c5c4bb89a70bba2a6c28686e929a233043699822840f0a6c1d987650ed60e6c14a839d024205843bf808f002e0eb4182815107e6081c2e098ad0c2207c495194e30ac2485c4d383ab09e1081e1cd829b0eca1dac1ce812107662d9c7cd820703e2176430842078eca1dac1cd800105360a541ce8121076605843bf83ad060a05441f98017056225dc20382068eff3684667967f1f9207c4416861123ce5f1a203c6b9134e2042182c39b05361d943b5839d02420ecc18283ad87522d9a182c295073605843b2876b073a04841e48365206d081eb4989071212242c417883d10ba2a6c286830482c30e6c14d87650ed60e740008121052a0ecc0478d95002e0ac409c89fd154a2d9cafb83a90e5e2d940b08775120e2424485882f107a21741ec81f10c2214342e08a9b060905861d487650d7205842e096ed2c5d05863b587650c2205840f893c482c30e6c1d6876b0eca1ae428684ff10220c14103816087670a6c1cd839d011e000414a8b3f0eca1dac0908d9516a61dfc2e08b27076628845a843b3964e17c409c89fd067657dc1d38b49128224f45a88b470e4e59942b7852f0a2e04ec09f89071212242c466882f108a226442e834d0b0a5f8499a840707651dfe3b2876b0c2207c43bf813913fa2d445a3856b0a1a2d0a3bfc663164d048639e85db0f1225540ef880a802f0a6c1ce87652ad2176c00b8981127e009400d964102aa55a42e0806f00da3e6c0f881a12ad9005e3bf95690bb617043b2839d07360394090807300e2009400d829b0f4a005c09c81550f0258fc50b8a0314be29844f2872506820e8c6de83da802f1e94ab485db0eca0e741cd80e50242035c037806d0ed61da44fe81a5206a221400b478180de01b41cd81392cc61e040d381f11f351e961ce83648f0327a44df8a2114011dfe037806d004a006c1ce87652d0605543bf89a303491dfe012801b2d060554ab485db0eca0e741cd80e50242035c3b58769206a2214ab7801786ce58dc00b90368d6f12d4ada468182fa3c922fed3cf0ac10f3618a83cc8beb2e842b58b8685b70b6c3244537aa0a2e821d7c151220a05321d6d5c1142a1ac42838a08867f0a8c3554305998a15ac660404d80360094036804c85370e741cd829b067e0eb414a89fd027225c41828b75069e20dc477931b16ed0eb619c833b1a350c1619f839b073a0eb418283391a350c161ce839b011e0a6c14a82b1075a31bc4b889fd02720cfc1d78d9524be0c146ba86910d622aac6b643ad873a0e6c047829b12e227f409c8295067e0ebc19d83ac860b0c143b2876b011e0a6c82f89fd0a32097c32582d51e5a627c35643ad811e0e6c6ca839d0ed62dd492f83ad16e63e0c5b4869715f10eb634886b116d2511c5b54305867e0e741cd829b052a27f44b883ad06090ebe5ba8b55075e2dbc2d58b6b288e097c5b4869116e50ebe5ba927916ed0eb609c89a7140a287493c8a1e860b188c14d87092c7e0c121b1d7f12c550cfe1ce8b2a860b417c4fe9105081e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e491a882f10ae20d44588bb12eaa1d9433183d9177e0e8439e87890b8217fa1d9cd5d0736005c5b28759000204245dd808f2eaa08841d983df176e2c24344863e87bf0ecc6ae839b002e2d943ac8001011e5d5411090c1047656fa1d9cd5d002e08841cd8b65053604245dd83df04762c24989882d10720eca1efcd5d002e0f7c8608bb687bf0f7c446808f1aba005c5d4851700022ec4358902b2dee2e4a1efc83f1aba0e6c00b8b65053604245dd8b09076762c45a843ab8e5a171493242d19b3e0f6214dc017073a35745ba42219aba005c59d4109811e042400b8d5d175104263b28001002e04244698bb082131d9400b810911a62cea084c765073a0e6c00b81091aba2c244bf836520f22d945a883a307922efc8c585c52f520a3cb17410991a62dd200bc001073a005c084822105360b445b88af906eb40348f143058e560f6a17bc73d081217ac23742d18212005c11082b105ee00045a58109002e088491a883711de0a6c15882f723c62bd214dc10904420cec3ac8017011e1dac158829b05a20bdc1828b431f06511c1ba85a70b5e2e2a1bad44724be0dce5a286b116990c1600b810905360b4404780012e1e5b3c11082b1168e0bde91a883711de047c8f042d18536042400b8001011e0e74ba582d12d9e2da45b68109002e0884000808f073a5d2c19d875924be1daca4295070862511c7ae82f7246a20dc477833b0eb2497c1ce872b07b6269c5b991f90d620c149258ac2860b1ac4b628dad054a62f217bcd350d6234ba168c001011e0e74ba5829b0212005c3b582d11f062da2168d6cf16d90a6e000839d16e2042400b822105360004047876b05622dfc7c1970f1732424408f8b4a853700045d6829b0d6200045bf850317190a6e084822106761d6400b8001011e0a6c7ec970f0a320f6c1ef85ab10810a6e349925f2e1e2dfca238c18852b09ac96b87b085031c5c4d4422180020e6c5af808f073600045508109002e0884140856716b50a061cd909116b5088628c808f073600045508109002e1dac5ae8757044215c45ab94471f062d645b086b12f6e2cfa110c22111ca20bc2f9834e8443478459f416797ea36120b0c56714810426000808f2ea20e7438b839b0ed62cac5948b350eb204242ba85710ace299c5968b312a0e0524a4294471f062cbc59b86b1119620eca238b2f083614647db893712765b0c59c87d322022c9c0ac83370e560e8c1ad410987362ca41ce8b2b15e61d0459383650e560e8c8f088e311de20e442e983d07ae0a248d1404982124e5a00bc049002e2c9a024c017073a01245a0413f8e521a343a340498ed604e4a838017168e000400b8b4b0736023c0b08765027e0e84c6a81bf0ace012400b8741073a2bd41b290a706e6454c16a82d130fa442c8b48281226104fe09f85670b5a0584024808f0562059c4988b010a2e0a5419d87590e2e1ca4b8a874911ca23bc417884511b62174989837707ae0bbc4014167802e023c5a4856700920cec00b816726265a0441a86930d1a223432f841b169e573c5a64167827a159c2d6816102ce088414783d726ae216a110c5670b5a49343a541678e7a005c09c874100020e6c1ce87650b821e24534836510161cd40b681a282c304e4000876b02ce541c0b081f59766159c5d0416182721daca838049011e0e9c0b085670f6e2bfc0fa85c5172d07d61d3966512ee242c42e828f2669059e024833b0e2e000404782b103ea059c4b58bb3074e1c9c24e8cd929e6172454e880d038e239447788450b0221741bb8221266a0bbc07f8f4482cf023c000804903ea005c0b38b5283eb0cec4b1896717462eac1d3849d19b253cc2e3880d03ea07ec47288ef023206c4422885d257a0ddcc679334852b41e458341678b8a33620b0c001002e2d2a024c39b167e005e000839b002e01240b0856716bd05860248017011e0e6c0008aa116be2d74594889b0eae145cb2c96c1083618ec615823b16c2184c32640498ed60e6c00b81392a0e2d6a00bc001073a005c09c876b0092541c5b8856716d90126000808f073a005cba587590e5601245b78b2b0a2e5964b608c2b0e9208ec319861311ca2dcc443952b0c9901263b5839d002e04e4a838b6c802f0d0439582b10746005c8f09617213a2394471905b108a20e43f2816123bd005e00b83a306821cac09c8001073a1dac158950703de21148ef988f02ce0d0439583a303de2114c47926d0232477c4178741030629d414a835b0f6a20f447788590e8e0f5c07f82ef05360c8c413882510521f743f987ff282a5dac0ff889b1662050c02496e08537269c346828f2dc22cf483c8b38852b07c409c8159040f0d940d141ef87460d04395883b10ae239498c835906b60f641eb905b01fe22b20b3c3d92b5e21640bc93ed107a1f940b0c359259a0bdc111829c82430e8c1a091e12c2e427447288ef02ea073408b905b108a21743f391df311e0f5c3fe809905de504c07f82250b8607fa00bc3a30682005c24e8cd929e6427469c81cd11ca23bc033905b09be211442e87e723be5f1404c8062802f0e8c1a082b1002e59947cd962f24ae241c484890b01fe416c42288e7107a21743f591df263220ac1778322802f023c00081390ed6541cb87801702422e642e083a315661edc2e285f70476538cad7863702b2384c90b864a8243) (ReplayFast.packedGroup 6 0x176e2d884290bb61bb437795c50f4d09367da908e80df006c037824d2502442428588a2908f091430a83390dfe59da126cb7b16ae211c5be8b690a2e3ddc5c080d7165a2e0c1268b42908f006cc17879b01be4f22126c61506760e8c39886ff119a20b442a88472caa5b841eb83d9049a0dda4a5d7c3170524ee00d8fd10d9224fc917850b09f212fcabd893b0d4d251e3598b148c6b18ec31a9680928b5be45c2493f8036429436487910e021c0c817878514a261740f6830d26c924de36493a88c633564318865e925b006ca6846d9861a08e4496924e80df3e840374073a8ca01cc528406f96f201bc00d90a52212228c199826c895b1a4c3428c1080df3ddc06b806f1bb2372c6ee86b10b621eb447386c92752375c2b395790db2376a037c4ad0d6216ac49b8f7701ae24fc6e9875f109625146e893c3316e1e6cc5e85c109220e8414b806f0dfa0dda4a2c0d7263924fe25684290d6216ac7bb80d7127a124499f493d80361b243c8826d214a484c353944312771c2481744ad926e3ddc6e78da71bd21b2449d84ad0db2379a256c5ab127a12b43468c0e927756b449d44ad8d92145c2d587912bbe239442288871132197c25685850b821e143848a511e5e350249ec26d062e63ac6a0493ba752377a49bcd811b0635ec21486b11afa35ec3648a49275235fa36ccbc5241a1b62496c70b082a164ca36492b873a0fea494d1c7237e160c85744498036187425086ad055a23e4293844928d123e600d9871036e53dc25085b70a0e142c47c841305561aaa493c01b30e253dc250838b0d56142ca264925854e5d2409a40d781ae1d545c34917817a570c02c864e82c316cc39e816081af035c488c79124d51e4e6e997bd1bd1194e00d852730b200da303c5b30bae1c3c384859b0d3e03a2091c01b08a261c40dc81228c07006c9da41618036175c84b879301d3175caa240e58b6e1db206bc75716f901ce314986480df1d5c8fb406d886a5d7a013c38b037d006e00d95bb004d013617f86528037006c4964025827a27d200dc9530a1a245cc20850d004a03a400d85a512da58fc02689e1139e26fc4e9856723c2239447688871162058409c806f00da180a026c97b0a1a25b4026893f00e647842b38503145901ce2868025122e23944178073128e4c4c06b823b048a1cac39489f92d1e27fa06bc8e5105e181c4b6806f00da48d409c81a103e22572026c01b0a1a12ac2df40259222143407481732c7e009200dc01b0a1a3d7200dc50d0036245a012c50d01ad006e286802700de01b4012801b0f2a035c4cc804d02aa275c0d040d781ca035c1088911004a006c0a7984280e703940129841037a1cf4013807300de4904389855e923f16cc7a4491d8b6a5452100c57f095101c62bf81b0804f009c03882012c86289a182c3390609245e074807300de58f42b046038c060682060c0c100fd1976a1391ba8bb71ac47dd407180e20d943a6850d01d10806100807084331ac430a89c680e3254c3a8893700e20864494891f0bb616e4a23905f2d063e0c48e841b124a249a2edc93700e208647ae891e843301b40378219034d01c60388937122e14ac026407180de01b40388139034a14ac81a404d80de0132038c751126e14ac0378071009a24a2038d5690b8201cc037962b0a5625344b685db009a01cc03880250036054c4959039205a3da4493865d0cb2580249bc06f00da098407280d7282124d630a978e926359a438794f692370ab41ca491387320ef4bba8d5e91ff23fc4898e3d0d2a37b2489c68f0d1237a247fcc1318721a1c61e48fd8e221c34389867f2f465c2a47cc4f90a163ca2470c7212ed2599a46cc7232fbe14f47f148ad8e7a0bdc2af48a78c4208a432548a58e7a14243c886730dd21e141e2938a9147229cabd867291370e8c48d9087027d223e028808c89f72a9c5d6435d86ba13ea444c09f2be922163b0876907f5216e2748f5a90830acc7f3483f80020baa2c9c59309d61052414c39b071d20962dc85488a8f147c2a340f9904a415407c8fca904b03fc07b8fcc9033492c2a248118a62012c217480d8e2a149e2948527006d202e029825a900704ac7a147938f2623823f4cf4328ea1932267c4cf29851f8e09a84ed29c11f6e02c825a8f6f16bc58147b18eaa1d646d047abaed660841d947a58c560a94354478182fe50220eac781039e07240ea90888f031e040e381d120b11e06828904c8eff0e6c39ac2a705cd1b4e0509218871307941c48e7a8cc703f414996452969194e07a92da831306240d68b668c6718a4315924a8c5f1c8ca2845ff87320e3a2f9d1e123d25a4a2f5c5eb16121a1458345eb8d121a4c5dd436386c6485a2e5c56b0ace31da2e4d7030b2b2f842c0c243048a31522b4c5210ab914be8d49853226914b60019031056a40ca24ecb9f0b622e4a203ce290ad238ea1f9c3c92ee6549a1efc1e903ba51fc95543b3807a03ec0c0807c85b72fac5f8856717d10a6e8ed9377308909b63c88a5484430b6cc0e95c883f70a9c52c41098b2a292c5568542811f023c70486b51949023e35986b11911005e35986b1190900061cd876b0562023c00080170212088414d8d5d17622d945dd833b07662e7ca838139246a20b4417883925da215c1ef81f903f62d4439883a318c20d6cc1e98b107ae4fb413692de87bf)) (q (ReplayFast.packedGroup 6 0x2ef457f4c258e7e4a72610cc251e663082661c5d31f5d33060b583629933040c1734a6dadae347247aca6d2a31175e47a91e728360ea42fb93c48713175c1c448e18c361cfc28c910520be10e4470438987123d422eec5dd1f5d287e3918a1e9913465423e8f84990b2824a834c77974a16ac5c74c6f8ae22eb23bac7270ee931664168839249130f65f9965917c130ae37a8534984b16b45814c19acb2311a5d9c5ad1765304629381b52989303e1cd8c0b96d20b8a2f9c79d0dd1070e8f088ef10ba17cc26f96a12f8a07340e14c098e560ce409e856f212515de2bb856b15b9297e52f86912fa9297e52f8b809803041433b4bf594b250cc36f84a897e3455c69b914c8fdf1fbc5984bd3888a19222f1c5e329452f16293859a977b16c457e4b918d1a371a5c6c51309fe51ea13bc27f04ed2e2e365960496f309e46bc95cc96db2c5435a8b78879b07941e64b6baf3649d25b4d6d905cd2d8e3888b6295a31e7c5684437886e19225b1d7a10c952d5ec1c8a0504e92d563108a0886c7187c1b14b3f8a1613e40784ae781ba03b410a4ad1873a1324b364acf8b622e42565c6912bc128e6a8c8a392a492b0e29385a29583546452685b531725284a4981a6957b16cc3b64ab7960a2ace3468bb49537159c54d987895631a1434994f10ace3092555cdb90d1a3002553c27f2b3a0b8a552c79f09ce1b94288888907f12a6e3468c2294f729ec54d4a21944230c2550c68b1c7d2a7e2d88e16953730ec3468e3e94f71a143498c3e94431a34719435f86be1a343428d91150d12b661b84ad186e28846074a758346069c028969c94db146c2da86c294d71c3c2cd4a6981b203742f74a2f873a28ba530c4fd14c1299e00082e894c31444078497bb18625ea284c5bd088e150c2a084351411111e2de851d0a12282422385488fb70b8c3ed82e694bf1a5c5824a558b4e2cca524d1051491169e39385a70b8a3842525c7630dd12926228905e948307b40784a3988622822514c5af0b5a37da313c39b306d148e2918626829f049c0a74a279f4a606c694932122f91bbe3778b7a944b0ee44e9477782ea4a6a2fcd3c50bf21dda46cc5c506721cac38b909511b225dc48386372cad12662dc8498928f251c5c08b57165a48e457d49f5a12a546c1d081f12f7518c628b863088bf1cfc22f494780de2e1a46ac4a70d4d00962b780248fef0ec48f392ed11aa17043fb988e91b31714b2647f78356293236ed87d2f9d1b6e36d86dd01e1059e0b387f71a59059e0b383a317ea351a0bdd0751f1a05ec86e4855a05e0efc1e0850b13e91b663c886c90db240ba037d64300dd01ce186807280df2e144a3885500de5d3c1cc8a27077a1e6c46c8a391702285c06b87170f5a239cb628a25145128e61cc84f491b3251c42a83bd2f760e643cd8a27178e23645c04a298e2e035c98e8d4291b30cbc5c193110476228c08182ea90ab251c5c088550d661ac458a893b16f121564a3928111b22e040378a29165a2c5442a98d894531b145be4a2581ae3394a8e8c7a91b3289446c8b8101ae2d0c58a8b7f165a169ca8e4a25928e4a045c0806f0e4648bc2d280d7168621546bb4a23867221ea4a3cb85144a28a4513839b128e28945118a338d922292513c79100de18bcc668a270f921e9a513c79100de63343178dc50d6a31e43e4c73d0f9128963c8806f170228a45128a270f4d28963c886b1144a2de2516c41b0272542a514cb81165a2aa457d4a27873e18ba512c0010c5d28863468de68f931e443e446d98db201ca50fc5190c4d2876c5c8fc6942f2dfc2d78b78841f0374076820e8ac707a42b14945a91a582a46cc97100dd228e88488a28d5f5a8c2af406f96f63e84357894500dd006e00d88d88a8f006c2a346d380361b4a444c01b1111203600d880c8a4f006c29348a580362292489c01b1225206600d88188c67006c31948e18036238250ac01b1fc5282600d924a85c3006c1704221803608821f9c01b07e513c600d84f085b3006c16c4a0580363ec2501c01b1f81214600d88509403006c7dc49a580362692113c01b044d0c8600d83208c4f006c31344138036104a451c01b114527fe00d92d293f3006c958407b803601ea05fc01b017d27d600d8aca93db006c56749e980362a7a4f2c01b29d5278600d966693bf006cc5049d7803662d24e9c01b2ef90c9e00d8326939f006caea49c780364b424dfc01b29c926e600d95829367006cc2a49a980365ffa1dcc01b077113de00d84f69347006cbe4499980365dca4c0c01b2eed1e3e00d878e92f7006c9d1496f803657224b6c01b2bad25ae00d937492cb006caad495d803655da4adc01b293d255600d92ac92a7006ca644951803652ea4a6c01b2899252e00d9442919b006c9d2451f80364942078c01b01e100de00d80368a13006c28f406f970a006c037873d0a12442435788cd214a5c7c81748cd9eee37045c088cd0d622de23e4c6c9054e1f22466c0d70f5a239c8f08b4290ab1a1483c8b828d5f3e8403788551452006c35748559702141c5bc84292d86252a3e4c0730f091abea3b93a9078a144ca72466b8c525e622f3c01b0d924294250866b04721abc151850b0bcd08e636484a10cd659a411c8709061a40ba3d3c6b30f9101be488806e81d31b242eb80e90c0e4a4c3858a512a7661ba377c5ad16fd) (q (ReplayFast.packedGroup 6 0x1c9c3aa931b1ade239460d97210d622f0a60dcbc90d6a306a5acce271c46398c6144a97952e2d6279fc6c70c461d94c09935b2db9398e8da8c969b870a2c8924c918ace3242008c0a1134e0274008498792aa09b2008c0110cb6261a646d3bf247a0b9a640d1e52d0e15725f5cc9f03791dee3bd86028173016405c45758aea5fe25f3cbe717d901ce36487910e7a01cc33a47858ace18c2039cdc300e61e1255dc56f15752fa65828b0315fe176c57e460781b60ca41868c0b099a0b9a1c4c51b0c0e0e222d5cba90b562e4a5f3cbe917d62f9c7318bee843310a410c427b914e09ea126cc81049a3232799c1130a292fe64f28bf898cb1d5c3ac8c649e631284a9145018a0245b2701ce1b0852380a797c2a707293c9618a88d48f271c243858f2511a9108e21187929cf71c649ed4311862219ca6e1c7910d92370c8174bf597ea102ca194d83854a290a13cc2792fe6360a72dc93d1cb639ec3848a509e5b1e443b64f298d521aac31484a89c17291402b858e9b87514c3c246138c2653b263fc4130d511e9e63f87a69917322c70548d5ad3e370c2ce46039ba2028430188d5006d3c9618a830d0d513c8e3768dec9e43184c70b4e8997662e8271ecc611c7a477a73dc26d300e00d48b64ad98b6a2b6236cc7910d921cf448886d89cc71a142ed4e5b8f221b2436cc6d90f0935ce58c85a91635358620d88e89a4b35846928d729c7f1b1c3118dfa99071ac43598c829c7b0a5c0d58c2c91eb5d1c47a41f996ea07e45d84e0b9c161ad46534e318eaa1d5c7184dfd8cbe19c63388dfc9b531c64c7d4395872a38a403b4d459b5237c487b8d449c77170435c89309c73600ca9381e9072138d62d8971a9c6738cc0c3817d1e7138ce7a6817f20b10e3e1c783cf1c530e3c0f283949c43115ca0186a69c3316cc70c4e15ad660852708c6b5171d06d60da859c9b6f3d2c70890ce9b3303bcb574d619b3236dc1d18d609c2763d4bb28e349bdf37bc6f886851ab937de3aa97909b8b1d543ab8e1498ff023c2b58c799bee1ac43598c7e8f4f1e9c6e286b518f1290e52182e28847384c2118e209bef324435a8df69c33174c2ad4e178d5a5f8c3534e098b4a1db2211c423084e3822709c425084e37e2708c47721a137b638c96b89bd7600c9a383908dbf1cf436f97aa9bd3451c9be9162893f127c3564aeb8ade2baa203c40715dd379eb9f87469493417c2048a48940b1e7c50246258e5618926edcddb0ab9379606c83d09bbf62f422b4ddd9bc615826d6c4db1a8d32560898ffe82b7102491540e79f32039c0ad8dac952b1a3c58445238c46452c2918036951b115cb0594fa828b045c0a28a4e8adb2a3464a856d1529376e07693ee9bb300cc2294a8983c24c2a542ca890ae22a1236ec6c70dba62f26d3cda723452d5e5ab94569baf16e49164d9da26205fc83147538ea6367232ac6550cae19648cd4655a25a195489b4dc79b8e3d9432a8f6a9ba31aa435580a30c05373e02f84529b97183c9e54b579fa22d5a6d2c4bf1b49371e32b8e629b8343cc7f782b9223d36e6192934f00f936ce01e803b000536b60738f969b4f59d47c44da1821a02426cecd9d2321367e07792ea9b3b3e1423b9194962f2c5c2d58b1a9b372d642d58b5c9b232ccc2d48b309b1b1ac47d94d89968a16ac5a44d85b1b22c3a6c1c3130f0d3546b868d509b031d1c379c8e511ce22dc3794631910e18c237cd38d05d514e637c8538947f2b7c2228a3f04a6151a6bfc0a1013a0ba239dcb2f0b562cca1c4c73b07121c52223c4472e8135f619c83e707b535ee395874711ca20bcbae8fc89af3017412c4d75848a5b826b8d71316492b4e30d8ad291ff03d474443638c360d8a2edc5670bb512b625688fe91371ca444d4d6d81ea3f0a1f1c6eb07c50e263868388947356dc51c402783ca009a492c39b1249357e08891f29abb01bc6f544378c3e10da336c66d0d511bce38c86f29403019496149b3978e26ca1c1c38314011f5e01f87d68c4b16b431249ed813a27b23e2c1d10f8935660e998609107108c4414d4788fa6252113c0a1044d0f8e3ad83e290e70c5c43947d5839a1f523dec1850f7923a62db88e89a8703fcc8a49e99c3227a26a0c5b731cd0bfe17f92da8dff1c7437f4d3782226142647c7592b7d31f62e58c7c93bf57044ef49d3aeea274a63acb7314ee07e45d6495d8f3a539a2e5cc750b9615c464743898e260e24c37446b900a1acc56343c3878a0f0c4ae42dd88d61cfc28c8f192a1502e616e80b897b314842e996f297ab2f642b38bd49a6b32d42b38cb0973b2e742d68bae959f2b3c5ce4d2f966216c45974d2b8f42330a694d3bb0ac134860d48125034d252e4a5878499c714646714d1b83ca1df2685c5ed27e133e6683856719f1342639587291ac533960db8c710b3e1c4c8934c71836e16825b4c39d16d2453a62bcc5718e123f638388fc99c719cc39e80f128f617b42ae46738f2263544df8672997314444514c03878a56925fdc72b19712fe64b78648953f2a7c5fc868517f52a7e349868d1b3528a65148a9f1c012aae55586850d26300a558ce270ace38e254dd6fd19f528865588741153653c45104cd9aae655d266ad6ff168d1ede3db8afc999f2e6c2d88b8e944b0e645124a0594964eac50283fa99932d142d78b4a998b2d1c2d88b44977b) (ReplayFast.packedGroup 6 0xf043c392930e1a1c0446685e92482396a2b7c2a7247e47321b9c741077a2f1c1cc87950e7a44244518c031226147c012c36904160fe200bc0250ade1a4c860801714f60dcc3db90c114461a4c342871730721ae436389a28adf430400b8b05065e453c825987d19910dce012801721821d0428698390d8e12b2012c02506e61e9c5ca8b0b0d622aa21b9c0250de908361538a451856382c00f8023123a04f43888beb29fd04f609a87e30951009600b80250f4e083409e8a9f0d8a3ecc4cf87b6827b083409e931b11ca20bc3588afd0d621e9c91c8d751a3d083609e80252636239442290c12e623ecc8608017229e0a5c5b098c106e504f65118016804b1e9c00b914f209608344a98a9b1562289c3938a6f157a15bc09e80252ce209145fb4abd9b0e48e460b4ab19536005c3d38a270d622a7e5548bbd1f652a6e00b87a7229e412c10689532182289caf5927916c1254e3a082a106d2515c10484ff12a508368258f351fa2453c10697bb061a1afc5c681a094f729ec532c6c7307128a62148cfe8f4f1e9c59e4a278e46375a511c32f112d268e54f8c1d17de1ac4941484f81b637941fc47a78f4e005c42786850d2660e43638bdc909f005c42787a6931f0e8435c8626909f263cb94884e931f0e7427a8d2f109f36345974387870e268a40dc6b9131d1e9e8608b368de70f8c7918d6e802f005c36ec6230db916067e9965284c72c941318d111679098e472826286bb636467f42638e8e6364aaa424d956a34ba00bd0c10e82005c53d84ad0a1a093413187b70eaa2c143428bdd2a3a2fba131cbc90d0a2f2a126c75521821c5c349868d2e62328c70386b50f5a49541264017a1821bcc00b8263179e30ecc6c8be084c71edc5e14017ae7e430400b8c8b04c616049888d1731b232a2131cd131aca319c6534017a636239441786f3002e0d744274017802e43041314017802e43043d3881a933f3ecc5549752909f3ecc554972890371c8cb4247a7a636239441787550e2e16943d3835d11951e9e98d88e5105e3ecc58f86b519de5c4c6a447458ae2267a379d0c10de61d1461d8c3f17e62f84b818a228e8b4304379973f17722c943a2967c8deb43045dc46f38dea430498d88e50de62bc46888af28e8b22dc68891b516711bd600b86f526362394417835d0f423ecc5548cc30e751bd686086f3a63623944178b4d2e0e2cda126c6930d1a328c68797131ac5005e86080170499197e0868d1c86bb1acc40d86b10de509365c4824d14f62884a79957311ca306c41786f4849b2e24b9f865f06ba47c4126874517aa3ecc7d48ab08e8b3ecc55885812a61197e5c4973f0e8a23944178be90dea574432f46f597fa2e3c359881b0de735d4624465f916e2d645dc8fb50b0254c470645f59d5e3b141418e56802f430400b86f30cbe14343a084ad0f4e17d2379cccf177a2ad439d465fa1821d0428684ad0cbd0df61cc851f07720fd200bc7412182005c1be4671813e028c2cf465f924244621bec5b30ba60d641b485b30ba60d642868151095a443481e91932bd62994121884e86b31e84b72424d94520df200bc35908365cfc8608017049a37cc51091f106ba0df49678645153609141238bca86fb35443a388e5105e33e41be97131f6630ea1becc9119390d7663c87470ace23941ae8c83105e3544b708d06849b43041be401786b2106c860837d1be6093453d94f311ca20bc44380170cbe1a143498be717965b8c5ee401798f2005c6fe424d9be65cfc3a288e5116e20bc443824d0cbe4b3ca8b8d5319f65b8c649465f8dea3362126c74511ca221c63c865f0ce21acc126437d8a1a11321acd0c1089a143420d8a27157a1134286973f171235f45c48745089a106c379837d06b2322a513d0c1089a106c2868a27157b5cfc51091f11579289e860844d0a1a2e245138d7d94f61d54a6b8c1b17fa005c3468e06957b2e2455e8c7917fa159c6418e00957b2af42b38fb316b12af61ae86451f6638da513c79f07323c3c704973f0e8a4304226857f08e2106c55e8afd144e1154253840923ae0a6c8e74a27804201545134abd97fa1bce4728717157a3ecc3798e2297fb1ac435a8b1e978b26a45e249cb8d72272a40cc51910312e2e30e86ad1716296255ec88715792bae0aa81a886fb2ef45758bfc86830d041be4d2b9b26197c6c74cc99e6a196a2facfb30be91bc63958d6f1f661bc2662c6c914b1321e1de867498cf50e4b894c4f8ae2313a5fecfb32ac61d645fe4c63aaaa35ba62dc72b1af91bd637a85351b8919b61cd82a70cd91a0e34181f69857291402d858e98531cf4beb96aa962f079c0784aeb95fa1ad45784acf9b123f2439d4abd9856232a54bc56715d525663d08abc91bb15ac32f481b8d621acc62d435984c64c6c4728845116e1c9c3aa83591ade206c46e8d89198a34ac66448dd8eaa1c9c6b785a52636239442288b707622374c60981512ee06ac14b85c129d22c5c4ac841b290a62f4567481b9b362a5c58885210ba61e8466191b52de62b3a1acc6b10d66318c62d98c1302a0a5cc5e8c8684c74c6c47187270eaa0d646b78c2904c6317435a8d4884c70ec4131435998ee2d8466787f71699098e98d88e31072239442283cb12ee137c3939815068263041ac829704c662f440d86b51c0d30a66c586b518cd306e00b8c1a9787)))) (q (q (ReplayFast.packedGroup 6 0x9363aa86b32ec609322cac7270e561894aaa41f583ea1a444d381610c5a16543cf832f3072140c27c850b0d9a251c1dc82a7136516560fa85950c5a058434886938a0601ba2cac1f50d22058431683db0b2a5d3ca2389468b2b07d4349869102c216542818c148b2b07d42ca87550d221d04377874319c231f4a8e8ae08e871a4437794f32ae623943598637105e2c3cb708c468de71a4431689470b2b140c0b0424d8fde318a0fac1f50e4616540b085bd2d1107d62ca8161127605847e8832f03ea0a9c3bf849f2a8202cc27c8a2483eb0584283839d0f3e3f443788d95049a5c3c5a9872b1aee09343a388e503ea18c638c8b6717422d4c3188baa8de316dc25080e50e0a1c0c2cd94c52cd2079c31ec6cd167d179e1de856e838316f428d84a111d2070420d80311e4218f22cac5950bce058437887d70d921c2c38486a7097a5d7a378c24d0de1179e0b085e70e7a1f5a2f3c24d1679165612685e707b616541268c870de3636459245958fde321c6868cff0ace1d2c472859518aa1d6cb9045959a1a159c2ca45e7849a0f6c2f34625b1b2317a2f3c6251b0a179cb87872b0e3263643a38c6516222c6458d8b1d11ca1e146bb45e782c21bcc2f38ba116a62ecc3784625961a2ca45938b31166a1acc3ac86248de71acc2f38b248db3632c4e595ca8c27128409a89250e1e249a232cb5d03de2d6a1f1c2a729ba1f8caa083b8849b1b740b0879f049a0e741c4862f065e0f6c98d88e5108a20bc1f18465123235d411d914f112e0a5cc608af688cb05843a08b4908ca353c2d3850315c11196b6885a716950f8e0b0879f073a0e24317832f263623ac46183e308ca1b642d3861319ed1b663a0850319c1184e98d88e5110e07bc2d396f088cb18b46818bd70c2a60542328cc70d720a9c2edc7a50fb50f8e69a8cb50b4e32ca1c4c0e50e0a1c0c1c4424d87b64c6c472875502c21c64316824d11960f8c490964687c74c6c47288b72ea21fbc28d83892e9e184c47443db8a0e05821c4d66929ee1ae46ea427393463642126c62d0d662c3c5868243924224620f7c42711b9058612180e904760584358931115521b74583416182c21a4c35880e904764c4436e8bdc82c3058459e8b270e561ac40f780e904760f8c12697291add093639180e904764c443798b3907121cea0f7c5db126e2cd20b0c1610d261a4435880e904764c4450e416181d208ec358931b11ca22dc322841b105e1dbcb2395a9049a27b4b9440e9a18203a40398b8e823f242cb49407382c209cc08f89c3002e0f6c106807301d24304b9881ee87b7270c07490c12e6207bc39190c101d225d436c41ef8e2e2eb45a68bb90bae55ca08fc9c302c229ac13986b501d2430428c8017175a2d341ed87430672000410691f923c22d840398a770ae2047c0f78bb917022114bf28fb7052e290a3a1c8ef10ba23944228b4d07b6000410698ed16c11b6636488a50db109ce0b08a2914d627f409c8a6f13fa04e4882905f12e203a486087170f3a330c7d78c770b82627cafe98b70a1a1d0c42a82730d7237da537c0e921820c145a64a6ba18203a459b4a2982c2430407489c30d6a28a44fe813901d243045358fc9105a479c4b8879d09ea3ebc00085c12836329a535c5d518b928a662885d5800213d20b0c1610baa43040748ccf166e2eb45a68b9b0ace5b04ab98757177224445d241618baa43040748ccf02c1288e92d96d3266905865118b4d1aee3ecc3ab8bb902c22e922eac9c301d243042ea8bfd000228a45d68b4d1736159c8f088e511de211442e98ed16c2117455b4a458d1a2c12514c001175a2d345cd85670e962394477884510ba63b45b08897054e0a0418b87112f8a29445dc45d58baa03a48608a23960a1a5c2868b808bab03a48608b4d07b61cac000874711ca23bc422885d31da2d8444b85d502d2247a2eac5d5148a1c44011813c9387005c86080e916e51fde000839e8bab163c52294ff29ba225c082801f03ca06f4c6387e30baa12945354281a9ba49dc44b424d8d6234bc7d98a29057903a6074824385021a4c5a2872b0e8e23944178d75165d03a614080170d622aa44e182432e5203a439d424393861ac4140824315521a4c126873b164e2cf498d83a911c623bc3fb885d1652339c1068b0c93871ac41408693057a10a43798aa9002e1d041b289c31de235da4e1cfb32182270c65e89e31962083465687591ade41e45fd42438502005c1218ab51655090e35882811552288c39582810d621a4c00b86f3057a35bc12184290eb2311466b820d197d288e3588281002e2aa4657428195fa0a043428691143b2c1c71f8afa85032bcc1408bbd0f6e316c57a428195e61ac415e8281083610a409c8aff15ea24746bb8757160101ce4888072857b1c5c6c086ed0dd60af24f6c8252a4a04e45674595aba21654ad545db9662176c59743db9c222c7a140c2810dd61bdc1ed49a3b1b235ca42ac7411bde1a445504449ab821122314c01f10a9127e314849e80db147403645f98eaa17e22ebc7550bad16a62d497b485c30b84ae7499fa212338a4a9c0d9181d244e1978b6890ab037c60848478c3633023ebd0a510a91e9e38e88468ca719c43294383813e0e0a3c3c4830fad041608289ec8deb16d450e951887831e5436f4017802e1e5449e826d0d920cbc195833313fe) (q (ReplayFast.packedGroup 6 0x51a4b028597218218742c9867501461c842388487091a14342888a61082631fc185935b05525734155879f13f241ec10a80f90aaa5f7207cc11503aa06240bd883101f246dc8b88f9120ee3c6c3c040f990620f6c07c92f10fda489443a87bf05fe3e2c7c78dc731fd0bfe07d808481f33ce4839906501f20bfa44bc4e128d21794b0248319b9a20c4149828b224520c67ba82891ec5208ebdd839d0bf5040e08196d8809b44a47be9183200201348c640e7a90e039a3c2c22b055e55fc63945e98d921e44852893d04da044c27087850bd2294438487d7929640ba2f4c30312d617a494983c52afa03a23c2c93d09c209b408986c922da3ca401a830312d6300c157476fa9fe1c4409a474b8c3a3d4a3a1c71b2e010eee1cd87210c2618740fd82a72c22127c4e98999062a53fc64f824d23ca0eea37fc71d11ad1bce2a68555243d1bc606d947c8db32394471889923ce1b62377c1a704c22a0236dc0fd05e2351a340d0190d023c9a0bdce3302f50ba615182e88d272f8c5f2463b803e376231ac06500d63e02318d12d09b644ca312c39d07ca17ee64c8c0a878f54a451c851b0042487c1e345db89425e722d4c43f2a591656a63932686ff0dfca86982516a9111e223862117a515d6abe8c7e89471874b34449b845209da235d6cb0c890e7e1cf8b1c87870f0c53e82451515106625184310831119638c85b104311146a1584510a890f863aa8dec867f000419f86f087b73d347f090bf21b6013486f43c7846e290a1e1c24714fd07be12381ee873f16b458c41ef8e3207ba1c4c6db0d5102fe6e886ad09da02fa1c1d1771e8500be00e802f08a660b21aec6230db637ea12ec25d04564f8a191d21f006d07d654b978283df1eb4aec8dec838300d4b1a41618aea2aec6c7401784ae005a090c1210d2205843168693038205840f786c708ba141c71f81f4857b1c64359824723dd07d60fa81610c4659a40908691057a2d0c5968b8716fa0d745bf42bd81ae334c6968c6d2e9654720f7c1610a0604843428691170507063798120823f38f4b34884b0d72047a058c39b054e163c05980b1093e02744cc89d31c520f0c4df849b0d5504161cd82a7112e163c24f809d016626644e98d99020904860b081c1024242943c881ef07360a9c2b79465078a126c4c341ef82c207d409081c1127e070e3c886c9000219d46858f2d0c0e0f1a090c1c103ea058431683db057a048439185bd038607bc22e973f0e8e238c8f3838307420c8c1c487b3062e225c11d891916922d4c1d58b4e871307041ed82bd024218b40b081f5038607bc19187230b7a0e0c1d0845d2e7e1d1c472882f071234ec6ba8c06871325dc2e28b6e864705840fa87230b7a0e0c1d0845d2e7e1d1c472882f06461ecc18b8897047624645a54383854e127c1cd862729ba0e4c48a8382864734cc6ba8bfe83df18b40fa81c107b60af40e1812103de05842de8d7b16a507be0fa82b102c21c9c98d88e323ce07bc1918d230d721e940c489772a92171453989690a110c8e98d88e323ce07d40c48b6f212a2d020f7d31b11de2174472882f03ea3494bed897707960d3426f824516e20f5c1ec80ff05ea07349e3832324b6208c5088a0f1165070eaaa874711c623bc8f383892aaa1d1c47191e7166a07bc59e4121857a07d41ed81c102c218b4090839b054e11747fd849f2e7e1d1c47188ef23ce21741cf81c316a624645bb823b0503163c14080b31331070e0fa973f0e8e238c8f3839b05620f8423288e323ce070c5cb9759168d070e47191e711ca226441785670386171428b85a90e221b620e1cb4912c6259c5d396931aea506c35e81c288cb5c3c7d987550e8e2394b878b4b17462ebc5cc89190c2a145c31d883087c32dbc5b885c53196263c4bb439f83ea18b41c4cb3d10ba0a9c1cd8b2b07122c9cbac8b32871332d4b4997c50d720c5c2ed41ef83122c9c84a8b3282430af46ca83db2e1e1d040e081610a060e240908db516a61d2cab1872b0c622392090c62d128e4c6c472888703de0484182c56b0ae22e62090d31b11da22c447288872e1e3ecc000839f0bf6169c5a4846502420c121cfd31b11de21744728887105e5f6c1a686350476288c69541ef83ea1d046d18b6f03de169c6d843898c5a251c3a0955519c21d1c47288870712295459e43899a0207bc67b42bd87b605840e082bd067f12842db8f550a424cbca7b81e70dc20cfc59f42bd87b605840e085b71eaa00043784273ad2638eca0d42638c2a1bfa126c2a7071d07060b081f503821e44126862f073e4294519424d82c2140c13181610382355c3a0862d00de093463e874b11ca221c1398b0f123218b44904273989607bc626424dae1e1d0435998d9049a33841f04263926e0702126c6b30e8e09ccc6c88e52e420af43ab842719e907061318161049a07d42ca83db0e8e23940e0846b03ea0e22235c5bd1eaa146ca7b85c112ee23e456341c18eaa16f445b86b32ec65c84ba88f550a3623e40e0424d82c2140c1264389961e2c4c58e8b1b161a0d761d488d8849b16541ed874711ca093459287411b6a1acc1ae8b871766574a126c59507b61d1c4728887049a0e2458c8b1503de2c6a1c4c1f502c20f6c2db8f55049a18947d9862d0712148447c4389873e11ac1c489770dc21704498462583ea237c66a97351639) (ReplayFast.packedGroup 6 0x5d49ac902c830713647b080ab2262060c044902c8a0b02ac04844d9830e44c20fbc55320c502ae0898107021a44847f78f6109b202ac8f681f6815704347b080ab04d7033489840f3890644d2066c485226902ae3dc886b25fe041c7f78111217a3aec05580cd019e07340e581c7039244cc894909920c65284c49836f223e551c879854d0aa644b2055c7bf0ffe1eec3e387b90fe213640868f61022242f40838fef0226448407980db015640b487393e503fa35b487982b107aa447cabe822b22520dbca9c93b7213102ae3dd87c7015644dc0868f61020e3fbc089912104d635b4351911e84d71eec3e3810d1ec2041c7f78113224244bc9c0912d0a0a121cad8912b095e52c4b28826b05620ad431690f31af2447a282d12f270244b405591371d761414019812902562512282c7bf0ffe13640868f61022242f40838fef0226448406c91ed0a0a17c47eb8f6f213114160868111226242f43778c0d0aa613de2fb913289b3043408880d90c8502ae89885552256044c89082f5021a3d8403281071fde00ec04a8111217a03cc2408f3b0f7202ac89984df039a22ca055c0f3022604340838fef022242f42aa912b1ec200ec2408f3b0cda1eec3e38187224202ac84c88ff1ada029c3de912f223e0ac4816805d0d4a192412c40ab8f761f1c3dc85552256044c89082f5021a3d8403281071fde00ec04a8111217a03cc26c8d43116644a40e49063025a02ac25796a3225d0e2e1c5911e815702ac15a958b223d136606c80db01aa137426c912d225e57e42cb84f70a0a29a487a84568cdb1b6c3dd45558226448417a810d1ec201940838fef0076025408890bd01e63aec336912d09ba44c423d8f3b0f721eec43588b30f8e07340e381c92266426483186830a9b04b40868111292e04b406a85550a9a116c1fe8a148db71f1c8908683a74e43ca321c1730c8519b624380dd081248ac90386b930bd190e85e8f611d9606049f7902c8c6b229c9ce44fb8de22592224ce770ed9083e120888a823f169408f84fb02422ae4a90820f0fde308408f84fb19aa35d441988bb236a1b745ce411f823e2e24390970f0b4a5a143cf966d1e6243021cfc23b2181047e1cf8e8919aa2e24b8788df0c3a047c2248ad4873f2e246ab970e841f00041cf4137841e214c444939b026d05de0bb86828bbb0cbc1ce983909ce0ee408387348a730a84173435186a25b2c41a8643111a14e2259c7552e4912c6af581210bc10c7e2cb986485331f2c25884b309ae026c07b93e5272207f411e8299063e47ba054d7af0151164e2728a408b1b1c3c38881368a771ca449a96c4880f0264a2e43e38b0635621edcbcd07b6295cbab8c5287b730e452b8ca4876307b44b243978f321d3a1bac61d054e193c33680eb18550d9e17f827486170e64153832f229e1dfc3ed9177038201641178345248a26943f183e32c3d0bfe1b4836504165eea161c25304a200da154c11721c105ee7be91290516462a0b0c3b102c235a40bd41f583ea101a0ddc53b174105be4cc8396809b1874a34804d0a1a1e7428990f126b617744ff404da8d206ec24384e12c0a01340b796ee836b55fc374416f8376144430e9469091a121c860823b09c25814026867501461c2c0da816f0456296463f86e10d9a1b9415481e30ac10aa638580a30b3a27643b58561043705649cd83f904362be45858af51a7e2bca0b7c4870e161384b0280a313f2596c2ce876326b629840b785608437062441841b5a50e08a46b389f921de62f43b181b5223906ee860945b237206ea0eacdb300f906eea34840b09c21c8430e90c12c0a43c428d804d149a03e491587250e1a1454089810d020e03cc9a6979b0e720754018821b045609440dd85ff06ca56c431a82a908da0b0c8cc90d91fe6469c8b584db039a26148fa42c388da0b0c7c390d72266465c803803b1e564cea161c46d03b20b0c7b991671b5a4482161c63505fe136c1858095058647d2185cfef1a8e3c72161c7b7056a2c0c58482c31d9a43142fb974c85ff4544a069002855346247be918322ca44a48c584db0db5075630e946909c25814878851b009a29342da897a82f72bbc1d88abe81f31c5490f813313f1013627080a30c3a225c07c817b0a2a0434a3490c109c25814051840b0c3a225c0bd80f928b643c4a8c801b0e1a2b4cace861d0146225c026817b8f3a4d6c496404d89c251a4b02861d01f243c4a8c804d0816028c860801b0e4a1c3409c86752c86225c4ef859700c208ec2c6841b0b821c849a6855502f6075435c86e10d4659b41cb800105fe0aa4629861718a90bfe1548c4f18a50aa61a9882d23ce1dcc6558bcf18d60dd465041d58c3a1aa4374966f0f3e28241b382612b622a14bbd417ba8b604e411d82b103aa604c0bd86b905520d4c41691e70ee6383c7028d4d0ae22622154ccf319e233b42b8861683ab1db44c086e12afa1aa20bdc13904761244c0986b902f60d4cb9495dd10fa22048f388af0ee634643a28d0c82f720cc416888123ce57743b9972a809b51a430e80f921e2028c86081390cea225c27096050b2e08ec2c680d7009a1b84366966d125a285c0008b2d0e3a0d4c41b8b6d0ebd0136a34840b09c2028c860861d003648acb21990513be018435486e9302659bc3cf898114120d9c0b395b1009903e644b89df09c2))) (q (ReplayFast.packedGroup 6 0x44b40d6800501564cc4a968151046a3a3c0d342358c120012095c0411e75011e0028047035a417a023c0470a0e0012023c12b225e135405586771fde06b489584af008e0ffc8988473000a17c40c1944510da21c44318893085a04842be412b815619dc7f78459000a17c40c1812b20c60b843188609217a08d4c779098846b08d47eb412ba26206b4895847303063c447b091bb0f7221acc2591332d4604aa170d131035a44ac23980050be2060ca228871244a224c9f6857d213203a40938f42835b001417085b3082a44b422a81ad23fa44ba22ac415225a44c423d83ae882b0b8429f841528e906b605582e1099e3fbc00285f10306135422a8f6101124d648318197217a03dc0d6445581560b842678fef082f44c40c1862c85c30b848969131240a3d8423d92051ec264147f7805f030646ec3dc87bf258e224c20b852b02aa049409386a520c5105e89880050be2060c2bc42e1800a141c20a94750a7a481c39f805f000a3ef43ce966d09e60b8220ac455024a418c09390990306105423884890cba3d8220ac12520c6049c84c81cf022a44c400285f103064bc43f392250ffa1efc7eb90bd24523d8406691ba875f48147b04343a23e35b489041ad8392250c20a87f88257426400285f1030612048dd87bf0ffe3f5c95190bc80ef48342ac4045a37603d4a394005800a02ac02284c10ced011602280771ec2122c89680ab0112418c095912b07fe44d400284e1014611c40c18503035a3d6c2b0855f0e7a248c84c93ed0fd61fb441588752a7a116c89b80d1018a253437291292242240419290bd07a6065c10941ad80ee3d840228751091644c40d69135025651a41a18a2117761a245db414f89ba585203bcfef00ee049c84c804508e2060c8dd87b9258e04941d7407780ea06b403b8f432c6101de095912b008a06b47a1913508e23fbc87986390a0603a47434005a262001403b8fee800b02ac002808902563d84895912f030623fa03bc057035a4d74002d12f025644ac0228471226a44c4002805700a201747f78f6121e658c431c9650800b418c897841703060114238848b225a6114438922527da4264095912b035a053c0cb90bd03924bc40028077053712ac2578f351fdd01de0228471308a21c4449886d10c604ac895840103060a6c216857f024201dc2be81e709ed105e831812b2256011423881ad03063d8402083f70f724b1c9f6841687ef3d840c1808323760fda095c04508e206b40c1805f091a121c7b0912d025613648974455b20a3fba095cf61225a44c409591350816138422a804d2fd61b6a26cd90509b23fba279c9a72269123e27980f0882b21ac963845b002a4bc21fbcfef2b624a94b18438382422e12162c33918b23f22022c045225644c41fb8f6109020b140d687511c2633840908c13048a0e0c87942c5835a1d448988ce1027206b43a891311d7a123c20a8c7d01563cdc94690f3058a3fba20ac045225644c41fb8f61090206b43a8857303060ac420a8da30d06193442393d50d6e3fba341d131035a1d442b981391d7608ec1a9882d10723d0c4018129108e5aac57096e91b691056022912b22620fdc7b08481008206b43a8857303060cbca2b9121031603f4831836300fe10543dc94252131123e08f978d15c110ee4478f60808b01140d69474882f565484c41fda3764f547f7412b8306132c25e8fef0c5a44ba022c417225a06b40c18ebb0256049409392470c76418c84c84ab039e4fb43f287e7244a1f1c3fe913106c61584614855f0b821ce45708db519c210ec7b09229217a132c7f7804501ee5ea40fe443b8f7e060c23d91bb09963fba20bc05f035a3aec9e894750252105c30d914a882f10245464415824e1fa21fbc0ab111d0ebe9f69062835b02ac1d7843b225606b4897840107ee507c6f19133225a14ac0c1913108e6203cb5890bc87ef10ec0d6912f08e244ac200852b0306521497e8fef008e12bc215886110d221ac3e19845237644b42458f60835b44c41d780ab09c2145421d852b2a4a12a420a920d006a00cc1fe84170a8244ac97e8fef008e1dac3b1912d08e213840518183226a123c9ad86db26d642f407b880f226609a4c2481eb213244a41fb906329021f14053836f035a0ac41578a5088770ebc055853d1ffe10ec23891350d0647f427086db0bca29340f192088db7269c89680ab01e2104c17691370caa1374b8e4683887612347b083af01563ffc896913100be44bc0c1862d0cdb503c7f745878b0e15ea21dc3af01563ffc896913100be060cbcd945b13fe44bca078fef0c5a02347b043af887644b445584bd075d10ee45591310306132c25e8fef225e10ec336818d23fd10ee25e912f088a10ec34190bd226212ac29590630c86100c0c1806f101e611414d913310e215fc27285ef244a079c352d3ed21311a0e89881831156132c21d84bd1fde44bc914866d8c5a3d82321c479226918b623d84d988061354b2591ba875f62dc9034183815605cc0c190bd09b23d846ce81dd042213647b08d9d226206148168173024a0eba2a6c6e5224113660c190bd0a9a1824899913102e647fc89584d9091644d4896984b10da218c9b593fd205a60d4879454d830642f42a6936b20591556187911e8a9b44c40c190bd02f2485483144d982e614120c1c173015613647b0818320c6) (q (ReplayFast.packedGroup 6 0x11ec8dd813721321ef40d881ad225504de0698f61030644c407c912d08f646ec3df88930f76218c3dc886b0922073c8998005205a165c8fe912b0a620ffcb0a907d0af6204426e86850a7503e624880d3039e44cc0f080ab064213ac7b091310146001420880f92132165c8f281bd037e5a8c00f813305560694512813681f3104407a8005205a1ef40e980f92255034e8988005205a060c0558ebb028a1044154912b0a62122c90081af038a418c170909901a6463a170c6230146076c4e382e107120aacbf34307882213a491582e104d215a40de42e188ae028c018801f0266148a154c0ab31ad05160028307225a44c415482e120c611cc0a2913485c344c4002902d030602ac0c8808b00aa44aca859430855344b48988005205a060c23882e1225644d4298814520c606441549133309621b494c918f30064262154c6092429051689683ff000a40b4298806b03e2010c04a818301563ae475e811704b244cc0f082a92c2a41f40678655149e0514a1086d30fca1fb419e911f10c6225410f881110f615ea154c531008621b44388863112610ac2bc85af096a499a12cd149244e612a0e2c1910a09058e24881cf000a40b40219131030602ac75d80f7039a17dca1e81ff09560b843fe912b25c6612c896848b02c506be002902d22623aec0558163097a44ac298841109d248ac22b81af038a15a20e7cf6101ea01120e2d133000a40b4898912b0a6259ec28387372b9e15cc70981211ba6386c24085f71ec2064485e41af8afe001481681830aa6165c8319099039e3fda0b1c41109d248ac22b920d0a2a216c3118ddf2c72174c2d98715071a156a03ed131000a40b40558ebb09824834a8c807d090e122c895913528d23d8429880fd224202e48798f570c72308a03ec4c1241a13a428a891f000241ea022d12f0b8244c4002902d1ec200f40c180ab09c201f4022851508e201fc3dc87bf10d64b1c43b88932292418c0b18fff225a18c489a86db08c207140f486550fa244a4351846c82c71384055851508e244c4002902d030644aca348531309644b4906951902c642f40d485f715b5058e89a80a3030602ac9cd82ed0d9a44dc26f86c10ca228842bd4045800a40b401e81830956130425e8fef22561204022407d8a0e17c48988005205a3d8401e818302c601f43df8893035e556489541af800a47f4a8c850d21e2187422641639ec200140d791fd2a32058a0d7c5f122620014816803d030644ac2408531151d058e28690f1089a191cb184115875e00148168043030601148dd88f709561ad43dc87bb0562213443592c70fe24a641a19121022a42648c7852b23964e643728005205a04640558a592afe0c0c1b786a713fe07140d74115a24201844d38005205a060c08a86e5226e29647de912d02c60ff400a91bd2d2d045689082b100c208ec002902d03060a5c12c957f045654e4181864706de44a44669133022a0504164881f24aa5b84154935f20c6105489b4115800a40b408a81171352418c353841583c601ea1a1c2b100c20ad49a2911e863f102c8e0920c8533154c0d141d3814600148168043030646ec02284ab241a0c7c2bf81b121310746055867881f30744238840b09d248ac22b800501563aec25e885b0c4603e428a968f13fa11320e8c1d108e212f422b8623241a293487841d188e202ac8fe84bd0b2e58e46f141b1800a40b408c87b90f761fc43e381b10156074c0e89133225213ac4b6895b068501e6831801983920014816811700ce03dc021809b030602ac75c8ebd20b601e43f287e7244a17c43e392990ffa3cf40a18141095612bc295912b00aa12342278de307fa44cc14c80188613416c8314235800a40b408c8183226208d4a0a8f61060f0b84895414f815627fc2708005205a1fd49db814f224225ac1838e58829f00148168119038e1fd40d8857f015627fc1849137030603fc0ff913123fa44ac002902d0232060c0cb94150bee1f64899886b0aa6053c896430983060c2418a9121008e44a2170c40b00aa12348e14235800a40b40cb80fb2eb61ef4899912b0aa647f4896857f08f624320cbc1c7000a40b408c9063032e3d8407d90ab0f7a1fd489581b1035b15fc8fe419783e200140d19063205a04640c191ff22565054069d4250fb1011e07f93848067612cbca9414800b06b4002804720be00cc8318125035a44ac8988f111ec212040cb40478066418c0d6912b226200142f881830f7e224c82f8f111ec212042be81ad0066418c002905f024a3d0c28380e8806706b4895818301a6049c84c823500663d84020942707ed00ce06981290066007c0158031008e44b475d8523240108d60d6912b226207f623f913481a706b489591310156034c23884810875034e0ac81ad000a034c84c81fd046a3d84028905f02a908d685e81ad225644c400285f1030601d409581a70f7e1ffc7eb93af1fdd07f60699099226200142f8818301564fb43f69225112a1efc2bc852b032e4d847b04197830607f2069c067046a44cc0eb82e1292a06b434d952502a2065c7b0836f0afe011c89680ab09c622240aa82ed000a17c40c1805700ba3fbc8798095237603d43dc80d325fe137caa38555226d0b868988159008e44b40d6912b000a17c40c180ab217a3a3c7b081a702561efc44985790a56054211ac159008e) (ReplayFast.packedGroup 6 0x269c05593bb2be5012e9029131001642f4002902d030644ac298804b20c6064490a882514e1012e002902d226244ac2988045225e100402580330916138c00590bd030602ac89a89a708fe4e347f784af0856218443392c70fbe45248c79133213207849e780470f3e0df455684d0806700cc896800b217a01148978005205a060c02785f10c1244c4899807103223d84316847b1fde6114c8288712256224caab4071808a44bc0c19803293242642c18a72809f002c85e8033008a44bc8968403000a40b40c180ab242a3d8401e91310c5a11ec7f798451012641443888632256224c9088531095615ecb6c8072806700cc022912f225a013cc2286432261013e022912f0806135424a886c806700148169063008a44bc89684d5030612ac019912b095e3fbc79a8f612682012ca22887110ea48943e180c1149d00ce255912d001642f405599051fde00cc7b0848d0ac2011e3048de28067011420b912e803312bc305400b8032011489780472256002c26b81cd01360014816913100fa3d840199099009e15fc03c968700e101e6022912f0136011c895800b09ae073400c807d1ec2001481685310802060c238848b101e44b2027d131008a44bc00580472256026c26b81cd003201f47b084010faa228443c829b092500ce08c8583121e43acbb540198032418c002902d0066046484c81e300f25282019c01920c6013c8908033223e0bec372913680670064831804f22420bb4023912b00160014816818301421b9489b8301225207a4478912d006644c2027c0ab05e60bbc17a9129223e44dc05093ba80330114897804722560014816800b20b601fc7b080191fde4e34002902d022e011489784d7030611c4245804f225901fe91287bf0186011c895818325b244d203cc09f01560bb407884e7226e0c0417d838b2251011e023920504d63d82035c4852261011e898800b039a001481685f7075e00f479d92f526f5002e0f88045225e001481691332262002c26a912d00d6011c7b0803d1e761ee496385530611011e0f89133008a44bc00584d5225a001424580472256154c038c005205a44c429881f1008a44bc0c190630346045cb0780bb1fdd01ae8988005019a3d8402381fd2255011e14c91fe801744c400580cd1ec2011c902912a808f44c400580cd1ec244cc022912f08e644b405c8fef0aa601e2005c00b226e01c48949131000a40b40238f61007a3cec3df87ff00fd011e005913700e244a4898913303e201148978005205a02ac045806b008e0bcc23691210da60a140f381eb21e642640d1811923fe44d489586390802243c40888690fc101ae899806b225a019c0fb408b81fe1532023c00b226e01c489481cb008a44bc04d88b30ff2011a03fc1cb008f060c023854c801701c489481cb22620114897809b000a40b4180800b225601fc7f7804301ee022c1d78065014d022e002902d00fe3fbc07b807122520c040e5913122660114897809b01163d84032847b25ca44b485581f6811711c4002800b225644c489981f10156015404581a30aa6190c89640a7a51e3cea03fc00b320a44aa005c07122520c040e59131008a44bc04d8005205a060c298807d1ec2029c00580bb1fde02e403f8045225e1004002902d0096060c21588670fbe050a05dc4af20d9029e022912f013644c4038912903960c0403e8f61000a40b405380b91fde03dc25799090f9d02e6238938c814f0114897809b226201c489481cb060201f47b08005205a14c420d9133014e03dc07f8fef224244d405c886110d63efc896848b241e1814879864f0a924faa05cc045225e1004002902d0a62012c408842b0c7212ac05c90f2814f0114897809b03960c0403e8f6108020014816853100964b94432829b085501f6032848101f64a3c0954071a26244cc0f88045225e001481680ab03da13944b2911f00e244ac0258531080201f47b081a900ca120407d812b0f764bcc431842b095e3fbc04e894d226e101c0e381c92132418c096946e80fb0014816913100e244ac2989133008a44bc0c180ab00fa44dc080894d1fde027c257906d0232426203ed13303da02ac272896500f901fe2558f3480fb011435c86aa80e30ebc89880cd01f60014816803d226607b405584e512ca44c479d87bb0f8e64147f780a71b82045489a404f883a1fb443a9444808b01c47f78045009e02ac26080b6808b01fc89980711fde44c42488f61008a03f489084c100fa02e4896847b000a40b40c1990501d244ac2988587309501fe03f807109823fba03fc0711fde02ac05d8005205a03e4895804b09d6034c84c8119012e01c47f79131030602ac15881370046013c02c84a91ec243cc2bf80650902243485e832105da0a8c88f821f053a205c97987a900fe0ffc03e912c826f01c433640f980e207447f740b5803e0d1ca7f80b481a701c47f7849101563aec26080d3226603e42c88f3520f63d8402280fd01f6448485e83eb05be183cac740f980e234f47f740d38b2e34f2038d131000a40b40c1804301a642f407b81632266138403890990b2e47f489585312d46418c08b877720da17c425589230e7a07ca038c0d3217a058c8998005205a44c408c81c7032e07ac07c87dd121e08d489587fb23fa1fcc03840f98ffa053a069d13101460014816818301a63d8407a80f9225a))))) (q (q (q (ReplayFast.packedGroup 6 0x8142da822d0a7e06fc28c8fb7006e05ac10384310a323edca2382050b6a08b401b816b0a7e16e40df872315ce581411782a703860a943538a8924110a9690b8aad0b1908be00086ad1e5217ec4dc9216845b18ac1744205837e10c421f85191f6e511c00087232a0e3cb4b218ffb0c66321415287a5075a290c3668915078e08b417381d306ca3cd4c838551158106fe000872329de06fc218843f0a323edca2380010b6a14fc102802d075d0816102901b03be0f94312820b0efe0a8c45183d0840b00041178a43054a009c01b816b03425de41c541bfaf7610c428c8fb7288e0004391901b037e541c1f581491fd20b9c175822b006d06fe1058205288e406c218843f0a323edc00085b50a7e08bc6bf81be845f096c11782e9854a0eb20dfc00105d230ac52e80f1037e00dc234816b2ef2157a1fbc32f10450f8e9458d9f10de530c4b282e687875c9c12d43af84b635fa1d6c6a9075a1ab21cbc0e904260db40fc8005219e42dc7a590d31fbe0a0c2578c1e871b1784810438b8912615a0fcc1f914f10e16736876c86ff0784247437da662630cb54854286c31604b7142ff86c20bfa02dc45300b60baa1b3d7d319990d861da815108de5fc428c8dda85ff0bfc0a843518d6210a41a8434b8d721aa21a1d1772ac900ae0159888864316942a0811e861325341fc42ff8a323c6217dc75f1cf620dc1a542f5a106468c0c79046805700c401585090c75018e0e684df00c50bbe07c94fb0f3e0b861e4804c85bf495416ac39f2dc10aae30a8d75048a1a247ed42a98e3a125c647875f062e08ec425962705c50986130916f14c50a863b58a04838b57040e240c39df6030a14ec51d08310a6ebdc8c7e847302e411c4007820e001a095c4810255011e0888046853304a47a141b59f3a06d2142c0310c51086638c821884d719c45e2424d88e215b211ac39f284508c6c0e81fc843745dc0de40f981f243020fec61d2b8204d44fc83bb14a5075e0eb821b03fa07da10dcb5706c2086c28885030461075ec1c84e716ae3f441ce81fd03ee14441109469087e075cbdd86cd154a4e6c1b481512ef21d320ebc1d703fa07dc2888fd128d2481cc1c894d1a5107f6568946883ef60e42738fd128b65e6c9a697bb0d9217741e841d796ae075c39b836883af2d5c0eb83611761075e197879f21de07dc3a081d7175e086c0fe8b99160661fc118868d2dea4512118d8392182094c273981d0f3e3f441ce8913061e03c435182052cda5eec2df859314062b0a0fecb5730721d047e881fd05fd086ec1c832f0f3e3f441bf84471a3a0d9c0fec5dd0d924a2a0fbc74103e70da45ab41d7a27a09fc8a7407fb17a0a8c36387a5316e188c22e90792b9e0304a8f896f0ec601fc22f41d387360932076c61d26fe057c25480ef01ba03b42ba41d187360ca41508c0a839f0e6c194853883971cf46cb41c795c619aa0e2c0a706e906d62de8a3e83630e741978a6c835f0d9400241a39e1211dc7824073895601ca0cbc43f28d1060e2dd94e682c7146c206414f9c3a192a0a2c001181504de30f864c8157141c05541158d6a1eb2081d285268a44ea080c2d5268902ae055861d30ba040428981032d2212a2081c61d2b821c8448f9639036e0e1463f41018156187409a979c81571874324861d0c9614343ce861d0202174c24c8521015504063ce80f90d9618749ad823b0182143471089372b821c845c58785054a55fc9218b790a26481490580f10ac25fac10d40f9836a2962060d80921dd02e62db80b90f3a1e447aa87650942030467282ab167d03ce32a852e81a7278c5e88bc1048e2fb2066c5c91876329c1208d12817302e40604079878601e2061c3b90bfd03062db84a11eda30b435581b70c7902e625085b701721db41c2932e817700a475540b98e0a16dc2cd8c7109f2142c4b586d30dd102ae2d9859b0c9212f4a8f40a78c3a04d4128825314a6129c01b408b8a2e1b6203fc04d0a52235203ed805255625aa03bcf5b00ed01ee38e823080f32a4c5518241150d01c6860804500a601c44f2848d0c9101c6029904f0002122c90286490e222654b15404f977636fc0254045891a0112025cdbd2315011697b816b0c92122cb1540339b7e4332005c18f2ac900160058033000a121c8954005801611c4002902d00963d8401e80450f760fda022c005205a44c4298818300963d84022912f0802002c01e8471226a1e1c87980ab10c610ac25584af2db23fba005c04b1ec2013c89580f3009e44ac0258033001642f4022912f000a40b40c180ab2262542c2988ac9034a155c03884ab095e3fbca0f84ab072e374c081807280e3060c002804f2a1640b489591310a622b2402581a502d65acc022912f00e244cc26b84011ec200f4215886110be124c3d7857f037a4262038c04f2256012c7b08033000a40b40c185530a96069489885450a621204564406b82320f8a027c04b1ec200cc0559135240e013c83199031fde01ac002902d022e44d44d3804b1ec201140c180ab23761ee496392f131fa075c8949133129a52ca027c033240e138c89a89a708120014816804b1ec200f400590bd008a44bc04d8183015607742a9806b273644cc3a882ed09ae013c89481d900e201ec89095b101fa2802038d129226600cc91591372f9e1e343b8861b1be204846ae404fa26a) (ReplayFast.packedGroup 6 0xb3640e81d7012a02644da82c70636265a11cc239103a075c04a80991266426c166898a8473226442281d7012e026c04c8a3d1462533c52382390172296ca898a12865b21fc04d8095065a0e2c2d88395075e43044dd86b509710ebe40e823b068224ca1cac4ab072e08ec1ca439781d208121cac4ab105e0e54b708940872b226442281d7012602644ed89c1045e477c05389c4871720bc51e90c104760e0e4e896e113e10d0604a809927290cb643f832712bd0ca604a809905962084b7041d78652075c19680ab0682075c1bec205027e1b744bc4341840a2bec4c6899d0e56543a196c20502420ca40eb8b8113f61cac196869713410ca6194892e865b1d1c1024329840a075c09f8e3f12f1075e4a781d706430c844b943278136025435884ba864304841024303840a0ba609089fb2dc2276a16ac9db24b2284a14ec899108a025c04d822f05aa496414e42d5913221145059259045d0836055861d032e3d4c2df41d7841a239416a81d705bb02e40e241d791ca2264390879f2bc6169405582d503ae0ba4860823b05b90ba604b809b13aa16242e285c12f12279a16ec899105e025c04d96e113e65a542c542d58f3e0e6444c882f05ba02e4317822f05aa250216ec61d0e421e7caf18097012a026448b979d02be0b741d685911fa90b76bce90c1055a531c4fc9468841b08344a442a593622264417881d012e026c04a809904760b2c1a6875d0d6a1bf4503858b26fe1284506420d91ca2114106429da99e2832117c097013608ba130c845012e026413089c106822712130c8452d6908be4e894cf13a9083692c8938840b25f43cb88d312f907ce18196dc83a7130405e41d1a86a195c1449440839707b494f41c78e8200d20c4c2a7124a1dbc68d86aa829b1e443649109122219d46858f290f9213ea0a5c7230ae63bb2091c05f2e86048c2508d4080ab02ac02a406bab820b0c6c1803680ab141c01ac055006a4a8c0358033038e17f2035c033006a417c5b5403586ca00d401980552e86103cba2853f00021c8c3b686e10d4d00d60358055037e00cc28c905f029a052ca9283210386062401a8e31176e2e4c45c98b7177500d6a92814b01d200d412d4189a41a1d4c0c6856124620232035c055037e00cc74a806b2e8a417c0e58b81142e062409086b11a89072e0199745219e417c2708515021a3d2c24190d8838f1024ba1406b838e01540df803300020ac403590d11492507c08997cb021a432417590cd1e960bcc02e8fbd219e198c86c406ba1a6071c7ef8055037e00cc00082b108b21754035803b03963d2a035c4592f36516c1e790cd00d6072eaed818d021a3772035c4590e463d2c035853f219e36dc2578189970204846e4406ba8be432486c82f308fa0a4cc35405580661464a8581cb00aa1584271815a80ab00cc28c89fd0396150c02a84e32d1a03746d2985a80ab0d94a8595192c0a00ccc4489fd03965e6c0b88b6b0066542cc449519037a06fc00085190352015422884090ab21c34a9383e30312428c8c390cd2312461481b85f709ae01aa0adc56102b615720e5d519037e27f453480331bc5071e35f99052a15070e1c18b80837f1c8c03b8025038505e61b5821321b205360fc812118e900963918fa100021e5431798cd006a05e445180d9065a0094057814d06d2372c1fd40258e4601dc0e383c100021e54c66862f09525194012800102f2228c3ca862f319a00d41e084a9006e06fc4b885190e46405490e812f039506fe19694fb04b6041c1754025800205e4451879507823e8439e98d5064e00944284179803a081203bc00100ee1e542f3407780021c8c03b85bd1e5901de391873d0a32083490f80770b6a5d844bd85e280ef0a9c01980010a3201dc3b185430a820e545fa97430e22102c09a4077854e1cf400086df0ade3ca41e293dd190201dc3b7414d8002008caf78818806700cc13081bf03e504a69a482ea8067000427a8261037e0dac1178441086210fca2380010e463fec019821318ea04a448887c9038504a6094899903a6036c0e84129900a3892019d44704c2048414e822f087e00047fd81bf06d65a9c22084310e46084c0fc90d5025214fc810814d038600ca0a6c1f9042638b400089990f920dac71c905702f22b5c5628aaf15d22bbc35885d6825306fc1b58121045e000422087232a0e1db40a6879102523cbc019c3c900650a76090822f087e00047fd81bf06d6110421885b52a3263343c886f5042605340fc837d0bca04a41f99527006509860df95bb0e7255aa117c1bf045e542c0cb88f2845f52143b181bf04c255b40df82dd288e542c1178c0114ce09fc82f82612a4a0ed48b68c01072e044c9ac4261865e08be0009485288e542c3b181bf05ba0b8c175827f1e6a19dc33d80d927de098411695bb06d20982116d56d06d506fe28c81bf2a4a542c7db9447000200d471f81972c863fec319881908ce0a74116822f06520cc48d78955133e0d9412d97eb01d2382c027422f837e542ca239525006a065c0008ffb0c662064bcb9485045e1a8c97e82e6845f06fc5259484845b06fca8594472a4a00d40cb80011ff618cc40c9797290a1d8c19787db0d461ba201ac0350459081601695c1075d06fe10285b50b7206fc04f80a301be038cbdc90a50ede17bc38482b71b2d06feb2194470862)) (q (ReplayFast.packedGroup 6 0x7c40288317057e0ad48568319140204c42e187ab00c6220c57d806717e21a8c8d84067862a01cc8ae909f0146019a039c31500e61a8c85840738142019e0f28a6080c7050c0a3811b0e3a455408a4051808607349a183b30f764a643e38f3d319203dc3df87ff03fe16bc004801d0dca018c0e680f707661efc3ff87bb0f8e3cf4255975b0f724b1c97f804326864bcc50d80a503e2014403380d109b6135c82d90a1229a43fc8ba906922f204b434f920d0b323b742ab8715243e51541a4912506de3c7a033c3a100ca644c5f84063801a073407b83b30f7e1ffc0ff87b90fe2010c9a193b72ed60e942e18a0080a30ecc3df87ff2eb603dc3dc806500a20bf409886a322f101461d987bf0ffe5d6c03184db00a245d2031c3b30f7e1ffcbad87b910d601448ba91250d4609fc8bc865102b901462879124801300e40e683b30f7e1ffcbad87b900864d0c1e98a1b00a2527400486e51dbd00263ac92ff05623b940f98ed505720be4759829f0012088c76340518eae1eac01c83b30f7e1ffcbad81cd01ee1ee450d82b100864d0c0328051057e0ad418c81311d5a3b4c031822b1d1a54e477e406384561a8c77a95391d1501460e680f707661efc3ff8a1b00864d0c1eb8859107a215c40e80390f761f1cbad98c90f72227c95b83d300a2176437b86eb0eae1d541ad937d05923d0406885d080a3014476f82b12dbd014675b86e51d8d00e600681cd01ee0ecc3df87ff03fe1eec3e38f3d0b5e632494c87b9113e010c9a192f300ca137c0318fa7060200743aa87570ba100761eb885d092e003c0a34019821a0244046933d00a2464c81e801d234e00648cc91a307fe05cc298847304b2203c838819121b1006600e91a7011a014400f933d272e02449c69193207a468c298817320123bbc00c819120e245243f288792532463c85481db037a0c1c2bf919f095e100426b84928033464c81e91a30a62402486c81cd0bee182c00c84ab00e6467c9068751123a2e7a00ec00d011a014481e933d23264e5c886803900460074010809102e6026c8cc85532fe2206483891a32f1658b403381170a6250545cd800516f61f6410e841f0f45026e0468051207a4cf48c98039003e00740108091271a40241ff809b21b203dc05890a903ce06f4134857f233e135425780a9092502c69c6900901220234010801d267a464c028903d013643649cb81730232468c29884730ea241b40398b848137011c8d185091885026639f9620812f04a4405409589ca2c5a049c36d02a2084c0fc838c801f1c6ca1b400d81622634058809b120e239442b883b040a075c1e98741001a032c063872b23c21d1c04983a92d26506c35c800f0ca2195c04a835728d253ec52c827f000a0dac0b992f10fda22a4ae385f7035a1732007c09b11ca075c10291e110ae20ec007800d0196031c06486c1119e1f9c97c827106ae4bc40be83d8812b081404d88e52d8a2682049c2050136239439587470162024c4bc96c50d1626840eb80b1012e0f4c86094690462026404a8984813308144d585e90a06272204ad0c10476187404a809906720ca411986b5062e09b45158f53146d024e058809320f226aa058c09b11ca0df204bc09b11ca215c41d820503ae02c404b8a1913d6271419c8991027e4c644c18978812f026c472883b040a075c04c80970e5660f4421874705120c5c13689aa812f270404c809729b208ec14040b1929202c404b809903ae0814393837b0d72026c483966511ca215ca7993352fc20c5c2fb85f313ed02c604b809903ae0814393837b0136239441d800f01960324c1e884303a24c6a04dc09b0476086c130820501d2075c1e980a78162041204dc0a70136086c4178383038e27040da8302838f20bc04d8383038e086c10296e10242276c30e81c5304a04f20e3c0a7043620bc0eb83d3040a024c1dd82e8814f211441781d7012e0b1c63092591381026e11c821b10fe024c04d822f038e029c4ab832712e5071e117887f108a071c16a83270729071e117852b0436071c10281d707a6024c03f80ab12f21ca409f87490ace2672117c38b0435026e04d80971132533c295882f045e5b844f942398a56086c0eb83d3072e0e2c11c8105053908e6295821b01620e2c14e421b903a086c19082cb068208e416682a521810c8611d90c10476086c102807304710b2e41789ad2dc226ba163c2cb1389086e102812112e6430411d882f103a24e4b70825f058d071e49c81c7108a4964417821b05975b844f5421b908a49640e3823b21820b541228990838f086c0e3820501d220bc40e823b2dc20b1e4f78341135d086e0e382c704360b2c222825685970b1c41781d7043608ec1a98139069a1bf40e3881d012a026448e82cb136e5fb44cd42cb9132207404b809b012a02642c5875d059624ca10dc21b06720a068608205024227ea10dc2c7105e0d3c09c8adf0641071e0eb82c711de21744178093054e071c24f82810736024c30981b5054e08ec1a6833729fe38a410d41c7905e0b1c0eb8205036a0f4c0e341b586ea08ec1a9834d02720cdc0da81c50da90b1e4af832d058e226404b809b299e255c1c58966872b281c92c89cc8717024c3098260858f08e4860823b059a24cc152c09b012e2264a67823b108a20740eb809501320b1c18d898b1326266c92c80b90549) (q (ReplayFast.packedGroup 6 0x63c02b80bd024a22ac0a9400b856250cc8ae82b50566404488a805904b9001e06282b1000e3c3c76e82930d463b4440982b51d560084730400789b6135c00e854f0016136c26b801d0d460ac4a468007056253e487f400b89b6135c00e800b0d9a05b422b80a314c1002e34f86a309b6135c00e8039302e00540059233003e0a1c1499144803f370c8be400b8016007a00ac69f0029007e7fe90ff302e432c01d801e80730ac4003400bb02e002c00a8fe50072600c7ee4039a1fe4f5c00fd2e10a59002e06280cf0b820ad48b08039241a600c0058a4d090e43c2004c01b001e135c26d84df056217048ea8f13003e46948e8917f00a200240218007202e018c87681dd07d2372a031c4df00a200ec15f90492476446a004c4df234a170426b91d502e6064c0c790ed20920024003901680a30a4c8ee4043a34a019c021812d024a42d49eb90488087104405182b130060dac85a87390a9e4f5c82498bb142a5f0200fc4df09b6474426f801b0b82135c8ea800f0562469426f8f1309a61b9c469804323ba446c14890c10226007c028945f07de3cfc5558c0480a3483488d85b31ffe001c07491c5120a405a021c113003e48342bf80430b66164479990b524c64b8423890ed121a4122021c11307de01f452c8256803f1b9c25f85030eda0fbc79f84568037137c84284d720fe0ac4372804320d1003e00d800f07a6135c26d84df01a2134c158805123b246948e8841100c648ac2a780652092007c01090170076019ea1490ec803f0f4c20884572456153c032904901463c4cc5e823700ce007c097852280cf153c9158f13046e019c33788d126425634876917f07aa46da033d11b0ca2451c10e8271256e1ee41d993b921d901960518f1305620494c5d8a1500ca405a031c4df234a135c8ec83d30562018c092818f3176405c9938065a2360afc15c917f03e6458a031c4df09ae47648d283d3056241240318021202e00ec876811103260774286821680c7137c82480c508e2136c8e88487238a010404087c1118e47748d28f1509ae47641e982b1223618e4031917f057e0b0434c869d202e1d0439490c12e9a074c2a7836b0a663edc611406389be136c8e88487238a477488d8639018a11c402080810f724adc26b91d901460f4c26985c102264aac03e955d0c9e1e2c9b98de9236e0ea461d40518036137c842401b89ae0ac4372801b20d241fc021c6a320ce0ad41598fcf0042418200dc6e509ae006c158919d0d46605cbf4802180b2074a00dc6e5001e135c269801b22f200848ae80a1061e010c088810721d240441ea803b23624ef48224043a7764e6cbb891b080433c2c1e982b50566404488a809d020e4eec8d883d521d2064c0ee93e127e9006e26d84d7003a031406882b10146006c8be8043020e4f4c0e984c12dd64eec8b980210d46441c8878483229a523c10f87b900a25154892404380360f4c7fe86a3008643fa00ac0152f7d014697f92b7053e0e8c9be4043a5c240cca1490cb00770604004401b89b6135c00e801b08221a8c05183d3018a1a7c01d84c101d63fd487f805100c6402c1ea8fe50222077410b83890a02115a01dc2b10d460f4c062803b0566010c87f805100c6402c1ea8fe50222520a031c1e90efa08b2028c3d302e6064c0c781d51fca1ee41ea900b062a07a4944940b1fe1010e05182b1020e074cb7593bb003e443c9dc976e8077028c7fa810703a64eec00f93b917e1006e26d84d7003a104435180a3018a033c26980a5056a43fc8b0869f00724834005848700c243c4915801b063d002e05290ff056a4564a9294b50f721fc401d852d024a002a01dc57f2c06427cc018173032600248634039856a00ec25584bd22b251cca5a401da39245d400e900f056a1a8c8ad401d8562074c02c86a322260acc8ad4015825e4ee2007c3d305620c6c00780150dca441c8be828b273e449200ac4df22fe137c269980f255647741459373228d003e03a84df04760a440079181301e4aac23184d326e5003e372829122f900260048051007207341d987bf0ffe5d6c50d804326860f4c1588fa705da0c64039400980120ecc3dd87c73192073407b87bf0ffe07fc79e85af1436010c9a1800f00a200e42f884ab2eb64a643dc806509a6135c441814700c611c4799917e801f00340048039039a03dc1d987bf0ffe07fc3dd87c71e7a16bcbad98c90f82231c40092990f724adc50d804326864bcc0338141028e00540098117023a046c38d800f0e8638d43da88c3049e023400e83191402136c2e3809106b60d5c398827081234adc1378090811b07349a192b725fe0194a4e91ef3226136c2e3808d07464df4048c09101365d3434e866881371bb4394869d0cc9024634c86192ac61ccc8f5408d85f20a7a033c1cd01ee0ecc3df87ff03fe014400480390f761f1c79e85af2eb6632494c88630f72213450d804326860f4c97980650e3a045445a92551102018c00e808d00ce0ae417c9913191e5b842e383b680cf1c7415e91ef047a019a046c5af0562577409882ed00e75b748bf406780ce005409d842e80cf0034033814280c7003438e88b51102045492a80f700860afc18c8063069a04c409d833d096e019e21087a280a3003400481cd01ee0ecc3df87ff03fe1eec3e38f3d0b5e5d6cc6492990f72286c021934300ca) (ReplayFast.packedGroup 6 0xa4c4d394b527761f04c458ef68257059c01f876102fa3b5c0ae8e970296144477696bf090e3ba43748eef0256269c14987c1277620ac4808ee68297035c0ae81670ece1c843b0871f0e463bb4308848108f6052c7748eeb00ca06a20aec16702fa0574776817501ae11ec242805f1dd505d60ee81110a1a085c0c5940082bb05d40ae850d007e221408887690ec20fd40f4821082eb1c8438f872301ae05740a58507089a05d4776415d8ece1da43b0815d05a60e120c0c0fd1b7105f638087050ab905de15f817682eb120477441678e021c142ae81671caa05a601f8e4b0ed21c7c39180291c860494bd295651c820bac72382bf1522093428680d682cf39340c7970882bf00fc75f82871db1057601f818f031622120a9c1530332063c73c41539cce064c732414788fe120c72a40ad81ae1c8c18298f680bf1d9c3b4876101ae043c056805f0052112207ac03f01fa03d472e4141807e0a2c1448e4a827719645dd411d807e1c8438f87231db639ac298818515ba048453c40ad8e421c8c24393d080eb01d405681a2821f12142408f0482173c04066c4831e1d02b60568eff1ca502b623a847d1ca100fe36e803e811336fc090880480e7043c10a403f8e065ee401f870300e60224056980b322d02b607784e511e20992044c03f02160224039803f0e021c7c382824b0ab2139428f954c80f30f6c7344073807e05a403987010e0a092c2af40738ed21c7c0b6836907bd00fe0b491af007e1c7c39082570e460da47268ea7000a0f6c0698079050604846118c0917b500fe8d781690e421c7c391817300e60f4c1958333015a228c12b811d01ae12b472b85f51d5e00fc1ed80cd02423bbc61195990ad63a847bd9342823b01cc8d7872102d2095c38f86e50a06005c5dd83db1d463abc32b8eb080e71c0c37298f300e6602c28187030e021c14530816d0aba157c2f2846730ca1a9a039c7210e3e12b4462406580be4f42031c8cb0ebe241c032400d848a1cb4039826706720ea40068d3f28460b1403182d0801b0ea419c872d0c2a1c64ac497a7120e24244858249047e18dc41788db107a230442e86611f920474bf783d9080a05d40e4800c81ff1c643af88371196241c41d872d0c2a1834b498fc907525fbc9e284b300c7047435e86bb02ea018a06bd64303862e140868b4301ae430411d80ff07a62cb419c82df2dc221644168837162a20e4477813102ce4c6457d40ff81ae03fc669801d188d03fe5c2861d0276430411d80d7021a2d0c39582df123224245e980ff003a04c46d5816721f20bba07fcafb0dba03fa09dc0d7168605041cf80ab170a04ec00e8cd31b4659620a0c0d7021a2d0c30e8b2d05be2e1c4849693162a1ae409894fb05de12f432440d7970a043406b82b1168602ac30e81410286338459a8cdd19d2176c8f0808b19bd050e30e864b047602ac48c96590dba37820a0c61d0c922e1406b82b121e25e7206bcb430156187438b80d7218208ec5e98a17165a0b7c48c811515f61b745c8413b8b963062098c01d025f60741ba81fd28d1046ea81833e81971cf436490a5019504661a2891a822f048459b411381d25b245a6410d8d9202740fd800e80e71e9c3ad82aa8013258400488411ff1010e039801d008502366908aea80e70274021406f810e0da2021c04306e64a0465c405bae2e016a021c043065e09b2021c08d02422cdc3ca81130242010c684806f0e9223944178c370486048464380d30219010e0378741159a384c2b8873d0a322b2c03980e92ebe59ec17b88ad02720564403818d0085044e08986cf3071044e3cd83bd057641e2086d3132cb2349a082c919169903fe346869718f503e63c9804c81ef0e9c00082a881cb00741b240d1871e1c4438689e113a6037c1e740cfad8e09aa065c7910fae1ba2064c72d2d160a5c1a540c7869a0ce495340c5ab820eea04dccbb04ce2f7a00ec79f073a1c843b6801d099251a200ec01d015607da03ed38d2095007603e879f073a007203ec32f0f3e0e747e8872101ca026c1108511307214a403e8c0a81371e7c390839d01ca02ac0d898390a4201f604d807d26121e7c390839d0eda181c07280c50d46168a062c1ed038a0f4203ec79f073a1c8407280ab018a516c062879f073a1c8407297bb01563f44bcd807c818b1e7c1ce872101ca0fdcbdd8fd10a220134c1c830f154a0dfc576409b92223f4445180d9037e02ac04d8721245e2cfc2df40bd8c3a294c153943305b2547a032d6932836137c1d4833910ba20dc3da83d707b25b8492480ff039a0192058c5ed0ac66352054d55d1a39029632580ab241e197a04ed83b02be57043648cc50f2219d46859867061a2cfa04dc3bf0dae44fa048c25321810236283801680fb273cc1c40738e46487ca03925d0a890036006942080cf00349b14065801a1802031c00d0449015eb19819f14f1014600c95b0808746647c4847b05e900e659a942d16bd00862d985d306b10076106966c80371acc1238fdb2dc100560908ba4801f1e4436480f880171874a348f532c0900264b088730572440a003c00f0036002437284d700ea136c00e8007233a00848bc84d30562002c00a9011057e445400f90e900764b848224021a466600200fc1dd13ad005618786a10142041c9e984f12736078c87490b105ae445414693d7208a)))) (q (q (ReplayFast.packedGroup 6 0x1da4009872104ae014ca5b822b191a066c9c780410005004e009803f0e421da438f802f003e3aac01683db30fa0b8a00fc029003d00be001848b000d00b67618f0f0e061c0438f8f070cfe04ea00fc723003e054401f8769005a0bac00987210e3e01e2016c01f277e001a00fc00300260044003803f0ece1c8438087690ec21c7c3828195033639a47358449051e30e431c8a831ce1000e003803f0ed2007c37c8002803f22440034003800e4e340038011003e066c009802d000602ec00987210e3e0f6a001c03f1cd239ac15f8002805b1c7c591401f80260044003803f0e421da438f87230b9e583c17585e1003e01e2009c011000e004c0ce871f06d1004e39180cb0d72004c2e0802d007a580429b8013005a04e40178041800e021c0088195007e1da43b0871f040e199c184403d805e004c0088007007e1da43b0871f134e01bc4a68a98805f00b400985c101961ae43908029005e185c3638854805f00b40148f0e805b004400387670ed21d8401680d7005e066c73a856b08921c8439186910d161b1c70f402f9b42001a016c01300221d9c3b48761003e39d4017802d089207ac003871f134e2b94037835c805b00bc008801f1cea1c1401687d315c900be008801f0026001c01f87690ec21c7c0ca8087005a269c4a683f9040d00b6008801f0ece1da43b084488027001c3808705252e004a00fc0070e46066c0a8401380261c8c06b83050022001c38087051f8a007c0ca855c803f1c8438f8723096239d2009c7670ec21842008c0110026001c3808705265a5002009c0070e021c8c382940130f6049499540119dde035c0088eeb08f23bb2008c0d700223ba423f8eec8023001c39087232c91001e008801f000e00fc3b387610dd21394286851101590046008871f00be00fc0088ed9005a3afc1788e4f01fa057c00f84710e421c8c1e98325104e4bcc51a948f010a00f47548173068639ba008c01f000e00fc3b387610e0a1ba42888011305617942094011807e1d8438380130ed20e44003801124060fe40174011803e00fc288802d0e4219ccad380108027001c02080130e021c143574041a1fa027c00f8007007e1d843748511061e025201dc03f0ec21ba2016c03b003e144400987030e021d8438280b131ba09e4016831114c100ee00f850d0a22001c2728013007e1d9c38087610e0a157c0f59827253d00be390871f0111004e01f8013000e13bc00f87670ec21c7c39186e91cae1434288802f015a39547228e4f00ea39240a0835505b5004e00384ef003e11c401f87670ec200bc288850d090e1ba401d80ad00263bcc76d8e83320203f4033817f134e408c0428ec10f820c4c415895112023a6a009c03f0ec21ba40328ee300260a441458ea506e23ad2009c02f003e121c01d803f00ca39fc0bf8767000e13bc288850d0ec21ba40568ed9008211c404187b9258e4adc03a8eb52936004c0b2406580821d9c00384ef003e1444286803f0ec21ba4056847101fa019c0328080815b1e0c18a81ca80cf0a4c03340658f8200bc00f84870076019403ac03f0ec248cc37440659056010400380651cfa3afc0bf82f3120206040d98e9080cb20ac07e82f1064a0f4c032817302fe4ffc7404065905603f4178832507a6001c032890120464f3c73c40658e3e017e1b28ee6807700fc3b086e9003e14440038f011dba3a1478794b501fa269c14987c1129a20ac77b82f312020c9474e83d312a2357c189817320463b0a017c553000d007e00f80650076141c017401f803e035c02f803a80cb1c0400f8705000e035c01d847b00ca157c02fc48500bd019601487230e3e15cc2a98e73031e3baa01dc01f007639140b480291c86063c726403b81ae056401d8e51028e395a01dc01f0e421c0439187050052157c0328e42803f3954003803f0e421c8c00f803b1dba3c0422696730812154c2558e611b9e5c5c7428e7501ea05dc755403b819a035a017c0d70e421c8c2268074803f3c1c06b847d1e1d001e38087050ab2001c0b3801f0a0e035c3908723089a00ba00fc167000e035c00f802f821e042a00fc0fb003e001c0b3803f0ece1c843b48723089a132c20484ab005e373cb8b805b01ea397c0568e611cea0a5401d82ed1a6e3a7207dc00701ae059c01f8edd090a3b8a07ac293051a3aba033c287051a3b141b88eae803f3c3400380d702ce121478b40078e021c142ac87010e0a157401f87610dd2121c28685110256059c00f80071dc23c0c78b8ef901fa0a4c17994b50f8220ac192890107a63a7c0c99880803f28ec9dd400782ce04ac288850d007e1d8437480fb0e021e2400392631d31001e0b3812b0a22143401f87610dd203ec0ac847103b2052c020801f1dba3c3c07e829305e661ac0038066803f1434288812b003e498c750401f82ce010401f87610dd2121c281850d0a2211c409587070e3e1c8c4d381531d26064c0ee801f07da07d408e82172bf63b2475a81610cf6050407a940482a701040ec815901fa0a4c17994b500ce1f0446386c702ba00a40a9415d8e421c7c39181f506be171c701869c8297121c01f87070e3e1c8cc808edb1e023a6c4d3819303ba007c1f6821703ea57ec7678ec107a6058491b40fb890e11c401f80fb0296640476d8f01134e0a4c0c393bb010a3bccc4587c0829700fc3e68edd1e1e) (q (ReplayFast.packedGroup 6 0x2bfa07fc5c11a2a003a07cc0f901fb048458240fb8a06006207cc0ab160503d62de982d0a8d03ae2cd800e81a7293400740d186ca186c00e864b29f22b4a01cc039186a2cd2067d67b0069033605c800e8007000c06840bb80061bca058c00329dd02b600189588153000c4ae409d8006285204ac003102902260018914810f000c85c408580065f7a041c0030f1d0206001968480f3000c1f740758006517a037c003243d019e001860e80c7000c3b6405f8dfe5e340694053ab82569a028c00302d6155c1914049a50e229cc3e92bf04aa036c5b4403f9ae22cf2010c5b7001d006601080cb2b8200640248131023600fa024c021003251a425e979c8033008430e87410032032c06b80ab060a43040288061089e43c4a7d9433316e1ae4c3492850476570400e80bd059e0d940244051a8d2008200cc6dd00421d0400c90c100060274055861d28d25e745e9814f009a4d145c585b500a21e7c1ee968525163472028d79d009a02ac1b297cb007602a200cc0210e8200741b2861d021a51a486086dd02622f4c11d827b1c420f24177804d0d7250cc16780190093017c03380508033008406b801900c500860908016803f1e747d74017802e00445a6401781ae045c00b8049024215dc021801f11ca20bcaf58fc91699007ea798d30802f014c00f851b2b6e005c03695250246546200fc05301ae007c0108304803f014c09080170086007c03780b916c254d45dc406f8b82007c0298121002e010c05c8a5f12622d8440d8bb880a7035c02181210092014c5dc830500ea169c00740538a0e005a024c0170a0e005c2de811701ae541c0908c6f2e9e04e40908043131235941f88d26802f005c08b812101ae012402980e9047601e42b88d5b00de246203cc12101d208ecb2c8b4c80eb04845d6405380860484024811701ae014c2de80791aca01d461d407981ae01e4024805301021b1400740818ae2169a03cc0d7022e012402985bd024230c46ad80758d2e35ea029c121175a0c140218121177253cc47688b111c6479c1ce8b4d00a627d40074053800616dca77404980061e841ce81210086035c513876d12b216ec0078bb90e4e2e6cbc38b8e8033035c055830521824e5c06e80490b9e483c029825f0ae201bc30e982500ea010c00c819b2a320eb40819507020204f43b1884e80eb035c2b8806f0e820d9400c406f8e82035c34b868b0dba30cc05584ac80cf035c033868b1529019e860823b01ae2eec34b8bef2cb22f72031cda7191211e42428f8080bf1a4c5848d39187900fea3490c1099247f4a7d95230dc259b201ec61d029e43042ed92852f3a531c0aa90c1094a51a430e814f089e126c086804d007a5f2caae403d8c3a4d6ca3495c10a2251ec246805e807700ec01e8521007d00f6001803b0e7a1d8c30e814f2b8200c440681331ecd00ee01d861d00c61a9c02695c1007a51a4860861d00c61aa4115896f08660c34032d5c10c3a053c29387650ec651a43cf88d5019e06e44cc91272a4d018e03187650ec618740a79469218214843cf8f251a364f7492280ce80c751a401e843300761d943b1861d029e4304ae0804d0dc61b34a19822b0a4e25bc4f482af0b421b0c5bc812d008a017ead8831d034a298a01ec03b00be6074bce804d0ec600ec0b180630b3a017cb378a59007a00fc0f283150f3e0f3a031c00300be4304c0e979d0076058c90f803d007e1d943b18597248a1e7c07c405f807a18740a786e10c0500fe3b1861d029e00fc3bd8652807f000c860966f243e1de452c403d80761874a348763029e00c4923803d019e2b6401d81630c3a1d8c01e859b28d216740a78031019e1e7c02683cd05dd00f686094c70f2200ec0b19469248e0b7401e82dd0d8a0b8201ec7630212168201dc61d029e4304ae084370942128c075830f045600dc1428b3e805b1d5438e803a802b000c1859684801f003c0558ba5001e1e74016803d002a1c6401f8d0517ae3e8465987371756340c3aa83a90e5e1a242838ceb0e7611942fc85b919e900fe00a803f2c8630ba01fc01517521cdc5d38fa117561d54007803d05561a2431f85071b1100f601e9643002a003c64d86b3007d00f60018015001e590c01e8e2f0d6237fc00085248083109c06b4015801e02ac00a403f815638ba01ec0ab001f590c007403b81fe018a016c02d16dd003e0168b6f17462ea400a800f16ba2ccc01d81972182035c11d8571007900ee599811f007603a411d8b970ace00f6b2c8b48807700ec0988b1a807704345d5861d1ea6035c2b89573169208d41609658801f2ccc01d823b17524c4c4178857105a479c1b78015001e2eac54e97e10bee599201dcba921820052017c003030500b6add8ba9002a56ec5d48b33005a03a411d80ab005e2d2448c9659032e1b7406b868b0ae238aa017c0030156007407485bf2d0a4a04076402d9666140c30e8bd302862d22014d46909865e7200fc1211699004e3158031055a0d1408c80eb2d7500460908b73019604845dc801102421b745da40118752004400f83170f3a004c98a83ca803f00441d4872b0f66004e32887410a1a12b2008c121148a04841d4872b0e8e25dc47288e3105e479c5d685c5174a09cc0898b36800f10a473d40038076001c3b4801100261c8412b8053296e1c1401f812925aa1c042ae80070022) (ReplayFast.packedGroup 6 0x4c40098039039e0e3c38983c280730e6c00980a30166131401b80f5024e02d2006c3312a7d001615398bd0eb6048400b836504fa0014034809b026204b435880f9017e010c00680fc804f005c013803f06ea04b40a6805900ae007400b82a7317a048401f837507360b8c18b95f7004e047c1d08039025a047c07686890432005201fc027002e053401382a7003a00fcae080bc807f015c0968059007d015e3aa8044807f04b4c5e81210c2a08ec08f85eb1bd900e68fd80f8804f140c013402f86ca015a013c017004e0314096402781ae02e400782a7003a005cc5e81210d0e18540138015014e08ec32088bd111a5a640724027884e005200ec01d004e0e6c3ce80a90c0e00bc1c396cc804f00743ce802f054e254a00ec39b09ea1e74017801d002e009c0f483650156143408b844d14ea46440959253096205443404027804e0e6c0548607002e0f3a013c0ab07360f140138ffb12a9009e39e85de803b077c0138039002e00740394039804e077c00b955e804f009c08884ff0a0e25b40a2402783be005c93a401d8736019a00bc39d007202b40078025002e035c00e812d1fa20cbc3cf98390a0e5b3427f8513022e113418780f104120fe401383b10d461b1c0908687125100e601c801703ed00e600b8039073a00743cf803f00b6412c0e08063097e62dc073405b873a1e7c2668062807f009400b839d065e007402d8023320a28ba01cc39d003a00fc03e4025873a13d41ce8fd1065e00743cf8025020e04448258129145e24ac0e0806110320da2012c32f002e0e743cf8039004a046cba78d1c8237367c945862f0a2900e61ce879f0c5e09d4bdd801706d2082c197879f1a39005e00b904b073a02c42668f3500720a8c532832f154e196c0764017802e3f4465c4017806600e415381130a0608ec00e812d14ca048430a839d0162169400b80fb02361ac473d4017803a04b4532839d0162169411d8503008a048430a8017026a17ac0994135885203a2099c7190c8222ec07486b123a5016635880e8807314441ce80b11fa20cbc00e82e705c6302c02c84c722ee269200bc01d025a00e435880c7003a04b400b82ab14ca048201cc0330a060402005c00b007104b60058bb68137002c04d40938016024a02bc00b00ad04ae0058a788247002c0fc404f8016013a090c00b1775047600583da8237002c1014119801616aa08bc00b084504560058e308227002c3d8410f80161272047c00b011d04360058dbe8217002c4de410980165d52082c00b2e6d040e005897e8203002c6fc40fd8016352a07dc00b19e103e60058dae81db002c58440e980162e4a072c00b176103360058b22818f002c6aa40c18016310205fc00b1c1d025e0058d6a8123002c634408d80163462045c00b16e9014e0058b64808b002c5df40438016307a01ec00b167500ee0058bde8033002c5a840178016309a00ac00b173d004670a808c80170064008803b01f603a411d95c1007a002c0cb80bd002e005409f4017802257040cb80fb007602f407482510c3a02445fc810d002e126c0058741003a0d941e48c57008a05ea00ac8e5105e031a008c12100762d3400880cb1772005c0008ffb00162ed400a80c0807f4e349078096807b048401e803f196e344c0218010807f00f400b803f01d244f401d800b0116014c0868cbd1a2e226c00e8cda811704c401d4053802e002c3a08cd106ce010c0d7403d802e00fc074913d0076002c3a08053011604c401e408b802e002c59c9815164d00f61b3803c80a700fc07480530076005c00581211a1e32dc0089815002a332a01fc03b002e002c09080cb007e022c68789dd196e344c30998151995022e3a58018807f045c055800f022e187406680cb002e002c59a8b39167a2cc4045813e807b0394002403b824200ec59b90c10c3a005c01e810d1bce2394417800b01f6053cbce9345009a29641d086b9079600fa01ec03b002e002c3468b388077005c005812100762acc005803d048200ec0908104807b00ec0908b1e807703ec07c80ab023e03a479b95c1007603b49bf84a5298e043400580fd048218743a080190c9201c4026841b08860bbc1d0928b268a1ae4366947b017e031c41691e70eea068429b81f5037500ee080874106ca187400b80fb003203a43248197298e089c5c5803b00790406ae080fb0032144427e979d0772013207ec0fb002e002c07e868d164103f605580fd01f2047a07ec0ab01d208ec00b9285021a379c472882f110e0d3437e80f901fa50fca3440fd821a18743a086490836110cbce9345009a29641d086b907965ff429a8c9681f3065c00c40c182422d34c0a8b60812b16ec04a401781f2048471f8016807f00fc5a940658c46053cae095cf316e102cb4798bd045600dc363810d03f60a8c06084bd23fa019402640f98c3600646fd86351849039e07380d6819b511c00c400b820603f408080cd05ba03f4066810101f2003c2e2861d03f61f8c09a86b90c2e15c400580d6819b040408480cd021203e4085810f0ae2035ca238afe821f169c07c410b81f2171407e856729aa185c24886b929f5042607c81090ace53cc47385ad0eaa1c5c578811515f9042600c80fd032e2bfa080c12102022c12081c0cb161504060808af301962bdc860823b153a30f2080c0f90ae2035c0cb80f90ace))) (q (ReplayFast.packedGroup 6 0x6401c80ab025a032c0034003801a02ac09680cb007a023c0018019000f006c045802d0089000e00680ab025a00f400080b900061d5c00380fd0202007c28b882d04c61b740904007815603343ab808f025a006c000824700221bec19c8007018d004609682470172006c000835100290036009800d000200740478081015a004200ec03d0196006402b801c802700f4006801900260e6405880210eae007600d80cd00f603b2009c00d073202c406686b3005204b2006c019019600f419c80cd011601141d48dbb01d9002601c812c800701840338359017d0006b218003025a00cc04d9643003a005cb218001004a000c0bc4001ac8600740df80010012000c0198519001a00d406788ab086a05247fd8509013a0d9411487a500261cfca01810d0792012c09040258baa007600182570013590c00680090006141c0bc84f90a0e032c03685bd006622ac25e98b7290e007401297b9013e5a32012c033000622ac01585190b7a630c28482ad1349007645584bd099616f4a8380cb0006590c3fb810d079218bc03a91110dc220fc08586330d4d0036004800d1efe04e4b218003003604b406580172e9e033408986b303de00f2006c0032c86006c004812d083612f406580172e9e044cc5b8121007236a2004d64300060024096803301d2033402180250079002600196430019000e00e950b08966094065801d2a2227f401996432a0e1d8c0318009004e191c05280370e7e1b4400180a903c25fd2001c033003a27f4c1295070ec6018c013851900de1dac06595110aba156402880a101aa038415b8d1d2652000a01bc01d2a0e1d8c019951113fa609422580632c8600240138647014a521c01b81a1008e158201bc033003a27f4c12844b2a0e018cb2195110012009c323876b02d605b401d82012b8200dc035937e80776094323844b01ba488c115829a804f032cb47864b290e188442383632d1a488c0b680a880131d8c004803b2d1e410c1b498f1004d00261b5800880771d8c32380a50256005c1b4876b063a531c846817107be0a8200ed6430a3200ec860801d015615041b48009002e1652004c2130246002486c401d8156032c860803b290a191c12f805d0066590c28c804f0f3e020402480a501da007468e95b12f360374945818f02ae01349a8815a803b590c019804f04be00eca4290c10102191c02e80490872007403c8121290e1b94079404fa18200eca428439029200ccb218365009e038c07780dd058646e419a933d2b6201c2027c0ab04be00cc02f851502da097cb2183650196430401d94850872052402e851901aa036cbe58051141246e40268099009e02ec1158fed02dd017eb2183650156032c860803b290a10e412f80330a32056c04f805f14125f2c115804d2865017e99e9325034d00ee019876b0a7e00ec02f864d026e1c4438486210c36021415b8a0905fd02166f590fb1031017e01d81250a7e1dac02e86490e2226544f2403b80660d8c01d401d8a321cfc5698085003900ee29f86488067065c71f964301960484a238033011e04b408e801b0076025c3aa80bd145a017a01dc11d025a1854a23808f019600ec046868907c1027e04f80a301be4d4204bc0970556030201bc037055a374435684ed040102fe05c87a106d202ac12b811d204e05440338fae817314341f395bb01da02ac00b812d023a033435980b50a0e045c32288bf106e0064b70803c81270704100402586c20062006c0250069002620d800d012602e4220848701da511c0969205019664140188009011e015c00d803d017b1c6417d4009804a0022018c12d048a00f2004c3650062096cb18932130fa0b9400480cc806323f44d38031143d02e6049812d013702d4076409381da02ac0069723088a516cb479205012646e404d8c9501a256c204dc67d0dca240a049c00d2d1e112c00b934531790036b2181210126590c090843f0019024e05c80ec80fb020c0108e17013603ac018988c80e3590c0764011817a570430e814f0c9210cc4cc8071087e10f43259643019604c4055979d268a3cdc03e804d00221444061401186ca024cbe58010817b04c430e8649029e192c065979d04aa2d8c9a280831bea296402680630d9a02041c793dd0702034a007c0210106003a05cc68f01ad02d634a80d68167159406b40ad8afe16fa054c57f0bdd003e2cf800e8137168400740838942003a03ec4a5001d01de0db800e80e7129c00740698b22003a033c5d3001d018e2da800e80c316cc00740558a42003a00fcfc901f5006e0308507003e006c39f806300c2417c28c910513fa0464adb8bd92932129c3118085010623d200fc06300c2417c28c801b088a16a421c81191c3256dc470401b80c6018400d81190ba6007a00dc06304be018ca2380d700aa048409686150d0e033401e801b003101560318061002e0152031c10f0a0e01860308109020a047c22288c880c3041408480b9025a041408f81090eba014c076803d288e035c34a82451ac223ea02dc0cb0089010e21280d6807f4c4c02940398d660332006c00d0259009eb1880ec803b01bc1a4400d8d1203b2002c027054e007400b8077000a00340978034801b005c03b98bd024202e4a23811501ae029c11d8131025a185434381091bd9001601382a70736005c002862f0b7a127c053800d0312) (q (ReplayFast.packedGroup 4 0x3dc02240078012001c35a80cc800f001c0744009802e001402980170206022c003800b21820022005c017000e032c11d80e9008a1ac4096803d0c3a01fc93080c90241002602c812c800f032c022800d007a0cec283836f000e04b43ae8009001e0484c5e98b7052e1244041800b06ee1714424884b113a242cb568584801300340048017074e022a007c72d007a002400b8507001a0dbc003812d0d66004c0079265120e242c417884510ba00fca17808b07ae5f8411f824525cd003e0d585c1001e171407240138e5a003401e833b0a0e0de4425890b01ca0eac07f9264801b001c09686b3001a000c048400d802e001402940098012001e3a58007303a10dc0658131002e1874032827702422a3408683c906ca012a003c003000e016c00185030156005407280b300190046029820f01d9001e30e8006801b18743ae85c50a2e53d4934849108364dfc326400780aa01f2002c00519fa04c41cd82a7124a189ca6e83930d961c4c38683470022003400381db03c601dc049849f010e00ba003c6270d9633f42098955000e1dfa006c6cb054e0e6c17180a70b1e0cc4044800d00d1004600294dd0022029c705401180020a62006c0b700460802003c2a710520d1c1cd8393124a0364057989d00e62662001c03d001a02ac0968003012a) (ReplayFast.packedGroup 2 0xb218001007a03b400280170006090406640038012001400b8003023e001c6478052801303b40558031002a00f400380ab025a001405c850d003602d4020846a800b022c002803d019a032c0228003002100160658005022600f400d800700a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38614 : (runProg 6 (evenMask 217) (s38614,get4 s38614 0) p38614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z6992 u28 28),(R u1 Z3 1)⟩,⟨Z783,(R Z4362 u91 91),Z783,Z783⟩,⟨(R u1 Z1666 1),(R Z5121 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5732,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨Z164,Z3675,(R Z7287 u108 108),Z164⟩,⟨Z971,(R Z4756 u84 84),Z971,Z971⟩,⟨Z1833,Z5260,Z1833,Z1833⟩,⟨(R Z2664 u116 116),(R Z6194 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3879,(R Z7510 u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2067 104),(R Z5390 u90 90),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2949 121),(R Z6614 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z557,(R (R Z4118 u14 14) u78 78),(R Z7732 u116 116),Z557⟩,⟨Z1476,(R (R Z4996 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2308,Z5526,Z2308,Z2308⟩,⟨Z3255,(R Z6841 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3531,(R Z7072 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z821 1),Z4490,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1717,(R Z5150 u84 84),Z1717,Z1717⟩,⟨(R u121 Z2542 121),Z5777,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3752,(R Z7349 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R Z4792 u90 90),Z1051,Z1051⟩,⟨(R u117 Z1905 117),Z5297,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2758 117),(R Z6342 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4018,(R Z7578 u28 28),(R u1 Z401 1)⟩,⟨Z1203,(R (R Z4932 u14 14) u78 78),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5421 u91 91),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6727 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4167 u84 84),(R (R Z7763 u28 28) u108 108),(R Z594 u108 108)⟩,⟨Z1553,(R (R Z5020 u14 14) u78 78),Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z5586,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3306 126),(R Z6872 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R Z7154 u108 108),(R u1 Z39 1)⟩,⟨Z875,Z4570,Z875,Z875⟩,⟨Z1753,(R Z5192 u84 84),Z1753,Z1753⟩,⟨Z2584,Z5954,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z304 7),Z3787,Z7416,(R u7 Z304 7)⟩,⟨Z1089,Z4825,Z1089,Z1089⟩,⟨(R u104 Z1954 104),(R Z5328 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6418,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4063 u14 14) u78 78) u91 91),(R Z7619 u108 108),(R Z461 u14 14)⟩,⟨(R u57 Z1248 57),(R (R (R Z4953 u14 14) u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u108 108),(R Z5448 u91 91),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3071,(R Z6762 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4255 u90 90) u91 91),(R Z7812 u108 108),(R Z650 u78 78)⟩,⟨Z1589,(R (R Z5058 u84 84) u91 91),Z1589,Z1589⟩,⟨Z2401,Z5653,Z2401,Z2401⟩,⟨Z3357,(R Z6897 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R Z7211 u108 108),(R u65 Z71 65)⟩,⟨Z917,Z4730,Z917,Z917⟩,⟨(R Z1790 u43 43),Z5222,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2634,(R Z6086 u108 108),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z325 71),Z3854,Z7461,(R u71 Z325 71)⟩,⟨Z1119,Z4866,Z1119,Z1119⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5356 u90 90),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6522,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4084 u14 14) u78 78),(R (R Z7683 u108 108) u116 116),(R Z515 u43 43)⟩,⟨Z1439,(R (R Z4973 u14 14) u78 78),Z1439,Z1439⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5493 u91 91),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 Z3200 126),(R Z6808 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4306 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,(R (R Z5087 u84 84) u90 90),Z1638,Z1638⟩,⟨(R u107 Z2438 107),Z5688,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3420,Z6937,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R (R Z6999 u28 28) u116 116),(R u1 Z7 1)⟩,⟨Z794,Z4380,Z794,Z794⟩,⟨(R u65 Z1689 65),(R Z5127 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2489 104),Z5741,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R Z188 u84 84),Z3710,Z7298,(R Z188 u84 84)⟩,⟨Z977,(R Z4766 u84 84),Z977,Z977⟩,⟨Z1848,Z5266,Z1848,Z1848⟩,⟨Z2670,(R Z6254 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z365 71),Z3883,(R Z7520 u116 116),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2071 104),(R Z5398 u90 90),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2955 121),(R Z6646 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4126 u84 84) u90 90),(R Z7738 u28 28),(R Z569 u28 28)⟩,⟨Z1485,(R (R Z5002 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2319,Z5535,Z2319,Z2319⟩,⟨(R Z3260 u125 125),(R (R Z6846 u28 28) u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3548,(R Z7091 u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4508,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5156 u84 84),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5788,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z269 u14 14),Z3757,(R (R Z7360 u28 28) u116 116),(R Z269 u14 14)⟩,⟨(R u117 Z1062 117),(R Z4798 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1919,Z5306,Z1919,Z1919⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6366,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4042,(R Z7588 u28 28),(R u65 Z421 65)⟩,⟨(R u120 Z1212 120),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2128 121),(R Z5426 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z6735,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4182 u84 84),(R (R Z7768 u28 28) u116 116),(R Z598 u108 108)⟩,⟨Z1560,(R (R Z5034 u14 14) u78 78),Z1560,Z1560⟩,⟨(R u62 Z2354 62),Z5596,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R Z7169 u108 108),(R u1 Z43 1)⟩,⟨Z884,Z4650,Z884,Z884⟩,⟨Z1757,(R Z5197 u90 90),Z1757,Z1757⟩,⟨(R (R Z2607 u116 116) u118 118),Z5978,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z309 7),Z3800,(R Z7434 u28 28),(R u7 Z309 7)⟩,⟨(R Z1098 u30 30),Z4839,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 Z1961 104),(R Z5333 u90 90),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6450,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z470,(R (R Z4067 u14 14) u78 78),(R Z7632 u116 116),Z470⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z4958 u14 14) u78 78) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2188 u108 108),(R Z5458 u91 91),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6777 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4267 u90 90),(R Z7819 u108 108),(R u7 Z710 7)⟩,⟨(R Z1601 u91 91),(R Z5067 u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2415,Z5661,Z2415,Z2415⟩,⟨Z3375,Z6901,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R Z7244 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,(R (R (R Z4736 u14 14) u78 78) u91 91),Z928,Z928⟩,⟨(R u107 Z1796 107),Z5233,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2638,Z6114,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R Z7475 u108 108),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),Z4887,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2016 71),(R Z5362 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6538 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z520,(R (R Z4092 u14 14) u78 78),(R (R Z7693 u28 28) u108 108),Z520⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z4979 u14 14) u78 78),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2255,(R Z5502 u91 91),Z2255,Z2255⟩,⟨(R u126 Z3206 126),(R Z6816 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4314 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,(R (R Z5092 u84 84) u91 91),Z1644,Z1644⟩,⟨Z2443,Z5696,Z2443,Z2443⟩,⟨Z3427,Z6950,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3512,(R Z7023 u108 108),(R u1 Z14 1)⟩,⟨(R Z806 u78 78),Z4395,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1698 65),(R Z5133 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u108 108),Z5761,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R Z192 u84 84),Z3725,Z7309,(R Z192 u84 84)⟩,⟨Z986,Z4777,Z986,Z986⟩,⟨Z1871,Z5271,Z1871,Z1871⟩,⟨Z2680,Z6298,Z2680,Z2680⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z3974 u14 14) u78 78),(R Z7537 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1172 71),(R (R Z4923 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5406 u90 90),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2962 121),(R (R Z6695 u108 108) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z577,(R Z4135 u84 84),(R (R Z7744 u28 28) u108 108),Z577⟩,⟨(R Z1496 u125 125),(R (R Z5007 u14 14) u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2330,Z5549,Z2330,Z2330⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6855,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R Z7114 u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4531,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z5172 u84 84),Z1740,Z1740⟩,⟨Z2566,Z5837,Z2566,Z2566⟩⟩,⟨⟨Z289,Z3762,(R Z7384 u108 108),Z289⟩,⟨Z1076,(R Z4812 u91 91),Z1076,Z1076⟩,⟨Z1933,(R (R Z5317 u90 90) u91 91),Z1933,Z1933⟩,⟨(R u62 Z2789 62),Z6398,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4052 u14 14) u78 78) u84 84),(R (R Z7593 u28 28) u108 108),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2151,(R Z5433 u91 91),Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R Z6744 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4199,(R Z7783 u108 108),(R Z621 u14 14)⟩,⟨Z1566,(R (R Z5040 u14 14) u78 78),Z1566,Z1566⟩,⟨(R u62 Z2365 62),Z5610,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3328,Z6888,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,Z7179,(R u65 Z63 65)⟩,⟨Z897,Z4674,Z897,Z897⟩,⟨Z1761,(R Z5202 u90 90),Z1761,Z1761⟩,⟨Z2613,Z5998,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R Z7446 u28 28),(R u7 Z316 7)⟩,⟨Z1104,Z4847,Z1104,Z1104⟩,⟨(R Z1975 u118 118),(R Z5339 u90 90),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2857 120),(R Z6478 u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4072 u14 14) u78 78),(R Z7645 u28 28),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1312 u28 28),(R (R (R Z4964 u14 14) u78 78) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2232 107),(R Z5467 u91 91),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6791 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4275 u90 90),(R Z7829 u108 108),(R u7 Z719 7)⟩,⟨(R Z1605 u91 91),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2427 u43 43),Z5667,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3385,Z6918,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,(R (R Z7255 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R (R Z4741 u14 14) u78 78),Z940,Z940⟩,⟨Z1818,Z5246,Z1818,Z1818⟩,⟨Z2656,Z6138,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z333 71),Z3866,Z7490,(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z5371 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),(R (R Z6563 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4096 u14 14) u78 78),Z7704,(R Z540 u91 91)⟩,⟨Z1459,(R (R Z4984 u14 14) u78 78),Z1459,Z1459⟩,⟨Z2259,Z5511,Z2259,Z2259⟩,⟨Z3231,(R Z6825 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z758,(R Z4331 u91 91),Z758,Z758⟩,⟨Z1651,(R (R Z5100 u84 84) u91 91),Z1651,Z1651⟩,⟨Z2454,Z5707,Z2454,Z2454⟩,⟨Z3441,(R Z6967 u108 108),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,Z7038,(R u1 Z18 1)⟩,⟨(R Z810 u78 78),Z4419,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1706,(R Z5141 u84 84),Z1706,Z1706⟩,⟨(R Z2530 u53 53),Z5769,(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R Z7322 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1024,(R Z4787 u90 90),Z1024,Z1024⟩,⟨Z1899,Z5286,Z1899,Z1899⟩,⟨(R Z2689 u56 56),Z6314,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3990 u91 91),(R (R Z7562 u108 108) u116 116),(R u1 Z392 1)⟩,⟨Z1184,(R (R Z4927 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5417 u90 90),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6713,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z584,(R Z4152 u84 84),(R (R Z7752 u28 28) u116 116),Z584⟩,⟨(R u126 Z1530 126),(R (R Z5014 u14 14) u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,Z5571,Z2339,Z2339⟩,⟨(R u126 Z3302 126),(R Z6865 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z7130 u28 28),Z35⟩,⟨(R u65 Z856 65),Z4562,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z5181 u84 84),Z1746,Z1746⟩,⟨Z2576,Z5846,Z2576,Z2576⟩⟩,⟨⟨Z296,Z3778,Z7404,Z296⟩,⟨Z1082,Z4816,Z1082,Z1082⟩,⟨(R Z1948 u40 40),(R (R Z5322 u90 90) u91 91),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2825,(R Z6409 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z440,(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7603 u116 116),Z440⟩,⟨(R u57 Z1239 57),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2161,(R Z5441 u91 91),Z2161,Z2161⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6755,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z644,Z4230,(R Z7799 u108 108),Z644⟩,⟨Z1581,(R (R Z5046 u14 14) u78 78),Z1581,Z1581⟩,⟨(R u126 Z2386 126),Z5638,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z6892,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,Z7193,(R u65 Z67 65)⟩,⟨(R Z913 u84 84),Z4690,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1765,(R Z5209 u91 91),Z1765,Z1765⟩,⟨Z2623,Z6030,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z320 71),Z3833,(R (R Z7451 u28 28) u116 116),(R u71 Z320 71)⟩,⟨Z1110,Z4858,Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z5345 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2862 117),Z6498,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z493,(R (R Z4080 u14 14) u78 78),(R Z7663 u108 108),Z493⟩,⟨(R Z1363 u28 28),(R (R Z4968 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5487 u91 91),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6802 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4290 u90 90),(R Z7839 u108 108),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5081 u84 84) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z5681,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3412,(R Z6922 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z156,Z3663,(R Z7268 u108 108),Z156⟩,⟨(R Z966 u84 84),(R (R Z4749 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1826,Z5252,Z1826,Z1826⟩,⟨(R Z2660 u116 116),Z6174,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3875,Z7501,(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5376 u90 90),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z2945 57),Z6590,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z550,(R (R Z4103 u14 14) u78 78),(R Z7719 u108 108),Z550⟩,⟨(R Z1470 u30 30),(R (R Z4991 u14 14) u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2264 u43 43),Z5519,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3242,(R Z6835 u108 108),Z3242,Z3242⟩⟩,⟨⟨Z777,(R Z4346 u91 91),Z777,Z777⟩,⟨Z1656,(R Z5109 u84 84),Z1656,Z1656⟩,⟨Z2467,Z5715,Z2467,Z2467⟩,⟨Z3469,(R Z6982 u28 28),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z6994 u28 28),(R u1 Z4 1)⟩,⟨(R Z784 u14 14),(R Z4366 u91 91),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5122 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5736,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩⟩,⟨⟨Z165,Z3677,(R (R Z7288 u108 108) u116 116),Z165⟩,⟨Z973,(R Z4758 u84 84),Z973,Z973⟩,⟨Z1834,Z5261,Z1834,Z1834⟩,⟨Z2665,Z6202,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z362 71),Z3880,(R Z7512 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5392 u90 90),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2951 121),Z6618,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z559,(R (R Z4120 u14 14) u78 78),(R Z7734 u28 28),Z559⟩,⟨Z1479,(R (R Z4997 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2310,Z5530,Z2310,Z2310⟩,⟨Z3257,(R Z6842 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3545,Z7075,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4492,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R Z5151 u84 84),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5778,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3753,(R Z7353 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4793 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z5298,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2761 117),Z6350,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4022,Z7579,(R u1 Z402 1)⟩,⟨(R Z1205 u56 56),(R (R Z4935 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5423 u91 91),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6729 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4168 u84 84),(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z595 u108 108)⟩,⟨Z1554,(R (R Z5029 u14 14) u78 78),Z1554,Z1554⟩,⟨(R Z2347 u125 125),Z5588,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,(R Z6878 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7156 u116 116),(R u1 Z40 1)⟩,⟨Z877,Z4582,Z877,Z877⟩,⟨Z1754,(R (R Z5193 u90 90) u91 91),Z1754,Z1754⟩,⟨Z2585,Z5958,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z305 7),Z3789,(R Z7419 u108 108),(R u7 Z305 7)⟩,⟨Z1092,Z4827,Z1092,Z1092⟩,⟨Z1955,(R Z5329 u90 90),Z1955,Z1955⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6434 u108 108),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4064 u14 14) u78 78) u91 91),(R Z7627 u108 108),(R Z462 u14 14)⟩,⟨(R u57 Z1253 57),(R (R (R Z4954 u14 14) u78 78) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2185 u108 108),(R Z5449 u91 91),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3079,(R Z6769 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z651,(R (R Z4256 u90 90) u91 91),(R (R Z7813 u108 108) u116 116),Z651⟩,⟨Z1594,(R Z5062 u84 84),Z1594,Z1594⟩,⟨Z2403,Z5656,Z2403,Z2403⟩,⟨Z3359,Z6898,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R Z7217 u28 28),Z88⟩,⟨Z919,(R (R (R Z4733 u14 14) u78 78) u84 84),Z919,Z919⟩,⟨(R Z1791 u43 43),Z5224,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2635,(R Z6094 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z326 71),Z3858,(R Z7464 u108 108),(R u71 Z326 71)⟩,⟨(R Z1124 u118 118),Z4867,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5357 u90 90),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u120 Z2913 120),(R Z6526 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4089 u14 14) u78 78),(R Z7684 u108 108),(R Z517 u43 43)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z4974 u14 14) u78 78),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2241 107),(R Z5494 u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3202 126),Z6809,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4308 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,(R (R Z5088 u84 84) u91 91),Z1639,Z1639⟩,⟨(R u107 Z2439 107),Z5691,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3422,Z6939,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R Z7005 u108 108),(R u1 Z9 1)⟩,⟨Z801,Z4383,Z801,Z801⟩,⟨(R u65 Z1692 65),(R Z5128 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,Z5742,Z2490,Z2490⟩⟩,⟨⟨Z189,Z3712,(R Z7303 u108 108),Z189⟩,⟨Z980,(R Z4768 u90 90),Z980,Z980⟩,⟨(R u104 Z1851 104),Z5267,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2674,Z6271,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z366 71),Z3886,(R (R Z7527 u28 28) u108 108),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5401 u90 90),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2956 121),(R Z6658 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z573,(R (R Z4127 u84 84) u90 90),(R (R Z7739 u28 28) u116 116),Z573⟩,⟨Z1487,(R (R Z5004 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2320,Z5536,Z2320,Z2320⟩,⟨(R Z3261 u125 125),Z6849,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,Z7096,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z4511,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z5165 u84 84),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5818,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z270,Z3759,(R Z7366 u108 108),Z270⟩,⟨(R u117 Z1064 117),(R Z4799 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z5312,Z1924,Z1924⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6386 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4046,(R Z7589 u28 28),(R u65 Z422 65)⟩,⟨(R u120 Z1217 120),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2136,(R Z5429 u91 91),Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z6737,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4187 u84 84),(R Z7772 u108 108),Z599⟩,⟨Z1562,(R (R Z5035 u14 14) u78 78),Z1562,Z1562⟩,⟨(R u62 Z2356 62),Z5597,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3322,Z6885,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R Z7172 u116 116),(R u1 Z44 1)⟩,⟨Z885,Z4654,Z885,Z885⟩,⟨Z1758,(R Z5198 u90 90),Z1758,Z1758⟩,⟨(R (R Z2608 u116 116) u118 118),Z5986,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z310 7),Z3810,(R Z7440 u108 108),(R u7 Z310 7)⟩,⟨(R Z1101 u30 30),Z4842,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 Z1963 104),(R Z5334 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6454 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z481,(R (R Z4068 u14 14) u78 78),(R Z7633 u28 28),Z481⟩,⟨Z1296,(R (R (R Z4959 u14 14) u78 78) u91 91),Z1296,Z1296⟩,⟨(R u107 Z2226 107),(R Z5462 u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6783 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4270 u90 90),(R Z7821 u116 116),(R u7 Z713 7)⟩,⟨(R Z1602 u91 91),(R Z5068 u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2417,Z5664,Z2417,Z2417⟩,⟨Z3376,Z6902,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R Z7248 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,(R (R Z4737 u14 14) u78 78),Z932,Z932⟩,⟨(R u107 Z1799 107),Z5234,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2651,Z6126,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z330 71),Z3862,(R (R Z7484 u108 108) u116 116),(R u71 Z330 71)⟩,⟨(R Z1128 u118 118),Z4888,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),(R Z5365 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),(R Z6542 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4093 u14 14) u78 78),(R (R Z7695 u28 28) u116 116),(R u107 Z523 107)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z4980 u14 14) u78 78),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2256,(R Z5508 u91 91),Z2256,Z2256⟩,⟨(R u126 Z3209 126),Z6817,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4315 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,(R (R Z5095 u84 84) u91 91),Z1646,Z1646⟩,⟨(R u107 Z2444 107),Z5697,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3428,(R Z6955 u108 108),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R Z7031 u108 108),(R u1 Z15 1)⟩,⟨(R Z807 u78 78),Z4399,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1701 65),(R Z5136 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z5762,Z2507,Z2507⟩⟩,⟨⟨Z194,Z3729,Z7311,Z194⟩,⟨Z989,Z4778,Z989,Z989⟩,⟨Z1893,Z5272,Z1893,Z1893⟩,⟨Z2681,Z6306,Z2681,Z2681⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z3976 u14 14) u78 78),(R Z7548 u108 108),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1174 71),(R (R Z4924 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5407 u90 90),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2963 121),(R Z6698 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z578,(R Z4147 u84 84),(R (R Z7746 u28 28) u116 116),Z578⟩,⟨(R Z1497 u125 125),(R (R Z5010 u14 14) u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,Z5559,Z2332,Z2332⟩,⟨(R u126 Z3293 126),Z6856,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R Z7124 u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z4534,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,(R Z5173 u84 84),Z1741,Z1741⟩,⟨Z2567,Z5838,Z2567,Z2567⟩⟩,⟨⟨Z292,Z3763,(R (R Z7393 u108 108) u116 116),Z292⟩,⟨Z1077,Z4813,Z1077,Z1077⟩,⟨Z1934,(R (R Z5319 u90 90) u91 91),Z1934,Z1934⟩,⟨(R u62 Z2790 62),Z6399,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4055 u14 14) u78 78),(R Z7594 u28 28),(R u65 Z430 65)⟩,⟨(R u120 Z1228 120),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2154,(R Z5436 u91 91),Z2154,Z2154⟩,⟨(R Z3043 u43 43),(R Z6746 u116 116),(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨Z625,Z4206,(R Z7791 u108 108),Z625⟩,⟨Z1569,(R (R Z5041 u14 14) u78 78),Z1569,Z1569⟩,⟨(R u126 Z2377 126),Z5615,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3333,Z6889,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R Z7184 u108 108),(R u65 Z64 65)⟩,⟨Z909,Z4676,Z909,Z909⟩,⟨Z1762,(R Z5206 u90 90),Z1762,Z1762⟩,⟨Z2614,Z6002,Z2614,Z2614⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R Z7447 u28 28),(R u7 Z317 7)⟩,⟨Z1105,Z4848,Z1105,Z1105⟩,⟨Z1977,(R Z5340 u90 90),Z1977,Z1977⟩,⟨(R u120 Z2858 120),(R Z6479 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4074 u14 14) u78 78),(R (R Z7648 u28 28) u108 108),(R Z490 u90 90)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z4965 u14 14) u78 78) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),(R Z5468 u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6793,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4282 u90 90),(R Z7830 u116 116),(R u7 Z720 7)⟩,⟨Z1606,(R (R Z5076 u84 84) u90 90),Z1606,Z1606⟩,⟨(R u107 Z2428 107),Z5670,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3386,Z6919,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,Z7258,(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R (R Z4743 u14 14) u78 78),Z942,Z942⟩,⟨Z1820,Z5247,Z1820,Z1820⟩,⟨Z2657,Z6142,Z2657,Z2657⟩⟩,⟨⟨Z334,Z3868,(R Z7491 u28 28),Z334⟩,⟨(R u7 Z1137 7),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z5372 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2942 57),Z6570,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z546,(R (R Z4099 u14 14) u78 78),(R Z7708 u108 108),Z546⟩,⟨Z1461,(R (R Z4985 u14 14) u78 78),Z1461,Z1461⟩,⟨Z2260,Z5514,Z2260,Z2260⟩,⟨(R Z3232 u64 64),(R Z6829 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z764,(R Z4339 u91 91),Z764,Z764⟩,⟨Z1652,(R (R Z5101 u84 84) u91 91),Z1652,Z1652⟩,⟨Z2455,Z5709,Z2455,Z2455⟩,⟨Z3443,(R Z6972 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R Z7043 u28 28),(R u65 Z19 65)⟩,⟨Z811,Z4442,Z811,Z811⟩,⟨Z1712,(R Z5142 u84 84),Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z5772,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,(R Z7328 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z4788 u90 90),Z1044,Z1044⟩,⟨(R u117 Z1900 117),Z5290,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2691 u56 56),Z6318,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z395 1),Z3994,(R Z7563 u108 108),(R u1 Z395 1)⟩,⟨Z1193,(R (R Z4929 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u121 Z2115 121),(R Z5418 u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6716,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z586,(R Z4159 u84 84),(R Z7753 u28 28),Z586⟩,⟨(R u126 Z1535 126),(R (R Z5015 u14 14) u78 78),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),Z5572,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3303 126),(R Z6867 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,(R (R Z7133 u28 28) u108 108),(R u1 Z36 1)⟩,⟨Z864,Z4566,Z864,Z864⟩,⟨Z1749,(R Z5182 u84 84),Z1749,Z1749⟩,⟨Z2579,Z5852,Z2579,Z2579⟩⟩,⟨⟨(R Z297 u78 78),Z3780,(R Z7407 u108 108),(R Z297 u78 78)⟩,⟨Z1083,Z4819,Z1083,Z1083⟩,⟨Z1949,(R (R Z5325 u90 90) u91 91),Z1949,Z1949⟩,⟨Z2842,(R Z6410 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z450,(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z7608 u108 108),Z450⟩,⟨(R u57 Z1242 57),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2162,(R Z5442 u91 91),Z2162,Z2162⟩,⟨(R u121 Z3055 121),Z6756,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4231,Z7800,(R Z646 u78 78)⟩,⟨Z1582,(R (R Z5049 u14 14) u78 78),Z1582,Z1582⟩,⟨(R u126 Z2388 126),Z5642,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z6893,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,Z7195,(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4691,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1787 u43 43),(R Z5211 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2629,Z6046,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z321 71),Z3835,Z7454,(R u71 Z321 71)⟩,⟨Z1113,Z4861,Z1113,Z1113⟩,⟨(R u7 Z1995 7),(R Z5351 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2863 117),Z6502,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z496,(R (R Z4081 u14 14) u78 78),(R Z7669 u108 108),Z496⟩,⟨(R Z1364 u28 28),(R (R Z4969 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5488 u91 91),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u62 Z3181 62),(R Z6804 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4291 u90 90),(R (R Z7849 u108 108) u116 116),(R u71 Z733 71)⟩,⟨Z1633,(R (R Z5082 u84 84) u90 90),Z1633,Z1633⟩,⟨(R u107 Z2433 107),Z5682,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3413,Z6923,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z158,Z3670,(R Z7274 u108 108),Z158⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4750 u14 14) u78 78),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1827,Z5253,Z1827,Z1827⟩,⟨(R Z2661 u116 116),Z6178,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3876,(R Z7502 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2061 104),(R Z5377 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2946 57),(R Z6594 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z551,(R (R Z4114 u14 14) u78 78),(R Z7727 u108 108),Z551⟩,⟨(R Z1471 u30 30),(R (R Z4992 u14 14) u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2266 u43 43),Z5522,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3245,(R Z6837 u116 116),Z3245,Z3245⟩⟩,⟨⟨Z778,(R Z4347 u91 91),Z778,Z778⟩,⟨Z1658,(R Z5110 u84 84),Z1658,Z1658⟩,⟨(R (R Z2475 u40 40) u64 64),Z5725,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3470,Z6983,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R (R Z6997 u28 28) u108 108),(R u1 Z5 1)⟩,⟨Z790,Z4372,Z790,Z790⟩,⟨(R u1 Z1674 1),(R Z5125 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u104 Z2482 104),Z5737,(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨Z166,Z3707,(R Z7289 u108 108),Z166⟩,⟨Z974,(R Z4761 u84 84),Z974,Z974⟩,⟨Z1838,Z5262,Z1838,Z1838⟩,⟨Z2668,(R Z6218 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z363 71),Z3881,Z7513,(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2069 104),(R Z5395 u90 90),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2952 121),(R Z6622 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z561,(R Z4123 u84 84),(R Z7735 u28 28),Z561⟩,⟨Z1481,(R (R Z5000 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2316,Z5531,Z2316,Z2316⟩,⟨(R Z3258 u125 125),(R (R Z6844 u28 28) u108 108),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3546,(R Z7078 u108 108),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z4494,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,(R Z5152 u84 84),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z5781,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3754,(R Z7356 u28 28),Z247⟩,⟨(R u117 Z1056 117),(R Z4794 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),Z5301,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2764 117),Z6358,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4026,(R Z7584 u108 108),(R u65 Z415 65)⟩,⟨(R Z1207 u56 56),(R (R Z4936 u14 14) u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5424 u91 91),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3018,Z6731,Z3018,Z3018⟩⟩,⟨⟨(R Z596 u108 108),(R Z4170 u84 84),(R (R Z7765 u28 28) u108 108),(R Z596 u108 108)⟩,⟨Z1555,(R (R Z5030 u14 14) u78 78),Z1555,Z1555⟩,⟨Z2348,Z5591,Z2348,Z2348⟩,⟨Z3318,(R (R Z6879 u108 108) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7159 u108 108),(R u1 Z41 1)⟩,⟨Z879,Z4584,Z879,Z879⟩,⟨Z1755,(R Z5195 u90 90),Z1755,Z1755⟩,⟨Z2586,Z5962,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z306 7),Z3792,(R Z7424 u28 28),(R u7 Z306 7)⟩,⟨Z1095,Z4836,Z1095,Z1095⟩,⟨Z1957,(R Z5330 u90 90),Z1957,Z1957⟩,⟨(R Z2850 u56 56),(R Z6442 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z464,(R (R Z4065 u14 14) u78 78),(R (R Z7628 u108 108) u116 116),Z464⟩,⟨(R u121 Z1279 121),(R (R (R Z4955 u14 14) u78 78) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u108 108),(R Z5452 u91 91),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3092 u64 64),Z6772,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z705,(R Z4259 u90 90),(R Z7814 u108 108),Z705⟩,⟨Z1595,(R Z5063 u84 84),Z1595,Z1595⟩,⟨Z2404,Z5657,Z2404,Z2404⟩,⟨Z3372,(R Z6899 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,Z7218,(R u7 (R u1 Z89 1) 7)⟩,⟨Z922,(R (R Z4734 u14 14) u78 78),Z922,Z922⟩,⟨Z1792,Z5227,Z1792,Z1792⟩,⟨Z2636,Z6102,Z2636,Z2636⟩⟩,⟨⟨(R u71 Z327 71),Z3859,(R Z7470 u108 108),(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),Z4883,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5358 u90 90),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6531,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4090 u14 14) u78 78),(R Z7688 u28 28),(R Z518 u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z4977 u14 14) u78 78),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2253,(R Z5498 u91 91),Z2253,Z2253⟩,⟨(R u126 Z3203 126),Z6811,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4310 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,(R (R Z5089 u84 84) u91 91),Z1640,Z1640⟩,⟨(R u107 Z2440 107),Z5692,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3424,(R Z6942 u108 108),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R Z7007 u116 116),(R u1 Z12 1)⟩,⟨Z803,Z4391,Z803,Z803⟩,⟨(R u65 Z1694 65),(R Z5131 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2495 104),Z5746,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R Z190 u84 84),Z3713,Z7307,(R Z190 u84 84)⟩,⟨Z982,Z4772,Z982,Z982⟩,⟨(R u104 Z1857 104),Z5269,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2675,Z6291,Z2675,Z2675⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3895,(R (R Z7529 u28 28) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1169 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5402 u90 90),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2957 121),(R Z6690 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z574,(R (R Z4131 u84 84) u91 91),(R Z7740 u28 28),Z574⟩,⟨Z1490,(R (R Z5005 u14 14) u78 78),Z1490,Z1490⟩,⟨Z2323,Z5541,Z2323,Z2323⟩,⟨(R Z3263 u125 125),(R Z6852 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R Z7097 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z4514,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5167 u84 84),Z1735,Z1735⟩,⟨Z2560,Z5821,Z2560,Z2560⟩⟩,⟨⟨(R Z272 u14 14),Z3760,(R Z7373 u108 108),(R Z272 u14 14)⟩,⟨(R u117 Z1067 117),(R Z4800 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1930,(R (R Z5313 u90 90) u91 91),Z1930,Z1930⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6387 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4050 u14 14) u78 78) u84 84),(R Z7590 u28 28),(R u65 Z424 65)⟩,⟨Z1222,(R (R (R Z4940 u14 14) u78 78) u90 90),Z1222,Z1222⟩,⟨Z2140,(R Z5431 u91 91),Z2140,Z2140⟩,⟨(R u57 Z3029 57),(R Z6738 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z615,(R Z4191 u90 90),(R Z7778 u108 108),Z615⟩,⟨Z1563,(R (R Z5036 u14 14) u78 78),Z1563,Z1563⟩,⟨(R u62 Z2360 62),Z5603,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3323,Z6886,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3606,Z7173,(R u1 Z45 1)⟩,⟨Z887,Z4666,Z887,Z887⟩,⟨Z1759,(R Z5200 u90 90),Z1759,Z1759⟩,⟨(R Z2611 u118 118),(R Z5990 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z314 7),Z3818,(R Z7444 u28 28),(R u7 Z314 7)⟩,⟨(R Z1102 u30 30),Z4843,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 Z1965 104),(R Z5335 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6455 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4070 u14 14) u78 78),(R Z7639 u108 108),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z4960 u14 14) u78 78) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),(R Z5463 u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6784,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4271 u90 90),(R Z7827 u108 108),(R u7 Z714 7)⟩,⟨Z1603,(R Z5071 u84 84),Z1603,Z1603⟩,⟨(R Z2423 u43 43),Z5665,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3382,Z6906,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R Z7250 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R (R Z4738 u14 14) u78 78),Z935,Z935⟩,⟨(R u107 Z1808 107),Z5235,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2652,(R Z6130 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z331 71),Z3863,(R Z7485 u108 108),(R u71 Z331 71)⟩,⟨Z1129,Z4896,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z5366 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4094 u14 14) u78 78),(R Z7701 u108 108),(R u107 Z526 107)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z4981 u14 14) u78 78),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2257,Z5509,Z2257,Z2257⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6819 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4326 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R (R Z5096 u84 84) u91 91),Z1649,Z1649⟩,⟨(R u107 Z2446 107),Z5700,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3430,(R Z6957 u116 116),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R (R Z7032 u108 108) u116 116),(R u1 Z16 1)⟩,⟨(R Z808 u78 78),Z4400,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1703 65),(R Z5137 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z5767,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3732,(R Z7316 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z994 u28 28),Z4782,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1894 u53 53),Z5275,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2682,(R Z6309 u28 28),Z2682,Z2682⟩⟩,⟨⟨Z387,(R Z3978 u84 84),(R Z7553 u108 108),Z387⟩,⟨(R u71 Z1175 71),(R (R Z4925 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2078 104),(R Z5410 u90 90),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6699 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z580,(R Z4150 u84 84),(R (R Z7750 u28 28) u108 108),Z580⟩,⟨(R Z1498 u125 125),(R (R Z5011 u14 14) u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,Z5565,Z2334,Z2334⟩,⟨(R u126 Z3294 126),(R Z6859 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R Z7126 u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z4546,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z5176 u84 84),Z1743,Z1743⟩,⟨Z2572,Z5841,Z2572,Z2572⟩⟩,⟨⟨(R Z294 u78 78),Z3765,(R Z7394 u108 108),(R Z294 u78 78)⟩,⟨Z1079,Z4814,Z1079,Z1079⟩,⟨Z1943,(R (R Z5320 u90 90) u91 91),Z1943,Z1943⟩,⟨(R u62 Z2792 62),Z6406,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4056 u14 14) u78 78),(R (R Z7595 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z4945 u14 14) u78 78) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2157,(R Z5437 u91 91),Z2157,Z2157⟩,⟨(R u121 Z3045 121),Z6749,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z638,Z4215,(R (R Z7792 u108 108) u116 116),Z638⟩,⟨Z1574,(R (R Z5042 u14 14) u78 78),Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z5636,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3339,Z6890,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z7191,(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4686,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1763,(R Z5207 u90 90),Z1763,Z1763⟩,⟨Z2619,(R Z6014 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z318 71),Z3825,(R (R Z7449 u28 28) u108 108),(R u71 Z318 71)⟩,⟨Z1107,Z4849,Z1107,Z1107⟩,⟨(R u7 Z1990 7),(R Z5341 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2859 120),Z6491,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4076 u14 14) u78 78),(R (R Z7650 u28 28) u116 116),(R (R Z491 u78 78) u90 90)⟩,⟨Z1358,(R (R Z4966 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u107 Z2234 107),(R Z5471 u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6795,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4283 u90 90),(R Z7837 u108 108),(R u7 Z722 7)⟩,⟨Z1614,(R (R Z5078 u84 84) u90 90),Z1614,Z1614⟩,⟨Z2429,Z5671,Z2429,Z2429⟩,⟨Z3388,Z6920,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z7261 u108 108),Z141⟩,⟨Z943,(R (R Z4744 u14 14) u78 78),Z943,Z943⟩,⟨Z1821,Z5248,Z1821,Z1821⟩,⟨Z2658,(R Z6154 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),Z3873,(R Z7499 u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2057 104),(R Z5374 u90 90),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2943 57),Z6579,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z547,(R (R Z4100 u14 14) u78 78),(R Z7714 u108 108),Z547⟩,⟨Z1464,(R (R Z4989 u14 14) u78 78),Z1464,Z1464⟩,⟨Z2261,Z5515,Z2261,Z2261⟩,⟨(R Z3233 u64 64),Z6830,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z768,(R Z4342 u91 91),Z768,Z768⟩,⟨Z1654,(R Z5102 u84 84),Z1654,Z1654⟩,⟨Z2458,Z5710,Z2458,Z2458⟩,⟨Z3445,(R Z6978 u108 108),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R Z7049 u108 108),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4464,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1713,(R Z5143 u84 84),Z1713,Z1713⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5773,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3739,(R Z7333 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4789 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1902,Z5292,Z1902,Z1902⟩,⟨(R Z2692 u56 56),(R Z6334 u108 108),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4006,(R Z7566 u116 116),(R u1 Z396 1)⟩,⟨Z1194,(R (R Z4930 u14 14) u78 78),Z1194,Z1194⟩,⟨(R u121 Z2117 121),(R Z5419 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6721 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z589,(R Z4163 u84 84),(R (R Z7755 u28 28) u108 108),Z589⟩,⟨(R u126 Z1541 126),(R (R Z5016 u14 14) u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u125 125),Z5576,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6868,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R (R Z7135 u28 28) u116 116),(R u1 Z37 1)⟩,⟨Z869,Z4567,Z869,Z869⟩,⟨Z1750,(R Z5185 u84 84),Z1750,Z1750⟩,⟨Z2581,Z5855,Z2581,Z2581⟩⟩,⟨⟨(R Z298 u78 78),Z3782,(R Z7413 u28 28),(R Z298 u78 78)⟩,⟨Z1086,Z4821,Z1086,Z1086⟩,⟨(R u104 Z1951 104),(R (R Z5326 u90 90) u91 91),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2843,(R Z6411 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z456,(R (R (R Z4061 u14 14) u78 78) u91 91),(R Z7614 u108 108),Z456⟩,⟨(R u57 Z1244 57),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,(R Z5444 u91 91),Z2171,Z2171⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6757,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4248,(R Z7801 u116 116),(R Z647 u78 78)⟩,⟨Z1583,(R (R Z5050 u14 14) u78 78),Z1583,Z1583⟩,⟨(R u126 Z2391 126),Z5646,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z6894,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R Z7198 u108 108),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),Z4702,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1788,(R Z5216 u91 91),Z1788,Z1788⟩,⟨Z2632,Z6058,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z3837,(R Z7457 u108 108),(R u71 Z322 71)⟩,⟨Z1114,Z4862,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z5353 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2864 117),(R Z6518 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z499,(R (R Z4082 u14 14) u78 78),(R Z7674 u108 108),Z499⟩,⟨(R Z1365 u28 28),(R (R Z4971 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5489 u91 91),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u62 Z3191 62),Z6805,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4292 u90 90),(R (R Z7851 u108 108) u116 116),(R u71 Z736 71)⟩,⟨Z1634,(R (R Z5083 u84 84) u90 90),Z1634,Z1634⟩,⟨(R u107 Z2434 107),Z5685,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3415,(R Z6928 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z162,Z3671,(R Z7276 u116 116),Z162⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4751 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1828,Z5256,Z1828,Z1828⟩,⟨(R Z2662 u116 116),Z6182,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3877,Z7503,(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5380 u90 90),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2947 57),Z6599,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z553,(R (R Z4115 u14 14) u78 78),(R (R Z7728 u108 108) u116 116),Z553⟩,⟨(R Z1472 u30 30),(R (R Z4994 u14 14) u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2267 u43 43),Z5524,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3246,(R Z6839 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R Z779 u14 14),(R Z4348 u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1659,(R Z5114 u84 84),Z1659,Z1659⟩,⟨(R Z2477 u64 64),Z5726,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,(R Z6988 u108 108),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R Z6998 u28 28),(R u1 Z6 1)⟩,⟨Z791,Z4379,Z791,Z791⟩,⟨(R u1 Z1678 1),(R Z5126 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u104 Z2488 104),Z5738,(R u104 Z2488 104),(R u104 Z2488 104)⟩⟩,⟨⟨Z185,Z3708,(R Z7297 u28 28),Z185⟩,⟨Z976,(R Z4762 u84 84),Z976,Z976⟩,⟨(R u104 Z1845 104),Z5263,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2669,(R Z6226 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3882,(R Z7518 u108 108),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1163 71),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5397 u90 90),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2953 121),(R Z6638 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z564,(R Z4124 u84 84),(R (R Z7737 u28 28) u108 108),Z564⟩,⟨Z1484,(R (R Z5001 u14 14) u78 78),Z1484,Z1484⟩,⟨Z2318,Z5532,Z2318,Z2318⟩,⟨(R Z3259 u125 125),(R Z6845 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,(R Z7085 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z4506,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1726,(R Z5155 u84 84),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z5782,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3756,(R (R Z7358 u28 28) u108 108),(R Z268 u14 14)⟩,⟨(R u117 Z1058 117),(R Z4797 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z5302,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6362 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4030,(R Z7586 u116 116),(R u65 Z418 65)⟩,⟨Z1210,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z1210,Z1210⟩,⟨(R u121 Z2126 121),(R Z5425 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z6733,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4172 u84 84),(R (R Z7766 u28 28) u116 116),(R Z597 u108 108)⟩,⟨Z1557,(R (R Z5031 u14 14) u78 78),Z1557,Z1557⟩,⟨(R u62 Z2351 62),Z5592,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3319,(R Z6883 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R (R Z7168 u108 108) u116 116),(R u1 Z42 1)⟩,⟨Z882,Z4627,Z882,Z882⟩,⟨Z1756,(R Z5196 u90 90),Z1756,Z1756⟩,⟨Z2596,Z5974,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z308 7),Z3799,(R Z7430 u108 108),(R u7 Z308 7)⟩,⟨(R Z1097 u30 30),Z4837,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1959,(R Z5332 u90 90),Z1959,Z1959⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6447,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4066 u14 14) u78 78),(R Z7629 u108 108),(R Z466 u14 14)⟩,⟨(R u121 Z1280 121),(R (R (R Z4956 u14 14) u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R Z5453 u91 91),Z2187,Z2187⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6775 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4266 u90 90),(R Z7815 u116 116),(R u7 Z707 7)⟩,⟨(R Z1600 u91 91),(R Z5066 u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2409,Z5658,Z2409,Z2409⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3637,(R Z7234 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R (R (R Z4735 u14 14) u78 78) u90 90),Z926,Z926⟩,⟨(R u107 Z1793 107),Z5229,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2637,Z6110,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z328 71),Z3860,(R Z7472 u116 116),(R u71 Z328 71)⟩,⟨(R Z1126 u118 118),Z4884,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5361 u90 90),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6534 u28 28),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4091 u14 14) u78 78),(R Z7690 u28 28),(R Z519 u43 43)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z4978 u14 14) u78 78),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2254,(R Z5501 u91 91),Z2254,Z2254⟩,⟨(R u126 Z3205 126),(R Z6814 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4311 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,(R (R Z5091 u84 84) u91 91),Z1643,Z1643⟩,⟨Z2441,Z5693,Z2441,Z2441⟩,⟨Z3425,(R Z6949 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,(R Z7018 u108 108),(R u1 Z13 1)⟩,⟨(R Z805 u78 78),Z4393,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5132 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2500 104),Z5752,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R Z191 u84 84),Z3715,Z7308,(R Z191 u84 84)⟩,⟨Z983,Z4774,Z983,Z983⟩,⟨(R (R Z1868 u108 108) u116 116),Z5270,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2676,Z6294,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z368 71),Z3947,(R Z7535 u108 108),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4922 u14 14) u78 78) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2074 104),(R Z5403 u90 90),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2961 121),(R (R Z6694 u108 108) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z575,(R (R Z4132 u84 84) u91 91),(R Z7741 u28 28),Z575⟩,⟨(R Z1495 u125 125),(R (R Z5006 u14 14) u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2325,Z5544,Z2325,Z2325⟩,⟨(R u126 Z3291 126),(R Z6854 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R Z7105 u116 116),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z4530,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,(R Z5170 u84 84),Z1736,Z1736⟩,⟨Z2561,Z5826,Z2561,Z2561⟩⟩,⟨⟨Z285,Z3761,(R Z7375 u116 116),Z285⟩,⟨Z1070,(R Z4811 u91 91),Z1070,Z1070⟩,⟨Z1931,(R (R Z5314 u90 90) u91 91),Z1931,Z1931⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6394 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4051 u14 14) u78 78) u84 84),(R Z7591 u28 28),(R u65 Z427 65)⟩,⟨(R u120 Z1223 120),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2149,(R Z5432 u91 91),Z2149,Z2149⟩,⟨(R u57 Z3031 57),Z6741,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4195 u91 91),(R Z7780 u116 116),(R Z620 u14 14)⟩,⟨Z1565,(R (R Z5037 u14 14) u78 78),Z1565,Z1565⟩,⟨(R u62 Z2362 62),Z5606,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3326,Z6887,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,Z7174,(R u65 Z62 65)⟩,⟨Z888,Z4670,Z888,Z888⟩,⟨Z1760,(R Z5201 u90 90),Z1760,Z1760⟩,⟨(R (R Z2612 u116 116) u118 118),Z5994,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z315 7),Z3821,(R Z7445 u28 28),(R u7 Z315 7)⟩,⟨Z1103,Z4844,Z1103,Z1103⟩,⟨Z1968,(R Z5338 u90 90),Z1968,Z1968⟩,⟨(R u120 Z2856 120),Z6462,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4071 u14 14) u78 78),(R Z7641 u116 116),(R Z488 u78 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z4961 u14 14) u78 78) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),(R Z5466 u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3120 u108 108),(R Z6789 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4274 u90 90),(R (R Z7828 u108 108) u116 116),(R u7 Z716 7)⟩,⟨(R Z1604 u91 91),(R Z5072 u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2426 u43 43),Z5666,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3384,(R Z6913 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R (R Z7253 u28 28) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,(R (R Z4740 u14 14) u78 78),Z938,Z938⟩,⟨Z1814,Z5245,Z1814,Z1814⟩,⟨Z2655,Z6134,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z332 71),Z3864,Z7489,(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z4903,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z5367 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4095 u14 14) u78 78),(R Z7703 u116 116),(R u107 Z532 107)⟩,⟨Z1447,(R (R Z4983 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2258,Z5510,Z2258,Z2258⟩,⟨Z3211,Z6822,Z3211,Z3211⟩⟩,⟨⟨Z754,(R Z4327 u91 91),Z754,Z754⟩,⟨Z1650,(R (R Z5097 u84 84) u91 91),Z1650,Z1650⟩,⟨Z2451,Z5701,Z2451,Z2451⟩,⟨Z3439,(R Z6961 u28 28),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R Z7033 u108 108),(R u1 Z17 1)⟩,⟨Z809,Z4418,Z809,Z809⟩,⟨(R u65 Z1704 65),(R Z5138 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),Z5768,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,(R Z7318 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z4785 u90 90),Z1023,Z1023⟩,⟨(R Z1897 u53 53),Z5276,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2686,(R Z6310 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z389 1),(R Z3986 u90 90),(R Z7561 u108 108),(R u1 Z389 1)⟩,⟨Z1182,(R (R Z4926 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5411 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6702 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z583,(R Z4151 u84 84),(R Z7751 u28 28),Z583⟩,⟨(R Z1499 u125 125),(R (R Z5013 u14 14) u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z5570,Z2336,Z2336⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6861 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R Z7128 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z4551,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R Z5178 u84 84),Z1744,Z1744⟩,⟨Z2573,Z5842,Z2573,Z2573⟩⟩,⟨⟨(R Z295 u78 78),Z3776,(R Z7401 u28 28),(R Z295 u78 78)⟩,⟨Z1080,Z4815,Z1080,Z1080⟩,⟨(R Z1945 u40 40),(R (R Z5321 u90 90) u91 91),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2795 u53 53) u56 56),Z6407,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨Z436,(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7596 u28 28),Z436⟩,⟨Z1235,(R (R (R Z4946 u14 14) u78 78) u90 90),Z1235,Z1235⟩,⟨Z2159,(R Z5438 u91 91),Z2159,Z2159⟩,⟨(R u121 Z3046 121),(R Z6754 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z641,Z4223,(R Z7793 u108 108),Z641⟩,⟨Z1579,(R (R Z5045 u14 14) u78 78),Z1579,Z1579⟩,⟨(R u126 Z2382 126),Z5637,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3341,(R Z6891 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z7192 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4688,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1764,(R Z5208 u91 91),Z1764,Z1764⟩,⟨Z2620,(R Z6022 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),Z3830,(R Z7450 u28 28),(R u71 Z319 71)⟩,⟨Z1108,Z4857,Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z5342 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2860 120),(R Z6494 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4079 u14 14) u78 78),(R Z7656 u108 108),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1362 u28 28),(R (R Z4967 u14 14) u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2235 107),(R Z5481 u91 91),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4286 u90 90),(R (R Z7838 u108 108) u116 116),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5080 u84 84) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2430,Z5680,Z2430,Z2430⟩,⟨Z3390,Z6921,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z153,Z3661,Z7264,Z153⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4745 u14 14) u78 78),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1822,Z5251,Z1822,Z1822⟩,⟨Z2659,(R Z6162 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z336 7),Z3874,Z7500,(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2058 104),(R Z5375 u90 90),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2944 57),(R Z6586 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z548,(R (R Z4102 u14 14) u78 78),(R Z7716 u116 116),Z548⟩,⟨(R Z1469 u30 30),(R (R Z4990 u14 14) u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2262,Z5516,Z2262,Z2262⟩,⟨(R Z3234 u64 64),Z6832,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z775,(R Z4343 u91 91),Z775,Z775⟩,⟨Z1655,(R Z5104 u84 84),Z1655,Z1655⟩,⟨Z2461,Z5711,Z2461,Z2461⟩,⟨Z3446,(R Z6980 u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R Z7064 u108 108),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4468,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1715,(R Z5146 u84 84),Z1715,Z1715⟩,⟨(R u121 Z2541 121),Z5774,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3750,(R Z7339 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4791 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1903 117),Z5296,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),Z6338,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4010,(R Z7568 u28 28),(R u1 Z398 1)⟩,⟨Z1196,(R (R Z4931 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u121 Z2119 121),(R Z5420 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6724,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z593,(R Z4166 u84 84),(R (R Z7757 u28 28) u116 116),Z593⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5019 u14 14) u78 78),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2345 u125 125),Z5580,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6870 u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R Z7141 u108 108),(R u1 Z38 1)⟩,⟨Z873,Z4568,Z873,Z873⟩,⟨Z1752,(R Z5186 u84 84),Z1752,Z1752⟩,⟨Z2582,Z5856,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z302 7),Z3783,Z7414,(R u7 Z302 7)⟩,⟨Z1088,Z4824,Z1088,Z1088⟩,⟨(R u104 Z1952 104),(R Z5327 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6414,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨Z460,(R (R (R Z4062 u14 14) u78 78) u91 91),(R Z7616 u116 116),Z460⟩,⟨(R u57 Z1245 57),(R (R (R Z4952 u14 14) u78 78) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,(R Z5447 u91 91),Z2180,Z2180⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6760 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4254 u90 90) u91 91),(R Z7806 u116 116),(R Z649 u78 78)⟩,⟨Z1588,(R (R Z5056 u14 14) u78 78),Z1588,Z1588⟩,⟨(R Z2396 u78 78),Z5652,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,Z7203,(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4706,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1789 u43 43),(R Z5221 u91 91),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2633,(R Z6062 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z324 71),Z3850,Z7460,(R u71 Z324 71)⟩,⟨Z1116,Z4863,Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R Z5355 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2865 117),(R Z6519 u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z514,(R (R Z4083 u14 14) u78 78),(R Z7682 u108 108),Z514⟩,⟨(R Z1366 u28 28),(R (R Z4972 u14 14) u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5492 u91 91),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6807,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4294 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,(R (R Z5086 u84 84) u90 90),Z1637,Z1637⟩,⟨Z2435,Z5687,Z2435,Z2435⟩,⟨Z3417,(R Z6936 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z163,Z3672,(R Z7279 u108 108),Z163⟩,⟨(R Z969 u91 91),(R (R Z4752 u84 84) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1832,Z5258,Z1832,Z1832⟩,⟨(R Z2663 u116 116),Z6190,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3878,(R Z7508 u108 108),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5381 u90 90),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z2948 57),Z6602,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z555,(R (R Z4116 u14 14) u78 78),(R Z7729 u108 108),Z555⟩,⟨Z1475,(R (R Z4995 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2295,Z5525,Z2295,Z2295⟩,⟨Z3254,(R Z6840 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z780 u14 14),(R Z4350 u91 91),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5120 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5730,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3472,(R Z6990 u116 116),Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38614 ok38614)
