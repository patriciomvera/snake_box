import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s42411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 8191102048734865047574) (lf 57349)) (node (lf 125905692565667) (lf 981901276059746388) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 1035922479140732972) (lf 44535388921925) (lf 44535388921925)) (node (lf 125909316706469) (lf 9371864829330008408128) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9731907717) (lf 3490139) (lf 7969885243834116915238) (lf 9731907717)) (node (lf 4228243495) (lf 13690830900) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 8486529189186280128556) (lf 14027432081) (lf 14027432081)) (node (lf 16040960203) (lf 8412724221582542372950) (lf 16040960203) (lf 16040960203))) (node (node (lf 1204243) (lf 1105972) (lf 1204243) (lf 1204243)) (node (lf 483381) (lf 131955757547606) (lf 483381) (lf 483381)) (node (lf 9076798001593970114710) (lf 1117012562409111604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 134702523777060) (lf 811091) (lf 811091))) (node (node (lf 120957017735308) (lf 981879285827190828) (lf 120957017735308) (lf 120957017735308)) (node (lf 117111747289283) (lf 918836583665713192) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195679) (lf 1117015860944044086) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204243271870) (lf 972878683709308936) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1335429) (lf 3391803) (lf 8191120065332397817882) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 1144031962157006934) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323589) (lf 7822257251347178405932) (lf 130306155323589) (lf 130306155323589)) (node (lf 108203214782563847118798918) (lf 8412724209487914467392) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11611021453) (lf 3457381) (lf 891817192172601406) (lf 11611021453)) (node (lf 12953428113) (lf 15033172022) (lf 12953428113) (lf 12953428113)) (node (lf 14295916691) (lf 136347495350324) (lf 14295916691) (lf 14295916691)) (node (lf 1941677) (lf 8486529214475047567450) (lf 1941677) (lf 1941677))) (node (node (lf 46732801122323) (lf 14362402902) (lf 46732801122323) (lf 46732801122323)) (node (lf 96114251527134608588390430) (lf 136354743648356) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101272277) (lf 1144050653250650164) (lf 15101272277) (lf 15101272277)) (node (lf 2007269) (lf 134703731900490) (lf 2007269) (lf 2007269))) (node (node (lf 12819112095) (lf 119852807651339) (lf 12819112095) (lf 12819112095)) (node (lf 12027736550504384708614) (lf 1144019866924613672) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9371954918371161129118) (lf 9150449853951027707962) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 8560226086891635212320) (lf 2483101701)) (node (lf 32438613270563) (lf 1117024658312331376) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 9371810775139363586092) (lf 6375989323) (lf 6375989323)) (node (lf 131407143297191) (lf 8855446073854818779212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 3375473) (lf 936859785516154954) (lf 1187979)) (node (lf 12550824099) (lf 139650460008506) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 1026926274868150324) (lf 121510599237781) (lf 121510599237781)) (node (lf 13503584176538181550126) (lf 9371981940512506298464) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 86871553228934) (lf 16644104312) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691389089) (lf 1008900880973791272) (lf 106115691389089) (lf 106115691389089)) (node (lf 120410684874907) (lf 1035933474257109046) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783975) (lf 1103512766159634536) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100813471) (lf 126453166161974) (lf 15100813471) (lf 15100813471)) (node (lf 14564253833) (lf 1008923970718318632) (lf 14564253833) (lf 14564253833)) (node (lf 123710025179297) (lf 9150539925943575281722) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293455) (lf 828752500785184780) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 1071957877390688292) (lf 13221798021)) (node (lf 3020251149) (lf 11543167020) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 9371900847131911159852) (lf 1712209) (lf 1712209)) (node (lf 62129454227497) (lf 8855446078252865290324) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1140957193) (lf 3506553) (lf 8560262135479863541828) (lf 1140957193)) (node (lf 16644571321) (lf 126457528238156) (lf 16644571321) (lf 16644571321)) (node (lf 119311441748167) (lf 1008922871206674484) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372026984762097385646) (lf 1103469879568367636) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120407194820755) (lf 125353386082344) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235342531) (lf 131948911951912) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 1117009263874179126) (lf 1826911) (lf 1826911)) (node (lf 9187586568371679461560) (lf 828747002958528520) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15235063971) (lf 1080966174479351866) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766020744) (lf 1117018059967332392) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1876195) (lf 9371954898024021098554) (lf 1876195) (lf 1876195)) (node (lf 3277083) (lf 8560027921910960783380) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548869) (lf 3309867) (lf 936849887629803542) (lf 548869)) (node (lf 1026915284114751620) (lf 1026937272333533268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104516) (lf 837764092583657516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9003074085041039229124) (lf 8486457142587358347328) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 221195) (lf 3277151) (lf 8191291208715307974694) (lf 221195)) (node (lf 1433767) (lf 15033172020) (lf 1433767) (lf 1433767)) (node (lf 15101206673) (lf 8855473077860397006892) (lf 15101206673) (lf 15101206673)) (node (lf 16040878283) (lf 8486529212276024311894) (lf 16040878283) (lf 16040878283))) (node (node (lf 5570224147) (lf 442379) (lf 5570224147) (lf 5570224147)) (node (lf 434221) (lf 125358956118106) (lf 434221) (lf 434221)) (node (lf 66526963769431) (lf 1080987063388209204) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023669) (lf 134702523793446) (lf 2023669) (lf 2023669))) (node (node (lf 2214846491) (lf 1026915279751708683) (lf 2214846491) (lf 2214846491)) (node (lf 15369609413) (lf 1026922976333217832) (lf 15369609413) (lf 15369609413)) (node (lf 140202833862863) (lf 1144039658134208566) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162371) (lf 7969885227341442498568) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3350935) (lf 828752502127362080) (lf 1335431)) (node (lf 126455045701766) (lf 1080983764853276683) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132676) (lf 8855274919476792344620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608643271) (lf 8486529200181396406336) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 13758472325) (lf 3408231) (lf 1044939579503476798) (lf 13758472325)) (node (lf 105564794618000) (lf 16643981366) (lf 105564794618000) (lf 105564794618000)) (node (lf 14698569875) (lf 954865381221548084) (lf 14698569875) (lf 14698569875)) (node (lf 15906676941) (lf 8855473103149164445786) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295408787) (lf 15033491552) (lf 14295408787) (lf 14295408787)) (node (lf 140200686117051) (lf 139653412798566) (lf 140200686117051) (lf 140200686117051)) (node (lf 1117015867454570708) (lf 981886979388424246) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8121147495) (lf 134705745166440) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579355) (lf 131950724382772) (lf 14966579355) (lf 14966579355)) (node (lf 14430101703) (lf 1008918473160097832) (lf 14430101703) (lf 14430101703)) (node (lf 53332690018385) (lf 8265060181606887161914) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 7010429357724455305228) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 828753601907441700) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 12482723880) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449862223) (lf 8265060173910305767468) (lf 7449862223) (lf 7449862223)) (node (lf 8781695141208057757862) (lf 9371972922318135263308) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695889) (lf 3482023) (lf 999913478834339920) (lf 1695889)) (node (lf 29140480991253) (lf 119859653066816) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 1144019866924613684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194287) (lf 9150621013826612281444) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 9060122664) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1116987273641295912) (lf 1597507) (lf 1597507)) (node (lf 990912328639266970) (lf 954875276826345526) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929))) (node (node (lf 15101075617) (lf 864793387331960843) (lf 15101075617) (lf 15101075617)) (node (lf 14027366537) (lf 1144031961552699432) (lf 14027366537) (lf 14027366537)) (node (lf 1013431976714764496) (lf 8486466146488078221370) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227925) (lf 7453250294686092181516) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3359063) (lf 8560262117887677497380) (lf 319495)) (node (lf 11611234445) (lf 116559775957036) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192721) (lf 9150548925446248644652) (lf 62128917192721) (lf 62128917192721)) (node (lf 13282160193960349040680) (lf 9150611997831264501844) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5435957257) (lf 3416479) (lf 8191327255104513048646) (lf 5435957257)) (node (lf 3959775259) (lf 117661971955796) (lf 3959775259) (lf 3959775259)) (node (lf 135804250415303) (lf 1117009263874179124) (lf 135804250415303) (lf 135804250415303)) (node (lf 202317723713640) (lf 1103509461987557396) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10805797013) (lf 136348770959400) (lf 10805797013) (lf 10805797013)) (node (lf 55530505150531) (lf 105557411676200) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825498701855) (lf 1035945568885194806) (lf 69825498701855) (lf 69825498701855)) (node (lf 1941725) (lf 828752500516749320) (lf 1941725) (lf 1941725))) (node (node (lf 12013887651) (lf 954868679756480523) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1144040757645852712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007331) (lf 9371972912422530613306) (lf 15504007331) (lf 15504007331)) (node (lf 3244321) (lf 1044936278552674324) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 7305766419586253045782) (lf 548875)) (node (lf 1368103) (lf 1117009264881107028) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1008900880973873196) (lf 114912724082885) (lf 114912724082885)) (node (lf 9003074085041038983332) (lf 8412679173491640680512) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1269899) (lf 3408225) (lf 8560262118987189125158) (lf 1269899)) (node (lf 12819226795) (lf 16643981364) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 9372062976718496792620) (lf 1728595) (lf 1728595)) (node (lf 130857723248842) (lf 8855473100950141190230) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14161191059) (lf 12483387450) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 139652607492186) (lf 69823350956091) (lf 69823350956091)) (node (lf 1549304248956297302) (lf 1080989262411497524) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2023651) (lf 1103496269055787046) (lf 2023651) (lf 2023651))) (node (node (lf 2080595991) (lf 1116987273641295883) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 1144016568389681192) (lf 15369543813) (lf 15369543813)) (node (lf 122610245099679) (lf 7527136375461634375738) (lf 122610245099679) (lf 122610245099679)) (node (lf 3252619) (lf 7969930263337716285448) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3227973) (lf 8560036935707285307424) (lf 1597579)) (node (lf 57727112241189) (lf 1026943867054456843) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 7822284272944942678060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407277777063) (lf 9371981922920320254016) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 3342697) (lf 972885284000301124) (lf 253969)) (node (lf 131954281660560) (lf 116560715481146) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972254741) (lf 1080966172666970164) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826572574823) (lf 9372026973210245202010) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47830836371475) (lf 15301640203) (lf 47830836371475) (lf 47830836371475)) (node (lf 140200551866527) (lf 94561490010152) (lf 140200551866527) (lf 140200551866527)) (node (lf 1558297154224275482) (lf 1080966172666970166) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 8523800663) (lf 1103509465208782916) (lf 8523800663) (lf 8523800663))) (node (node (lf 8191210140627843104918) (lf 102263641554998) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027382981) (lf 963886874261880872) (lf 14027382981) (lf 14027382981)) (node (lf 1585320401457315920) (lf 9150503897146556252218) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244301) (lf 7674512144379207122956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 11611234467) (lf 14362001448) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 9371864818334892130348) (lf 16040730831) (lf 16040730831)) (node (lf 1908841) (lf 9150666036628746534988) (lf 1908841) (lf 1908841))) (node (node (lf 1302663) (lf 3424627) (lf 1044953873154637912) (lf 1302663)) (node (lf 34638307581975) (lf 131954281152576) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1008918473160097844) (lf 1761367) (lf 1761367)) (node (lf 140203907735727) (lf 9150666050922397696102) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10404369013426501148682) (lf 102263909990440) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 5570617411) (lf 105557411659816) (lf 5570617411) (lf 5570617411)) (node (lf 14832853197) (lf 1026932871938015286) (lf 14832853197) (lf 14832853197)) (node (lf 206716307046488) (lf 7305577260705321746440) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2617548835) (lf 981886982408585274) (lf 2617548835) (lf 2617548835)) (node (lf 15638143185) (lf 1080983764853276712) (lf 15638143185) (lf 15638143185)) (node (lf 1013430876934635680) (lf 8265123232001670463546) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211543) (lf 972878683977744396) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3178841) (lf 891813892429758502) (lf 1368199)) (node (lf 15906218149) (lf 125355869110316) (lf 15906218149) (lf 15906218149)) (node (lf 12396716473473078755344) (lf 8486484153190006341676) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 136905372803303) (lf 9371981933915436531796) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187981) (lf 3441023) (lf 8560262142076933308496) (lf 1187981)) (node (lf 105015911276699) (lf 126458065109076) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976533143) (lf 1026938369496236084) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175194321) (lf 1103489670912180246) (lf 16175194321) (lf 16175194321))) (node (node (lf 14832328853) (lf 837764097751072812) (lf 14832328853) (lf 14832328853)) (node (lf 11953940565911115702338) (lf 119852807667752) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 105785658228184424664186958) (lf 1008926169741606966) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1720444884563640414) (lf 828753600028393480) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29139809902627) (lf 1080969471201902603) (lf 29139809902627) (lf 29139809902627)) (node (lf 13893214411) (lf 837764092583641132) (lf 13893214411) (lf 13893214411)) (node (lf 55531981545509) (lf 9372026955618059157562) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162407) (lf 8191327227616722354196) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 8560262110191096102934) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 1008923970718318603) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793849541) (lf 1116987273641377836) (lf 121509793849541) (lf 121509793849541)) (node (lf 61029942616103) (lf 8412697187890150195264) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 936849888971980842) (lf 9887652990688889487364)) (node (lf 16040583343) (lf 13690830902) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 123151745204276) (lf 5839151123) (lf 5839151123)) (node (lf 130857051963562) (lf 8412724223781565628506) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12013756563) (lf 13691347020) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705567) (lf 136354475212896) (lf 69823216705567) (lf 69823216705567)) (node (lf 136903762043093) (lf 1117019159478976564) (lf 136903762043093) (lf 136903762043093)) (node (lf 1859763) (lf 1103496269324222506) (lf 1859763) (lf 1859763))) (node (node (lf 6375596055) (lf 105557411659787) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1008911876090232872) (lf 1630279) (lf 1630279)) (node (lf 140202699579551) (lf 8265006138411358617658) (lf 140202699579551) (lf 140202699579551)) (node (lf 3482023) (lf 8781650052977196253192) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 972878685319921696) (lf 7158066364012550996100)) (node (lf 10920940888539839889416) (lf 1080989262411497483) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436465223) (lf 8412580083304722071596) (lf 5436465223) (lf 5436465223)) (node (lf 131407143526599) (lf 8043735291414593568844) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 3260783) (lf 972886383511928902) (lf 385055)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522401300) (lf 954868679756480564) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 69826438291535) (lf 9150612004428334268512) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10256777031044682629126) (lf 16107044871) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1144019871287591070) (lf 918828887084204072) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122610379350171) (lf 963875879145439286) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986667575) (lf 1103512764146368586) (lf 7986667575) (lf 7986667575))) (node (node (lf 10625756967207516225552) (lf 116553870131211) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564335815) (lf 1080980466318344232) (lf 14564335815) (lf 14564335815)) (node (lf 1585320401054597152) (lf 8265096210403906191418) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162383) (lf 8781316788803793485836) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3260753) (lf 936849888569327652) (lf 11074117765)) (node (lf 12550758563) (lf 16107044904) (lf 12550758563) (lf 12550758563)) (node (lf 14966972615) (lf 8412670155297269645356) (lf 14966972615) (lf 14966972615)) (node (lf 66528037642343) (lf 8855419056655101018196) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695903) (lf 3408249) (lf 1071984267011932264) (lf 1695903)) (node (lf 1573049) (lf 117661435084876) (lf 1573049) (lf 1573049)) (node (lf 47834326425623) (lf 1117004865827602484) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114718415) (lf 1103463281961631756) (lf 17114718415) (lf 17114718415))) (node (node (lf 14698143899) (lf 116553870016523) (lf 14698143899) (lf 14698143899)) (node (lf 14161584323) (lf 119852807651368) (lf 14161584323) (lf 14161584323)) (node (lf 1843421) (lf 1008922871206674486) (lf 1843421) (lf 1843421)) (node (lf 136904835801273) (lf 6124994647185017716744) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6644097059) (lf 1026922976333217803) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874766020804) (lf 1117015860944044072) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 6778806307) (lf 9150566947541339553850) (lf 6778806307) (lf 6778806307)) (node (lf 3326231) (lf 6051207677487115059220) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1188959098322862084) (lf 3359067) (lf 999900283486847014) (lf 1188959098322862084)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 8412724198492798189612) (lf 16174948559) (lf 16174948559)) (node (lf 16175145189) (lf 8412697199984778100822) (lf 16175145189) (lf 16175145189))) (node (node (lf 14026940553) (lf 1138728) (lf 8560289168072744091736) (lf 14026940553)) (node (lf 104466155389082) (lf 119861129461846) (lf 104466155389082) (lf 104466155389082)) (node (lf 8191327264458147414166) (lf 1008926169741606964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587536) (lf 134702523695130) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832377997) (lf 918828887084204039) (lf 14832377997) (lf 14832377997)) (node (lf 11953940565911115702276) (lf 131948911968296) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 105785658223678075989245982) (lf 1117012562409111606) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 140204310388927) (lf 855785093397463048) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 55528894308389) (lf 981896874993221643) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698537163) (lf 963864884029063212) (lf 14698537163) (lf 14698537163)) (node (lf 13134550210374361710628) (lf 8043699256020504772672) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309863) (lf 6125057705276382412822) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 8560036930209727168534) (lf 90117)) (node (lf 125905692565637) (lf 1008922873824018516) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1080958476085526572) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307766132901) (lf 7896161332227578953792) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 79174032212100) (lf 3162463) (lf 8191246172719034187814) (lf 79174032212100)) (node (lf 7449468967) (lf 14227767348) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 8855464070661142249516) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040960171) (lf 8486511197877514797142) (lf 16040960171) (lf 16040960171))) (node (node (lf 1543675923) (lf 425995) (lf 1543675923) (lf 1543675923)) (node (lf 483373) (lf 136353804124246) (lf 483373) (lf 483373)) (node (lf 1777753) (lf 1144034160575987764) (lf 1777753) (lf 1777753)) (node (lf 811059) (lf 1103490771363348516) (lf 811059) (lf 811059))) (node (node (lf 120956615032972) (lf 981879282806915083) (lf 120956615032972) (lf 120956615032972)) (node (lf 125907840311491) (lf 963872580610506792) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162959) (lf 1144037459110920246) (lf 123710025162959) (lf 123710025162959)) (node (lf 140204243140798) (lf 999900281473581064) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1597573) (lf 3244351) (lf 936849887898239002) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1008926169741606923) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 8043618180232095678508) (lf 114912724033677) (lf 114912724033677)) (node (lf 108203214782563847118798886) (lf 8486511185782886891584) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758505101) (lf 3506533) (lf 936853188446388286) (lf 13758505101)) (node (lf 16174817453) (lf 15301640246) (lf 16174817453) (lf 16174817453)) (node (lf 14698602707) (lf 139646432886836) (lf 14698602707) (lf 14698602707)) (node (lf 16175177957) (lf 8855464095949909688410) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801122309) (lf 14362001419) (lf 46732801122309) (lf 46732801122309)) (node (lf 96114251522628260181950494) (lf 139653278580836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136904298930389) (lf 918836583665713206) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007253) (lf 134704134553680) (lf 2007253) (lf 2007253))) (node (node (lf 14966595743) (lf 125353386082356) (lf 14966595743) (lf 14966595743)) (node (lf 12027736550504854511622) (lf 954875276826345512) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9371954918370892693662) (lf 9371810782835944980538) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211529) (lf 6124985642184786214924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 8560262115688654241824) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 1144046255204073483) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 7822338316140471222316) (lf 7449731147) (lf 7449731147)) (node (lf 135805189808295) (lf 8486529206778466173004) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 3408241) (lf 972888582535184458) (lf 1187975)) (node (lf 12550824083) (lf 112163071557696) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 1035933474257109044) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194343) (lf 9372026976508780085344) (lf 16175194343) (lf 16175194343))) (node (node (lf 963857191810515078) (lf 16643981323) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575585) (lf 1026915279751708712) (lf 12953575585) (lf 12953575585)) (node (lf 999920078253867210) (lf 1080969471201902646) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17114783959) (lf 5460866824533992112136) (lf 17114783959) (lf 17114783959))) (node (node (lf 123708011454623) (lf 131948911968267) (lf 123708011454623) (lf 123708011454623)) (node (lf 15637995657) (lf 1026938369496236072) (lf 15637995657) (lf 15637995657)) (node (lf 123710025113761) (lf 9371900854828492554298) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326223) (lf 8560027917512914272268) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 8560172045895129923620) (lf 7231862348606289805445)) (node (lf 3020201997) (lf 102266124582956) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192783) (lf 8043744281021662281772) (lf 62128917192783) (lf 62128917192783)) (node (lf 66527500738601) (lf 9371954912317672259668) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 3539321) (lf 7969930297422576746566) (lf 2214731789)) (node (lf 16644571321) (lf 131955086458956) (lf 16644571321) (lf 16644571321)) (node (lf 122610110881991) (lf 1026937269984591924) (lf 122610110881991) (lf 122610110881991)) (node (lf 1974385) (lf 1103472078591655956) (lf 1974385) (lf 1974385))) (node (node (lf 120409073901723) (lf 125351036780555) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 136347495333928) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034775) (lf 1144030862041055286) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121530463204868280) (lf 6051252706886319079432) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11476983971) (lf 1116994971229945914) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766004360) (lf 1144039658134208552) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15369789635) (lf 8486529196882861523002) (lf 15369789635) (lf 15369789635)) (node (lf 3326235) (lf 828753600833699860) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 972878684648833046) (lf 155655)) (node (lf 125355399856260) (lf 1026937269984591883) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920104460) (lf 918828887084285996) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9003074085041039229092) (lf 8855392024062220468288) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 352267) (lf 3318163) (lf 8560226090190170095654) (lf 352267)) (node (lf 1564847) (lf 15301640244) (lf 1564847) (lf 1564847)) (node (lf 16174948497) (lf 9371981911925203976236) (lf 16174948497) (lf 16174948497)) (node (lf 16040878251) (lf 8855464093750886432854) (lf 16040878251) (lf 16040878251))) (node (node (lf 10134659219) (lf 12482723847) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 126458467762266) (lf 1564735) (lf 1564735)) (node (lf 66526963769429) (lf 1117015860944044084) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007267) (lf 1103489671985922086) (lf 2007267) (lf 2007267))) (node (node (lf 2214846487) (lf 1035922481355735084) (lf 2214846487) (lf 2214846487)) (node (lf 13758931077) (lf 1035930175722176552) (lf 13758931077) (lf 13758931077)) (node (lf 140202833862815) (lf 1144040757645852726) (lf 140202833862815) (lf 140202833862815)) (node (lf 3187075) (lf 8191246156226359771144) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3547567) (lf 8560027928508030550048) (lf 1597575)) (node (lf 126455515504774) (lf 1080983766665396314) (lf 126455515504774) (lf 126455515504774)) (node (lf 8117504253868195217548) (lf 9150422824656682041388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108608643239) (lf 8855464081656258527296) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552835717) (lf 3424615) (lf 1071961177267748926) (lf 112711552835717)) (node (lf 131954281660588) (lf 17046683702) (lf 131954281660588) (lf 131954281660588)) (node (lf 1744981) (lf 981886979388424244) (lf 1744981) (lf 1744981)) (node (lf 15906676909) (lf 9150621008329054142554) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408773) (lf 15033171979) (lf 14295408773) (lf 14295408773)) (node (lf 140200686117039) (lf 136355548954736) (lf 140200686117039) (lf 140200686117039)) (node (lf 1794139) (lf 1008908577555300406) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 134706147819630) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095703) (lf 136348502523956) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 1026932871938015272) (lf 15503843527) (lf 15503843527)) (node (lf 53332690018337) (lf 8412634134196832010298) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 7305658340891777351716) (lf 4630683653)) (node (lf 102816082665643) (lf 12885426216) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 8412634126500250615852) (lf 14027448523) (lf 14027448523)) (node (lf 9076843046387410583718) (lf 8855473095452583051340) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302667) (lf 3506545) (lf 1044949475108126800) (lf 1302667)) (node (lf 3557072917) (lf 123158187999296) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 954875276826345524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735783) (lf 9371981942711529554020) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50031738740763) (lf 3489988619) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 1144008871808172072) (lf 4765294659) (lf 4765294659)) (node (lf 999919527894007962) (lf 963882476215304246) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1693419988264484952) (lf 8559919828922833928200) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 123708011454609) (lf 918836587625283642) (lf 123708011454609) (lf 123708011454609)) (node (lf 15638143173) (lf 1008926169741606952) (lf 15638143173) (lf 15638143173)) (node (lf 1013431976714764448) (lf 8855401027962940342330) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277077) (lf 882806691430170636) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3408215) (lf 828755801064947750) (lf 581639)) (node (lf 15906218155) (lf 117659287601196) (lf 15906218155) (lf 15906218155)) (node (lf 12396644407632502292496) (lf 9371909854331165917228) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132506789404901) (lf 9371972926716181774420) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436088337) (lf 3359103) (lf 8560262136579375169606) (lf 5436088337)) (node (lf 34638576050203) (lf 119860995244116) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441649815) (lf 1144030862041055284) (lf 119311441649815) (lf 119311441649815)) (node (lf 202317723664464) (lf 1103472078725873686) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 10805797005) (lf 94567060111404) (lf 10805797005) (lf 10805797005)) (node (lf 55531042021443) (lf 112155286749224) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364451415) (lf 1080981565829988406) (lf 69825364451415) (lf 69825364451415)) (node (lf 16376496348) (lf 7305649318299359805448) (lf 16376496348) (lf 16376496348))) (node (node (lf 15235113123) (lf 981890277923356683) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 1117024657037197352) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859779) (lf 8855473085556978401338) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 8191246162823429537812) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 7969930271034297679894) (lf 286739)) (node (lf 30239321546787) (lf 1117009265149542484) (lf 30239321546787) (lf 30239321546787)) (node (lf 121510062301387) (lf 1026915279751790636) (lf 121510062301387) (lf 121510062301387)) (node (lf 1892455) (lf 8855401031261475225664) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3440993) (lf 8560289140584953397286) (lf 1400971)) (node (lf 16040452267) (lf 17046683700) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 102258474139700) (lf 5839167571) (lf 5839167571)) (node (lf 130857723248810) (lf 9371981935014948159574) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10403111059) (lf 12886007872) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956087) (lf 125359358771296) (lf 69823350956087) (lf 69823350956087)) (node (lf 1549304248956297300) (lf 1117018059967332404) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2023635) (lf 1103503965637296166) (lf 2023635) (lf 2023635))) (node (node (lf 4228112411) (lf 3624304651) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 918839882200645672) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202699612367) (lf 7822284280641524072506) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260675) (lf 8560226073697495678984) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3260741) (lf 882806692772347936) (lf 1335443)) (node (lf 57727112241161) (lf 1080987063388209163) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 7896071249239915102252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 135805324288199) (lf 9150666030031676768320) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385041) (lf 3162479) (lf 1044942878038360132) (lf 385041)) (node (lf 131954281644176) (lf 117660227125306) (lf 131954281644176) (lf 131954281644176)) (node (lf 1531272257522516036) (lf 1116994970222805044) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 62129856897103) (lf 9372063002007264231514) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 47832446984211) (lf 15301959780) (lf 47832446984211) (lf 47832446984211)) (node (lf 864796144299262110) (lf 94561624227880) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1558297154224209946) (lf 1116994970222805046) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 8523800631) (lf 1103512763743715396) (lf 8523800631) (lf 8523800631))) (node (node (lf 1318945) (lf 102258474139659) (lf 1318945) (lf 1318945)) (node (lf 14564253893) (lf 1008922871206674472) (lf 14564253893) (lf 14564253893)) (node (lf 1585320401457315872) (lf 9371864826031473524794) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260685) (lf 7969660049559096819724) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 855785095276511268) (lf 11074084997)) (node (lf 12550774955) (lf 14630469672) (lf 12550774955) (lf 12550774955)) (node (lf 13893198023) (lf 7896161321232462676012) (lf 13893198023) (lf 13893198023)) (node (lf 62129454243941) (lf 8412679184486756958292) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433735) (lf 3506547) (lf 1071975470918910040) (lf 1433735)) (node (lf 11437512784544503578662) (lf 136352327729216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 1026932871938015284) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114718439) (lf 9372063014101892137072) (lf 17114718439) (lf 17114718439))) (node (node (lf 85232590957989897410068490) (lf 105562444922920) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644359235) (lf 112155286732840) (lf 6644359235) (lf 6644359235)) (node (lf 1810651) (lf 1117004865827602486) (lf 1810651) (lf 1810651)) (node (lf 136905775456473) (lf 7674512142180183867400) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2885984291) (lf 981886979388424203) (lf 2885984291) (lf 2885984291)) (node (lf 14564335753) (lf 1117012562409111592) (lf 14564335753) (lf 14564335753)) (node (lf 1859683) (lf 8412697184591615311930) (lf 1859683) (lf 1859683)) (node (lf 3227927) (lf 999900281742016524) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3227993) (lf 909828290939273254) (lf 1630343)) (node (lf 15906218125) (lf 126455380754476) (lf 15906218125) (lf 15906218125)) (node (lf 14027448525) (lf 8855419034664868462636) (lf 14027448525) (lf 14027448525)) (node (lf 16175145191) (lf 9150666041026793046100) (lf 16175145191) (lf 16175145191))) (node (node (lf 14026940557) (lf 3473791) (lf 8560289163674697580624) (lf 14026940557)) (node (lf 105015911211163) (lf 131955623329876) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068439) (lf 1035945568885194804) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175177961) (lf 1103490770423824406) (lf 16175177961) (lf 16175177961))) (node (node (lf 14832328845) (lf 837764092583575563) (lf 14832328845) (lf 14832328845)) (node (lf 11953868503918561476612) (lf 123151745204264) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 105784551419033653416149022) (lf 1026940568519524406) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1720444884563640382) (lf 7305658325498614562824) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 55528894275619) (lf 1080969473014235200) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758980291) (lf 864785690750517292) (lf 13758980291) (lf 13758980291)) (node (lf 57731139018789) (lf 9372062984415078187066) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 828750302432985110) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 6272613645666841002010) (lf 1106053)) (node (lf 56628540203047) (lf 1026938371845161046) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 1144008871808253996) (lf 112713566560397) (lf 112713566560397)) (node (lf 57731273252903) (lf 8486484164185122619456) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797105876965343236) (lf 3375461) (lf 972878685991010346) (lf 9887797105876965343236)) (node (lf 12953444525) (lf 14227767350) (lf 12953444525) (lf 12953444525)) (node (lf 14430150867) (lf 125351036895284) (lf 14430150867) (lf 14430150867)) (node (lf 1974509) (lf 8486511200076538052698) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 14228185172) (lf 14161240211) (lf 14161240211)) (node (lf 69823216672815) (lf 139653010145376) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272279) (lf 1144040757645852724) (lf 15101272279) (lf 15101272279)) (node (lf 1728691) (lf 134702926594110) (lf 1728691) (lf 1728691))) (node (node (lf 6375858207) (lf 112155286732811) (lf 6375858207) (lf 6375858207)) (node (lf 56630687883331) (lf 1026926274868150312) (lf 56630687883331) (lf 56630687883331)) (node (lf 9371954918371161194702) (lf 8412580091001303466042) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3227975) (lf 999900283084193824) (lf 1089541)) (node (lf 1333122667058069512) (lf 1117018061242564708) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 6376005711) (lf 8486367059599694495788) (lf 6376005711) (lf 6376005711)) (node (lf 131407143526567) (lf 9371900864724097204300) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 3285391) (lf 999907981276201030) (lf 647199)) (node (lf 3557187619) (lf 126456320278586) (lf 3557187619) (lf 3557187619)) (node (lf 119311307530437) (lf 963875879145439284) (lf 119311307530437) (lf 119311307530437)) (node (lf 13503584177088541540430) (lf 9371972933313251541088) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10256777044239291965446) (lf 16107233392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1144019321196232862) (lf 954857684640038952) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122610245066955) (lf 981890277923356726) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114800375) (lf 1103509466014089296) (lf 17114800375) (lf 17114800375))) (node (node (lf 10625756967207516225552) (lf 117653515976715) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15638077639) (lf 1117009263874179112) (lf 15638077639) (lf 15638077639)) (node (lf 123710025212121) (lf 8412670162993851039802) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211535) (lf 6272586616372495335436) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 972878685588357156) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 16643981352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 8486457131592242069548) (lf 16040714439) (lf 16040714439)) (node (lf 62129454243881) (lf 9150566961834990714964) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1695919) (lf 3424633) (lf 8560226103384309628990) (lf 1695919)) (node (lf 16644571321) (lf 119860458373196) (lf 16644571321) (lf 16644571321)) (node (lf 52232641372183) (lf 1144026463994478644) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114718383) (lf 1103466580496564236) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550627475) (lf 116557561364520) (lf 12550627475) (lf 12550627475)) (node (lf 15235326147) (lf 123151745187880) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 1026937269984591926) (lf 14832804045) (lf 14832804045)) (node (lf 1121531563521933528) (lf 7969669054559328321544) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11208532131) (lf 1035930177937129530) (lf 11208532131) (lf 11208532131)) (node (lf 972891882010476680) (lf 1144037459110920232) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 6913024067) (lf 8412724206189379584058) (lf 6913024067) (lf 6913024067)) (node (lf 3162395) (lf 8191029990041315360788) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 1044936279760633894) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 442420) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 8486511174787770613804) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712016101) (lf 8486484176279750525014) (lf 16712016101) (lf 16712016101))) (node (node (lf 1319057) (lf 11543830572) (lf 8781695132953935151192) (lf 1319057)) (node (lf 102816283967642) (lf 123159664394326) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076798002144061571222) (lf 1026940568519524404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974947) (lf 1103492969715548186) (lf 974947) (lf 974947))) (node (node (lf 14832279693) (lf 918828887084204043) (lf 14832279693) (lf 14832279693)) (node (lf 13758931139) (lf 136347495350312) (lf 13758931139) (lf 13758931139)) (node (lf 123710025195735) (lf 1026943867054456886) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204310257855) (lf 891813890416492552) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 55528894341157) (lf 1008918473160097803) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 981879282806980652) (lf 14698504387) (lf 14698504387)) (node (lf 1603336999258325028) (lf 8265060184905422045248) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326247) (lf 828752501456273430) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 855785094336987158) (lf 155653)) (node (lf 94569074278532) (lf 1008922871206674443) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1116987273641361452) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474179749) (lf 8043735284817523802176) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 3211615) (lf 8560181054193896308774) (lf 1138699)) (node (lf 7449600047) (lf 14362001460) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 9150611975841031946284) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906660555) (lf 8855446079352376918102) (lf 15906660555) (lf 15906660555))) (node (node (lf 1812111379) (lf 1138740) (lf 1812111379) (lf 1812111379)) (node (lf 532533) (lf 139652339056726) (lf 532533) (lf 532533)) (node (lf 53332287348821) (lf 1026943867054456884) (lf 53332287348821) (lf 53332287348821)) (node (lf 679987) (lf 1103500666968145956) (lf 679987) (lf 679987))) (node (node (lf 120957017686156) (lf 1008900880973791243) (lf 120957017686156) (lf 120957017686156)) (node (lf 125908377182403) (lf 981886979388424232) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202833862871) (lf 1080989262411497526) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203706269886) (lf 1044936277747367944) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1138823) (lf 3277119) (lf 1044936278955327514) (lf 1138823)) (node (lf 95668720124038) (lf 1026940568519524363) (lf 95668720124038) (lf 95668720124038)) (node (lf 130306155323533) (lf 8264979109117012951084) (lf 130306155323533) (lf 130306155323533)) (node (lf 108203214755541699262988326) (lf 8855446067257749012544) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112711552868493) (lf 3539301) (lf 972881985465417790) (lf 112711552868493)) (node (lf 16174653585) (lf 15435874358) (lf 16174653585) (lf 16174653585)) (node (lf 14430134419) (lf 864793387331960884) (lf 14430134419) (lf 14430134419)) (node (lf 16175177933) (lf 9150612001129799385178) (lf 16175177933) (lf 16175177933))) (node (node (lf 1243022085866012676) (lf 14630838362) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 106115691405487) (lf 131956831289446) (lf 106115691405487) (lf 106115691405487)) (node (lf 16711885013) (lf 954865381221548086) (lf 16711885013) (lf 16711885013)) (node (lf 2023543) (lf 134704671424600) (lf 2023543) (lf 2023543))) (node (node (lf 10671579287) (lf 125351036878859) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 963882476215304232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9371950412022486253726) (lf 7822338323837052616762) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227913) (lf 6272559594774731063308) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 8560289137286418513952) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 11543085096) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 7896125292435443646508) (lf 6375989319) (lf 6375989319)) (node (lf 9076870068535266394310) (lf 8855464088253328293964) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302673) (lf 3441009) (lf 1044946176573243466) (lf 1302673)) (node (lf 102266595197074) (lf 116561118134336) (lf 102266595197074) (lf 102266595197074)) (node (lf 121510330671253) (lf 1080969471201902644) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114734831) (lf 9372063005305799114848) (lf 17114734831) (lf 17114734831))) (node (node (lf 117657878806662) (lf 16644137080) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953526433) (lf 1035922479140667432) (lf 12953526433) (lf 12953526433)) (node (lf 999920078253867162) (lf 1116998268757737526) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16577781975) (lf 6051162634893771505672) (lf 16577781975) (lf 16577781975))) (node (node (lf 12953329809) (lf 139647037456438) (lf 12953329809) (lf 12953329809)) (node (lf 14564335813) (lf 1035945568885194792) (lf 14564335813) (lf 14564335813)) (node (lf 123709890896033) (lf 8265105217603160948794) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178773) (lf 828753600296828940) (lf 3178773) (lf 3178773)))) (node (node (node (lf 73735) (lf 3473749) (lf 8560226089090658467876) (lf 73735)) (node (lf 1351104630041640972) (lf 105564659515436) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192781) (lf 8265105209906579554348) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528037642281) (lf 8486529211176512684116) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 3187075) (lf 8560226107782356140102) (lf 5435957261)) (node (lf 1531963) (lf 136353133035596) (lf 1531963) (lf 1531963)) (node (lf 135804653084887) (lf 1035944469373550644) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129856913489) (lf 134702523645972) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120409073868947) (lf 126452897726504) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 139646432870440) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701915) (lf 1008923970718318646) (lf 69825498701915) (lf 69825498701915)) (node (lf 2007277) (lf 6125039683181291503624) (lf 2007277) (lf 2007277))) (node (node (lf 12013854883) (lf 1116994970222805003) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1080990361923141672) (lf 1663051) (lf 1663051)) (node (lf 15369789603) (lf 8855464078357723643962) (lf 15369789603) (lf 15369789603)) (node (lf 3178785) (lf 936849887495585812) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 999900282413105174) (lf 155659)) (node (lf 1026915284114751620) (lf 1026937272601968724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495237412451287052) (lf 954857684640120876) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9003056068993060733092) (lf 9371900858127027437632) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 614411) (lf 3342687) (lf 8781587019075087368230) (lf 614411)) (node (lf 1958063) (lf 15435874356) (lf 1958063) (lf 1958063)) (node (lf 132506252353681) (lf 9150666019036560490540) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040681643) (lf 9150611998930776129622) (lf 16040681643) (lf 16040681643))) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 131956025983066) (lf 35738356244535) (lf 35738356244535)) (node (lf 1549291054346977364) (lf 1144037459110920244) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2007251) (lf 1103490771497566246) (lf 2007251) (lf 2007251))) (node (node (lf 4228128799) (lf 1080958476085461003) (lf 4228128799) (lf 4228128799)) (node (lf 15369674949) (lf 1080966172666970152) (lf 15369674949) (lf 15369674949)) (node (lf 122610245099727) (lf 1117024657037197366) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195139) (lf 8560181037701221892104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3178821) (lf 828753601639006240) (lf 1204363)) (node (lf 1035923583015338118) (lf 1117012563684425818) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 9371783753541599313964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805726957799) (lf 9371972915721065496640) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 13758734477) (lf 3457383) (lf 909834889216999492) (lf 13758734477)) (node (lf 131953073684624) (lf 105565599039546) (lf 131953073684624) (lf 131953073684624)) (node (lf 48933972369429) (lf 1008908577555300404) (lf 48933972369429) (lf 48933972369429)) (node (lf 15906480301) (lf 9371981937213971415130) (lf 15906480301) (lf 15906480301))) (node (node (lf 116558232961156) (lf 15301640199) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117023) (lf 139654083887216) (lf 140200686117023) (lf 140200686117023)) (node (lf 52232909840411) (lf 1026922976333217846) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147447) (lf 1103509464806129726) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579351) (lf 136347495333899) (lf 14966579351) (lf 14966579351)) (node (lf 15503909063) (lf 1117004865827602472) (lf 15503909063) (lf 15503909063)) (node (lf 53332689952801) (lf 8486421110491804434490) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178765) (lf 7305577262904345001996) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 7674593222366639472676) (lf 4630814725)) (node (lf 11745468587) (lf 13690830888) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 8486421102795223040044) (lf 14027448519) (lf 14027448519)) (node (lf 9076870068535266164902) (lf 9150621000632472748108) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433739) (lf 3359091) (lf 1071971072872398928) (lf 1433739)) (node (lf 1387137825643986964) (lf 125357211287616) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002017000365523092) (lf 963882476215304244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192058031) (lf 9150666049822886068324) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404224882845061103626) (lf 9328558120) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033730115) (lf 3624304680) (lf 5033730115) (lf 5033730115)) (node (lf 15101305051) (lf 981896874993221686) (lf 15101305051) (lf 15101305051)) (node (lf 206716307161192) (lf 5534689829625983565832) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1008911880453079184) (lf 918836583665713163) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14564237449) (lf 1026940568519524392) (lf 14564237449) (lf 14564237449)) (node (lf 1013431976714698912) (lf 9150548933142830039098) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326229) (lf 909828289194442764) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122439) (lf 3424599) (lf 855785095410728998) (lf 1122439)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220432) (lf 8265123224305089069100) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 136904835916005) (lf 8855473099850629562452) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9731940489) (lf 3383707) (lf 8560289158177139441734) (lf 9731940489)) (node (lf 11584834533905444192282) (lf 123159530176596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122609976631495) (lf 981902372551442484) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175194349) (lf 1103473178237517846) (lf 16175194349) (lf 16175194349))) (node (node (lf 14832378011) (lf 94561490010123) (lf 14832378011) (lf 14832378011)) (node (lf 55531042086981) (lf 116553870131240) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364451359) (lf 1117010363385823286) (lf 69825364451359) (lf 69825364451359)) (node (lf 2089087) (lf 7674584199774221926408) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 1008911876090232843) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500754599946) (lf 1144046255204073512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859747) (lf 9371981919621785370682) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 7674755343157132083220) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 8560226081394077073430) (lf 548883)) (node (lf 56628003282983) (lf 981902375571374166) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306155323595) (lf 1035922479140749356) (lf 130306155323595) (lf 130306155323595)) (node (lf 61029942616163) (lf 9371909865326282195008) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1663115) (lf 3473761) (lf 8781650069469870669862) (lf 1663115)) (node (lf 12819226791) (lf 12482723894) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 116553870131252) (lf 6107603027) (lf 6107603027)) (node (lf 130857723052202) (lf 9372026971011221946454) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12013723795) (lf 13691314252) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 126458870415456) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709622509781) (lf 1144039658134208564) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023603) (lf 1103509463195516966) (lf 2023603) (lf 2023603))) (node (node (lf 6375596059) (lf 102258474123275) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 954868679756480552) (lf 125908377182341) (lf 125908377182341)) (node (lf 140202699612319) (lf 7896071256936496496698) (lf 140202699612319) (lf 140202699612319)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3342661) (lf 891813892027105312) (lf 1597587)) (node (lf 57727112224777) (lf 1117015860944044043) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 8043645201829859950636) (lf 1695823) (lf 1695823)) (node (lf 135805324288167) (lf 9372026958916594040896) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647185) (lf 3211631) (lf 1071964475802632260) (lf 647185)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 1144016568389681204) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 62129856897071) (lf 8486529217773582450784) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 47832447049751) (lf 15436144742) (lf 47832447049751) (lf 47832447049751)) (node (lf 1144019871287689390) (lf 837764092583575592) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1558295504352788506) (lf 1144016568389681206) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 7986798679) (lf 1103509465343000646) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297071879269629968) (lf 105557411676171) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15637995717) (lf 1026937269984591912) (lf 15637995717) (lf 15637995717)) (node (lf 1585320401457250336) (lf 7896161328929044070458) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293453) (lf 8191020978444014092300) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 882806693040783396) (lf 13221568645)) (node (lf 11745452195) (lf 15301640232) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 8043735273822407524396) (lf 14966972619) (lf 14966972619)) (node (lf 66527500755045) (lf 9150548947436481200212) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 3252619) (lf 1044957171689521246) (lf 1695879)) (node (lf 11437512784544503578646) (lf 139650862661696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 1035940071326974004) (lf 52232775720983) (lf 52232775720983)) (node (lf 16040911055) (lf 134702523547656) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579283) (lf 112155286634507) (lf 10671579283) (lf 10671579283)) (node (lf 13356277955) (lf 116553870114856) (lf 13356277955) (lf 13356277955)) (node (lf 15101305045) (lf 1144026463994478646) (lf 15101305045) (lf 15101305045)) (node (lf 136905775456441) (lf 8191020976244990836744) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2886000675) (lf 1008908577555300363) (lf 2886000675) (lf 2886000675)) (node (lf 15638077577) (lf 1026943867054456872) (lf 15638077577) (lf 15638077577)) (node (lf 6913040483) (lf 8486484160886587736122) (lf 6913040483) (lf 6913040483)) (node (lf 3277079) (lf 1044936278015803404) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3277145) (lf 936849888703545382) (lf 1122313)) (node (lf 130303739076749) (lf 131952938975276) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 9150566939844758159404) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712016103) (lf 9372026969911710318676) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805715081) (lf 3506559) (lf 8781650092559614853200) (lf 10805715081)) (node (lf 104466155454634) (lf 136353669906516) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804116066455) (lf 1117010363385823284) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175177937) (lf 1103496267982045206) (lf 16175177937) (lf 16175177937))) (node (node (lf 10805747853) (lf 837764098019508268) (lf 10805747853) (lf 10805747853)) (node (lf 11953940561512599404548) (lf 125351036895272) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 105785658228184424664121374) (lf 1035947767908483126) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1720444884563509310) (lf 7674593206973476683784) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 29140078370853) (lf 1116998268757737483) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698520779) (lf 918828887084269612) (lf 14698520779) (lf 14698520779)) (node (lf 1603338648727339076) (lf 7822338327135587500096) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227943) (lf 7305631311597431685142) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 828753601236353050) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1026938369496236043) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849485) (lf 7084387488397454164012) (lf 121509793849485) (lf 121509793849485)) (node (lf 65428391780423) (lf 8855419045659984740416) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 999900283755282474) (lf 81000834017446539126980612)) (node (lf 16174669997) (lf 14362001462) (lf 16174669997) (lf 16174669997)) (node (lf 14698586323) (lf 126450682740788) (lf 14698586323) (lf 14698586323)) (node (lf 1941733) (lf 8855446081551400173658) (lf 1941733) (lf 1941733))) (node (node (lf 7748434236364146507923) (lf 14227767307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216672799) (lf 126459138850916) (lf 69823216672799) (lf 69823216672799)) (node (lf 136904298930391) (lf 1117024657037197364) (lf 136904298930391) (lf 136904298930391)) (node (lf 1108019663920054450) (lf 134703329247300) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805829787) (lf 112159514787892) (lf 10805829787) (lf 10805829787)) (node (lf 12027664488512300269574) (lf 1035933474257109032) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8265145767599913156766) (lf 8486367067296275890234) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3547567) (lf 5682263784414951669772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3260743) (lf 1044936279357980704) (lf 872488965)) (node (lf 1400875) (lf 1144039658134208523) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 8855301941074556616748) (lf 7449747535) (lf 7449747535)) (node (lf 135805726941383) (lf 9150566957436944203852) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 3309935) (lf 1044943977549987910) (lf 647215)) (node (lf 3959873587) (lf 131953878499386) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 981890277923356724) (lf 119311307530389) (lf 119311307530389)) (node (lf 13503521126143398363182) (lf 8855473106447699329120) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84023517546408279781031942) (lf 16107044875) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 963864884028997672) (lf 1581121) (lf 1581121)) (node (lf 122610245066907) (lf 1008911876090232886) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130791) (lf 1103509466953613406) (lf 16712130791) (lf 16712130791))) (node (node (lf 1297089473536073744) (lf 125351036895243) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 14027382921) (lf 1144030862041055272) (lf 14027382921) (lf 14027382921)) (node (lf 123710025212113) (lf 8486457139288823463994) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244303) (lf 828750301761896460) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 999900283352629284) (lf 11074183301)) (node (lf 1417261) (lf 17046683688) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8855392013067104190508) (lf 16040845519) (lf 16040845519)) (node (lf 66527500754985) (lf 8412724220483030745172) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574581133446) (lf 3449251) (lf 8560262132181328658494) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 123158993305676) (lf 16644571321) (lf 16644571321)) (node (lf 103367511432038939215151174) (lf 963886874261880884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773452495) (lf 134702523580428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14698111123) (lf 117656804573224) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 125351036878888) (lf 13624729795) (lf 13624729795)) (node (lf 1810645) (lf 1035944469373550646) (lf 1810645) (lf 1810645)) (node (lf 1121531563521933496) (lf 8191029983444245594120) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476967587) (lf 1080966174210916410) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476048404616) (lf 1035953265466703912) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 6913024035) (lf 8486511182484352008250) (lf 6913024035) (lf 6913024035)) (node (lf 3195163) (lf 7305649324896429572116) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188972292462395396) (lf 3440987) (lf 1071957877524906022) (lf 1188972292462395396)) (node (lf 4228243499) (lf 12482723892) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 9150593961442522431532) (lf 15101206733) (lf 15101206733)) (node (lf 16712081641) (lf 8855419057754612645974) (lf 16712081641) (lf 16712081641))) (node (node (lf 14027071633) (lf 11543085067) (lf 8781695136252470034526) (lf 14027071633)) (node (lf 855786745484361882) (lf 125358687682646) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076770979996205891734) (lf 1035947767908483124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974931) (lf 134702523744288) (lf 974931) (lf 974931))) (node (node (lf 87971266199692) (lf 954857684640038919) (lf 87971266199692) (lf 87971266199692)) (node (lf 14295802051) (lf 139646432886824) (lf 14295802051) (lf 14295802051)) (node (lf 123710025195727) (lf 1035951066443415606) (lf 123710025195727) (lf 123710025195727)) (node (lf 140203773386943) (lf 909828288926007304) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528894275589) (lf 963886877550231636) (lf 55528894275589) (lf 55528894275589)) (node (lf 8043708269824413548682) (lf 1008900880973856812) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1603338648727093284) (lf 8412634137495366893632) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408169) (lf 828753600967917590) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 891813891356016662) (lf 286725)) (node (lf 125355869642914) (lf 1008922874092453972) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 1144008871808237612) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497435301) (lf 8265096213702441074752) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 106507) (lf 3244383) (lf 7969930279830390702118) (lf 106507)) (node (lf 1433771) (lf 14630469684) (lf 1433771) (lf 1433771)) (node (lf 16175079633) (lf 9371972904725949218860) (lf 16175079633) (lf 16175079633)) (node (lf 15906463915) (lf 9150593984532266614870) (lf 15906463915) (lf 15906463915))) (node (node (lf 1812127763) (lf 1105974) (lf 1812127763) (lf 1812127763)) (node (lf 532525) (lf 123159932829786) (lf 532525) (lf 532525)) (node (lf 66526426882133) (lf 1035951066443415604) (lf 66526426882133) (lf 66526426882133)) (node (lf 1666396739890462770) (lf 1103509463061299236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302559) (lf 1026915282100977708) (lf 1302559) (lf 1302559)) (node (lf 14295867589) (lf 1008908577555300392) (lf 14295867589) (lf 14295867589)) (node (lf 123710025162911) (lf 1117018059967332406) (lf 123710025162911) (lf 123710025162911)) (node (lf 1148553160883421374) (lf 7674737322161552801800) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1204359) (lf 3309887) (lf 6125057710773940551712) (lf 1204359)) (node (lf 1035923583015338118) (lf 1026940571136852058) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 8412553061706957799468) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407277777123) (lf 9371954901322555981888) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11610988677) (lf 3359079) (lf 999903583229689918) (lf 11610988677)) (node (lf 16174817425) (lf 16107044918) (lf 16174817425) (lf 16174817425)) (node (lf 14698569923) (lf 918836583665713204) (lf 14698569923) (lf 14698569923)) (node (lf 16175177901) (lf 9371972930014716657754) (lf 16175177901) (lf 16175177901))) (node (node (lf 1243039678052057092) (lf 14630469643) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115691405471) (lf 136354877866086) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711950553) (lf 963872580610506806) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 134705074077790) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819095707) (lf 131948911951883) (lf 12819095707) (lf 12819095707)) (node (lf 13893165251) (lf 981896874993221672) (lf 13893165251) (lf 13893165251)) (node (lf 1843297) (lf 8043699252721969889338) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 828743704692031500) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 8781695102167609573408) (lf 2483134469)) (node (lf 10994520702001000833034) (lf 426024) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731143) (lf 8043699245025388494892) (lf 7449731143) (lf 7449731143)) (node (lf 9076870068535266394278) (lf 9150611993433217990732) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 3457393) (lf 972891881070067792) (lf 1433745)) (node (lf 3557187605) (lf 117660629778496) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406084) (lf 1116998268757737524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194319) (lf 8855473108646722584676) (lf 16175194319) (lf 16175194319))) (node (node (lf 117658348609670) (lf 17046757502) (lf 117658348609670) (lf 117658348609670)) (node (lf 106115624272032) (lf 1080958476085461032) (lf 106115624272032) (lf 106115624272032)) (node (lf 999920078253801626) (lf 1144019866924613686) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1144050661371723990) (lf 6124949611188743929864) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 15100813457) (lf 139646432886795) (lf 15100813457) (lf 15100813457)) (node (lf 15638077637) (lf 1117010363385823272) (lf 15638077637) (lf 15638077637)) (node (lf 123709622460577) (lf 8412679170193105797178) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195157) (lf 8560036924712169029644) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3490133) (lf 8191327236412815376420) (lf 188423)) (node (lf 11611234469) (lf 112161729380396) (lf 11611234469) (lf 11611234469)) (node (lf 62127843418129) (lf 8486466138791496826924) (lf 62127843418129) (lf 62127843418129)) (node (lf 13282196226605860044900) (lf 8855464092651374805076) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2214731785) (lf 3219847) (lf 8781587036667273412678) (lf 2214731785)) (node (lf 4228341787) (lf 139651667968076) (lf 4228341787) (lf 4228341787)) (node (lf 122610110881943) (lf 1080980466318344244) (lf 122610110881943) (lf 122610110881943)) (node (lf 1657386792662138960) (lf 1103496267847827476) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 8043618172539877081226) (lf 126453166161960) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 102258474139688) (lf 1613893) (lf 1613893)) (node (lf 69825498701911) (lf 1026938369496236086) (lf 69825498701911) (lf 69825498701911)) (node (lf 2007261) (lf 8560009900915381501960) (lf 2007261) (lf 2007261))) (node (node (lf 15235080355) (lf 918839882200645643) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 1117019159478976552) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892579) (lf 9150611983537613340730) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 999900282278887444) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3440941) (lf 1044936278686892054) (lf 286731)) (node (lf 125355869642884) (lf 1080980468130512980) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061920055308) (lf 963864884029079596) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9003074083391570215076) (lf 8265105220901695832128) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155211) (lf 3375457) (lf 8191327237512327004198) (lf 1155211)) (node (lf 11745452199) (lf 16107044916) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 9372026947921477763116) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15235375275) (lf 9371972927815693402198) (lf 15235375275) (lf 15235375275))) (node (node (lf 12013707411) (lf 12482723851) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244527) (lf 136354072559706) (lf 35738356244527) (lf 35738356244527)) (node (lf 1549304248486510676) (lf 1035953265466703924) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2007219) (lf 1103492970520854566) (lf 2007219) (lf 2007219))) (node (node (lf 6375612447) (lf 1116987274648551468) (lf 6375612447) (lf 6375612447)) (node (lf 14295801989) (lf 1116994970222805032) (lf 14295801989) (lf 14295801989)) (node (lf 140202699612375) (lf 1144050653250650166) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227907) (lf 7969903241739952013320) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3195205) (lf 7674593220167616217120) (lf 1335435)) (node (lf 22542605918217) (lf 1144034161180262490) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 7527136367765052981292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407277777095) (lf 8855473088855513284672) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 936856486981271620) (lf 7527046280383705464964)) (node (lf 1080969475363537040) (lf 112162668904506) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 46734814781461) (lf 1026922976333217844) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 9150666044325327929434) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 140200551866543) (lf 139654620758136) (lf 140200551866543) (lf 140200551866543)) (node (lf 1558297154224275530) (lf 1035930175722176566) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 8523800679) (lf 1103490773510832196) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966841503) (lf 139646432870411) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489704943750) (lf 1144026463994478632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332287299617) (lf 8855355991966666555450) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 7969741127546529169444) (lf 9463472261)) (node (lf 102815948431523) (lf 14227767336) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 9150503889449974857772) (lf 14966989007) (lf 14966989007)) (node (lf 9076870067985174806694) (lf 9371981929517390020684) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 3391859) (lf 999917876880851032) (lf 1695883)) (node (lf 30239992635415) (lf 126456722931776) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834291348) (lf 981896874993221684) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735759) (lf 9372026978707803340900) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10404368998033136959498) (lf 102258474024971) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033746499) (lf 102258474123304) (lf 5033746499) (lf 5033746499)) (node (lf 14832853205) (lf 1008918473160097846) (lf 14832853205) (lf 14832853205)) (node (lf 206716307161176) (lf 7231790284410349322248) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1335331) (lf 954865381221548043) (lf 1335331) (lf 1335331)) (node (lf 15637979273) (lf 1035947767908483112) (lf 15637979273) (lf 15637979273)) (node (lf 1013431976446263456) (lf 9371909862027747311674) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162391) (lf 936849886958714892) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3490135) (lf 882806693175001126) (lf 1237127)) (node (lf 11611185293) (lf 123156845821996) (lf 11611185293) (lf 11611185293)) (node (lf 12396716473473078771728) (lf 8412697176895033917484) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15638257893) (lf 9150621005030519259220) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715085) (lf 3408255) (lf 8781650087062056714310) (lf 10805715085)) (node (lf 105015911276715) (lf 125358553464916) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653068487) (lf 1008923970718318644) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194345) (lf 134702523662358) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403094669) (lf 94567328546860) (lf 10403094669) (lf 10403094669)) (node (lf 55531042021381) (lf 117653515976744) (lf 55531042021381) (lf 55531042021381)) (node (lf 69825364418591) (lf 1144031961552699446) (lf 69825364418591) (lf 69825364418591)) (node (lf 69826438225983) (lf 7969732104954111623176) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1351717) (lf 1026926274868150283) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 94561624293420) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876069) (lf 9150666026733141884986) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 8560226080294565445652) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 8191327228716233981974) (lf 548899)) (node (lf 56628540153895) (lf 1008923973335646294) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082829) (lf 1080958476085542956) (lf 114912724082829) (lf 114912724082829)) (node (lf 61029942616135) (lf 8265123235300205346880) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155085) (lf 3490145) (lf 8781695105466144456742) (lf 1155085)) (node (lf 16040452263) (lf 12885426230) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 117653515976756) (lf 6107619411) (lf 6107619411)) (node (lf 129757540335786) (lf 9372062999808240975958) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14161207443) (lf 13690830859) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 131956428636256) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564384981) (lf 1080990361923141684) (lf 14564384981) (lf 14564384981)) (node (lf 1859795) (lf 134702523826218) (lf 1859795) (lf 1859795))) (node (node (lf 4228112407) (lf 102263909990452) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 981890277923356712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202699579599) (lf 8043645209526441345082) (lf 140202699579599) (lf 140202699579599)) (node (lf 3350935) (lf 8560262102494514708488) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3162439) (lf 936849888300892192) (lf 1597603)) (node (lf 1333122667058085924) (lf 1144037459715145824) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 5436465227) (lf 8265006130714777223212) (lf 5436465227) (lf 5436465227)) (node (lf 128108608413863) (lf 9372062987713613070400) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 3244399) (lf 936857586492899398) (lf 385035)) (node (lf 3691421747) (lf 123157785346106) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 918839882200645684) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826572574767) (lf 8855464099248444571744) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256632915856606773254) (lf 15435874315) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019871287689374) (lf 864785690750451752) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 122610379350219) (lf 918839882200645686) (lf 122610379350219) (lf 122610379350219)) (node (lf 7986798647) (lf 1103509465611436106) (lf 7986798647) (lf 7986798647))) (node (node (lf 1297089471455674384) (lf 112155286749195) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13356277897) (lf 1035944469373550632) (lf 13356277897) (lf 13356277897)) (node (lf 12986944728738332016672) (lf 8043735281518988918842) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326221) (lf 8559955859918876213260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 891813892295540772) (lf 10000375941)) (node (lf 12550791339) (lf 15435874344) (lf 12550791339) (lf 12550791339)) (node (lf 16040714443) (lf 8265096202707324796972) (lf 16040714443) (lf 16040714443)) (node (lf 57731273498665) (lf 9371909876321398472788) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433759) (lf 3375481) (lf 1071978769453793374) (lf 1433759)) (node (lf 11437512780695877238806) (lf 116561923440716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 1080976068271767604) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040911023) (lf 1103509461182251016) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550660251) (lf 116557292929064) (lf 12550660251) (lf 12550660251)) (node (lf 13624713411) (lf 117653515960360) (lf 13624713411) (lf 13624713411)) (node (lf 15101305037) (lf 963886874261880886) (lf 15101305037) (lf 15101305037)) (node (lf 136905775325369) (lf 6051207670890045292552) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3422871587) (lf 1026922978682372154) (lf 3422871587) (lf 3422871587)) (node (lf 15638143113) (lf 1035951066443415592) (lf 15638143113) (lf 15638143113)) (node (lf 6778806339) (lf 8855419042361449857082) (lf 6778806339) (lf 6778806339)) (node (lf 3293463) (lf 8560226075896518934540) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740061023700435124228) (lf 3342681) (lf 972878685722574886) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 136350985551916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206735) (lf 9371927868729675431980) (lf 15101206735) (lf 15101206735)) (node (lf 136905372803301) (lf 8265123247394833252438) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187977) (lf 1105960) (lf 8781695128555888640080) (lf 1187977)) (node (lf 104466155454618) (lf 139652204838996) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798002144061571270) (lf 1144031961552699444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175145169) (lf 1103512760656707606) (lf 16175145169) (lf 16175145169))) (node (node (lf 14832378005) (lf 864785690750451723) (lf 14832378005) (lf 14832378005)) (node (lf 11953940565910645915652) (lf 126450682740776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 105785658228184424395685918) (lf 1080983764853276726) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204310388959) (lf 7969741112153366380552) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 55528357437477) (lf 1144019866924613643) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198019) (lf 954857684640104492) (lf 13893198019) (lf 13893198019)) (node (lf 1603338648727339044) (lf 7896125303430559924288) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260711) (lf 7969714098252183502870) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 7674611231267590848538) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1035945571099918422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 7527109346167288709164) (lf 130305886871693) (lf 130305886871693)) (node (lf 61029808136231) (lf 9150566950839874437184) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112709673787525) (lf 3424613) (lf 1044936280029069354) (lf 112709673787525)) (node (lf 16174817455) (lf 14630469686) (lf 16174817455) (lf 16174817455)) (node (lf 14295916739) (lf 131948911968308) (lf 14295916739) (lf 14295916739)) (node (lf 1941709) (lf 9150593986731289870426) (lf 1941709) (lf 1941709))) (node (node (lf 1220629) (lf 14228217940) (lf 1220629) (lf 1220629)) (node (lf 96111964126363120197550110) (lf 131956697071716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16711885015) (lf 1144046255204073524) (lf 16711885015) (lf 16711885015)) (node (lf 2040053) (lf 134703463465030) (lf 2040053) (lf 2040053))) (node (node (lf 10805829783) (lf 116553870114827) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106338197510) (lf 1080969471201902632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9371954918371161194654) (lf 8855301948771138011194) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3383707) (lf 5903624713299868942348) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 7969885240535582031904) (lf 1409359877)) (node (lf 32438747504683) (lf 1117019160754192486) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 9150449846254446313516) (lf 5302214727) (lf 5302214727)) (node (lf 135805726941351) (lf 8486511192379956658252) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 3342703) (lf 1071965575314260038) (lf 81605370723245044590002182)) (node (lf 3691405347) (lf 136351925076026) (lf 3691405347) (lf 3691405347)) (node (lf 117112149942421) (lf 1008911876090232884) (lf 117112149942421) (lf 117112149942421)) (node (lf 110621361578709332299202606) (lf 9150621011627589025888) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 118208171532435) (lf 16107266160) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575609) (lf 981879282806915112) (lf 12953575609) (lf 12953575609)) (node (lf 122610245001371) (lf 1026926274868150326) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130775) (lf 1103512765488545886) (lf 16712130775) (lf 16712130775))) (node (node (lf 12953329823) (lf 126452897726518) (lf 12953329823) (lf 12953329823)) (node (lf 15638143175) (lf 981902372551442472) (lf 15638143175) (lf 15638143175)) (node (lf 123710025179345) (lf 8855392020763685584954) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260687) (lf 6125057699778824273932) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 1044936279626416164) (lf 13221666949)) (node (lf 24741897609229) (lf 11543150636) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 9150539918246993887276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528037642341) (lf 8486511196778003169364) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3473785) (lf 7969930296323065118788) (lf 1187857)) (node (lf 2031801) (lf 125358016593996) (lf 2031801) (lf 2031801)) (node (lf 103367511432038939215151126) (lf 981901273039798324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773452463) (lf 1103509461450686476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14698373275) (lf 123151745089547) (lf 14698373275) (lf 14698373275)) (node (lf 14161600707) (lf 126450682724392) (lf 14161600707) (lf 14161600707)) (node (lf 1810637) (lf 1080980466318344246) (lf 1810637) (lf 1810637)) (node (lf 1121531563521802424) (lf 8559964864919107715080) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013838499) (lf 1080966172666970123) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874094915720) (lf 1080989262411497512) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15504023779) (lf 8855446063959214129210) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 7969732111551181389844) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1188972292932182022) (lf 3473755) (lf 7674737338654227218470) (lf 1188972292932182022)) (node (lf 7449468971) (lf 12885426228) (lf 7449468971) (lf 7449468971)) (node (lf 16174948557) (lf 9371954890327439704108) (lf 16174948557) (lf 16174948557)) (node (lf 1117024664621465828) (lf 9150566962934502342742) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1712273) (lf 425991) (lf 1712273) (lf 1712273)) (node (lf 532539) (lf 126458199326806) (lf 532539) (lf 532539)) (node (lf 9076798002144061472918) (lf 1080983764853276724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974899) (lf 1103509462792863776) (lf 974899) (lf 974899))) (node (node (lf 120957017735316) (lf 954857684640038923) (lf 120957017735316) (lf 120957017735316)) (node (lf 15369543875) (lf 864793387331960872) (lf 15369543875) (lf 15369543875)) (node (lf 140202833862875) (lf 1080987063388209206) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204243271902) (lf 936849886690279432) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88255274378863047984037892) (lf 963886877818667092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 1026915279751774252) (lf 1679437) (lf 1679437)) (node (lf 128108474425509) (lf 8486421113790339317824) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457321) (lf 7969741119849947774998) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p42411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0e22785a48ff30b443fc5281820e0b44901527f8902037293ec0c9056149ee01e809c900f1e944035279886e01941a7839ea4ef01941cf527580ca002403c47c38f8602fa939c8d50f1d49c60328138a25316b4894526f8f4a215a3c8c0650f2149b63ca83a2a4d71ee405f52698cd6081a933c20f043d233e47488cf0e0d49961888b66a4c71bdc158407f80ca01fa930c065045e010403b525f85d60c7a92ed1d900fd496e0328078a3d701940218078a37b16b423747f980ca47ac44587f9043a004c00391bca3d701943d487d723d5209645d8824a4b31bdc156525784ba0aa292ac7d30fbd472600c80bf23921e32404c88b1011494e03781ad09ce050a418c8d510614946377912c908320a442047f18fe202fa927c05904da49360ee82048f771eec05f51cb85d602fc8e5814ca4970d141715129817e11bc89487b8a4930a3437c5247807e019407380790f8e0492922c3011bc9490e3a482dea4830194070809900f248fe3d287b0a47b041c09b424385d6090a91dc4970ac614c291cc5631d75231e03888c6a46f125425952358116090a919d223246308dc3ff88de904323a4410522f8fa61fa2916c06d00a2468a722c06d00a23912915c2a3040948a642e88290f6d1ed6404888b0f69089614482248fff23243ff51ab817e46ac03c5227818a03448f4479b8f36219a463c289118d48968ac85b2a4471c9c3a6522191de21ee474887aa43f1f4c403521d8b6645643a748db91ba236a3e0c7c1017d21be437889911e921864748860a4371cc42b38774a433069c19d52178caa446a475c8ed11d646523e3c7c711ce1e8a90ac45101b9484e22e85a0a42301bc0d58140a41f01a43df87f7017e1ae4111520d848a201605f91c91009200e4728802a4170c04603520983aa187c111520791aa1fd2902c7e90f4b23543d2520380ce02fc8f1813ca40303f42e381cc8f5f239c3d751ffa212226a8fec5f723671c1c8d9889aa3e3022c03481d523e209143f991fb91ce20128efc06923e11fc63dc88e50f591e5e027805103051e5642080bf0f2e1f0a3c5c7f10ff21e2c3ca87a1107e477a8fcc7bd017d1e4605f87b90f7a1e2c3c887a11076477e8ef807aa3ef0d2c05f839f0f7a47d646a883aa3e71fe4445883ea3e3075410f51ef869e136c1d251ed820e47828f5c077000a04da8f4c0510105479e04a91e5889603728f0d1e1017d1f4e46a87d2a3c71f4c46a87bca3c31efc8a68136a3bf00241cf47cf91ca1f3a8eec0670082039c8edc07723b302fc8d5d1ab0f41475e14a91d580e208923f0c8bb0fc1474e0fc8e80a37346e43f851d1832204da8e7c8e50fe11f7647387dc906f239441b51cd817e472e3ee91c991ce1eea8e3c7e5036d4716145833aa387031415451c181da020a8dfc10b02811f563ea88bb0fed46f609b807723771f3c8dcc8e50f4146de3f391b591ce1f1a8d9c8ed119946c63ca87f8a35f03ac0da420f8ff202fc3ca87c0840f081c010820e82cf02440b351ad83aa08720b3c11302cd46ae47287b8a35301c414a88c783b608923ccc799118d442e885874aa34f008c01b8204a34b03dc15651a381ea020a887c09102cd0cde393910e866b0cdc06b8334a3431b2c3c0481f8e460e1c2ad84c68f3b1e7440f519f83ca079c38e516b8abe45aa8cec71f0a4a19d43ad519b90ce1d3c3cdc79b11c146668c5879f8f3e23aa8cbc0a3086546563938774a3272364409c8e910251e7e3cf88d70e9d464606d85a2a2eb1c7c8ba518f8e4e1d3a8c6d1470071462e3998774903323b440c51898cfa1be28c3c5b1230b21844748890a3070c145ff5181892a12d28bfc5510ed545f615b821705a5218e46e8862a2f71cec3c0517990be21e64768878a2ef21e447688d6a2eb19c43ad517381f60aa28b8c71f0cfa1d6a8b7c1c90ba12346383887d11ba2342434c8ed10d145b6153829f01b945ae0e280a3030145a6385911ea2cf0a4412d51658ab61aa41c98428a2c70dcc00c882d11ca1e228b0c69f0aa20fd4214515f8ee21b9c47588ed118145763a5915b8b62456646d88dd1125455e39086090ed2131a8aac73306260b4a8a9c493096539460ef81dd05f5393619482f69c9713c4276811c9c8f01b4722c0f7010513fe1ae84fe9c87390c72286530cbe3932722ce510caa392a721ce471c8a1964721515188b206b4278859c8003002400280010872135c1ce8139229f20f48a6c8bb0fa9452e31486330e39452606780d50071451e0ef81e10e39451639d873f0b35450e039875b0e7a1cfc1d751418df20a3489fc45d01b93fc62ab842e9fd7113c89e4fdb9fe23f6c26b8feaa27b068c2ce513b8e7a1d8289cc0f5226f01b4041488391ca220a89ac55708651d8e2938762a2671ab43b551318e3e1d8a897c71f0e761d7a896c0fb068a0ac2895c46b106e44a64728852a24f0a3437044ff812a114c1fe44f989fe1c4c27c45c58b8a1daa2dec5bd0ed544961d884f88b3f02541ab91248b37167c06c859aa24b104422583fca2471ab4890c70d223f157c3b5511d83c6096a88dc74d0bee446646c889d91d2227288bc6ad222b155c3b5511388ee122406e51118e4e192c32786510d5e443e3a6910d8ee6442e46b910991da23aa883c72d0e9d441624f84a1007108b60f1828f0459440e2b19101892e14ba87fc217046d) (q (ReplayFast.packedGroup 6 0x43c08883af0c7318e431e871ca6db156c9b5c7230ed54da60478182a6cf15743b553658b0a17221afc36106be1c728e5c08b04fa472a3dfc08b04fa0bac3df53638aae10a28dcd1b9043d4d86168923d0faa0872967c273259d4ae6027826f25714d7e367877ea6bb0a2c07d834305514d6e2b181b6a6b30a343c0526183a249848dc821ca6af0c24092526381fe498a9aac459075d4d4e21d8898a6a3170c0e6534f8e8616143c1534d807a101c9a5d25b269348fc04d534790ba11ba9a2c1ad02814d0e34f8696a6831b643bf5211a4224cfe00f9136a67b1784304533b8d364ce63628694a66f0a3437782aca55701bc95553358dea1daa999c2710ed54cc613f91f8a65f06bc199532d8d4a1daa995c7dd0fce06d2994c32701b94c9e14581af254144fe0d7913ea64b1b84991c5e70d2d4c8628b849b103d4c7e2d7846aa63b0d2c1ce531b8d8e037298cc6a104ed4c5e35e88290ff54c560858142a59306ac03792c8a6271ebc3f35311802e0e7a980c45d260144fe14c913ea61f178434b530d8f921ec2985c5e70c954c2634d8696a60f49bc23553058b5e01fc981d205036d4c063be92e8a5ff1f6c0a752fd8f4a496a97dc03d01c21ed297cc40701354bde2d781b6a5eb1f5411152f382724bc68a68018a5df181c3b552ed8e3e1daa917c5ab09aa06dc9178138a5d7136c09e51c79132471a974c2990dc14b9e2588126a5cb394410252e3827249540a752e186aa0eba96fc02904094b761728332a5b7134430983aea5b31e9403b52d780a644da96ac61b25a70d2c1cf52d1889a0eba967c425015d4b363a1877ea597175488d52bd88b6037295cc0af0abe05fa95bc69f0ed54a8e3be829906714a561c486a922d21822947c0f3084602ba3dac0990f6a09121adc1790ed50d661ad83590e394a0602c8275084e02ba93dc195113149de3a185850efd49c60289136a4d7225c2d85267825a15740c051f3a3e60e7a3f8c0870fe1491e0349266a41f0a0c9075241887e4a523c5c06b0f1547760c591dca41301a495c42438116090a8f8c0e908d546f621d91bca3df0234947483b889220ea8f4c2812501450e035920891db11048f748e9820a491a473c0872481239638f914291bb062c95b48d580e64a8a469c18b24e1233621c92769193021c93d48bf84f647c245ec05d04091d8e38f876280ef019403b407d80ca01f20a6c08902990876034821c813b021c04e4245811609120a7c089029d054e0448152874301ac1d0439f80d60e7a04cc08701310fae04683ea873b01ac1ce43a580d60e921d1c06b074505460448150844701a4111421f80d2087a110c069044104f6033813c8273019c09c413b80ce04ea09bc067026d0fa604683e88137021c04d440988ca1022124c08b04910fb604683ec848f022c12348bb8e3e4af2459c06f23d122ae46e88aa90db2374436481d91ba207244fc8dd113d2136474884c901b23a4406478f91aa1e3a439c8d510e51f2646a87c891332394935478991ca1e22421c8e5116520ae4728842900320ac40048979132225a440c8991101219e44c886690a3226442848ad919222b2427c8c9109d228646488a08f2723b43c948a791da229a414c829117d22c641488b0911b20a44464877905221da42ec82910b920d641488349117222c45e48af911622ba444c8bb111121d645d88748fd722ec3f5478d91ce1e32417c8e7105d1fbe47387ee8e0f234c3834793919a1c1a00cc79300311e3e3c780188f1b1e3400c47898f120062946c06925194746083806723a14b160c492c4844b01c4112519d8e7a46728b3c09322cd44ee38f913a87fb02541fe40af811e02ba305c7210c1508a60388228844f01c4113422b80e208aa12dc09304b54476049911c8eb71c7c3ad44c98e4613220a0c06f0281051e0378146828b01bc0a2414380de050a304c7210c11184639086108c1b1c84306460f8e42183a267c723099d132e39184ca898f1c8c26344cd8e4613323aec71f0eb91d8638f87608ebf1c7c3af51758e7a45d2116c07104594b2614c9214a58f1fa40da51a380de013c8d151bf833e01bc8df52c5811204140a652c38bd600e2960c4250b894ab603792aca57b147c95e52bf89622a6a95ec73f0eb54a6e037819f25354706027806f238148f60c9806905a248f27f5c5c31fd50ebe03983aea57716842d1925f894615228d6c6c50f09209e44588268feb0a04034819324be1fd48d652b98502064c17591ad06461fd63fa88d51045318e2b38c62909320a442447db91ca1f6a95bc103026d4ad633982b0a56700d41cb52b1812206a495052af83f2446a956c19f02814aae0cf80dc900b00dc1cb47bf900a092205fc7bf017d4aa6027806d23814a9e0299138a54b014c72352a381fe113406e52a181fe113c06e5273803249cc3d840838052008404147f18fe2027294fc4870ba14a6e94d8140a53b01bc0a1929b803e468a3e5c8bb0f954a660459202a52f20dc3d0529580ca02343ca9278a5271f7441c5291a45e06ea947c34f07d94a3613d91aca51703fc3dc52899072211647388448f73024c14380dc80f7019405f87b911ca1e8403d800724cd478e15280dc90771dbc2bc47bd817e478c09c4079817e1ee43de88e511aa1e8441d807900120e72943c07105120372940c19301124a02942c5a708dd) (ReplayFast.packedGroup 6 0x542629f84feaa0f09ec1115505860a32c2a81c51b0b92515c88941cb839612142e64fdf83024e347eec10d221d268e9e5881492c31b4c3c04949929225840fa89a2929307ec0fb89489fb33f747ef84d71fb154060388227005e0372a7fc8d9113a17d2a7ec6cb29f71d043bf54f98e521d2a968c3df25a20f8aa7bc525103d464e38182cc902b15642e646ff8cbe1bfc45085f70df61c0c3a6919305991bfe40a88df059a1bfc3a654f583425112a79c1f9059a205440b88a110ce17dc38084b4a9e31c9c3a545fb8e0212bc2fd54ef8ed253b60c0817f00ae02ba218c3f5086153762ef94dca9d7214445154e98bc2093434954e78aca14baa72c37f072200e2959c01f25654c8e04a80932645538e44f88c4a373085c83d4997932e025400e8093005e4c3c105499792de023c049931892eb46e403b496f92de265c4ba54e190d2137aa6fc0cf019a025404987110e7a1ceca6054dd8cde18228d0c7412341536e0fb85fca9b3147ca4d54d7812a02442a98546a9ab09ec44c54d38e7a1d72a68c02f23a925be181896ea5e34bc446e54b38aae52caa67c47d0ba153368848772a9770254047869f29754ce634d9338a9970db438394c990ce12caa63c08f005a0074048812d03055316351876aa987157c21754c18d2e1a6434d86e0a97f1abc3b954b18a9a52c2a5ec40708023f32a59c6a5296552ee23e842e92df0c044b754b98a42131aa5bc8a1102952b604780912959265e1848996a96b222c3e049c18e5a1ca44e054b3812a023c241842ea9630254048857f0a8d52be332874ca95b15640e48180a9570d1493354a98cc217da933c08f005a0074048926702f9529e3b481808c4f189c38e54a5811e0074049802f0ed6528e9c88276a73710fc9cd54a184ee527e00e802f04154ce604a80932671238e16a879d8f3a238aa4ec5850b9548fe2b28530919300f492d923f1191526e39f875ea92f0a24a4b549980b602ba0f4c1e903d61c72a4bc1db044d52562d180c5091d524e07f848ea92301a40e88788a91f110c1a7861f0749523630f83a2a917041c3de5489811a110444c54878502066c8fc548580ae5202a41c5a90aed52060788269015d51fe3978772a8fb03eca3dc1a101b951e637b8345055551de07d947583460372a39c287055a1a6c3485471850e099ca37c1dd04b551b60d0828b06860ccaa35cfd5008a3fa2475c8eb11ad51a624a8530a8cf197c2fe9119a2321d32a2bc06f28ad4f7625193dca8cb511406e809105f5518e20184011f55516ea2d82e0a8c31ba4a2fc79911bd516e39f81a128b54e269c4839ca4434884298545d8d321a7c1fe545b839a1474a2cc2d90ebd515e03984f8a72f10e49cb83a2a8ab00f4201809a901720a44055453820a4952a28c05d0259513e3208226a89b0644083814ca8970a2c199544985160aa2a23d23f01314b9e02592e6a88b024c14880dca8871a7c3495441896214323e3c4b10f8e496aa1fc103020e3e723e3c7c7024d109621280af0d4e123a3dec0670f7949560c8814d24aa04e2a1ec4470c2e0e7aa1dc4eb287306940898142a86f069c1798291066550d613982b381e202ba155c2b3018e0aaa8ccc317233150ce2af80ad030950c6a18943316c6198468954338cca197c5ae54319a3a2d843318d10a85f14148474c2d996a0c2461653b386164ecaa16d3270ba15086a1085050ace50a41858861068e22440d985b2a85717542fb54298926141425a5427914e226aa10c493284147f62ea91fca84b16cca11c89711e95086282921b096a507e43188f0a83b15543b5541b8aaa131aa0cc4a30a89505e2ac92eca82b1c5c3045413893a207aa08c2910671503e24e84c6a81b1a6c3b5540b81e6123aa04c6a10ed5501e07980aea80b1d6c388860aa78319dc9e05403909e1032a00c5650b654ffe2a7849d09914ff6430889d0bea1c0425953fb8926218425953f78d3a4fda9fcc49d09994fde390876aa7eb19e430453f38aa202b40af8182a7e30e3426753ef81f617240d19140a7db126c26453eb8726183a9f4c25305f54f9e2f08690a7cb1c3c3b553e383920d1a9e3c551278d4f862a993dca7bf22442d853dd82be15128abc38d22ad4f6e2b28532a7b30e2421953d791b21d3a9eac5e50bc600e29e9c49d0a85478e14e91e2a7a31b143bf53cf8da21b3c06e93cb091a17329e6c6d101b94f2e0e381c101b94f2634e876aa78f0fd42a153c58a4217229e1c2530d254f062f0860aa77f094c17a53bd909e21fa9ddc52522e14ee604680870817119420553b78ef60bda9dad23b10fb4ec443e53b383660d1a9d8c8db0e9d4ebe227848d01b94eb615e831705d94eae24a8534a4330a441799218a7531d0c3c353a780d220fc8fa91b123f2003c10f53a5803e08129d1c5510a914c4e0da931301314e861758322a73f0174105539d8f5e20e29cdc34f27330e7c9cbd29700ed4e5603384db11da453c09e5393808a019c071809911ba1f3c3d653918e42082a9c7c5e70d214e362ac8184a717010c1cf9389a52e496a9c3c28b067e498a9c2c11325594e0e2c684a30a854e063568430a6ff1d0c3c0537d81324c4c0db537b834a05029bcc19705a204da3dac27b03aa1ed29bbc0e50092101c04e530f8d3a4c3a9bac7a100ed4dce0cf834303994dc626a813ca58717b4961536f806a))) (q (ReplayFast.packedGroup 6 0x2b8c1b68af2ab5b03dc1585447807a511a29ec11b0a7956ae2d7846eab530744140821c8413099c30281dd0411569e24e8544ab4b039421e87f09bcf0c046f3510b8e4e442c3b855a3869a10041f455a185f60ceaa23c0e1288e01daacfc04d0be60dd2acec4550a7e1682acdc69f0bd60fcc348559981f6073415482b12b2f1564aac55958d621dcc478881d11560b4c3818622ab271c443858717233e08a28e4c089020e06448e44795811201ac26981950f2a4c72a7fc729142f1754a7f874c9407285c501850913f9285e2858507142d553e2ea86552a9e1d32ac8c92900e601bc282850b1242250427c85610921549e30f9526ab1f157c0c2558d8e1a1c24280479f8f3e1dc2ac5c5bf2b1314ac2ce55878d861922ac2c2050c1d4c4e07193128f371d4424a879aab0712444a05581833255fe26d8138aafb065c326557b8ed61bcc1565579860a06d2abbc551085d55d63d78098a5bf006c96f5573811607543c655718aba4fb2ab7c045024d4cb62ab932caadb101404d4f93808a038c7c9556b80e601c43a2864aaad31d1428055678bbe1822ab2c8df0ea1558e3588620aac31c6c38a8500aabf1cac3a7479b8f3612caaaec1d5248d477e13d91dea4c308bc930555b91d6488aaacc6a70ed5555e39d875aaaab062c0dd555381a6030c15841d983b2075c3c955518e96553e3c988d6aa9b20f48fa914d23f2003409c554b8bbe182aaa4c7170e2213f2aa3c8450fe5193614087f88c9319343888648aa8b1c9c3b8553b87ea1a42a45c6ad015a10ca9ccc341039945fe3a0917ea61b0d3c1f451618322522a84ac54f0ed53e4e04d930d024d244e7c989129f0f14940964f6d802e001c9cc48fb8e761d722dbc55f2659124624885030b6e1184039806d0056006c7b687591252240448382b70a3e14941ee892112360d9c24987390966217c430889111f624541cb846512761a8c7c3860b0ba61e4a47dc027003604b448083090b6623ec0d994329edb45843ae873d212a24d47b680712a7641e2aa1c6a30c11550641787a2aa7f17542fa5161892216dc23080d501a201c4494851f0cfa19d41e5893b08ca245486d907922c21672a9ed39d013554ee30d90d4aa63082c355876a892316dc230807300da0f84248867b0cea436ca9c44918b6e1184039806d09221cfc39e83e121b654c2248c75b21ae1242a9ac30512254e2e379876aa1fb0adca9a500186964e2a2dbd001212a16dc3ad90fd092219eca9cc90111ee01c400d8029041624bc0fc904e89231944039806f2a6213f424886750cf623dc4838901125e24d415b81f92a6b1754a158737236554c6039807100de006c014867b0416248447b8901125e07e47fc84d7209543b6039806f093613f284ac0d501a21cfc84a50d78cea436a800c5b700e2006c01490ed1eba400484788f7046608bc87c90d720cd420e4178372a00301c40379083200243f62db90db21eb1cf4877c6750eb5436e47b90db120d420e876807300e2135c841892911ee241c28282171236467449a4f5d80e601bc0368f951eba135c7c550ed8b6e01bc03984f91241435e33d820aa12b1cec2d1504d84461f5409e496b92d6424c8418617212925ae4b590ed0c3243ba4b5c61b0c3e43f22dbc96b01aa034c06885b7209a184c33e851f07a21b8449d85a3128e1ac487a50a7a176187c86b504d8b6e19d449a4f6d80e642ea2dbc96b0a0603540688929128e3db448395310eba1c5439f89210b4616dc185904c8b6f24a48538317121a0bdc1a38149036616dc0af8891124a21ec91d5531920e24a44b589470a06244c189904da4d6462a7b6c92912d6140c3ab8f6d209a241a9c9d26b0ee941364a3873300e601c42d8888f22121dc4357864d126a3e1c358893a9edb25ac4a389290eae23dc2818f6d1f26244c48389010e6641343b8926ba4d623d2826c07300e21abc32689350d62085c49d86f505464f04826892f0cae4142915c55302be05fa8bfc07300e21b2c32650db842e24d24b5d5390eb214944b54f7584ce0aa24b5cf75117625ac16c5089860224324b5c73b01aa03448bf833f0b3a1e0a4a4c94912d641360fa81f9130d3fbe4868fd7860224027c9c30512013dd645d807300da0f7447b8f6d1eea3e1e00d802924560b627bacf6d01a6030c038806f004e006c7c986071eea422c80a82b1055a09bc1a2833f04ba3f5c096904121b63fbc16893929eeb1ceca9a807300e201b48268f871eea186c49a504d9eda1c7c06a80d301a2030c03882332112167415682670ed614dc9874f93aa623db6038806d1f2654ec82682331ed954ee038806d046208d47ba4f9380e201b47c9908b045e4192a9cc73b0e3e035406980d1018601c4036875d0cfa147c1e890c920ea3dfc2ce88f7045e416415682712a6f154c3b5553580e601c4a99c5df0c9554c600d8029041545fe38f80d501a6030ca9882ad29261ab48bf55318de21bdc8bd873b067e1d72a97d1370042475293ac7a7107a49d41ce552d8f16087aa95c553030954a60e895278506087aa92c55d098d4b6696c8856aa4720c4423552181b203240e6551f851e09ac34d82acaa3b106ca8dc35707f95466082814e8a7b14f48875517a33e4752a8ac52d02a5544e0c881070279544603381990f81543e1a082f4aa1b0d9438e550b818603041ab805f0071) (q (ReplayFast.packedGroup 6 0x5c3e38c82f4ae1b07dc5b2570b8d46177c3358608ae131d1438e570783ea2f52b23d647232956163519584ae0b0c2462d56b58d465ad262fc30918bd5c0e8ad94f0a99353244515701892639fa8cbc55f232d5bfe1848c64adfb0db4b1b5693ad261d2ab7dc305185d5be6445883eadef0c1461a56f586123202b79ccc3060e3002b74d1d50c9d5ae63b896b90b615b8e18296e8997f5b8c65f56f1861231d29ebc2b7119e4f5ab77c36d27f95bb61848c6e99230c2464856eb861231dab74c309187d5b9e182830918695b961838c04adc70c1c5fe56e1997a0c1c5fd4c41adc20c141848c40adc3301c1838cc8adbf0c1456556dd8cfa44c2b6dc023226d5b66384870b0c895b5e26d8fb4aa5f03dca9756d582821402b69c3292b995b460fc8b4aad9f0c1c65b56cd8ace1dc2b65c7130f05485e2ea8729242d5b2615b87370f2532763948c9cad8f142c68356c58ba607bc3054c39861230e2b61c4830b995b063a283ad09ed5afe23f86730df1462623f9188ad7b128c27b56bb8e761dfab5cc4612d6f1abc37c56a38e525a8aa86c3632a195ad633b86f8ad67141c2858e80ab0b00dc0119584ad63121c37c56af860a0c24618558586ca0d5cac256ad8cf2182aa7cc50b06da1954b1894f8ad57177c335860aad53539430456a783f250aa2fdc5fb09655a9638a8e4cad4719543a64e8d9d72141474656a186da454ab4fc7450c895a7638d82f6ad370f6402a83e0ad33154c0af961b0a895736ae68782ad2f0524299567dacfa26bab4ac7430e395a4e46c887b22055a463a2864ead1f440c584568d812a441426384c906ae04a401c568b81b20ce28acc5b322b21d2ab44d1770a695a1e2b38e78a7631c9c9d8568582d2172ab41c3011b3d3f7e0e48fdead0321ec9ef4dc186023702b3fc30506023662b3ec3051b4559ee1808da09b470c046d15679860a59de1808d96aceb32ac17f8cbcace70c1470c5671860a3872b37c149030159b615b82ccacd70c1470f566982924eaab33c2e31e01599601a80230259598e1e585c8acc31184373565f8aae4bb2b2ec8671145596e3a0864eacb30d941ab8608ac7b07ac0ee860a90fb1c9c285887d2c79595e32c96432c23584447856558cb253e2b29c38929b959461b38608ac9f1c1425a5179a20645e4a14560586525812b26c65f0dd1592e46c874cac9323643a856478616052417b56458cda177cb1f55678cda559ab21c72f0d621dc2b20c0ff056158fe39e8644ac7b1254a73563b80720b0cb1cc4a50e3958de24a93ab22f212cab1ac56b1d0558ce17b830b2ab558c69fe88d8ac5f0184105562d8e2a0bda957c663255d58ae011820aac530eb4adc44b9a33612e2b13c50b097158960d381bf0301588eb118301060a364ab11cca905fe32e2b10c0d70399587e17f8cb4ac3b23ac3a7561b8e1a1daab0cc47d0a4e1722b0bc3890c1d58560308432ac2711fc33c838907b9584646d9222a8ff1ac4a3f560f833a0372b06c61b2215582e393911aac130a1c158560791b21d2ab01c3d12c0558163468784ac070ee4324560185be0d1a6e6c3011b9957fe39d8782abfb142457455fb890257e61c58432abef1c9c3968ca299eb142c2828cf4abeb0b6c79255f38a162a427efc5591fbd46663999198a6fb038c9be522f831e48ba8e5c19323954c1607493048f7f064c3df52b981e24ae2af8c0e92b551e562228794a9ff1954a7f54a38eca528aab1c72f2ac549d60749274a37319748dc548780d2521aaf7c0e7036d52562279494a90710eca41539781d24e5a9cac19927294e8613e93a0a6c30a049b0536f88b64dba920c0e924814dce07d9372aadf0414ab7557380d255caa97c2892a5d54560ca951488631544218537183324dc2212c0f308495236223948ca5f3039497c547d851651f292ac10724a9496607f9258abdb011404c534d81ca4d32121c27d048546f607591bcabd710fc8f7483b833620ea8a1c27f228523b603588ecabd300f447354b98aaa52e2aedc5532bb557262a795c8abcf0794114420980c20822ad1c4372b4556760d4959ca917157ca455251851a4942a74c6a129d152ee2ab94baabcb067c0a155e38ca650aaaf0c297289d577e189918aa54706bc95153dd8aa64f729bdc11326f54f0635193c0a59f03cc967559381ee484246ec06711b94f9e34e93e68a7b06a429e462b8c56564a88ec28f2239577630f952cabb7057c2a355d98a8a1c6c17d55d788ba575614980dcaba711942d848fd901e1a8418488fcaba30c044e455cf860a0c244bb46878e361a1c17d55cd8e2a0bd2ae5c6a10d3a262240ac1c9102957260af95a6ab8f19b43ad86470c8a0a541d9860d2953076c8ea498d861226324cdc1f92951227e28b84c6901f203c34d89a6901f252cae489ad0d421a7434f95c712da26944cd880f03ee198444f942b0bfa24dc1b6919d133d57264a589930e5a52bc46c880d2b8f021c04586a10d3a25b44d281f704c9571632b81f728551ff6144822a847308e4a15889d0ff9570e019801f041501e603c800300224e22ae0c7190c9556fe2f0869d0c155176a2e8692ab7b1baca2f8750ab771e8492d545ba376496a1a0c34128b50e861a583a0aa5b3db4a96550783aa541aadcc7430946163c27b55b7860256d617f8a7eab67197c32c8de2ab63155426455af963e) (ReplayFast.packedGroup 6 0x140c3a888d911be204c430887b0f322f4487f82b50dd23aa42ae84cd023e0b345474ea98a0607bc75450ff85ea1de438e4ea9856a14cc0be811f059a4604673453382920bc429985612b992f463a888df0f321ffc3748d7717a243fc7545863818e19bc370585f8bc21a8412986930d2e115c04a985f30c31b6c06e833130a9617ec2e82f90cde4ba2c2ec157051a0372c2cc6a12652616412985e10d421a5c3498457054202541fe802b064a0be40ab985b85360372c2cc72130af1a8488f53298e4254da192c325265161560ab82f8b0a71a84c28c5590ed5613e5628507158d6136575850715f1612e14382acb093198c52c584788b20f82c22c65f06260cdac21c663168d6106534850714d560fe20a876ab07b13f49a284f6b0770f84b4d91369a2f195432f8d16b073057c2a458378e26131ac1ac0c7018a0ce2c19c5c90ba216249e54e7d892a124c73e583188fa2052bafc28b067130f6baf8c3cb05f198c5cf54cf8a36533ac16c2d90eb921be1848cda8ee31cc44378770a1df1cf4877582b86122d1a877c52721dd60a629394ceb04f03242d258258a4e1d6ac11d1b32bc56086198815705ed1b4619786d10f01607e2c48784a997124ca6553cf8ab24f3c3bf574183925d0272ac495092e3952c0ec48508ea0372c0dc55d099160662848afcb02f1424729581586122d02c09c15f05ed604624a980f8ad6591a437c86f09bd60361828a64b017142453558038aca600ac04c85d0fd92cde1828309166d30ce1828c32b00f1254b23c8d911ae21ec88496470a614ed639593b4b00b600c3a753b5a76a3932c01c8d711c2442444b91950b660c2cc00c1b32c014ed60a493b4ac3b1c9cb0e5565aaca17dabffc309167d5fce24993d6a763486c9d888f0a9c314242858c529a43538446b4c919922348263ad7f318e959aeb358d00af671424bd953ed8a2e4fb25a5cb6506122d2abfec30919d55afe35296beaff70eb41ec57f98d4a10cabfbcc590612338abfad22908d55fce1848d00afe31b2ca7e93270df155964509564afdf165c3bf57ed8cbe2bcabf5c6550cc62f5abf4cc57061233829ebc72d27ad31a61848c68afcf141c57d4aa98a162aa239cc73d0ce21d72383c739056e1c1abf2c3091a095336a6688c0a4430c2c91057e3817e22242b9572786123432910c731092e15ac9108774997f5c9c65f57e185b223ea995d2c5031203ac99557df829205faa79c66129e55f7633a88baaddb5bb467d570d990e0c2468a5425a84a1dd2b68d6d106125c32b68d6d1180d5f6e28296a0ae43157cb90576198c60c24bb057d986123222bebc73f0a3e45c2b96c55d2e595f5628f8760afa7266c52e575f860a5d7a61ecc3d19895f462b285671cf9318e2b28c62af9f15942b38af8af9b07dc5234c3d861230f2be5c2170c455f268bd845d2bfd4af622a859ca4ff11cc93f518380e64af261cd18318723302b73d6e72dc1460e1839182af8f4a941ee57c586be0ebabe1c36d246e59742fe57c198de0c1c70c5403a80621fabdfc17f03025ef602b812caa2f0a5ca8b57bb8c125ee60308204af6f03242d157b58cf6555a886d10d0e9d5ece39593b4ab8f177cae357b18d5e1584b5d57af81b60a4cbd457ad88ba1672bd5c67b11755ea69bf859d0f095e9e08b8144af4b232c2d857a38e821e02bd0c0d9091d5ae644888ef2d715e7e23286652b795e76332972eacd30f94b34579ba36a20e2bccc021006604b2b5cc7310ace5ae2bcbc5672c85232e44b88caaf2b5dbcbc9c05b0305504617d941105ed5e46b95945f2ca95e3e46f88ad0c455e362ef9782af171abc3bf53f58d464fd2bbec7452ef95a7eb4f9789852e4752bc3c3ad07c15e163c4882d06e95e0e1d6969eaf031a8cb55577f8d461842bbec3ad0c955dde0829776aef71d0cb9a5779909e2192bbbc14d0fc200628add15b0e9d5dbe0bf818301de02ba91fc495247d5b962c793dcadc75b8cb7256afad5e5dba6aec72d0e523572bbac7330ee5317e62f8ce8aee715948af55958e665652bb8c2b70e5a0b4abb7cbf7060e32e2bb6c44f07de10a2bb5c4550b455da604880252ea9410e87890430b5a43e2bb3d74b05e95d96393872d0e52362ab40d23b0ac65a02bb1c45508ae5aeab67d6cf17e932ee5fc8307197533debb08d030ac633dabb0c5670aca33b25a8cb51060e2cc2baed75d15115d7e601830719895d762848a84aeb75cfc17b81a102fd5d6614380f105595d5e332865d1a2d5d5617b82f901265d2aba9c09101260be2ba8c45d22795d3e06080cb039a499aba6c0c90b395d2e16082c300714da60489368ae931d3c396872b1a715d1e06d80c905595d16b529734ae870ca41a3574186525802b9fc17f030603bc0e6573d8b3a5cee22e8780ae731a2c38e5737824e46dc0db573586521e0aa62c72129895cce1848c8c913f126c2ae889ea3db019c8f657318936227a25dc71309761d6ab97d46124455cb624d8519098d5cae35886590dcd5ca614b864aaca71aa4b29510b8ace1424885572786120c1461b4535829214d2b92c09703055b4e39086a9223d5816b0296d2ae47047c37f57218d4a4bb2b8fc30918e15c761848c7aad0f1594b43571b8626486ab8cc1fb03f22d02b72d6e5198d5c5e2f4871c9d0f15ac2b28e86ae2b0c2461d57138d4a4db2b88c56b1d01)))) (q (q (ReplayFast.packedGroup 6 0x25024ebc0e7036a26ae902925a931f139449484910e76261a4c5c9291442159c2b28a14930f251c2b3892093030e349fa44e58e7e13944c389ab0e7e1d0c38a80d501a2145ca2b85a10612263c180898113c5261e27287430e8a1c5406a80d11202261c28b94570b420c244c583011302276a4c3c4e512021d0c06a80d10a2e515c2d0940f06ce0e34a7f871506020c244eb89871303057c9f444e589ca24a44c094570ac21d0c39f87251236251c285980493a3142c90e49818e7e2502272c73f12822404392850312521d3c39f87430e8a24d44c084e5124a600c4a344e589ca1c249ee8553060250344ee498192521d0c1808309128e1d0c3a280d501a61b8c37087250a061d3c46b910909ca1c4438996432f221594232898127ba61a41fa89ca9303035401589d11302094ca2e59058e8601cc03784a3320943b628b90ecb20b163c280545fa8be1d32a48c07300e241c426d9078a6eb0104a489374b207147ca2b590189b64e22c7fc6c527cd63f68c793fb11b163ee47987990dd163e69e182532e1d4f0e35093c2a357010c8d558f7871a5372b0cc5572c3149d621c9274a743064c9d058f18e7e63c2c5dc69b31754e060569380b053155cc1458398aa660e29f5c6a927d510c634f8430abdb038caf650ff8aa643fab10c6ab2c41503e2a7940eab8f042caf251e180ce4782aa6c0672a9910b639e95c6885710b43b4842aa3e7187c8f99526b1eb062cc4c5389a4ea45344698015000a4e228b0c08922c163ce029918cb0b70a84c2d54f18a9a53c2c78c51d0eb563be44e85fcb1db47d41cf46df8e821b7c3c058eba9fa4c9c8d058e9afe24682c73c6af0dcd63962c585ccb1c703f490a53cd8d9e4f32c70d8dd0f021e0c1a398df851a51dac6ec32d06560372a78c57f0b9923ae47594f0b1b715948c558d98d26447432758d7b15e0ab2c6ac091012a1522c69c0a3085d5da606580cd06725da2c68c0ed015d63262a998c8b19f1f743d158cd83924e32c65c31115296326c348549270606a406e575bae961574bad8038ac431794100860a9d3f031cb104e87833a443a71bc18503020434a284a379d0e28dc74f4d8f9b1e38dac63c1a102f93de6836822f1ef15d5601c815b2ea9511e7c0905b288e08bc83b58c5a0d23e5c1179090b187338491b8cf8b1831594b2358bf85fe2fc2c5ec3011b6562ee3618692b1731dbc82956398e8a58e2c5bc09101260beab56c6a32d59628e04a98a2b16b06bc17b525fa4be151cc59c44f0b4543fe0ae90feb1634aec2a358a781b6629ac57c287051a1a4ab55c5e10d465aac36198ada8e21a4ac55c28704b5622e2f0860b311662a60308608a387035c8e158a781920aa297cc04925f15eee38c81df2f7562960d3910ea74b00cc9d258a386ae00e2c50c30317f5621e1849886a4170c0c905589f9a0262761808dd8b13704e40068898b133040c09c561f8a162ac21b1c36307f9332666483052c3d38f62f08e3cb04f0314c135897852a089ac4ad76b0a9105560aa817f033e04726f9c4db22c1363e6f9830d1b1d5c061758a489cb74294867876f21a5395672a97011cb5624e0ac8544aeb704a40ad975a91c71c9c471918e9b4701049cb4d459b463512932c03f24b52dfe5be8b91061a2e825b4cb7f24ca2da2c48cce1311f0c046dc588d822e1c72c45c5e10d2e49343055889a46e31b2947c05b251d621e1808c24b10b128cc344c6b98fe31dc2b18c6a9c7b38f434950dda1f643743b790f896ff0c4c18b8b7ea21b0a5c1134e7f8e4e44323cfc7270f3d368637e84b29a8b368418b8d44946f159c73f4a2fa0ee416c1178f80944328dc51785631441613ec278ad2b1071574882803902521322c40c56117a161fe05694c2a88f3e04a238fd0b0fb0c441898d26b0f72a1c2b58a84b0f30c3456057cfaf9e2c1c2b58afab0ef2c44c3ac56316092efe2b38565177d61ce162835880f301ac03c587180be04b2c37c6a12a6d59eeb3d830505fe32cab3dd67b198d368e18983111a6533266d18cc8903b2074478410f821e044438e586d8d424bb29ecc55f27b161ae0d185a2a703157c9c058698aa6150a71ec5e10e421a8434b84571c7a18241ab98572a6e0ff2c33c30113b5455610b9154b0cb35fc6be865b16e5618e08681809c7b1a84c3186ef1c79618e350860529ba18142f086a10d2e115c14693f50dc1618608a84fcb0bf1d64857585d83aa1efa75fcbd9042e3afac2cc72130a157660508180a1ff12a42a24e3d84ee02846f7c28d05612e3e1808dee8a670c045c742b58bc21a84129869330b20ad40af85532bb24a8c17c42b5ada6178435082530d261a5c22b83fd06ae4fd475487210bc21a8412986930d2e115cb6983fd06c60d5c304860f006a00ac01b82b530b202541f286af30ba1b6c369986121fe4754050949301f61dac2ae867b0ca20b6c71e853328a205f2299c53310fe1e643748b2a9c7b38f45e98e9f1af23abc7558465042e41d2c2ec5e10d42094c349869708ae5b4c1fe83570c1200ac04a866f0dc24ba4063985d05f1584639094089d531c84c2942b58d421c84c2882b497a35844aa242b58d42178412986970d26115c1fe835727ea1a842f082530d2e1a4c22b83fd06ae183cc2c86090ca207bc1b1802b09fe0f94357872130be031c05094932b5a03ecc3186d307b6) (q (ReplayFast.packedGroup 6 0x6f43f488731ebe06cc2aa929f23ea1f942e585d1295a06040d4892d127624e458f911304f23e3cc248512925b52b425585a71ebe06cc2aa85d11f1a24bc496911304f23e3c289866514a93e3e7ad8f891f1e062c21f88989f1b197c32985131f1264947c74f5f9ebe3e5cc938f8cb273178434e9938b27f15540d9992f0986172c2e8859f012e14fc0c0536b8aaa4daac9ec107029d64ee36b82550d2564de2aa992f098664dac9cd8af254164de0d985cb02164d12c9ac4550a7e546ac99c52b32631154a8d592f812e6332c96c18b13ad60163029804b25707a48b359298efa596aa8fd51f0ed5649e26b850cb24b0d3c21f839eb24700f492d5921860230a2c8fc1ad028d3eee04580891f7561ce01b803530e54a460c59291026d64660d98555323164761e485d0b23741c416890a0b2330f241e685d0b22f20d43db59158d561822c89c6a1282d64465448a850ace2a4a97bc0eb25ed0a3e0f1828f23a9643e07b990d85120ac2028c0510259642e75a8e650a163b22c84c45306ba0eba458c6192a521fec4588668a74f4e9c1cf8011002e491ac83c28d24fa449ab7cd6f90d79278e34e89e2b1fb112436053a387ea4e8ac67c54d0afe1512c42c29704554b2e0d58146900b1ca4965420d80c220141065867886e11b2c02c06104195f5639f97d4a76314249d858038aaa121c9e25801a6f61402bbcc55325d95d163a1877f0b1e5a7622a83fcac1b29bc2858a68910b15cc0a787dd1109569e34f92ecab3f1ac4a159583913a230c37455358dce538c2fa54699bb60c5c6bd540b8bce191a9dbd105098d4ed645688f2a7330184c515375882e502a9a5c58f31094bd628284092ef2454a975c50731f94876296901ca3cb187c30c90bca1d3227443085fd059612da86bc2f70e1e42ae34f911ea113067404880fd23c940fe1a6804d0031405e03291da9fef00fc08280e7029e633c92d4ff58802567a7f7c3af006e08a27edc19909aa62627ebc44526393e6621c84d726393e2e21f834f07393e1e0828189029d3d76202934a83d7096c0f58690944316ac0c795ee8f8f00fc3e34a1f832204e250dc19925d528561a58a0389620dca4f1c5e10d2526fe362869292e3153cad341d99242076416a892900e601bc4b88a030922555c89785610f0628544f18a15092224a40398071137e16b450d84db21ae420250dc06f270e404a50ac0d101864e62501c9131252241c50a8a0312e207640388fef06520b7c83b82d1214928562848940940725c403782df201525c60ec8a0305aa12442b08783120225c450a9735211128564948563124a034c06880c3039a48ac1994a03920254d42948a150a9e280a50ac1d905aa0354068859d2e6a3fba501c49d03b2240439182d506022434194876b30721a043c049cb912e15842d949c5845e4dd24dfc07300de3fdc26d903e93631e9c92d41d985aa076450189211362490c50149b18a0624a4aaf88d72212035406885a3137e26c44a349bf8a0624a406a80d10b46271403980710ace1e7c85d90790d5e28844df85e70c9d26c603885671396486a4c5c5e7278525c6013801b1f0d07664c580d501a2168c494807300e201bc4a38a030e4e26c48c788d7221224842b3921b21d2423c80b8fdb12e20a0426c8a210206065c09b81d925e926c64d88a03928e248449485672b05262e4c5894693c7135426985ab1fe9276e0af969c9317009c00d812d131624824e5c9db20f1262e501898b01aa03442d195830e6224a42848071211e01bc80b807321d213644f18f5d142a039c0c589250a121cc4b0e82811395285649485090e624872501c0d501a2168c480849d2c19277638a871302be4edc9f049cb8e9e238444b88d710d2236443d84972f66440c2d884df011210dc8f6498f8206126426f42d585aa244a4aed0ab0c3e4282272c44703a247ca16ac2d5128e272c4ae84e5300624a44c789210e2a27744924a0187ca1a424eec9072c3a5ecc185831702920bdc48649cb89ca263c4d8d80512512576494898f09ca601416a895d128d25c6038806f211e0b4480b495d931e600cb0e895d12e20c5c48649719fae26c24aec0d509ca034416a85a3320d0b56c018901131e139449480d501a2257416a859d0e12154c3b587250e9e238444b87150e262804c1c830112e21ab435389cb2ba62772500c53f1c9a280a16ac98f12522404272895d3006280416a4a0386021a844b842d58e4a1d043a788e1112e235c19e8a0306161de42d885b301d6286c40c82b705a60b54c338217142a062c03f87a70fd606d250ac07300da3e2c30f8f9892e30c244b84a038e4a280a4aec741125214244ae8a1e94071d243a788e1112e60042d94a01b006263c27287250e121c544949745065257340a48785320e2854a34855d140628049da89fca8d31a0c3b54a15818601cc036850b0e9e2364470886110f6225ca3485b1142a11848a9836707ba094c99b59078e264f82c01c90112521394c015605ac0a150a50dc3011361042608481030969257639287110e260354061807300da140c501881f320e0f6c1ef848f0ca24fd44ae8a1b03f24b2ac83c367071a53fc50d58058a122482c01c561300624842b18924b0071c4cb06d3e12111481615e82d2a01b124c26e4a218c3e58324f1d61d05a23484aaf49db80de0b44806498f931e) (ReplayFast.packedGroup 6 0x296c0fc85fd06022afc4518897113621e44a087670e121d9438681b332d227f427b85610b6a11842328ae5015a61fc9f9818307ca5a5c58745f98e3e047c28193690e462bd425884ad1522201458c87211642296c0fc86cd164e17542fc8aa9113527f6387871f075265ec171950f038a095c06e48058e3e2a443908b2114b607e44a0876713fa2cac40281c132e927f638f872116422a443918af50bfa43a418283091146230c5698a7710a2642c0e498cd2866661c04b840f15c9201638f997305be1c8478091e3040d0b269b489570a061c7c39182c9150657cc4808a85151212c42569365152665fc2bd8a870ac21c3c911955b11b2591c43d8a7d05ce14c2164d36912ae140c38487230e1a66241648a4f13fa2ba40fc8309100a29a4182830115e22b1455883ad09fa13dc0d6856114122bdc2cb985a94131c2c5e886af27850b26cc4936912ae140c25884ad0a16283457d892114a22c0450482c915fd2946cc48a0d14a207e425894670e5a2a72504c6731411283628584ad096266244ab8a0d277a2c6ccaa82c916294ef625684b12c951b3633986cc941b140c4ab84b132fe15ec2b09369141a4d94256811f331a2c449de81c9060a2b529dec767299e17440c28d9d277a2b9acc6c957096212b4b259988a77b118404b8149081e4ef4298598badf20e8acc4d36912ae140c08f87670e421c3c3918afd125e2bbc25884ad0a162c4c9b28b232446236443d997f0ac215ecaad8b092c8e14c455c8149062205fc0e48accb2ff1d9c384870d09ee65fc2e4564b8e4e43a4b254aa98e3e1c8459085d52d922aa294bd2971f15661e3b286af0e161c7c4a086930ece11842e485d10b0e160c0e387b8b2171c7c3b386e708c217440e4830515a5638e165880493fb1c8c50689fca93b642ccb481c72a054d963b3934f24ee4d94a4e829932d2638aaa7c1c90b950b262ea87290e9a553c46c82c9113a17e28d9d1b30be9540e3b3950301b9661694b807cb307169c2475981906e20b2cbfc3b107763cc2a9ec0e51f16100ca9e57938ece1c8439183572a360e5c29f9792b2fb065cc4c597b9e520ed478e597999de0c14707597781d247aacbac5870b9565ce3b3858308f61722cb8d3cd24ed65be2cb935eb2db1d9437c9249141a1c24386914101ba116c27b596b81b21d942279140b2d31c2438681a3033e13eaa81c5832a05642e50687670b9617442c39112b1ab2a440fd8b20ae531c7c16e8f1cad37142c58a5369823e1d9c9b453ef8a162c5a737ce691ce6194c7374e6da8d23aea509c6590cbe3992508ce670caa39b2506c7090e1a01bc03984fc94131d9c3b28a0892b7637c37c495792ae256a504c48727de4a7a4adca510e421c7c581866315f9255e32885030e42255c4ad8a550cbe195452c86cd14ad256e4ab871f14b5255e28186510e3e255c32b86630cc2256c59586cd8e121c2c1d686450e1a13dc22e84fd035a1b34cb48a0892b71c7c59349578e421c7c590850312ae142c32e866512b6197439083ad1639256e38687090a0613dc27e81ad0ca21c84385895b141a113c50497290e421c7c391990b090e2f9a506c48b09123ada504c06f023e1d9c9b480dc92b71d9c39083e12d3644e42e88b1292af1944390870b0e121c7c391870d12ae256c5068e69141219743328e6531aa65ac733495b8ca21c2c384871f0e461c3432b86630cc239bc5088a1332da39ca4abc6510e421c2c384871f0e461c344ab8bb512b62eec32f865517722edccb6c3ad32d713f432284f7035a117436680dd32d3122c07b83e0b1ab1c8439183ad1cc928560258a14b0ef1d9c38680cf31aa1672be7d7cf30ee2c6acb3c3ad2d21659635099638bce1a4abe5c7372f9564fe34d86c5327e1be2b5ad93f2d6942a683d900f05a242a2cb0c5e70da61a4acafc1af0b394d9e3919366b2bb0a3c327595595121b4c2f399550d260c245378253329d617e1808a88a1bf617c86f595ba7fa581acacc64f23af467c8eb59558e821b4c350878114de65541818ab6b2ab0ca4caa5729ae521912cabc03723a965561838acab2a71aac305442d885a45eaca8c3091511653e1808ab6b29b156c1c984c6b1d71b2c33586a331d61be2c6fc45d31bd576e1fa95dab2971d0c2cc87828f3b0c5c396865d240a1e74911594988ba11549c758b5835262d2ca3c7410da6191aca2c4a306c5481610b9204b2871c841ad84270d565262ca0c521072d06e62d681b8a12b1c8c84a593fad764c9c8bd59378aca55128aec72b0ac64572b9bc10303165cda9dbc55d276d548e1a683eb2a460dd2c68c04f31a164be02f84c6b24f1cb4a5758bb8bce62eac8cc6a90c2161262ae84ccabbb194c358872f22bd4d8e2419362a9a31b0c9c74d9d8ece05fa6a0ce311b3a0c5c6a0545f888e57727cbc4d731e93e3e07080769da3063407587c29d9b63743c14ec98ab6133a763c5230eb52fae7d58fa31f5a111c0e8834b23e52f9e5ee8ec917c22fac3298be697cb517c3754bdd9d8e2f945ef865917b9304e7668c9b03ea304a766c1f903ee2fba5f2c6550cbe2f92763c65d0cc619947634ec99da23b3432d8ec89da3195c3308ed09f1b534406e4f5f8082496a496c107027106f6c9f833d0b4e038c0de87e90f4a64dc0d98555325e130c2e89919012e021c1c683c70762648c25585a7067a))) (q (ReplayFast.packedGroup 6 0xda678c8767253e055477e88071e32169c3b383690b9a494c777818b01ce4c0c7af4f199e1e201c0aa872305461b8c77e80e72f7a27f42568f2506d23c8c7af8f190f561f3c42e8f2f237a3c9a797c71f0e4614a492984d131ea3bba78cc0e71e271e847af4f1181ce496a787c2a31de60974af44eed8ce665d2773c4d70591201e77382a3100e3bca464c061072d201e4038ee71dda099ca5182a304ba3c3c46484072e51232607488c89e1f03a4390872300c20e5c1ff88c8900f3b9c15188071de71c7c77948079dda00f4133870b0d4e0974c5d8693292e1bbc3788f111e763c640ea827b046609144038f8e9e1b55cc3d14f0b90aa3bde42283ea9de70b6c76e4eed85463b82773c2a304de3b8638f9666941b1004c334957850608cc03d41ff8e420a9435391e30f72023ca5041558e3e0a8c171815512ae07fc07380e11dfa05d476e41ff804e00b450691e302aa042c0868ef912ae1c84ae18f01008200cc3b3870f054a0a74151825d1dc207fc0c0826905f60cca770c4350dc605d40e68edd0b4e11ec04c8f23268e1eda506c0d902aa042c777810d1df2064439095c31e02255c0328101006a007c013802d00661d9c386829d03fe06bca3e8f270a8a28326cec191229a1f843f5813926b6053a506cef901121d9c3908723030209a40568f17072e0ff40e98f1d1e4240fc366c52d0fc2053a0ffceef1e364754784822f03a24d820aac027005a1d9c387870d054a0a740aa8a0d12ae0a8c38f82e30e42570c78086cd1e4a0da479180e903fd28360898d9d033e009c01691e3086a0a8c38f82e31df2255c39095c31e021b3479283691e4603a403281010ece1c24152829d039a17049e7818304d23c5c19c87efa3963c6a1b4c2a30e3e0b8c37b8f29046a1c8452a85f3078a3c720ffc957008210d403a8101006a007c01987210e460a74353825d0dc63b8492d87a10f461eac3e791cf10ba11b41ff839707ba1bbc339822703fe3bdc7798eed0c3e28320ffc1ff1e1a3c2cac084011e26115478741ff8fde01040328723045e07440ff8ee71e5e0db41b489590f193b9eac095271e663cfc20084551e713b8622d83bf0df13ae638f95f48d9b0a8c36684d1059227f638f82e31dc91b364ab8027005a1d9c387870d054a0a7415186a70d9a11e40aac15501b91b362818101006a007c013802d0ece1b342e885c928ee11544fe4bd981d211bc937925a938b0d3c4e249fd8e421c7c39182e31e463b94c3f80e90f8e0e5c78e46cd8ece1c3c38686cd02aa0732256c4ad05911b3639095c30e3e1b34256966692af007c15282a3330d12b638f872312ae12b4282850919d112b64ab871f32fe12b24abc7210e3e255c25685071d7207e45ec49578e421c7c39185050a1227f2366c7210592255c7718ee71dc216bc3665987a26e65a2cbfc5071a1565ee914846cb2eb08b4a4b8276b2e711248ee59698e3e0b8c76a595d8e3e64fe16d8f28a94700dc01194a2b2171cf4a05c6c32815632e3de954d316300541ce582d9ed2417c83d822f1f093da6c16823304623da2c16d049046a3dc2813c7fd051e62ea7b2c2fb034e0bd27b1d8cb152d385670a902704663d8a70ac23504623d926e7cdcf1ade0c3470a581d8d3662bab8cc4190a6e64c2ae0c05f2973042c09653f18d36555c99c86c5327e5aec37c85610b7e1242984c0cd01820ac24f9c09501264c224a9c4650b712546249850709692536290929e91f30e34a0a94b8804b499c47c8025129a254447c8953060a27ca4f0c38d2e61254e0128665060a254a4d4c5550a424fc24a8c1c911f226a4ae08951060227824a8c0250cca25424d4c025129b26a4332894cab83032c06095c103992546180895091f35c6401288f90cc624cab8cd719054657044b757198e42032c0669598ae2f62dc4b755c186865d4a012c0251289537e23f86a50df14c9606780cb012a0244c584025804a033c0188651264a22ec1d753258ca24c94a5594d2a64b194439e982c9f1b1a849914a3f8e2a1c643224969a64a1a52012c02512d128ee292875a804b28ec01282d894771944a6f875c804b265c01280cb019e030406686511f1a024c04897530652568438c95c1298125a64b4809323a628ec32b8661147e62ec52055c18e2a5702b83cfa10be63eaab4bc5a30a9a1522b25c7e310920fb2a60c0cf019a025404994c09da3210476855f38ca21d72949c8ed25265452a87c39707b953ae251854aa99f00dc01a82c4a7e71aa430453bd8bbe65729b4c7412e2d3fc6134828b05f6069c06e43ef8d5a0a6cc2d981d07de3fc29b2c5e1006a094c16193c3261e0bec22b816507f9474e0498095261d3bd62c792cc8bf31c842fc457b8a3615ec2e44ef187e21a42587cd171a1e19646884aa98206066409c4a0d941a3bcc77880e920012946387802f0126007404798b7294625ba4abc71f0e46255c66e4a4f8a7e44f2506c6f71de9282618495e893fb39a40fc8bba92af33d4677485196b634140fb8bfc900b5c64b838c788d9b474c5e0440f881e53ac2fe45f984de081a2dac83710e112b639087231cba2ecc0fc8ce08593255c38f82c916061c7c548872315ea12b425887211642296c0fc93690a06047c3b38805163217e459585fd114621441848a770b6a50cc0c28ae5012e119420745b58e3e2a443908b211632) (q (ReplayFast.packedGroup 6 0x8b40d68fa50116074c3c781010285478e1a7839ea09b003409b48b1aa5e199e7d191e31f6e03d43338fb9254a44dc7d0805504625c1c45886e517d63c0e1de8fb08ccf478c7db8f0307a63ec41e086671f593c0e7d18fb300da478c7db802531be3ed414680f525363e6c26a92d9056245cc378825d1f62199c7d6845b209a51f4ad58fa51f5206740ea82d11e063e728f1c3c31f5a478c7dc92511f4d413622d80f500da024ca7a82931f5203749558281034606747cd8fb505a250fc9b887d7236241340e8821d04623e9c9288fb6a6e34dc4942c3c11f6541369538fa08f53065c03382d1001e47e490192070026088a007c00d001e4132334c27905120a2c7d18fa903aa0b4431fc2230faa544a05cc0c9018a031c06080b90c7756ac7a140b98c623edc06f8041046a01dc3d080ff1f6202e421c843d1f5a19047dc40b981f63e7c07f8fb101be032406280410c26022c76c86691f5a4e5c7fa84d10f4e1fac3d480b904fa09fc7d48fb90c7618fc4578f9b09b63ed43be92a30b460cf42d381ba915f050c08a988c8f5301948ee94ef113119a607d8f9f01fe3ec40208ff50c2607bc3d087a90f56473c457885d250a3e8c32086371f723edc11a86e50cd257c4b8383b31f654a160e9827b045e087a270c0f71e8603ec7cf80ff1f62037c06399711f461384cba822689c3037c07b8f4301fe3ec407d8f9f32e23e8c06392851f5a1384113528581f63e7c07b8f430316022c03280ff1f62037c06480c52712136c7af84d11f6a1e843d587a511322174ac9827f1f523ee4980877d0dc64a142d144e181be03dc7a180ff1f6203ec7cf99711f4607940f38037031601940648ed9075e138426884ed1f663d7c7da85af0f421e9c3d288830fd6564c2bb95551f521db419e9834b2eb3b6421b843908763ebc7d68fb509da6422cb8c08b031609ec11791dd0c9a10ec21e8fa71f523ed47dc989b867e4a8ac49c4d109b6514ac3cc199032a063c7cd8f9d270a3e7a894c43b2251619e21e8fb0af7b06bc3be868d2e535a5c2d256d790ae214c3e9989aaccf02540128faf1f6e0f547d883c3255a3eb2afac6130c361b843778fb6ab5701b407b80dcab331b8c1555593811609f48fc528b84f64a2c7d2557388a21df42df85a2a55b4ab47da83cf28c63eac07b80eb086e0f5c89b8fb3003e4c7c42b91f51f163e642688f9b2abb06b40a152ad879e518c07584370b5a11ac42b91f5255a3e2aa77c1891f3650e47ce54a383c6076c98c54a1867e3e9aa29c1431f354d6e21e8fb8a62f44fcb6b51e3a5363e6c1e78fab088e478c98e883f236203d495291371f42008498b8289044e19cc9a3d12d1f4d4c5e76c8fa30506187c0e882231f4e0b441a28fa905160684acc52d9868a3e9a8f1c4d123c63e6c0cf929ca3c7135c8f152ad89a6478e1eb8fb29feb03a403b46679f4e478c7d983cd1f564a947d0804d0cce01b401298df1f6a0a341a5843900d63b641a29599033a067c7ce8f9b0112041c26d839d107220bc3c68ff503a649be7d7921f8d1a3e92333d1e31f660f347d5834b1f72185ca1e86e5107e4a9445797070cce1d249258fa6a3c719441cc84610a060f6402a9138a07f0f5c7db4feda9523e82405c27f048a202c35e4f8f869e0d347d683b71f55005e03487c3248e212400b83ec9ec7022caae4f3f9f4a50dc7ce4f339e663e9498b91de9e6711640d7806d288a03d47cf818b1e6525d61de8fac92af18644ab8003001e25d279cc08d086e01ea799cf9b09e250e23fcc7f91f353cbe76c876a9e330d047d34f1782024ab21a0d37b1f3a061c0c48193028e3e7c7d480fb06813b467688fb71e2708c49528fa09da30f0c7d683cf1f56022c14180690c3e111c1a5929b1f3e564c7d483d5073e3b447d84e2d804a1b947d8828b11a918b6137928e8c4f18b43134d418d4a53ba652cc1d06060c1c652430d9a8237b41868d8a9a7f3624716830d1bd113be2778d3f062e366a277c313062234b2274cd4106260c4469744e189d2138438e44ed89da13bc8cf4f0f9b1e61e456a4d8f9ec62aaa6a2cd451b1d3c168838d889e07090c90f95129de7583453b4eeb89ea1c72773c55331253076182830906023072771c55f08512eaeadb8aad060a29f24fec9fd1fda10147d849fd880e10047d7436985d609220ffc0e925b228320aac2a306d265a44fe87670e421c7c15186a705b63bf40aa8eb9079a0f5ca9792a707a64aa47708ef32e5265747848f23086617cc118840717550556151871f05b627f477e929b1dde0554772806d0592135c26a8f1f1e4e068c22c81fe8fdf3c147758f031dce3b8a0aac1550fdd27f61b481550e460a8ccb4805113f93be61a5943c93fb0a8c1b4996903661d9c9548184900f062c26b813a8fdf1c8c02844ad887256aa1b4c71f05460b8c1b4447b8b124d7a1b4cf0f04d2023c40381550e3e1c8c152829d05460da40ba89fd1e2e1fbc777847b039a12b40b581a11e4a3be478d852905d61344a29447b8dc611ec24385a700821d9c79180e91e2617245ec9477087201cc78f447b8b4e0104371843508f62f6479147ef9e2e023c032806f2556067c21a9521028611ec0b599711e463be419c80e9020a1fba789c0650b823c9c21d8f131e4e0664081808b0f9e2264c4c958104fa09ec13f94911e3e3c6c795845b28f9) (ReplayFast.packedGroup 6 0x3e8c14087a909db186c81f424381723ec421c80831f46199c0ce81a303423d0c7ce8fb51f5203a426d91e8827702e47d8843901063e8c26b813b1f3e199c0ce81a11e863e747d480e923d104ee05c8fb1030e090c3e987e925ed02e60418fa301723d0c09d8fb71e2602e47a188b11f3e49647d988270fb2476c7cd89750487020c7d18807048613b28edc0b91e8648f409d8fb701063e8c0d592a51f523e8414081d123b6087a92cc0b907a63d0a91ec7fb104f210409d8fb701723d0c0418fa307a60ef41e48fb31f5a3eac30d83a109a6135c4138fb4a3b7186c4ba4827835a3e6a09dc0b907aa3d0a05cc0b91f6e04ec7d481a10356069c0d78f9f1f3650fc7da80e7078e0eec7d58fad0086516cac0413b81723edc0418fa3030e035c140813b1f3606940d6819f1f3a3ed47cf808901ce476c91e87e5104d48f60418fa300d2061c44c8445241f0eec7d651db867a498a413c1bb0b560f447d9413b81063e8c1688187104e48f409d8f9d03523ed426a84db32e63eca413c0831f460b4414080b91f6e061c06c80d70fae453441391b123b608bc7d08fa724b21bdc931912d04ce0cf47cf8fa50642039c04581d52a0e1db49078613224e3ee28edc0831f460b4405c8fb701ae56a49468fa11f4a0da613392588173020c7d1823306d2039c7cf819f033a06847cd8f9d1f520b4405c9361229a001c3d3807c86d30da40418fa30466061c8ed8fad0c364e9c1408fa903ca090a50fc0831f4608cc8cf8a1f1f69476e8ed8faf011a020c7d18233233e3ed41b483b91f66287e03f87a10f4a1f3ca438fa90356069c7cd8f9d09aa50fc50f51db81063e8c1198369030e0ec47d5804312ae3ee43c88fed84f6487a3c8c0831f4601a40c391db01123e740d281a70f21255e119828312ad0da60418fa304663fb47dc80b5233e3ed42228fad06d21e8403f519f81063e8c0c381ad035e3e6c3268fa89fdb02d405e80831f46061c2248fb5035a06bc3c8c7f91f5113b61688fa886d3473c3e780bd01063e8c1b4861323be087c1108fa5002613b47cd82d11f5206840d78f9f1f6a234c26a83b91f6513b60d68fb508821a347d743698f9e200c05a80831f46061c2768fa906d23ed40d6864d1f3513b60d081ab034e06bc7cf8f9b287e3ed4469844109a264247d74369816a02f40418fa3030e11047d787f9034a3e743468fa503aa0da2270cf9f11623d0a121c1870356069c0d78f9b287e55fc7da40b9833e067405c41b18356069c05cc7911f35020e05c80831e8502e60d880b9033e3e7c0738065035a3ed40d28f9d03563ea42768187018a035c03b87a10f4a200c8ea828f039e3e94ac98243089210ec12e82ad1f721bc47d841b181ae01047f640b981063e6c05c81b083cb45343d3807e8363035c8ea8f9f03423ea40ce8f9d09da07940f197011f4902e67a184ed01ce13847dc998503b63e8402080770f421f3c05c81b1233d02e60c381a7017250fc09c44e189da1382041c0d723aa031404144ed81ae475401080c5226e035c11584ed1f6e3d0c0328187018a035c30986310c6e3ee47d6844726323e6c0d581a5035a067c7d48f9d1f6a3e7c142876f0112039c3dd87c123f6222c35f86e323aa0a3c0e78fa50486663e12e82aca63313b47db80c501ae3e9c98c82b10ce20b6a98ccfa7068a0cfc98c8f9e89db13b47a1570185fa5c028cfd19f1f6d66262698fd70aee222441e597387723eb29d0c4db074547769d08fa489c3031406b91d5051e076c7d28fa1011609fc8ee84e101063d0a8eec28f1f4a09fc04580d723aa076c7d080210456031489b8f43036247747db84470c6e3eb298cc1b11f6e3d0c0738fa9030e035c03294a9051e08ac7d08fa50c6e18c47d68fb9088e4c5eac987a51ebd467e0628631266e08b498c41b19e86035c8cf81b11f723d0c0738fa9030e035c03288c71f420104c4291d5051e01dc32081cf1f4a1e843d28fad04fa564c40184451f6a06a41b48f9c8f2347447ce41b19e86039c0d88f9d035265cc06b8791233f08d47f647919f6a11244638fa123ba0a3c0458fa48c87099c15641b1b2e6061c7a1808903623eb430b84470f2213b6cc2823503b63e820d8c1b3025e05240d8808932e603643578f431db2661401b81e703b6078c2768fa1075e08d432191dd233e110c98b8faeb30b035c8ea597381ae09fc7d281e323a915a61418233086a116422684530d7e3ed47d88faf01d23ce42b4846ea6d3185ccc283a289c306840d78f9f32e63ed2098c1e31f4a022c0ed8fa11f36662414a84db1f6a06bc26881cf0c263b6405c84e126d23ebc098998d81fe3ec29b4c0c903c6079414a81af0bd200dc98b9369304e14fcad053178a765172270cfa11f36136c7da81cf005e00a401080dd089e11547d88faf026244dc7a14131869e01ac0209279248220e4098878c8173078c7d281db1f4200bc01484e10c8202e498b8fac89c3078c7d281db1f42134401b802f0052661c7d684db1f6a138489f598983c63e940ed8fa109a200dc017802904fe3ee4cbf913f1f6a136c7d68641330f116c1d7597f84fe3ee405c84e0b2eb0a3c7d2597188aa3ed2c46c1972b255c1e7fa82352be3231c7d0552f81f64aaaa89c43729df0d341f5539787863eda9b8c04d069610e4035885723ea3e6498e839f1f36134426986131f6a))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c7d68fab06961e541468fb9088e187c1cf4795a70e3ea437b87a70fd6498c896833d1f3e06340da4369850e0da2123c5ad031e3eb421c82470c26185c30f8fb71f460f5ca4b8fb31f4266249b886b12379091e2d6818f036615847d6834b0872086c2308083073e20f48fa888910ae46f43728fb707ae3ecc2e784d3331215cc35b876f0a56091c3ca8fa9011628647ce8fa509f20bcc0b347919f563eb41a5843900d6025410d808308aa208c7dc89571f3e1e4403680f72b564a1c3dc828b1f463e947d4861f031a63b4ac94791812a208c7dc8fad1f563d0c4ba86130f2125d621c821b2001255e2308083116203ec1ed85c125b20732411c4551f5a3eac2308083051a56ac1ee86ef10464d1c7cf48238dde020c22a828d2b563d0c21c821b1046184c800482789ce647a411c43900d6086c34693011f4a3ea4045818d04fa46aa403c21b08c23ebc4fe843708d51efe22d8083051a56ac01293968c6b0a3490a45c584e217140e643198d5e0e6432486f71f4e44b4a3c828732c909fec3c844704fe022c31a83190f23187c2384319811609fc223806b04361f0c4208083063118d6035821b0f862104041861306334e841d18f9b09a2051a123c21b00d622c41e78f9f1f56063c8fb414b85120ab412e86af0c5610e41cc8ed908aa0c847d79279107220fc8fd884511161e4431a87bf1f4a09fcaf592410d82091c172831902963ea47ce853d32b11efe144825d08aa3ebc93c883923f61e4413599488f2308b411386679f4a073c270c27f04890c86309832108e31ff47d143218c2610e410d806b0106187c7dc845d051a449c980876d1f520c843dc80dd1f4a02440ea87bf1f390c86140806f1f36065c1689553067a0c8441188250fa6413405f41b1aa9a0e7205cc43d017104ee04182792b5502e60c58067043616bc37296d708dd02de8d89506810702e47d8821b02763eb40418fa3016e10ec7da81ad035e06a47cd8fa91f3a0b440d88f43233e4744119914d1f6e1e9c27641bba3d63eaa0d8c13b1f5a4a140418fa301723ec405b843b1f6a06bc7d481ad1f360b440d18f9f035250fc09d8fad086e3ebc1ae843d1f72086c2d7937925221f64403885d0dc611c41ff84ff0d861644cc340b781723ec410d84e11f3e02dc7d481ab034e06bc7cd943f1f6a06c49178fb28363199c7a1813b07823eb205bc0b91f62086c0d886671e8602dc2708f9f01063e8c0348187050202fc3f587911f3606b47da85ad22521b8c0dd8807818a035c19e82b08f23020c7d1806901723ec410d80b7030e0a048fc920705a2088c00991e0816f02e47d8821b02763eb40418fa3011202dc7ce81a5034e06a47cd8fa91f6a1ea426a92848ccf02e47d8821b01063e8c3338089000600347ce81a5034e3e6c7d4945b26f1199e2708f9f01723ec410d81b101063e8c0c386671f6e08cc8cf807b1f6a0a047d481ab034e3e6c7ce943f00fe36743d3466789c23e7c05c8fb1043604ec7d680831f46199c7dc83b51f561e44140827b1f523e940d7868d1f6a47ac4fe85ad260d1e4609d8fad076a3eac05c8fb10436020c7d18069030e46aa333c0b91f62086c09d8fad01063e8c0348187050647e43d284eda3d60ed47d544e181723ec410d80831f46061c0cf819d0342199c7cd421b81d203ac27041b18c2604ec7d680b91f62020c7d181b11e8622c47cf83c3076e0f047db8fab1f6618642d78fb9048604ec7d680b91f62020c7d18069030e086cc8484d109da02fc44c888910a611ac1ff84ff0a5616442b98fb489db020c7f68fa2843702e47d88faf13fa0d3410acf0b08d506c627680831f460a0410d82151f5207940d844ed82763eb40418fa309da3ecc4038fab076a3edc1198a1f00061e42403c0831f4601a40c3804323d61e443d082170f9e2264044800d1f3a04dc0d28f9a89db04ec7d680831f46061c1df83b31f6e3eac119895700863ee480b824381160234937413b81723ec40418fa300d2061c06c80d7087204ec7cd81ab034a06b40cf8fa91f3a3ed47cf8281011216b407591f9017e22648fa882510a613b47a1912908d61b8c12184d31f66201c7dc88270c26186c3708fb70eda0f2c7d5804313fa405c346821723b9209ea96839f04660d2c7db83cb1f55201e05c8fb109da3d0c0418fa300d204ec7cd819f1f3e03ac21c81a51f3a02240c381ab1f520a048fc87a523ea187c2bbd25b00120e7a121c0831f4604ec7cd81ab1f520a040c381a51f3a022405c8fb1033e3e7c07581ad1f6a01a489486e3087202fc44491f923ea16b406c80d7048615da276c0b91f6210e409d8f9b034a3e74044818701063e8c034819f1f3e03ac0d58fa9050202fc44491f923ea06b47da80d901ae44a437184ed1f66134ca418243874652343b686130dc23ee209dc0b91f6210e40418fa3030e090c7cf80eb0276136c7da81af0352199e7d48f9d287e0a04168808923c113b61eb83cd1f6e4b547d5413b81723ec41218f9f01d610e40418fa300d2061c3338fa9034e3e7404484ed24da13b405c8fb104863e7c3338fa9035e3ed42d6843901d64e247a1813b1f66020c7d1828304f63ee47d283cd07463eac8fa885708d61a344fe44ed81723ec41218f9f087203ac9c48f4302763ecc04184ed1f45199e05c8fb104863e7c21c80eb27123d0c09d8fb30106) (q (ReplayFast.packedGroup 6 0x5c7d4802d004e45b419c512d9db2020c0898115022e005c7d4912d1f5e184c31c91ab1f5944b6344868d225a1c728d5c2e9005a009c04184f301ba037c7f68fa302263e743f1843f274e06247cf88b12a5a3d0a785c0690112065405f87e106760b94a8a4849805a009c04184f301ba037c00b8fa91fda3e8c03481131f3a022408b81150fc600d476c876d0ef21df438e8fb5032a1a247d784410a5a02fc3e18889109215e426885e707da661c1a78fac85d300b4013808309e6037406f80171f523fb47d1806902263e7404487e30c763edc1748fad076a0eec1e18fab1f623d0c0218fa7067e51f4c1a8f9f03123c4440387a11f6a22643be935a85d300b4013808309e6037406f80171f523fb47d1806902263e7404487e305d23ee430f844728fa3e7c0c48fa70f820cfc4459835091b1db436042e9805a3fb47d184f30c763edc00b8fa9022e045476c862705d23e9424686ef0dc1123608a81171e150ba601a8113022a045c279802d004e020c06e8ed91fda3e8c31d8fb70c4e123406f80171f5201a47ce80890fc6040411e912d0e3a46ac3be8fb5032a02fc3f082e90d123eba8d5c0832b4144b63bc95a089e744b427942e985d25452896c0c9002e3ea47f68fa30226045c10d88b91f62113c225854b225a46ac7a180e71f3e11dc9b951ab9f3a086c7d8844b1f5e113c7da852d089a3ee48d583d50c9146ae7d1821b1f6211347d6861f179d44b677592111e853bae1198fa7270e3eda279cf19086a032400b8fa91fda3e8c03481131f3a02243f187c10f86222c42484f31f723bac2298fad0c3e1af437194a105613bae0898f9d01121f8c21a8fed1f4601a43e1884909e63ebc7dc843501121f8c03487c3109247e43d291f51dd614b47da84591f5a187c8f14eeb886a0fb41a7834d1f5a3eac1db83b51e863edc366c23300fd13ce21a845b08ba115c7d68fb509e63eba00bcfed1f4601a40898f9d01121f8c0c986cd1172005c21a845b08ba115c3e18fad1f6a3ebc42484f38a5a47ba00bc6cd1172044c7ce81931fda3e8c0448117022a1f8c01680831db23bac30986390c4e3eb47db863b225a3e94279868d1f6a3ebc222852d002d44b63f181d505d6477c3f9868ba3f6092231dc083046618ea279c68b0d1a1b4c38e87452d2e13ca775c02d004e020c06e86cd1172044c7ce8fed1f46045c08a8035091a3bac8d58fae9dd700d4366912d23b63eb445c81131f3a02243f181931fda3e8c0348115022e00b4013808301ba12343e18849069e01a40418ed907da14ac279871d0d163baa279c77709e61692896c6cd1172044c7ce80890fc6064c7f68fa300d200d408a8117005a009c04180dd091a1f0c424912d0fc2040476c8fb523ba3ebc296951505d63e94345871d07da0d3c7d684f5330d47767ce91ab80d21a34775d85d1f49123676c848d1f6a11142208fad1f5e661c3448eea891b020c76c91db1f5a10e47d8848d087e3eba246d1ab091a1a24362871d09e6168a8edc4f1330d44b636688b902263e740c98fed1f4601a40448117022a1f8c013802d01063b6405f843501ba44b47da91db087210dc7d68faf09e218e4c8451db8d9a044c7ce819301121f8c7f68fa300d222e405f802d004e020c21a80dd225a3ed49508fb0a3571b8434487770e3944b621d998c9173009c016808301be086c06e84511f611b360898f9d03263fb47d187e30202009c01680831f7244b406f821b01ba3ec4226844f1f5a3ed430f876f0d9a22e4c7e46cd84363ec42278fb508961b347d7512d9f72044c7ce81931fda3e8c03480890fc644b48cf80bf23f222248fa91ab09a2476ca468faca3b713440898f9d0326009c016808309e213ac7da8fb30ede20eca41852b0a5a3ec47d7927f09fd46ae0898f9d01121f8c0c98fed1f4601a48cf87c310921f04445991f1f6a46ac30f86191f5a3edcc8483bb1f5e0ed47d8852d2b463eaa8d5c76f0fc663f28cfc1150226112422384431f6a3eb47d78e4b321144b6041912d0e8a051a896c117022a3b64826c5e70e391f8e13c803323aa1f8a80bc0332bc13fb601991d48fc73e8c13d8fa505023ea480b82f3006a00b4013801f2e963fb41418fb90066020c76c868b0fc63ed482684a52c7613cc08e504d8efa5ef425485a48fc73e8c13d8fa505063ee43468faf05023ea480b82f31f3a0b94041802d04f23fb4ad58f43004e51f47cf80bd020214b4a8a87df0fc61e9442483ed00123c4280bcfa3010600b413c8fed05023ea401380dd04f63e94019916705420cca7f6cfa305023ea413c80831fda0cec1418fb908ae3ebc22d8fad069e11747da827b1f4a0a047d480bd02020b941798f9d0a5a592ca8a4fed85061b647dc4f1385063ee4041845125153c2e3bc97389b3b1dfc388869093fb5aec170480780ca10ec10d91aa8ff710f42308faf13fa201c1a68f0a83c700dc1d79909330e3ebc7dc87fb1f46078c0f386988ff7023422c8fb5086a086c0e78069050636747db86e5043e3d0c4588f9f0ad3063c894421f8c320a0c119821f0ff6217441485689b3b0efc1e183b51f663d0c7d594630b520d3478591f08c7f0a0c26d861f0c7d287e21e844708863ec47d68faf012a235250cc21b24b525d621e828523f1255e0348fa501161e8444c8fa710473ea40cb83411f351e563d088370776) (ReplayFast.packedGroup 6 0x1f8c04480670f82222c30f8083067e123419c421da4f23eba0ddc0031f5a111c00b8f9b03221f8c04480670f8621043e091b109e63e8c30f807a81731f043e191b1108201ee9888222800f000c7d680171f360404013802d0106037c10d80dd1f62113c2258fb5272a3eba001c007002e3e6c013802d09e63e8c1688fa9000606640c58fb51f3e1164a3e4003802e3e6c00384f31f463e9c1688fa903763d0c05c80030c26019c3f18035003e009c01680831db20a2c46a833f1f620ce4199821b0eda1d04ba5807b04663edc314862f0e3a3ee408d8f9d01121f0444586c080f700b400b8f9b000e0b447d487e30006184c05c81bb1e860a2c0418fa7067e23547d8821b1ec63e94a1b8f9d011201ea0ddc007002e3e6c019821d03763ea210ec003004e00b404183ab01ee0a2c06e40b9843a02e47d4421d800e005c7cd803303770b441128fa2817302e47a18435004e00b404180f701ba0a647dc83bd30cd02e605c84350006001c00b8f9b005a00cc04181bb018e08747db8233250e3e8a10ec6370c5e3e8c7dc82d1087a3ea47758fb08377020c8ea8fa304663edc3178a1f1f7102e605c80b500fd02e600380171f3602e47d8843d08763ee47da82e91f460b447d4989b1f4d02e621a81010176005c7cd87a10f9e04e400383b91f66135405f8fb48007005c7cd8101006a08741d784d101723ec41de8f43000602ec05a8139237606ea001c035043a02e47d883bd1e860ec47d58043002e0eec7db83af09a23e6c0808027005a020c2768fb5033204e4001914d01be1e9c06e807d051208cc7d144ed81723ec410e8007017f005c7cd8027005a020c99380ff1f524a1c1688fa28173087400b8f9b004e00b405c818b032e02fa05cc035043a0ebc00b80b91e86086c2688f9b020204e4001914d0f4e0ba48f5807f1f463eac11984ec817300d410e83af09ea3ed42718fb309a2005c7cd87e311620f0c7cf8fb7017215e63df8fb889eb086c2308035043a0ebc25284d1002e3e6c03387e3020215840cc843b00063d0c45883c307823e7c7db8fb309f6173c3de96d7237a16ac39f89370cb228d2001c035043a0ebc26880171f361f8c080813900061ef210ec0171f361f8c080843508b2114c2268fb51f5e3ec40cc808d04361ef42268fb10436005c7cd8067086a11647da81990fc6114c7d7808d11321e8426a8fb307660f047d591eb1e85001e00b8f9b00ce1f8c0808007086a1164229844d08b63ed47d78fb11f720664046821b0f86480c42e84d51f660ecc1df8fab1f6e1b945064007800e08747d144ed876a3eda0ddc3b103750ba621e90171f710876019808305d20a2427a4007843a3d0c2bc914d0f4e1f5c8d88007016a0ba210ec3bd1f620ba43df935a800f1f8c003823309da3eda003c077000e08722bcc57901760ba22bcc0171f36040409b42e9802e3e6c03387e3020200d42bc828d05120a2c1438fb91f463ea47d2819701160ba48fc821b1f620eec7db86192a0e46c43eb93788d171f54a834579802e3e6c3f18101004e00b404180dd2b56037c07d8f431f3e062c09b91e10007453400189b089eb287ca278fb889e70a247f642e98fa6481c09e92db2a0d005e00b82e9051a3ee218cc1cd1f3d0ba6174801702263e740448117022a1f8c76c828705123e947d184f30fe613d430991df1da23d0c1198fb70632452c7d643199f4601a422387bb0436039c7d883191f3d13d600b82891f46044c7ce828b1f520a1c7d282eb022a0bf427a8fad0c3e2aea27ac01705123e8c03482e902263e7404487e309e6467c3dd821b1f620a2c7d482871f4a0bac08a82fd0d5e036c01a83af1c964ea41dd8fb51f6e1dbc30c8dec89e7044c7ce801705163ea41438fa505d60a247d181d50fc61a2a174c01701b6044c7ce8027005a06240c980bf9f3e51f47d44017805a13cc00b952f1f3d005e4248fb90106287c0898f9d031202fc4248fb9005a009c04184f301ba037c7f68fa300d202243f187c11116005c36040bf8af23eb405f8faf10923ee47f68fa302263e7404481150fc6184c30c99091f6e392c1da83bb07863ed47d58fb1100e3d0a00bc1131f3a062404487e3005a009c04184f301ba037c7f68fa300d21f0c42e85791f5a02fc7d788491f72045400b86130c321ac4c848fb71c960eec7da91bd1f61005e7f68fa300d2044c7ce80890fc600b4013808309e6037406f87c1111615e47d680bf1f5e21247dc82e9002e3ea408b8115006a3b647b18fa50d1e1af438e8e2d09ea3edc31983ae8af321247dc82e9005a009c04184f301ba037c7f68fa302263e743f1861f088e15e205fc8491f720ba40168027010613cc06e80df1fda3e8c0898f9d0fc6110c05f8fad0c3e15e62bc8f9f03124e9a2bcc0df1162517c7a140bf9e1613cc08b8115006a3b6405f83af0e82413205fcf0b0eda21247dc8443005a009c04184f301ba037c7f68fa300d2044c7ce8089022a1f8c2688e4b1f6a065429680bf111215e2785c8491f72110c0168027010613cc06e80df002e3ea47f68fa300d2044c7ce8089022a1f8c080912d1f5a3c2c725833b1f6a0b940ca91cd2a293c2e4248fb908860f940168027010613cc06e80df002e3ea47f68fa302263e7408b87e302023c2cb948fb4a25b21247dc8fed1f46187c8d54849909213cc89686e10106))) (q (ReplayFast.packedGroup 6 0x1ac01288b11f3e12b442b885d23ea0e7c1d1834f09a2134c7d78fb50486115409d87c2863f06c47d684ed1f6e03dc372821b088e1abc01288b11f3e020c3249287063e3eac1e68fb3095a215c8fa839f07460d3c2698323b2e23eba18fc1b11f5a1abc27686491f6e009404180f7250e1b9410d88b11f3e084c12391f51f6a215c22a8223941a3eba0d8c1b1075606c42768fb7089a3ec437288b11f3e11647da85ad04463af41e085ce844706c4276844d11625adc3b48184836306c42768fb7004a04ec4588f9f00da020c07b87b92b564a1c7d2828b1f46022c0ea8ed11f5201a47cd818d077a0b447d882230436481c4ba41b189da3edc012808303623e8c07b9286836306c47da88b11f3e063c22484ed1f6e009409d806d010603dc3dc8fa51ec6086c78141b189da3edc012813b11623e7c04181b1017606340c48fa91f3a38b479941b189da3edc012813b00da020c07b87b92b563e941458fa903620b4405c8f9a8363477c3fb88250fe621140018083063e13cc90481b1064513ce8ef87f323f607541888248863f000c04187f5063e06c67ce82e5221e14ac29f8faf08863e3c1f640118872062c26b81b10022632a276c8b11f3e599c27984ed1f7113ce1ea8fb111623e7c04187bf05d23eb49568fae89db0f3c7d583d51f6222c47cf83c31f5a091c9568fb50f223eba174c457051a56aa121cf9f0106063c0c48fb51f3a11549c6853f0b3906c60c584d70361084e21c92d2841f3e6c0cb87f882a71784307413d9f4a0634ac9411b852e18c4a8041199f6e046c318811882370a3407f8fb708a2020ca8081199f463e9c9288f9f07aa0f1c7a18fab01ce010c3ca925a817f3e6c012821b1f62020c03a80b711aa3eb40738f9f01be02fc9a881cd24023ed427c84db1242444a05fc0e7017b4b647cf40b79e8602dc05cc0030106050205bcf9b05123e8c1458fa905a208cc1468fb90c320a1c7d291df239e1e843fb914d016204dc002807c80f7063ca44401781fe18d2007cf43001e1bc47d382e900e63eb421f8faf016a02f40388fa301a6030c21a8ed905a249847d082ad04e21dac2de8413091d003e0078083051a4a82007c095004a3ebc7db843f241d001e3f487a51e21000e76c803500063eb40a98f9d0232046c0038435088e111421f84391f723ed47d78fb10a7e0ff4344871d0eee11f4ace400781723ee40038fb5004e00b400798df1f3d003e05b80b91f72090c0038fb5001e01ec00b8f9b0fc604040c587bc8173001c7da80b7001e01ec0a98f9d00063eb400b8f9b003e009c9588fb101723e7c9c48e471e8502e605b80071f6a01ec00b8f9b09e63e8c00787e300063eb430f87a91f520d0c07d82b1291a1b8cb7c40b780f613cc7d180031f5a005c7cd87e3016e02e47dc861f0f520a2c7d440b781b601ec2798fa3000e3ed40018fad002e3e6c08080b104363ec405f828d050e04f47dc8fa50fae187c05b40b980f613cc7d180171f361f8c080829905263ea47d2819705a24a6203dc4f31f46001c7da80031f5a005c7cd808309a2135c7d9807b0436003c7d880db0b7e02fc14682870b3a3ee47d2861f2a0e551c276407b80063eb400b8f9b09ae3ecc26880071f6a054c7ce8027005a01ec0c581971f3e3ea42e080b928ee0d0ca9040b98b82036c0ae913c80f718fc7d4828b09a201ec12184f51f7101ee00b8f9b09e63e8c03d8fa70c7e3ea40018fad09ae3ecc0038fb502a63e7403387e3010647e43e187bb0f4a20a48fd80b9041e084cc4d833f1f7250dc19983391f4a0b943b692350d7e0974acc420f89e63e8c0a98f9d0fc63d8c92381bb9f4a074417994711f4102e610b861b00fe06ea03dc63f1f52000c7d684d109e63e8c0038fb5041e02e47dc824308ba1df4afa807a8c7f005c7cd84d109e63e8c3f1810105a202e47dc824323c101ee00b8f9b0fc6019c8fc920723ea13cc7d1800300f63eb205cc20f09e63e8c0018fad002e3e6c03387e30c3e02e427ac0031f5a13cc7d1861f0d5e001c7da81531f3a009c01680830116023449b8fa51f5e115429f80dd304e1a3cb2d420f89e63e8c0018fad002e3e6c03387e3051a0a1c7dc8fa50c3e022c107950689db054c7ce80031f5a14ac29f95eb1f5d123622a8a4e801f009c016808301be086c06e844f1f61001e00384f31f45001e00b8f9b000e0b4427a8fa8800f000c7d6848d1f72187c27680171f36066426d87e30202001c007920289eb000c7d6848d1f72187c276856101063e9c19f89fd067113b60018fad002e3e6c080828705163e947d482d10d16286a246c243051a22e400b8f9b0fc606640018fad09b604043de41bba07e3d0a0a9c1531f7213cc7d180171f36064404480031f5a1f8c0808027005a020c14688b90376037407f8fb108723e9c6f991e11f6a0b44174d89b1f5106ee0a98fb9002e3e6c0c8808900063eb403387e3086a115c22e87c31f5e3ed4420834f09b60e720a9c2e901b6000c7d684f31f46187c00b8f9b03220404041828705163e947d481d50cd20bac168863f09a2135c8a181bb1f6a3ecc3f9821b0fba3ec4ac5815285d3000c7d684f31f46187c00b8f9b0202009c016808305d2037c10d800701ba3ec4168844f08963ea47d38fb51f5e0cfc96e929285d3005c7cd84f31f4606ec7d382d11f52000c7d684470322) (q (ReplayFast.packedGroup 6 0x9fe21c813b1e86086c0328fa7067e3ea441182d12b26481ca834247887204ec7a1821b00c601941418223045e3e847d38345067e3e7c7d4818d04423e944ab959323ea15da110c2870c8508760a58083012a4a1c7d18fb11f5a02dc7db813b1e861bbc7dc8283044608bc7d0821d05464b7c8b6421d816e3edc3778fb91f621bcc76c876b02763d0c1418223045e3e840f18fa504fe3ed421c821b00c65c648008faa83c70a1c7ba414b9f5a018c05b8fb701b6052c3b481e3043a087c93182b11f723ec437182211dda3e8a110c25d086a04ec7a18283044608bc7d082671f4a0754405421d83c610d403180b702763d0c1108fa325b23e7c07382471f620c647dc845d08ae08747da8faf23ea0234a43831fa9423ea218cc13b1e860a0c111822f1f423e9c133833f1f4a208c13f92410645091e09d8f4325b23e7c073843501b6035406780650006020c08c92a108963c4c7dc8fb51f5e063c04691f923ea523c47684d128a5088e09d8f430436517a10ec13b1e86046422b821d1f6108860f18769041f0a3c463827683c702dc03180db1f6e4cdc1568fb902763d0c37b8fb104361b8cc53843500ca083c7d181e31f423e9c1a2833f1f3e3ea40c6828f262e3e92107c13b1e8610d41418fa7068a0cfc7cf8fa9031a49047d784551f6a46f43b7885b11161afa0f1d269292d052e05b80db1f6e3b640a5957b02763d0c79782711f4208bc7d194a30449052e05b80631f5a3edc09d8f431db2078c7d8814b266e115c7d7927910821eac7fa804126663e820a5c4351f5a04ec7a1806303c63ec410d878b1eda3b647dc95271f46052c7d784551f6a09fca8f8fa4829710d47d6806302763d0c0f18fb104363db43c58fb92a4e3e8c05b8fb71db20f9422f938b0295078e05b8063086a036c06a80cf1f6e020c08c86f72542112c7dc82ad1f6a3ebc12e820f1f46078c7d08369117e3e92107c34f041e0e9441c91fb044a0a3c333420f8006020cc4941e3869e13920ddc2211f51018e0dd8fa3016e3edc031821f1f72187c7d681bb1f4602dc7db8063043e3ee414183bb077e0ed47d88fab03c6083a10fc6ef1bdd083e04180730f7204ec7a180431f62086c7d981bb1f4610f4107809501ba0a2c4ab925a841f3ec404187fb0b4e16bc18c406383763e8c05b8fb702763d0c04180630dde1bdc14f8fb91f620a0c30f8fad00e60efc1da8fb31f56010c0f187b901ba083c04a87fb068616bc7cf41e388b2114c7da8faf011a078a031c1bb1f4602dc7db813b1e86018c99b82ad1f7209e414582870c3e3eb41da8fab0086083e05b8fb702763d0c1dd8fb1043610f44ab80bd9e2202f2031c1bb1f46184c05b8fb702763d0c03280830536087c7d8821b041e3eb403983b51f56010c0318fa5011609ec0ea81e31f6a116406e8091006202547ce83af1f5e13c421b834d23923e6a0f1c3b51f5604ec7a19879100d018e05b8fb7076a01cc09d80030106099c3dc8063074e0ea40f19148841f02dc0dd8fa3043e3ec410d825d02763d0c00180830c3e10e41908fb91f6a088c7d2868d04ce3ebc7d0822f008201dc10787a084473ed410d813b1e860194045827b03aa52847d4819b2419087e7db81191f72187c90741bb8c261ff205bc0b70c2606ec238420f906e624c7c541bb816e009404186190c363ee47d680bf851a460a05bc13b1e8602dc0388fa3046625947d380b7017e01cc03886510c92034c041989b067e0ce4a7e82b0817f04ec7a180711f4608cc03780bf1f520a0410740b782763d0c05b8233046a57c47d140b784463ee4012813b010606ec05b8fa2837706ec012813b1e86000c041928707563eb44638fa1048e087a0ddc1bb08e1087e09d8f43008210d40018083273601dc7d787a108aa20dc7da9893074506ee1118fb9004a04ec04180b783761ee406e8fa5016e477c8e787a1027601fc7a141bb8506009409d8f430106036c21a831f2a5a3eb446a845908a63ec47da8faf0dca3ce410f8195033607547ce81bb1f510c7e09d8f430006020c123c141017d088e0128083051a03740418025002e3ec409d8f4308ae3ebc22d8fad24f221043d5821b04463e8cb83813b1e860104af8422382761b347a1422186863e7a09dc2210c2603dc09d422181ee08847d684ed1f6e088c7d1861b027708847d6813b1f7213b47db802511623e7c0368083002e0a341748fb101ba3ebc10d843908ba0d3c7da839f0b5a47d442b846b28c6090e02a9136844704ecc428fb8844304ec2bc41b180a6493209dc0f709da3edc09d86171f5a0ef47d886191f4600944588f9f01060edc1e08fab1f6616bc3fd8453250d04ee2768fb7036204ec7d883c904463e8c1108fa104622faa110c13b1f6206c47d6844709da3edc1e48fab06960e7c41f91b104463e8c141822101f20094036808304863e948ef8ed11f4e3e6c1688fa905160cfc06e84792b59088607c84ed1f6e01b404182212a0e08c47d28fa104871ee4143826708f20ab2111c7fd036213b43578649118e1abc27681b10c920a3c2768fb702763ec41e48fa103623eb42238fab06960e7c41c91fb01f200940418fa503a64a1c1448479055a0974270413b82763ecc0d88fad09da3edc372821b11623e7c1e68fab0426091c8fa8fb510ae1e44111413b863e24dc0d88fad09da3edc372821b088e) (ReplayFast.packedGroup 6 0x1c54389813502661d143a08245048e19bc176ce5d30223a62122c133048a19bc124c3011a090916099866f1bb504d63a283a91b8a04cc7408cef06120ad463241338e8a1c9409988d90e9a198c5e087250e9e141c5d94133954208f4392882110c20e9c5768249057a0c5c23885070926463c471961d1cfe233c46b8135026615ac2ec881905a60a0c180895125d60dbc09287c510061f6c122814f05d911c612483a98e8a0ea222fc10725c50ea61808cee84931d141d38aed10f6218412483a918ca371473b87110e2a094c10e966905f50ea64308249047a1c542838493231e0ea4636980f18490ea62838861074a21ec11e871506d2124c6e88da90ad648dc297836707ca4e02124c7450e821c5438983a9074a091c1248da88753091c6e243a7861233841d38309047a1d1438a8cef19a2141c249918f049233e42b583032c8e32b21d3c8610e8a0c246778ce1074b141cb5043699316094c35782f5061639fa1a0d9650d5e1ba2191cd2b06023262190c7090ed50c7e1b392ea863330441848c9884931a7c3a287410e264e8c9e38159049109fe1818cac848f4f841239838849365242d14247b16a5daa11ec7411635088e0d785a2843b1a84129869684370fd49a142098d5a61fa0ffc43b033622620f1c29928f506ee0788059223e02ba0a5cd8f1e1e0c4c18b8aac8277069cc634131851a1bc4157411b81d64d4a05cc05b3145020e37084570d2d018e073990080131a7c9c7400380c63e8c05c8f9b0012000c4638fa132fe65d2031cfa700120a047d4800f867e0b62004c009001e3eb405d80b91f36000c06f80c9018e030409d8f43010603fc07d8a1f1f623e7c7dc843b086e018c7da8faf1f460d747d3989b1f521934168863b1f6e18bc37783af077e449c7d9934f0b5e2a82031c00f1f5a10f47dc86410ff9003e05c8f9b027610e422384451f623ee40078fb48013046c0048fa300c602e47cd800301be031c09d8f4323aa08ac8d48fa1046a3edc07f80fb0c6e3ec47cf8fad02624e22004c00900c7046c7d3833f037602e47cd800301f63e7c0c580df0276018c7a14009823602e47cd800301be032406380c102763d0c032863b1f6e3e9c07f80fb067e3ec47cf818b037622648fc87a123ea47ac0a58fab001200148f08217119a0ed47d641bb8116022479f414b8006037c09d925b1e85046e05c8f9b0006037c09d8f4300ca3ea40cb814b1f460b44326823324c23edc08d8fa082973ea409d8f43118e3e84020800301723e6c07f8fb1032e037c032828f1f4a564c3d28a18827b031c8ea41378b82123208dc11b113247843d0800524b5046e00180b91f36037c09d8f43011600347d28137041245347d580bd8f4e47aa05bc5090a16380a031c06524b9000e05b8fb70006018c7d186370ff9018e05e8fb1000601cc041814b00c610f421b8fb91f5e0a3404a80dc80c7052c7d3800300e602dc7db808300c63ee4146821f29560372031c06302363e9413d80bd1f62086c09d8f4300ca06ec04591f9240e541c3e088090f8620a40ea813d05161b0412483171f5106ee08d8fa503aa3e9c03180b71f6e02ec411828b067e087c15882a91f721b8c12e880a8297046c7d281d504f604ec7a18fa7017a3ec410d800300c6019406d843508b2116c7da8fb9027a0d040cc8f9a827b022c3e187c11052202435e84e10dc6663a08dc13b1e86046c7d3822f1f4202f47d8821b000601cc03280830f7208840f1845908a6116c3718345067e3ed47d78fb91f3e3ea40468283031a44a208dc0bd1f62086c001807300c6020c7d3813d0f72046c21a845908a6116c7d08fb51f5e3ee40e8808d2a520a0c8d881bb248d04f67d380bd1f62086c001807300c602dc7db813b1e8601940418fa5011609ec8ef92072362052c09e80dd086a11643e08fb503770d04a888f9a827b025409e896682973e94045821b02763d0c032828d05163ee47d4882312e904f6314862f0d31046e05e8fb1000601cc05b8fb702763d0c04187b90442082422986e31f563ebc08cc04303fd02f605b8fb70776000e03180b71f6e3eb400181191f72046c1e38fab069604ec7a183c71f56010c223839f10821eac05e411b816e3edc00186f7023664347d1411b9f5a02dc7db80030dee0f1c7d5834b02323ee4223806302763d0c032839f023647d4775814b05623ea47cf828701ce04f20a5c0b700063edc37b813b1e86020c76c822f055617147d0411b888e47cc27281d51f420da47d2400382963eb403180b71f6e04ec7a180831f62086c21c80031f5e49e48fa885702363e9404987b9250e3e8c0dd83190dc61bbc2368fb928c60a0c1118209045e3e820ddc06f1f3604ec7a181bb24820a0418f41bb8316065c0dd411b9f5a018c09d8f431f62000c7d7821d02363e8c13d827f24823c647cd411b847a000c0a580b71f6e020c315811b0d3108760018faf1f5a3ec40a580b71f6e020c10e8fa305124ad4a80421d80c604ec7a19279107247ec05b8fb703aa09ec920821f1f4e3ee441184e10516495a001cfad1f6210e409d8f430436052c03180b71f6e01940018083012a4a1c7d1821d048e0c647d282b1043e3e9c1458fb91f52208cac991f5240e0e8c8a184d105a2514a18cc0832aa61ee2123c14b010602549438fa31f5a018c1238fb9051a03740378f9b243e)))) (q (q (ReplayFast.packedGroup 6 0x208c92b855324a202540f18965248e1a4a92bc55324a206842a385490e2e1a6414c81e30efa4c940e48338a4a3033c1fc85470a9244fc38b86989047154c07a806d0126208c1fc85470a9244fc38b878b0d22491e3508797245a5dba920c78131be1e0a91ec335214548d60be81850aa66292912d14f125948868c992891f15487e12989e2a42b1c5438c8646a423115ca8d520f87ea0022906c4650dd5482636196bea40f19cc7fa52058a164602901c6d3271d4806394865d0e9947de337954aa3e70e240a951ef88ae0ff28f4c6d7271d478eb1096a8a3c313fc1b184fc9b53126ca0d4d3f8d621932140cda50a1636a213ec28104fa41aa277c4ef1a7d477e3628ef4a3bb1a6c81f99870d21476e18b921aa39f0c5c8c551cd99e20c046e34db1860236c28e4c72d0e4e35ba759ca371d653eb60c48fac9d03179c7404ed981fa3b62725c6531c953fde0c48ff6a36f010c00351b1835e55ca008c0eb002112b607584aca3571cc4b6651a983464d428cfc6a927b13fd67fa91a09fdb035c7f65193887e4c328c6c4012a251b362ab86cc904701b4411518988724c728c1c2692eb10ba604a82e8994b0974652517f8ce2642a098c0ff026145be3529362a297179cca345e98bd264ea8a1c0e1324544b60659876a253112c9ba4fd789a63f5a4dfc69b137d3ed60188fb4a23f1a948c441cb8aae072a88ec54f27a5425634e933ca09b1d0ccb7503f8d3653427ddc0871f75059e0d28166a02f01b4c794ff5a2fe5fc27f6c32b2f5d3ee62ae968c9f6f140cac84fb5803a5da27d9c5512ed9027e04f95fa9f631a4434b845b2ba9123629f848c9f5f01748c64fad81c606da496c191125906ee13781ba9f57155c2e84fa98aaa148c2e44fa7871210a214ac29504553e961b6850b32b53e8e2d8852f08c20f947714fa1ac621d427cfc5d52fb6194cb2e862a9f3b159c9c94f9b8d4e4d9a7c7d4f70e264eea7bac5d50bba5e127b6c73724093d8e912955e90d3164c9af42978e7a5914a99954b052e52a226fc4930e56142c3a789d111b2235c470886110d2225c4a8915309be263c2d8804b0316049407587c9258d3d0e1f192e107c13cfe33a94d29e731abc5e84f338d623cbec7d96429e331564a1693e29a4334843a54f13a8c21d32787c55922dd3c2e24a91810a62047cbef4f038ab2553a776c55527893bae2ea97ca9db311440f14ed186da5a84b2e85f49d93155cb6148eb831e06344754ec59d6203742ca8ecc9d63164c9a04e9db1920fe406e8e958b223b9a740c6d3271e1a64350911c858b04541624e7b8bc239de1c493f49c971754b2193b52ac50a4e34b869105261b82716d4cd0dcd092635882489c07156c2634df38bbe5c226f8c0fb039937be27e810b307937b6358947f276a188a6c7c28f1a8308ac14a82f4991b09640f64c2b86521b4c8bd4c258a46503a5f5c5590ba10bae83582eb20d92e3e2ea862a909321243c14a4f86ce5cb251ac30514bd287e19488492e69054e34e815294370c046154a1989464f1a4fec8c511565f2a4d8c43908d925d60248373322e026a4b3c5d30df652fc349496584361c5c9d149578a12557a476c3011719238e1808b88919b2e3c68e48bf9a3e0c046f848b988724e22458c18b036d1bb6376876a91176374ca593cc8c6318c4c4248898e82162436ec6dd0efd216e1c4991890930d1cc6f8780907f0a5499748299b421d3a412c6792b7d06c613381b0904703d4a7a40b58a1a21c443988370fd20e7405d80b5036d16d622285ab09a60e742da850c901720e43d1839d016a496a404c2350be601f4aa08376900f112c1fe4007800e28823fdd2f7236e4b9a3fcc1050f8d1fde06c80c50dee123a3fac18100ae05fa3f9c05d00b2060a3f1c6a721291f5e362937e8fab61f469c47c18d2e09dc3dfc4572a391ea651b8ec48f2b057c915948503011e462c08ee68f171a7ca9d46cd8e1244ca35fc03704b60a4cacd468f87ea4cea345c67131d119a63538d408ccf1a8412982768c9b11943734643913a204c8c985f68c8333ec5ac8bfb2b8a33f231fc6c50f0118ee361898a8c6b1b2498d462b86da17d22e2c3ad2a6515e66468c7d08ca313a2bbd69b15e113d604a845528e913ce2b18e9489db39ec2b38e9a89cb3a74be88eb088e311c458c8af50a0a2c0a246c1a9257911c61d397e715d90e9e28595fc86d30c04557424fa21a1a4a124c6530baa54d211ec3871d9104ceca88a6f047a1c4c38a8745026609143a082470492093c1b442ed892e603a127d8b70aba24a428184c706fa0e3c5839883049e0bec17a8149244109263a28cef0e8a1c4c38a824502661c9438482ed11ae092418582f504a65bfa176c55d0e9e1d3428184c706120e346328e812ab2197c7424249848a08f488487250ee61abc3a2830913163192122d85f156d04d63e4812682671d143a087150e260bb4123989105da1c4c11e81350e2a1d140998741048e092412287110d3a594497542498492376a176c135026608f43a28715074e397474c96b30ad6463cb0e82ed28d10e9e1228135047a1c441d386ab0c120d9c9758aec874f04d4550823d0e2a0e9c8c797e9092611c4636856b2332591c6124471847a0e9cbf481350612124c8c788d910f633e42b5852f0f3e0ea61f286af27cd0e9e09a85072fd1091611e86512446) (q (ReplayFast.packedGroup 6 0x3fe60fc865721f93ede0aa98568a6b02b49c0818307ca14d27bbc55f2b4d3dce35680ad04ed3d6614881eb128e64aa154c2a91e7303c40c048f7a67623dc4df4e878a0e1d2a365c01b29fa46840d786cb0e821a6c2f3903f3176652427f9445054a63624edc69b0bce40fcca484ff07fa00dcb7449d180361a6c36286f92672367434893270e2218fa4e5d6ef2c91251e3898363256a4d0234cc5e70da61a624a0c74112c124ee129970f043924d64ed9838925324a417993a2925f117495d49298d3e0fd410d86950bce4c02492c54d0afe1c5c38885430d122452490c01b2585246e369898a922b15fc3bf4913891a1a42480c32f26b123de2f5969c9197154495b451dae6a1c4c2a69604892314248ad4381919619320ecc69f22424f1a039c6d329f501c6743818480df1a9489a406d8702380a014c4db24f1009e07d96088037006c01380290a3a515c2b098f10ca24c6c4a390ef2fae24d4799893a803700a400d802700e201bc0368901124223dc87790db00e6076426b8ff91eb207e411a892f0cf6400a0ecc027005243bc86d88f703b2006c038806d1eee54e482782350cf64242039c01b004e01cc038806d20963dcc0fc8235125e19ec84241d9a68e009a014c02709221584c8181d88037009c00d80290416244cbd581d89227009c014801b04164dc410249078ca6567a16ac6af1e2503561a58372804f009c47b40d1a17241dc30f90d280c7574c32685612f1500ae200852e804f0b7c03182d5004e1d9c3b489291226035401580d121da240448d89410a16157c2a9891507fa249424a89cb068e0c2c483910727ae236446b85d310c2206491b977106da436c497866f2ad5272e492892903660d6c483850b220e23644708861112e48dca5e85b8857f0afc46749878a124572486d0671f2a08bc8474027804e018c16a90ed03b1034603181d8804f009c0d98063125203444a0891b128e272c2b089870aca241c49284a31219272e39389d08eeb085c32d959481a32504489802700c60d1448d89290a16244c0d9807100da0b543ba8f6906861d443c189cb11c1009e489806312520344013801b03b25efc09682df1282246c4838fb71e72251cc829743221d1dd600d80290eea08127d3c6a10d252436039806f0a024f743a2890d0f3a24d279cd10711b221ec039806f02fe052491f89252456128c486879d233224d42b0956892931aa47d340639226018c151855900c601c4036801b00520b7c102982d0cf21bcc4a48f010ed51dd600d8029272254c2031c063120d034e2ac93f681871c8c2aa940880c70b7c061851b00e201bc49d89411242649c46c88df0f321dd403190db26c1018e43086650a42146c48981c91242246c039806f00da034c03185cd0cde155c81847758186250449d992711b21994290891b0a06244c2b085c10b761dd44a3955b06160d1a3bac86112260344013857f2e8624948879181023e05fa061c9411276030c98d9457128e1584b2b8f391269030e49d992711ae442446f87990e5a01cc038806f1242030c9c9891b2056124c805907721720b3c168901121b6136c3c98775219e174cc948946a72719942aa85d101a7118437540c392424e4c81587230aaa034c061940905594e4e489806f20160d0c8085031a05624bcb508914a0572484283891a9ecf1534a064ec78a9e4fe2291cec70a461c4cad84e159c2a40ac7b3822f20614e2e28f97b4a71310e41ce53878a560ff29bcc52b029d4dd635593669fff136c7ff4f3980e601bca2b95490ac23ce29b9c5091ec54dc63559416a6c702c492d51bba37624b29b0d4911ff94d6e0c781b6a6a7130cc385011a02201cc038991b05a2135c83b501180de404480284d721494046039807100de40429a8c73d0ebd4d1e28f852703b14046c8d9010a67b415c824861f20c14cde2ea978ea667124caa8531b8b0a515a98cc5e7262f1b4cb2d4f758bb63dd279cc07300e255acb4886511e714c462ea86530be925362aa894ca61b0714aec4a3f8d424f949f44a1f86525d4c50f464b8e321c5438d864b2a2e28fa983c3e522054b8e369842ca5bf0e249f94a3b8cf628ea306c67b0eb61c4430652dd8aba133a8abc7110e2614948ab52db98fe1e7460852d98bca076c305488b911663749bf52d5a9c231942838c5690a3142c5fb4063a1aa42f422290bd207a432c80780631f0920164028850a5a71d9437c52618122583a67bccf724c233e2963c3011841411682285af21e54af63bf833aa3db02248f652b58a7611541b152ad888e0e8a914c7d1105e0dd28e4c72b2391027621b840308d648a404e52998aaa133a882d10509994a4e25885b486ef12c40258376a00f134c80352918f021692946ce0b060a339a719c5070a162f02715ce2b305e38ca913c10b244e050a945c0fb06860aba944c67b252947a62f091e905253b663c185cb1db21722943c21d08ae4f0a942ceb71d16159c767527b8d4217b4128869283cb079409c416582ca12a408e5279a3124e749bb526f8126575a936c08924f549a626a892ca4c719fc1df912ea4c334342b58ceea4bb5c4475d52598cfa4fc292bc32905e9410692b90410b52410a92bc5ab208549460fb81f9180d491e02a839692cb128c27d4823a1b2479483d46858292208c03680f524ae259438586852a6d25960a4806d01ea) (ReplayFast.packedGroup 6 0x3272424c8492c1311ec196916c9ad31ca46b444ed89da1594b1a560786120c0c65756059ce2142c760520bad8e33920b2c2c302c9324e2ae93ec985b482c6164c0998120c0c1808bee981330241848c92a7db1d141d68517093637bc9f655fd9d2a128c87f96d4abf7360c2858d62984f06bc0d584f897ff309c657830317fd32960628c1d819245b25f9cc1d194a62fc5f9458183861602afac3ab0b3917163a285c49ad31cac3968d68abe31ab49b655eb85be4f8aaecd5d906126482af0cc9f060234c2aeccc03060632c2aebcea70ac63a3aaeacc17060634c2ad8cf0f251e6332ad4d23719fd569e37c83b10c91309e1808309184d2d765a1830916b95576085955cab3f0434a5353f3b30e4d543bf438387064fcaaa6c9e3261e1b641fe4b9d973a5532accc05900ba0612aa6d7572a992e761828b9d0cca197471753efa7de2bcaac8d22d0ba21224938558b8d3a63daabfc74f11b22184409964f059904460889870aa9b2d7c32c8b60973f00dcaa64b9d973a2e7aabdc6512a91478e35591e2aae7035cab5c0c505592e7632c8b9c91db23b45b0554d806a008c8d386ab2a9955a6144955381fe0ab2aa8c0c701b6123a719c4ff27cd2ec67198bb0aa9f194484a45818b021732127c22d049d5536012865126964f4c304554baa8260ea363c6c72a35322e64583091a3555261c69094aa8f1944adf4e0f9b6a14246dc40b7816e383c2838e06aa83661c37c442bac260164c84842aaa771c64a9d541587265054ca6553baf76182a7d9cfb30b455326a648afcaa730bfc1828caeaa6b0c14b7955338a122bfaa98cb130a162bbaa97c37d272554b62a6876aaa53159c8ad4ecb803e02ba5f4cbe91d95549e7448eb52852399292ec6c722d93a6692e8e989d972f8c32e8ecaaa43198c32e96f51a1d2fa632a866317d1547e0df855302b253b274ac4a31d29545e01b825aaa2b15dc32e865514a92d3e2439502966b2d3c180830916692d3e5a783031661544e06297b6aa2307140bf550788f2122c06e55038d361b0c37c53fba7f623baa80c36722a53976c0b8e5c97632ec42848bb297430c145ab4b6596ca0c145d054fda5861be2a7bc1a90a9153d60aa91c2a9cb64bc26454e18e4e15948ad54d19506141c5424ddb8602376a715c65f1c5552f622e828d01b9137e2b384de9c5752f471554cd962e14245804ed98b0a3b62a64c50715dd52fe68a8de9860237a2a5ec3052861528e2be83f90a85528622e93a88f3f159c284879ea93b3adc3328bd4a9230c2c4b3548f844a6312a46c1c90ab21c9c2e8846117c9520e129898b0542520aa44c1c92455521e4c594838daa1b5c192985501b940c62af90309b53409ca0545158a2a36a2a3ec4831f5551ee2ac81c927c60a8c8e281af034e205476481810fea501aa3cc2df1e3151de1fd8690a833154ca0c4f19839252b478c8f028a6b157c29a54758daa1b5c06e4f598d8a1a6c7ac863e92271b1434d87d70c7e46b438a871112260bdaa32c7d72575518e391855d28193d8e2848f62a8c31b1437c4f599eb223da76cced90efd516e2aa849d27fe633c2bf9684a8af1184c735453833e051a267c55d099e061402d9434a15f055c9d445978b2e0372856c52d24413f361a192409f9742bc7e6840308023f2a7e6d0ad080e3f32857cfcf21821014857544f92de4e9a36ec7430b2e1b72038c071030551163c197510f0128fe0af8a3ea87f3f5401e80e10f6950b60d58500a83703c415853f98b164f929fbc5930f094f9615393e49117413444553e5a2da4e84c0f53d986525cf4b9a51059e0644142c592a08a3b15fc28e51058ab242e200dc01b220949be00d926ea4c3006c93053d78036638250fc01b143d3b6600d8ed89f5f006c7d75241803649027d8c01b1f61478e00d91e29d3b006c74e4f1980363c62762c01b1d89212600d884892b7006c4ad44f5803613d24d1c01b13451a2e00d868a8c6b006c31a488b8036222a8f3c01b23cd02e600d80b8a733006c9cc40178036005a0f1c01b03c53fc600d8ff0a7ab006ca8143ef80360fba9e9c01b27a94f3e00d949ca79b006ccb54ecd80363b329e5c01b31d54f1600d96b4a76f006cc9c53b580364eda9d7c01b2ecd4ea600d985aa74f006cc6e5089803642229d0c01b27994e7600d98dea737006cbaa539780365d6a9cac01b31450c9600d8324a727006cc41537180364f3a93fc01b24fd4d8600d974a9f73006c7dc534b803653923dcc01b0f714d1e00d9476a683006ca22533b80365192993c01b28f94c6e00d93caa603006c9d7513f803644fa961c01b264d4ac600d92b0a543006c950516d803645b28a0c01b2281037600d80dca227006c8894039803600e2883c6c504a6441a95dc6c52786094c38c871126760bec246877ea2bb10048ad510791ee1dfa87ec559281943b649093c29ec7158c7b150db8afe4f1a85cc01b3065412e2c7904a8d1f1a9436283f50d1e1e2c0f58711052218fa434c01b0aa64ce4a06870910d218fc15398dca10b1b148d6877f0e261c442a29437137d2496362857f122a24948d68713137e50dcc6750678baa1cd4c11504bad76154c9a5868125d940c600d80ad2866522c9c090890305272e32f89caa0571c04315501186da4ff444888c32ba65ec432646fd86da3e9437d86fd299217d2801d6ef2c0d))) (q (q (ReplayFast.packedGroup 6 0x2e6437e8b949d0350aca138eea8dbf0cac36f4ddf8bce1b4c74099669b5f377c6d78de50dfa36fac05c2171ba914de3a086a10da614dc90154f98e821a84369920300e61e0422a832d0b3914de29b876aa2c7602c55b4eed8da6179c1d584551d02596a24cc49922c52ddebf38eec96e70a6c1a28b6da22617425b5cb6d16e62daca7c8b769d1b3a34734580b8a122acac00c69d045255ac96c57f1871a054abf7d80b14dd5fae623900318a9079e114828f03ce26fa5d9cbd517522eccbf5900287030e044a94fed9fda51babf4c47d100d57f63a283ad2bf95e2e369996500e65e8c126978aafcf611c7a1532f8d8a4cbc31f57df8d2e1a4436d946eafa355341ab930eaf7b201c37c578593a23d64bc297bb8e2226fabc5c58b0665459e0d087828f0f096c8b380d701b61b6c94887868d071a0cbc557b7b14a443c0d48784af6b0e3c76357b18d261a542f583fcaf5f165477343f787ee5e9636c8690af2715dca7f9530a65f4cbc3bf578f8eee5a7434856a98a525aa2bc6c6350d251afe49086bf007151de7de8093124251dc01c45378a6e1dfab87cf590e2262ac4df4e798b3a46b24a8c9511cf15a0e22e829288535c3c2144e0f8a5e440424a8e52907f1b4c3a08073107e1e026e2ce0f0a0e142c6e255b3ab665a0abc5d92b0f015e1634d86c50df262ac01b88069eb31b147ac877ea22b1a7c88a576f8d86179cbc1576d8abe0fd4c698e9caed748dc623576995ce2bdc37e8b1aaecf4deca0881ab05ed5d6e3c880dcaeb30bd47b28338ad17156c95b4e999d320c5c1898d909d33348c1888d36894f0dec34f83f308fa3b8a1fdc15f0aa6129c1fd85489ce72a7454d8aa7154a2a645518f9f1541373e06d968a8d7f1afc9c14d95818e032437047d59b9e1f5418b987d1b2928de74c8a369423284473951358d3e44d2b43c6531655575e2d285cea47327cc31a8fbc9d4f1d0c36c97ee9d2f48e475344e59d2e1392a16c7150e3606bca16538387e64d0a760d8950a893ace1fc93829d5b1ba47334e979d2e3a6432996872bad3a662768ead0ac63a4a74bca370ca63a6251bc4ed1d811ea651b87a91d66158c74b575788aa1dfa27dc4fb077e1402baad7650e99428e80490a305a241d2ba8c03731555d2ea8d8292a8bf08bca2f508f84660894847556b851e18c44f1518185160ab285fd1810c32186c85f5181a0e2185c83e408381061a4a7dec6930d2a02544904ec381c2039c7de425fa0923f1412f906a9d0b00fc01e800289e71aa49b644e589e63a14761856b09c913cebe884f309c9088e0d7822301b60cea375d7a50dd5381e1a391c5051655aa4fec9fd0c9934ae6fd836d1c0d34966928d2b1a5a1bf469144b7913a21842fa8701096d43a63539206a05740ac87442038a0e400a00dc203003514d68c09237023e14d2b9ec093011e09dab2ec66f2cb95ce686886f7218d5ca665b971586023642b3bd67719795c463559328ac9303a492d42afac9233742848ce0819b030406682aeae1f64241ed5709860a325ab83c367023e4b72b80c67910b55bfe562850b15955be6541850b151128d61838a34adeb2c54b79c46515c15ba60138f72a06719bc81956d7825604a49e956d5861229c2b27cce1200633422ccc559263d165e2cc8596a89f03acb9b4f5d81c23d7298fc7432c9d16062a685809db31d0c76c528b8652513a37ec50b0df946a6075931e837303ac0dc48b981ce22e28abc66f2f19171633785c4822312fc088406f890601ba404c67b22ad178e145928a819f032406740fd81fa46a21c1c5e307051f063e086928083010440447958aa61e529b4c44726d13fc60478ff0ad9b1984c7d4f5d80923d72442c19511094bf601f92fc852f19b414b4e9d89463a72799c6611e65046e0c7811aad8f1114cc453cf8a364f3ab61c0ef3285517e141945ea63f10e498f41b9831e06e2b5fc4552f254f3634e988a9c7b1a8471e40cf819e4f329dbd1d3276d4ebeba993aead6f0bfc53e56b59562141c55956b38d4e4daab54c47121a15a8602f8396ad3f1d141d6849b0a2e60f2b4dc331065e4ceab4bcce7060236fab48cb350cca5762b46c303061232c25a8d4932f8d2cde59b8b50ad0b07242ac986331994b1e9638bf7060632a2963c309258d54d6a9a97152de55a0e6f586551bc92e365c686631bc92b465689669860a2a3aa3cc52128f114d61b38534aa0b4604a0092c5247d3316a8296831989541617f9504aa732b341828a8a9c4338841828d049b3754e46cd8301198139e68c08e78accf6064589551f818a547ab2ec5c52f125e32159c26f0565594640a83c51e05593e28d8ed8ac97051c965819f068d53ae52c8663163d2ee673386631771356625194ea9aaf2d6c2858b548ad3355c2b48d589aaf142c2848d56a82b35fc2858d5e99331aa4a0a4c959932142c64a56498a16141c6774b799b0a198c5bc54eb875a1d14a755647889e114495e54ebb00253aa73ece7d096540d6395872d1acd40ce1d696210bbe5a7c2e24ff3a07640dc7de9033206a00a47f956458c92580c32383b1306d58eeb438e98a59b166496656359a0a142c671563186020c146cd45698a0e3592274c2830ad1058e0b184e90a8e1c6cc5a44e982c61522186c4e90619192e387864aac27195457e560fa09a222c062916c9cbb5acc72e4c9d8e5a) (ReplayFast.packedGroup 6 0x3c642818559039252b40a9874b11b21fd42b08815090e55cc88947f590f6218444e955b1ce23c2cb7586408f370e44192879a8f2b3c1c78a822f1dad1d1e3a4854d05be52b40e4951f27c60a2c8e287952456057cb3295a10fea4d822bdd4cf2a190c8e794876a828715ec1b381530646050c3a38be92a2a285a3a3d7651a922ec488c8c5929b64b520a1c1530af60c8c3a487472566547c2a9814305be11c4c3885291e4a402cbca815f30e60e5c923802100b63e04114952b1fa228bc83b834301c255f48524c79862e556a191c57b02a64acc19198712ca26334c139498942f285c8c743238e92054c95982df30e231e40e4922b064531e60a992b30e9261c416f948928f52f3e32880250d364974b584bb7861253422bdc1530af61d245f383672eca357c3a688d9113a2edc63c8d48976f15ec3a481531abe2f9c33f92b306ce0b7cc38979321a20f342a9979502be2cd43fe982c942f23644308a170caa198c5e79237176d285ebdd865d1cca48dc750457b8af60d9c0a98d77142e2fa4a8a8cee942f5d9450b8d489aef054c6afd2b330e2146cad84c7998b254fc2fe920b03f207ec5a24c59ac6a0c2462c8c7899df463c46c886119de19543318d4f968a0c245af4d49aeca1d2c46c889d10c233bca9f93fd2e0a3392677d6ed246e5fda2bdc69b02a615ec1b3976519de3524a8a8a17aa62285c2bb4d4992de1d2416f84a3256654dc74a8ca50e123c940a083c507960ecc8a0850099df054c9599871094654dc9ee96bf307115ee243854d0af5310e2ac9371260242e204ec0e50139305e17f8cb694031abc50046c78bc21a7434b86c713c52e9e4a38690970f1c5cb6b9848904b183c1e7860a8f83157400f812b00e11e6ec5285699d963f7a233c301072b0c24531439183921564a76438587f21a420b6d743143e05b4b5243238392381a0a9c15306371a749b341538636551c390869d2b7e474c0a985e106ce034c4ea8391056a1f044128323070a0e5428184670ad10e563a88da5170d0e166af94150f3635da191d5e1070a488c46c8861072a102419143959a9235346a7850b246d0e4618d8c0930f2054c4ea83952fa209648e9832907220dfc9cd4b818bc238cc98b43958636054c1b380d3104a0e54aa383852a8e488c46b91090636054c06989d5104a0e542f091d30d3a2e9c8fb839106fe4e6c185947f2ab635f42b28d74872b327c1848c16870b57ec6c18d5508121d4218dc15306ce0e1415a80d306361cb4aa3874d104a0e54476830117012e8e12c9396870b0c6c1c28b34970f236443098c330fa1024ad4438593aa551c396882501a61d340a983670bc2474c18d8ba7070a2e1cb068309072b2d845a9840916b50e162ae8395070a4e4c01c84c302b65e525c3c8d910c22e8c5c3982b061210245a04b8791b22184c61840916c12e065c3840917012756390869d2a6d1ef68a98dca8adb0f1cb31431bafe20c6a252c6dd2f050c6ec458c43104a33bc75498910d5617840a987c1056a474cadf93ef06360c0428187211b8a119e9a583b509490c6e180872d295e235c40c910911be1e640a983670bc2474c15b95470502371420491f7269613446e889d51bc25d2c6ee8101086a085cb2195952e560b5c2b6831b08ce1ef2c48d5470e5a1d2cc45882518863aa40a98367056a33bcc488da58602236443098930812369c91b8da4b127374491b8db8b1231cb43a588d910c20d9c1808dd7246e36fac45d711188562261808dc4b1073a542a98eb3275161fe1808c22aed71d0403144778afe11da621c82501a6054c1b3869d19de551c390976b2a6e310abb5c3092c19310e396874b06122364430987f31061024bb58c42b107317491b8c72b0ff622462b55a9ab52339aadccbf50606329a67cc2df1c0d33be0a983670d3a1cb4aa3872130a233bc412936719ce332c6708409295d33be34e872130a2054c2f091d32b7e551c4128cf90a06142c2838d0919de47dc1da8d0730fe3434adc84a526961f045d3827f84fe2ff2c3fc72d0d623c4a67cc4ab104a1a74390985102a60d9c39695470e96236443092372a6e33fcc3e8cf90813237c3cc88d9109a1022bbdc58f2ef5222644486d30e82480c48a951ab0fb332c91b8cceb0c31b144f156958652244a252c4a50e866184b4a556b835203725d3c2c12ad52e8e5d19237174d102620483a90c9938ce3178e32aad756fcab58c8c99131e746445879904a0aaac3bc54d0a89414e34d86c30ce65ac27bccf7920a5619e3ce8c0ab0c7391cc16585d80661a4cc0e825a9ce339c4735985d1779617e36198bb207e0a3c27f864897db198c32f8becb0bb5714630577f8cf25dfabd0c0c52f411f0612887c09a431cac6904c598a163162c2dc5e70da6659ac23d22d07c15fbebf78a76b07b01cc95a8698b06f474cc07574d818a5d32c19c05522726472c17c5293075608e228844f0f09293652c84651499607e328914b17b960661f880dcb02f2ce45a3864d16815eee5da92371799441e12997bb220d60461f292f4b01f1b6c36c80dcaf07165c7664477902a1224243847725161e1436d82ac856701641594eed8e821b4c03987811dda657a71fce5f200638faafacf6d1dd60c2c357937e96d72dac5ba545d8b121c448c1943500465172322c74129f65e0c3c08645035e57d25cdcb9b1726)) (q (ReplayFast.packedGroup 6 0x2d0c4ce836896870c74173815306022ae259dd4ad0ab2528cbad431d828652b4c29870f0e160c724ced22311b20d041808ab092fb488c46c8341311d0e1610e928707f90d0644e8bce85db2fb417642e785ce2a4a18ec2a10cce4a1c7f88a1685cf050c0a9874905ce0a8ca1842e786821d1c0a1831d12fa2ce4668899d2446236443d833d070a332c65384df199a620c667923f0aca0b9caad497d82861a841a08747063a4d9c4be4b398e462cc62ae9408942f094c49d82f931f2115c857497da446237c3cc84b712f34834544434182861d1cc29870b0e1e1a8415094ad2446237c3cc8749053621bc4bc869301061abc1a08337193e0c5c65849798ab207241348181243257aa437c6a104a64f0c7b2947501051d1e15181428baf1abcc7c4385a446237c3cc872704a60e14129922311be1e6439384b71e260d0490686b11a0d12de68486fd19cd0e1666b83411e261ac466a431d82a62a2a131c36d1b42400a0dcccd506da33920a1c1530286098c0dc42ed9d9e19945f1426384c60c7432882ed070a617a176c74905d90c763a48651169e0bb6184943084c71944131985f169e0e12131c2630cbe610a131cb430cca320a0dcc1b904c6050c1768b4b063a0c245a98b5b166a518c6498b6116ae12dc232898716b10c765a08b39166a324ca3184b7167a2d1c59f850908ca5382176c15304c606e418e872305da49442eb972717660c2446f8cdb0f3248342ae940d1a3d175e63f8c1b18a2301c396874d11b22384a31864331de225c647811f06ce4b7476385030a2e31acae942ed84c606e417683091502488c18488df0f322a249068531a8c62a3a176c15304c606e418e922311b21c9c1768bf518920c040fc864331de4abc60f811f06ce1c047639849188e1c6cc6042ed82a6050c13181b9063a488c46b910905da14c46048c930bae0c0453145d797f2476c5f8453182a6050c13181b9063a488c17688e1112e1d24a3182df19265fbc25b97610b36574c82e81f9180512de2ae849d2a3e057c76042eda4462364409889d100a2ff460885fd2cda621c1b3811f25ba3b1cc24851718da1c6c1768c64863b5c3418e8a1718950c7691188df0f3229c4bf2920d0612518c68841b984c6054c0dc8b4b24462d7446c8b3106122d4c5ad86fd16a906e6131815303725c3418e97fd10de1bf4b93431d98fe314437e8c608373054c1318143067a1c9c25b831d061207dc88d85d30a62334466595b90372335cbce92330d5e0844cb384df199914c618487272446236418188df0f3222743a38ce1195206e49068ce6837319cc34d81b930bd0c760a9922311b2238444b889d0e4e1d2418e81b305be3bcc533874718ae2fdc4a981f918ba19cc82f431da4462364470889710f6218444e8727063a1d1c5fa8c4912f625e418081f9255e142c60f86430bae176408f8123024248ac00c8c470fc2541218ed22311ae442446c887b113a1c9c62b8bf7181a25fc4be830103f24abc61086430bfa1c042eb85d9023e012c9158c550aca636c298831d2eed1d1e7d2836d100a17f225bd53114e2285cb0383091a0a338cbcf8d11207e1a6c1f281b910fa5bb2131c26302a61d1c5a5922311b221842ac8b5d16620c245aa8b532dde0e941b68503096e52341648bb09663227459c8b3116762f3e1b6902a84c71d1c0a982632e1a29e45e797fd29b60db45734bcf9142237c5d9c74d061257da131c2630285285e1848cd284c707243a482df068e3c6418585032c3a39fc2b086af102a121cab496028287054c3a4814304c6518c5f34851968619545a242638286214450b87231696488c46f855d0f32098c1848b5316b648345d8d40d16c1098ea318262942f054c50b81432446237c456872302a61d2416f8b6b0aba2f3c5d881f717652f3e3a481f91767417ca06867e976330045f78eeb0d6250346014b6badaa2a2a50bd70d24a2485c64548518e9251e40a147478e9251e2320c2953059050e0a981432a422d7432a8d4e82871d1cbb281530286446462c8851100a19042858d5706122cea428c5fd2856482cb02922311b20c2432184b118b5190640281f703f221420a1c7472eca054c3a588df0f32050c5d98b4b142e054c3a397650e9623640a18bb316d62d2c470889711ae442444e8749070a0b7c32098db27665002320d7ff0c81285e131830916c22d7c69f8b5284c72d1c5a286b1302d06e60af96992a6e158438796328287054c3a381430e9206e450b83850cfe1ff41314a17aeca1d2c46c889d1ce23524b86836d142d06e60a9874702861d243fe81b90cfe098eba3949305be42cc868905f305a432c29498d1078213447ea90bd04c649e20dcc74702a61ff4bb287490dc60e146a482df179e2fa482f982d17620f4c0d981b897d31b8c3fe81530e96237c3ff86f70dde0f5c1df81b903660d0c7bc8bb1046e418482b876f0c3e456471f8eb497631d2c470889711b222744029401176106e619e8153068e0c2cb0e8be920b240a40dc980923792fa63a588d72212236444e88051826636c5d8c64117625bb25e7d05b20ee5ce45178c1331a2085c7e88263080e31321c2c69b0aa64c941c24bb186125faa1c2c2a72a3e54dc8b686350e160e1250bd2512856393a3a3d76502a61d243a382df039215649f18a1717ce2f3c24381af0b99285e9f1828b0616) (ReplayFast.packedGroup 6 0x49eca3b427598d617bc07981ef18361d4446c8643023e633413a9367190703cc2f78c1b039215641378e3698d703cc2f781c90ab2566410581dd03c200dca5681ef183657dc3a6921711b222743509853018649ec2fe869705421c340dc845728ea1e441fe4a07ac3e2ada49dc5ef060236ba2fbd22311ae442446c889d0682281c3508b4304a607bc15095e30bee259c72f830b13166154a3a487da446235c884856910fa38e42eb99368ad3057c2a98935302615a417c930d0e36095c27a93e090fb094c49d82f907ca057c43e8ada98cb094cc7c82f90d5e057cc9b8e5898b33904b778e6098af2d2c46f4c0d981a4e6a2b4c15f0aa60bdc16197be87230e442b4910e98970a8c610c5ef1837081c0794c118d3e603c7784b5596aa659a5f7d961051e452a055d4130a422fba052c69f04a6199c05580a51012023c9b093af1eca5a6cc0783f10d29050e12986671012023c0559361275e373c0a14c0d84b24eba322c6d30bce1912604c6c529bd2fe6356855729761dac387870b17f1301e2f38c038da665841d6828f2cb530061858940838730040e1834327c9300676484830aae2ff6c72858922d92806c9b8a0129cd2fe69df8bf7a50e2fc6150832497df0fd434f849d26420e1c88e93a303523eca5f6c78b278e1abcc404be984a6262c36b9758979f446c3968aaa976f159cae946dfa236559439695fa8c831a6c36296b08a6f1b7c03986d30a6e246c32094f8976719ccc2f48e38582238a5d3c717174d2ec66b393b11af52e263328b8897231b1493b42038e56080a5b0c52b09fd2d6e48d978a96ab0a3ccb24b4fb01e4f0a5a5c79924192cd634d80d705225e32526c651139528ee6868ceb0dfa336a4edd64309a6558a2bec54d2a5a53c42c085cd0e1e0cec2be933a92a333940dc8fa092532edcc20427fb10e09fa476c6571dd5238e2f68c8c89d31a7427443f78bd60fda45ac6732edd21a6391968a901317ac9c1406d893e01b23cdc80914751dee36189da8d971954c7146c1a95a441234cc9292bb51a0e0c891ec89d3036c8f4431d8e623e720f5c561208106ee2fc81ba828703c47f840f3828603cc18e832911da050c18e832d01e607aca7d86a11f1a65249d441eb8286054c5a580f3063a0ca4274946d067e0cac19681eb0e9219fc14a899720be41ec81e8683275114f629e81808d0710d486c828304ba1db4350868308aa4a8422c86952196479413480eb0d823f5445a80472ae91a0e21a90d9050601a43b690d51b3a063c27f844b23ca432c49b86c101d652d229ec185021a6292274c143063a0cac07985530d420a843b594a50e123b1223bc71330d10c7607987490286054c15081eb16860c744cb980f037e580218ec6a105360a84471878126fe1e1438487110e8254dc34886930cfe13fc246993108aa13d4134817d091e39141ee40f382a6050c07981eb0e921b4c36d831d065213a218ec7490db60ab40e2960083ef1e04ab997470e126144bd440f383ee07ac0a1874908ee0cac19480f30a7a0b7c18e86411dd90c760a98749063919062f38ddf32ce655cb4e453d8e92054c0a181eb03ee11dc194832b00e613a616f831d966a469418e40f3865225bc1968fdf01e620542c480f10f3503ce07994070722007cc5244778f024dfc3c295732e8e1c242ce97411fbe5174c2842e78a523c920fbc1431dea054c5a585532a3e07ac3a4847703ee0cac194896f05be0b9c3bd85931d8a524c0e295ab01e2060429e848d09d219fc18e905f2196293440244e9a4061a643b28682863b19fc32042e783ee050c77a92cb0e920b7c0a98b4b03d6154c039877f0cfe0a54389907b21b2403c86a8543321242f48f284db15fd07de3a4814302a62d2c0f58ef50f021e143a089dd0cfe1ff416f991f215230220f5c2a302861b1418e86e302a6050c5a59339139621a434d9367169e0c2c196832b06521b2c14a82a7067e51b437b916d111607ac3bf8b550e12047c98a876b02f613a459a8d6912a207e40fb82e689d341848148fc11ff6412482c905d01d6021c03384e892a335a472e874b11b2235c430881912a107ae34d88f708aa07aa5aac3290d3621a43bf87090e225c3c4df985d0042520491a49519cba2544a938d5b1eda36ea5a7c69b10d21e048d689130e225e3cba888f6863b050ca568559281a0c74384960896971d2432889cb17ce607c3a086d30bce0a3c3c0983d0d261d948eb49cb93a21b1434d82a3053e0a9c37c91e7065a1e048d687150e124ac42ca8e4d2f0912de25b8cd6933b161403948e3932e238a476c32d0db2265c9d448e38f0a16242c593a8917f0ca4c7c474788ca2f921b4c5890b1645b218ed3f923590b9e5f78bf118022fe45fb82bd0baa141c999414382860c74173865f0cc62d0c15188ec85cf054c0a1831d05ce2d0c15188e30cca491218ec3690e8e0b9c18e814316862ce4c5e83011bc21bf46e1431d8e8e0da4173814301860c74c2982a3117e0c046d98b911b8607e44e5850705921bfa3a3c36905ce050c0a98b431bd10da60a18b39169626743a382e7169e0da491188df0f3223641a0897d241a5a5a5a7cb4b133a1d1c17381531bb62d3c1808daa969f488c46f8799241a49125a5cb4302852d1e28495d29687199c150808f014e285c19292870e3224840ad93e8933b050c06182e7063a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bf478088050656028c8b580ff232e563c2bec10d30e10cae2af83210ed60cfc194832d06564a2c156935f2c8e11547918ee30b5e0f2c79245378d3e01ca140c329065a0a040518c1125150a062af82812b1d04b619087830f0206a414692a1221e14fc217409f80e604b4191809e867719fc79443238abe531c0df829b275249fc1f8820884ff17dc7d7412d80e6027c096870b30ad04b6039809f054602b42af8181012217bc09681a724320a847b9829b238a566410581df10dd04b6039809f015a157c0c08091142e01cc04f8749039604b450383012df109d61e583d1291504b6a1980ad0abe0604086825d067a38dcc38812d00a20b7c7b982a12702522c01d828f049a479c0c3827507a2511a13ad03d26263f5204fc0730abe17bc34f827504fe027ca63857d0e920b7c0e281bf0d3e157c19d867f0645027e039869f0abe15f4039869f013e4c8ca604163ab36510c12c8038813f09fc3a481cb04ea01cc34f855f0bde0b7cab981630cfe0cec051916b013e563c0ad812c867751d41f74163840e417c402903d02c61a7c19d90d50b5a432cc57927e84ff01cc34f855f0a6e09fc2bec70b0ed515a6c4482ae8a6f09d43a48cf8896f0fd4c1c44858e923bcc18496f887df1a7ca21869104ae606219dc69f0b42484c77841638abe0fd43c595db02be058c497427f838a06fc0d98749039601cc1f7833b0ea2238444b8485185a09fca00987f17f512163a888e1112e0c241818cad196a500465543ef8f16086c93781d88677281c1818ef28503060408698710862443a13ac07304ea098e34f916913e6098c1938c1d064e27cc34f83250c6a3bc2131c55f281a1c3c17b82a702ae098a13ac0730d3e45a44f98ca504ea0a7c14084f5273a1a42140c0730e921a7c8b482750502580213ac0730d3e45a44f98ca50bde072c103855f281a0fbc13a8b35067606fc9218f271dfa3c0424288050b5a3c8a242c69f0de2105c34842638d3e45a44f9826287df01cc34f916913e632942af8275166a589419d427580e61a7c8b489f3194a07dc0df82638c6a3bc48b641f78e9258020e5c0730abe0724131827503ee02b43668181039606a41f78bf91fbd07dea56855f0d3e4adc890870921b6072c2c4858b03ee028c2429197319a5a14c3841f7a516603c0fb41cba95a20540e584751d9909d60398749096e09d21f7c1c90abe02b40c081a9295a0fba25bc55f015a07240c09685224652b45fc84b703520fbc88744b7a78e6294af5427580e609d4281847d1e1d09d613a875111b20c2443d886104c60724039855f0e921a7c89085373062158425b95ea85230b7c7944275abee1d2c46c887b10c2098c0e480730abe1d2434f82752242158429b95eb06160a4229bc1c919f112de18586992ab631847858c768523556c34c8ceb1e16340a140c1af06760a4414c944284eb60c40394263a95a0724039855f0bde120ca3e8ec90a060a8c5fe875111b20724a3e85030d4a45a476484830abe1d2495b981d0e1e06e4c5a8561295a07243a482df27c645b4153830b0afa65243fa41b985be51ea039c5ef18362ce42f78c1b01e607bc2fb8275096e01cc0dc85370602098c140453786525d4c150829b04ce495cae682f90e2a06a42cb815f27b1098e62585ef183603cc0f785f704ea12dc03981b9099a03cc0f78301242e17bc6d78d251b8a1bfc39684d10592519c29b836d1b7906e62818c95055e485c396920b223658a436e85d307fa08746ef407384ea17bc07981ef18361d4446c889d00e60c04a1581b9155e246c57041b984ea312c3a888d901e607bc039889d28560c04470889711be1e6443084b70bde306c13181b9099b0ca4136d753142d06e649d8dbd2ed636e2039c2750ea2236444e80f303de12dc2f78c1b037250ac350828f04a209b44a8820b0a6e01ccc2d920300ba1d9c2468182896f17bc60d80f3190609c49b3436385361b020dcc5fd28561a84cb081b884eb03cc0f782750a0612dc1b184cd0df61d3446c86432e0e63ba266d11b0e4e2f3a1b1c4b701e607bc13a83630602485c2f785f7183613342e986a10e9211c4503857727860e149ee856926460a8489f44cdac161b7a1b1c2750a0617bc0798c1b189615640e49599041607847818f0f089e0d8c893927a896f09d428180f303de17bc60d95f70e9a236444e85fd06ce12dc2ae80c3098e126cbae44b781e607bcafb874d11b222742fe911b0ba6485c13a85030bde306c0dc96f906c71a842fb855903923c3cc2995990e1a082c0ee85e905421a5c59d97e884eb17bc07985f72b8607bc60d875111b2227425b8643023e55942fe85d306ce09d42ae8ec7099a1a841c2807104da1a5c349845706c517de01b962a84eb03cc0f78c4b04ea1d4425b830111ae44242f78c1b0bee2b74ab286a12ed22abc129949110f917de07981ef0ea2236446b910911be1e6443085ef1836098cab285d30bee483450796971cea4a1c5f88c648bef1d4446c886104c6398c4be85f718b112de0798c4b04ea17bc60d84b703de1d4446c889d0bfa0d9c2f795c3150215743a888e1112e237c3cc973115122a3cae9895319ed12de13a95f71476593c07981ef189612dc2f78c1b0ea2236435095650ba61c0443d88d722122804470889711be1e64ae18a871502254e2a986a112a619340d986af2b32) (q (ReplayFast.packedGroup 6 0x496a0efc6a3265105865248301148d043e84a83c50762112ca8d8ca902c25af404a909506ae058408790952b7e01842f081df26c205920efc7212f4e1c720b2c1df0589043e84a81612b7e112ca8d85e11302043c65a939902ca51c46584cb5ab7e0774658c6f113c5043e2f08721021d058624586a30bc24254adf844b2a3632a404a816103ba5e343898ee682c3112ca8d809527320584b1686f1315905860b0981d2a0d32a684a97192989329635191ad0d8a115433c90950df2546c2ca93b6993f17849fa410d80d6023421f91f880a306140c0810d00a132562a695d6991b06ac98a4c8b9efa3e0c2968f6099071ea40398b7698ef3aac6bc821717a52dde5bb963b1d1d0f76aa083dc98d711e434c4c5998b22742632c20703ba19e4bdc909498b31a6c34697bc98971424b494c438652285a2c1c5832c8531069f48719043913a698784e928dd1376249872f0ace14148d585870ee223bc47888f510c221b444b942909ba16cc02588dd073648a2616c6a92c2d308669983011941306660c83091941189632b85d50c49307613382069823101c8958212980b031c062833297fb236446b887b221228025fcc73f0ec1043e087945097e310dc20091f097db022ca6a4bcf8f9e20dc26d8445316256025bfc04324b665dc073902e96ef58ec74b4b69828a051c00f80c5226d104e209983e96bf3dac26b8f569437035c50d4b3596362a841898aca86bf0d7c9f94a3b89b63e5250dc0c50561283e2d58afa93b72da45bf49bf81b649f24becdf101ae254a4b7d50d07f9254e07d82b092a30a2c8bd493b852a62148bd492f80ca01ac7bd49298892111c85d491388a21b82480c52116ed21f6c6a8a768c9f2354327486fa0e2111483c48518a063c6423848158a0a1b7a404d98727cd183e1c68b870c111796c4b910d22f5080635585e50402183a402c56122bd1fd63978dec8f831c7cc2b477d87ea4f3237fd909223910ae3579156870719e4390847f2ca60e24b808e7707064e9438b871127a6405c21546fb86ce4252379c5e10f151b7e2b386dd8b62508cb2146cd83b6093a360c6f30cfd168624385a08d331a6c31a86f88d1f1a6c9b545a18b422532323c67d0eb917ee34f976c894f129c52281f914bd17a6358958287e30fc477145c982565ed22d0c95b3005165e68e86531a3116262c48c05060632ca2c4c3091435161e9fd91aa8b0747fc98845779a1633d467444b78a9e127476044a783f65f32242d9111512574c54043f3a8ea510a1f7c69b2f190e2e7de869708ae078a1bdd98101a90ce605387c085a30244049808f294e09da154c8a911de276a131d52f276901c61318fb700e1098e038847f00e217bc13186510caa198ca818b5f06122142131c07100e61a7c3a485ef04c652cc16d820707de6144387870b1dc26574c0e82a92ece5d64777828f1e120ce478d82d118262d340fd8b328673373c19c98b513450aa634f98510e166074387855f064252ccc108c4308f626fc3dc83cb232d098e039807104c60fbc7da869f07160aa4606983528910aa634f83f306f63b8a131c69f0abe470cc5382630b6e0c84489870b26ba26fc48094370551098e347944b0fae39e2038c0730bde098c038847d0a6e4c2434f820902c60fc4ae1892126d602b434f855f1c6e62bc98d407190d2098c23e807082c7157c054961480e3098c24281c7038201c4a5d892902c6179ca3a9967051e510a242c26300e2140c7d5416384c601c449485030abe52ec2cc869f0716129c0b185c88717157c05495f882c7098c03889290b0e160c03994bb02c60fba038c073096e01c475c985680e301cc25b8537261202b4131855f0bde15dc2e385c110d2448cae1948b041251449e3838b07e212140384577815a157c2908e36896f01cc1554163a6c2058c0ad941082c724840b192e918190b76b41869084c701cc3a485ef1c5601cc3a485ef04c614dc0f782dd096e5bfc18296f8896f140c990823d2eba5c8ca6642dd815a0b742bb83f5086212dc10445778a6e570c056869f0abe4d9c71b9451030601c40ab8df08a6f02b434f855f2dd23dcca198181049a0944b20810d0562530ca858432896f0f141e390d0890b094c4049327275d098e434807304c612045f9426380e61d24242875111c2225c46c887b05ba1a7c1f78cbf2d5e4ff41b384b72dc212547d1856504c6310225bc3093019120634f855f2c3612da1f7c07317e5098e34f90ab0e1e1c2c7948f25316e60841e58263301e0fba191c36d0bf6589a140c4a317d9098e24091968373193c1df864680e701cc151832280e7308403982810ca21d241918c0904c606e2191c0730bde197ca75428180e6198c32f828105462962140c55f00e6198c32a87490bde0a04b89940d040e0b7c78085f31e3a0c8c79292090aed0c8e1e6852907660f1476a84d11e3e368c79141cb8abe1a7c19093671f9a072a140c0730cc6197c3a485ef305650c20e5d74312de1a7c1a391690501027e8e2834680e7027c4348072813f01cc04f81cb064604b62af86ad294a0c84899870f0a6e45a489180ad28660604086812d314a1e2c3be93c68a6f0ca4c10973529421e020e5c09f00e6157c3a481cb037e0714a6382df0a6e45a41908c1127ad0cae22c845b0f09072e2f78207013e07dc0e580730abe0cfc29b876b1e52) (ReplayFast.packedGroup 6 0x2bf4581866303c9380e371802520e203b406e863504f241f485f84473315234e26887a989ae134c7fe955d20f1156e1e48f7100da03b41d89071098641dc26284ab20e60dc483c844f082b10542474421a9ee62ca20acf0926690dc61a784d30b6a39e4738902c80db398c1b8907108421134036855b01da41bc701940f0e261c5c24d875f077a0ebc1dd8f712ca641ecb228025082a454496487a8882b010c389875f09361c6c38b83ff09563ff473a902d1e22234c3d18415105e41cc1a683729ceb03b47f581e30f5341e43c187a900e22dda1b8ce6320ee0ffc2558e75205a0e1c8378e03281e0d2c24d85b520f211cc2ce8187035206b480e8ffd020e135c09c87d10fb220bc43b837100e2143a755c92d203939d67318e75084310849b64e9789ae39e694b91429ceb41dc8378e03281e126c7f581692b8e41e480e8ffd09aa48947eb4e6387fe12ac1e984c31ee241bc0218e63077241c406a88350f56450c738c1751f89398e83783d31ee2398c8164e6595fe584c58148d388e641dc2ad83ff09563c240218f110f421e8c3e7882f01aa0dcc8388015069a0eecbe288d320e6591426a868d20f265842cd4e6381ce010c1dc925b20e21e8c41780d49cc30c04a264e5fb0e241ba72cd22d2059109e784876b00b6109ca1a47bfa0e23e2c1d190730f7e42fa727c0ed0485390620190ac9c7f57fc3c187430a5138e61468457255509fea4f827e9bdb042c9a9409d84ba02726dcc0e532f6026a6d7d5e51ff925d621e843b20fa4e7483c457581da44da10ac40712e90546076933f079a41bc929907907a60f0483a886f01d616b46f080efa5523f12076cdb902a241e407d902d01fe41d42d6843b01be03b423588550f5e026c023803d20924a947b840ed81fe41d4203906f01da03fc83a80c907fe100ca8d907281db14ac2ba80ed1f8a03fc83a815120f210ec10a80df018a16b40c780ef1ffa37848378daf0ae622343f681b69b5f054483c84db09aa36bc8384de1880e5fd497c4b7f80d641c2076c215018a03b4077c115028103b607f907502a241e4077902d0b5a03b406f8ffd11621fa43d28de082a303fc83a8ded02a241bc07b8f7116fe1e8c3d792f91b7138ce1e090709c57053c6e2c1071ff905460a88dc49bbb100c1ab907282a337b481680ff20ea01d46ee8ffd0316054483b85af1bc21e9c3f595ee9c0f135c45c4df19fee40720a8cded205a01d41d9907101e205426f6c0c10192031c9a34de19ee2450c6dc4ddd842a04549a2488789c6221c8384215842a36e2673c4f1262914ee21b9072842b03040648215018e14ec6ee4c119e121daa29dc0f71ee200f429d9077042a03fc83a85af1e221e8c3d387af0fd63eb480e8de120de30441ff840319cd378607b8f71007a3c443d187af01fe4be483a4ddf876e41c229dc0f701e214ec83882150192031c06081511bbb4d1c8164dd189a246220a8cfc51ee200f407f90750872037c6ed88870f621f7c3f48857269a41bc0a8846b1f5a0ffc2018dbda03a339ec9a907282a303fc83a80df0b4e5d342958c11080641cc29f901d031206d417f81509823037c04d488789a2139c45c8ffc8a7736e478480c9042a0efc83d83b320de138c07f907501be101c07b8f71110e18e483e853b32125f148398777141a1b8c8934639887a339a29dd06f01fe41d42038097042a037c78486390a7641cc21b846b0b4e1b4ca89453b8a764ad489a974c842b03fc83a9079042a16b42ba4215a0f236f483880f1042a3f122bac0fb205909861e7907a842b371410a80ff20ea10ec06f803d1bb61ec442b846b080641cc346906b04c2026210ac0ff20ea10ec06f857520e60d3c20182148aeb41f407b8f7101f640b403580ff20ea37442ba91bd110f376c42b457581f640b40c780f71ee203fc83a843b01be032435a86b7182241bc6ed8857110e11ac2ba83ff0a56546a6edc7a522853746816808701fe41d408d8d698f4235a26e7cbf110aa21148c64dcb8d1a41f26decdb920f236f46e2c0f71ee136f607d8dbc9b874c0c8a14da19b4241f26dec0ff20ea10ec06f902d22861e9c3d587eb10ba11ac203906f0766288483b4dbb876e3dc26dcc0f11f8936be1d990769b4b4dec80e4da3876a41ea6d0c68d20d536760c7818d031641e48368ffd09ce46c26bbc3d120f535a68a18f709abf044c9a24d5789ce3ff26a7d2d92f11301660293409a933ba43b54d3387ea13a2254c70b0f1505760ae84a9274534969a0926f2521347ec1b86e08d8f19e473d86c721293476ae186ed266a058c8764d198d424efc12987190105344607391c69a1b159c93591aa9a172a8454c8465154d34265738b2d08ca2c6a683c04f259e16f2682c53f2d39047638b87190239340e5458a9304922a3a67cca8b151a194c5474cf78a0a2a222cbc5971a2533d639493372d4533be045933099cf1b942364ce18fce1f743f487d3020e24b40a784d119b714ac2cd4cd7a63a0e8c85a861f20dd173600b845d0b99319663296ac99a7081c43e8f06885f03fc21745398a72166a668c9e327ce13fc9de481d8e660b4c40e918a999f559c14bc3b3052d333633b87210d4654dc9e08f77212a31943634cb58bee0e12658c6651e251c0e381899a9953134c26d9018930319e404a86a3021e59640ef83fd0192036434c42c59d0a))) (q (ReplayFast.packedGroup 6 0x1f4c7af9049000a3ff4703892d19c241c4268995506aa4d52097c0eb007a450c3d187a70f5e1fac04d94551f5a0ffc6de40059ee2001c83c842120ee41d40b7901d03124bdc3f487e70fda1e943ee885d1e2200140a7852b22a241c48d483ff0565001e03680071ffa042c2618e5e80ff16a40c78a21260a1fa43f687eb10e6217493a8511237a41c43328da2800f41d42109077098641bc0cc84d5025e3dc403f87cf0afa04e48168005000d04be210907709aa04bc83a85a90ac2130c83783b709f22bea03fc4d50ab601fc6d190708afb1f3c93480d480ff03a421d85a90f42214c438807f08de1994288455b81d206640008bcf2b75130e210907720ea03b42be9079098640b42ad8ffd116646dc7b8455b81d610ec2d4855b203a041c917455b82de37847e244c381aa15f483c842120ee41d42ad8ffd09aa16a41b3806d24d2130c3ec914d20e221dc3d3851132ee3dc41e18afb20f65fec84a95148ab703b4459855a8afb15f4816922d0afa40b483a855b8ab63dc22bec367084203b42be8ffd035a22cc67383da8afb15f44698f708afb41d421090770b5e03accbb87a70fd622c225ecf7101da1e943344421a0ea03b431e84bd0841130e9129188897b15f483799770f5621743d387eb0f421f6c3e78075205a03ac036811f01da4d347e2816f02f640740448189036e16b483c88872aba14a47fe84bd125a64f42618af3141a45e22bed02d0afa37b47fe457d876641c41e68f71079603ac03680ed1172134426d852920f223ec2be87a70cd3450c03f8fc5305a4a040dd457d8b3614ac0c5806d0fc264f42be901c8c7b41d431e906f079a0ecc83a8f7101d241c40ba81691f8a407401e91430f421e8c3ed87af013651541ff907326a637b40808ffd03222f3c0a7993320f118f62ad922d1ee1156e0ba934d1f89130e07580ed1ee20194021997713ae1e843d3833d0fd606dc231889904f20ac225ec66925d90dee21184111f8a39e483941e5a4ea381c8a6902d125a03560b4901c80db035483b806d20ea12ac0f284bd098641bca07863d20e21ea41bd855b1f8918f61e18f7132ee1eac42e863d17e241ccc8484ff0c5e0ffc83e843d23e1156e06a84c3281e41bc25e81e520ee01b483a84ab0ab641c41e18f7132ee1e9c43a850d0c7b16bc2d4902d20f2116489e455b898641bc06a907700da41d42559189107a21d428685af02ea40b2261c4bd03ca035483b806d20ea12ac1c3837d079e0ed47b8907109863f140ba902d0b5e1ea457d44c3a2861e9c3d587eb10ba130c26984d720f23ff4ae3902d0b5e3eb48d4901d0806341483944c3a2861e9c43a87a10f9e39e428690730b5e16a481690792b8e34147558ffc897b079406a907700da41d425584d1097a41c4094889f079e3dc493a914d10ea14342d785a9205a41e40d18169203a24b40a08ffc86f74624024840706f512f61da889e83cb41ec01280d520ee01b483a80ed03ca12f41c684c30c7a0edc2ad86ff07561d842d785a9205a41e40d181cd30d61d049eb476196262c6432f946329991bfe83d90771e865f9c73280d920f24c5426a8ffc8ab744bc89d855b2fce1bfa31ed07b01aa41dc036907520e21ea456c8afb08ca2c0489895871cc9130e06a8bf900da079425e838d00be41ec012907720ea04a413184c307c25e1c25f863d20e6100c7e28175205a16bc5898b150caa2c6231ecbf920f6009407684ff1d2a3a74490825517ce1a6c91c44c381aa01b40f28e4f097912fe56f8ae50caa2b8225ed07720ea41bca0783d909fe41cc2008add0b5e16a481690790346116444f859c83cb41ec06a907700da207c990838719321c4c83783e30ec2522c0f292a5209107962f9966710f903560369075095603b426184bd20de145c0f283ff01aa10869388f7086f31954b4340d59e1203a402199770f461eac417885d01aa0dcc1bc907106920d341df907320f60254c8486390be641f4824936f0c7a3eba0f2c1e5098641bc036907501da145c56c8afb080e11947e28b0100ae02bc1518ac7060a2a120f2c4c320de01b483a84ab084241c41a584bf11a63dc402181e532ed234e0769270897f130c83780ed080e3f140ba8057205a05bc80e84bf226e3dc225fc18901d61344021997713ae1e843d387db0fd606dc2d690792aba3ff417f944c88431494261906f09560f041df8f7120f603a402199770f421e8c3d587db105e2174210840708023f14839817509fe40b40b781290a5640744b89345031238aa210cae506f218e432a865f20fa2b843618ae286e365dc200834d03cb420c3d1406d83ca12fc83988d30842503c03684ab06e1234e837834d09561344b98817b1f8a01242028373105a20d441b87ab1f16450c83884c1877a3dc21b8d07720e6156c89784c107aa0eec7b8907106e241e422787f70b391306076907b212a27448a5848f1cca113c226907909a641c2210c1e5097e12f4260851707a21494210909520f627448a58be68843156c210911c897f01b40768f090896123c25f9077098250322adc59b2f9e41e225fc06d08960794281940f07fa00dc0118fb883cb01b407684c3097e0ec483b907107920f1c1c6837d20f6156c2cf844b091e44c44698e0301ae079483c897124c206948169125141d07960c38f711a0a40740d181ad0b2240b47fe80e7020e) (q (ReplayFast.packedGroup 6 0x42d3907501d606dc3f487a501da3c247af904925026142008c3ff083614ec23540058002169c002906f00223dc401e902d01aa41d4097c0e1228604bc3d390790fd64d6a06ac0d5203a00f481680111ee20014837800103820f1483b41c1812203842d391430f4e1fac0db8a21031a41e4961906c81ab00f404b80010ab259ba01ec011000a41bc00081690382072480e803d237e3ff201ec191007a170c2e3907920ee49a43e887dd327a14ac296859f20e500f67b880e100ca021c2d39075007a41ec6b480d508720ed483840d583221f3c3ed889923a2513413c831505ca0ccc836403d832200f4070806d22860ffc20187a10f5641cc3ed885d327a14aca8d9211086a41f4372846e802339640f290750002001483780d501da0f3483b85a700210c3e15788b31ff90abe0c588b109ae04e43f241e5800a05de1e4906e81ab0394003c3c920e9001600280e101c639647b840058002169c002907701aa3ff400383d3078241d483884391bc1001e2d38f71269a41d42e3902d000e22c206ac00520ee00042d380ed0216494c83c88b31ee24d3483a85c7205a063c6e140079bb61fa2002c0ed000a3ff400380d5203a00042d391430f4e1fac7d691bf2059012627f84f6800f00147fe83670002169c0768f09034a05a4816800720e20124203840520ea41cc4598f71236e450c83c87a10f4e16f441b87eb036e1a0405d8cd709a24c52024c04901da01b406ac8b31ee1001e0b4902d000a3ff402480010b4e001c1ff809b0f661fac0db818f031a41e483684f11919001e0b4902d009200042d3800701361eb43d9882b0fd606dc05d818f20f25424a779072800f101c202907501aa41ca002c503009200042d3800509ae13548389079000e05a481688b10fce1ebc04d83ff080a54248394007a03a000478c8049000e026c3d687db2b6e5132003c049080e41d41de85c31ee240b4af483073259001600085031e320124003883d0f66001497c809b20e241d41ff840520e613fc29580d5203a064422f40d5aa1205a483c902d236e1302003c0010b4e45343f5892d116240740b4902c800b0d2c02485a71f323f5c1ce907520f202ec22385c320fa40b49be825d026100067848001000e104c002406da28603849a440058002001c22580ed091e1bdc0008007000a40b40bb844b01da1052002d07b0002001c22580ed091e03547e2800520de0794838834b00da41dc1e98f7122861e8441b943d020f1bc483e406d800a41bc0008007089603b406a81e520e20d2c0358fc501c641ec02480870a060f7c89888b31ffa135c0c5806d328a13e427e87432b3a4074083892d24aa4bcc3e887d90f5e210404c943d04823682036c06d08e107960d983b9077a13fc83b8f710aa646dc83c9509030105ee157857681ab0004003844b061d001e002906f01da001c4598f71008641cc06a8fc522860384202934881ab001c06a90770216494c83c907300020ee4838843f07a241ec07688b31ee20014837817b02ea05bc816901d0a8e039c296900114a642fc32d86f11619035606a80ed0002001c45980050a060f7c22681e51f8a0c3e02b842502f630420f2c0ed000e22cc0028f7120de3d7483940d581da001c4598f71000a41bc839834d00020eec838843f01aa3f148a184051cf21e8426884d3105641e41f4844f035a562206ad07300020eec838843f000a41bc076800711663dc40218065011a023c0ba816f205a40740738f11236e06243d090791132113c0d6805f84f20372003d07300023ff402f83d107760f5483b90711ee2135c003405f9ffa41cc06a805f20ed035600083d307723dc483880d500020ee4838843f07a63dc483d808d000a41bc03684d109b641e4227810f205a61ac47d8528821f113c0219071004a019c07680e7031664b48f590010f4242fc3ed8899236209e483680dd061e06a4a26901c80bf017c268850300da44c4238405f9ffa41cc002906f0002017c1de90711f1620e441e87af229a24b480e816902de40b47e2804901c655b202fcffd20e63dc4003c00520de010c7ae8fc502ea05bc816901d23763c42002c00100da017c1e283c907620f1c83b8f7120e200147fe84d7000e41cc06ace791f163f1441e914d02de3aaa003cf7120e241dc7fe84d706f641ec076835708960e5c247810f2262380c6138470800b01b4ae0400180da130c837805f2972130c837842120ee3ff4000808f012a00947e2907320f60f3c1da8f711d2e41c2000cffd20ea108483b84c320de001483884d700020f3c0f28f7080033ff42109077000a41d400085af308e40b2002d0750002108483b85af205a25d4003907900da11642ad84d130d644bc2384001898641bc83a806d000a57047fe8001086e41cc04a89748003001c83c8005098641bc21090770002134426b907106aa11649aa995530d50006002855b20e200040c880d48ab7001c83c81a3098641bc83a80ed076a0edc22c907b1ee2009407480dd04f2458406a4001884241dc83a800102721e842ad96491ee1156e9168005898641bc210907720ea03b481680eb000a00461db88b320e23ff426b84390022062c13c81390fca214caaa84ad067a1b8cad64139906e1f3c1ce8015027100167b89075205a03ac0039079098641bc2109077025e3f140b7901d03124bdc3f587e90f4e) (ReplayFast.packedGroup 6 0x84c1ba87890e6a07cc32982bb23f908560008fe3020604147fe901d287650e46e8907083ff4be43d887c901ca011410a8015024d04d697c87b10f92039425892e7002a0852097d07501ca00047f1804503fe41dc097906f09624be410a87b1002a04d2097c6e320ea00047f18045025e41cc20184371b7104be20881ff20ee1b8c83a80011fc6011409790790b5210ec5ec8dba825f10440ff907720ea108481685af025e36ea210c41106aa36ec20ac09500023f8c022914300da0ffc27f8d050a56073c80e441183fe41dc371907501ca00047f18045012e41c421c8db907fe100c839809506ae0e7481684112e32341495a9931203a132429584151ee2073c162441586ae1a144c09246882341d4838843920ee1b8c07690790b522f641218f70873b10e40008fe3008a36e4201907307fe03942d784ad10b21fac0db8fad031e4074682907885cb10e41ce41ff83fe38cc371907500023f8c022843905ca41bc1cec4071b710b961e681ff8dc641d407280011fc601147b8934d20de450c03687a10f560ffc20187db10ba41cc04a81ff076641c421c846f0b4e0b9483c848d326240742958f87039e40b2172d1bd179e40b47fe95e502261042120c0011fc613442758aa91ff901fe03f83b3048101fe00095711e1203b4172907520ee106c1ab949900b613441cb86ab073a05e42a99719205a484483c807f0bc2278c7b8924f10490e76076841b2932016c1ab83970d563042172c41b293261bc2cf4241a0e2016c20d80ed29320d5c26880011fc60f341e283cb0a2e3dc483a907b072e00fc07484392c42496c05c87a1020220dc12087bf1ffa139c87f41ff89a20254076808707660f341e283cb20e23dc4497907520f603a48a184390f4220dc1ce83a3002a42fc12084571ffa139c83c825b205a07fc955425b8b5a04ba0ffc1e304f207fc8364241a4ea45340008fe301da22e4cbe9581205a41b483c828b09e9073e0008fe3020a1e843ed8415029d05360008fe3203a3dc4070803f00ca041404480ed20de4d343fc907520ee112c1dc85c7091e41c41e8834b2bd2450c83d87a1106e1f6c3c4943d039e105483e814d0d120b94120981d04b641aa20ac195032641e48368455264d1046203906f01ca00047f1901d020a011407682431ee257a492d83e98f4646d49ab4107820e0f4c7b84107a0e2039c1f487a10f4e20dc3f5844b01da0f148378411091e0f4483d8ef9020d10462d385bf036e063c83c43e981ce00049328fe282ef00047f1810520ee0fa497381771ee10bae07691e7089600047f187df258a1ee414582ea87d300047f1818925ee41d407387f920de167c2958ff6866706240008fe3020a0ccc7b880e725fa1fe43ef906f029e0dee295859e866700047fe8fe3020a0f2483792e70f8a1f3c7cb819d877a41c20ccc44b0b4e03b4199902d0b8e0674930827906f606649c28ffc86f741dc043844b012a0004076837b01c23dc400b87b9264e41f4836876f2d8e41bc1ab859f08224ffc4f1924686f7134c222806b23f25f8c8fa852b1fae167c8374333810e111403580011fc603b40c780e3238e06dc13c87e923ce1f4c0d28ffd09b6626211fc0011fc60114043844500d6169c0828195062a41dc2e3902d01c63eb49be91c70fce097413c87dd029e4b1429582e5047e201ca8b906a862b00047f18105088a134c442852b0b3e41bc187cfd702eb5e6c973416fac226502002c005076e001483a8f7101d200047f1803f0b4e03b41da83b324b641ec3d087a70f5600943e787eb10ba05bc05f8435087a05d497040bf804a03b423786e5017e41f20b7d0770b4e00047f1804d20f2173c7ed819f1ff901360d681a31ffa22c481640058b4e41d4837804d02de061c1e08f7132ee03a43d387eb000a10ec83c85c1036e40b2002d0751ee265dc3d5885d0b4e373c83980e923e211bc1ff86e3000a13fa0b7c04d20de169c83a816f0b8241e421d830f07823dc2187c0ed32ee03a46e787ab20e6217404a990908de0efc187907a82df013483785a720ea40b407583c11ee265dc3d387eb028e22c47fe404d80023f8c837907520ee01347fe810302de40b40c587fa82df01347fe80011fc641bc83b84b102de068c83c84d515d105be0008fe3009a3ff4081906f20ea41dc0b78f7101d21f1a187c6e502eb51d483e416fa0de41dc0008fe3096203b448f83c320f644c457a90950d325fb4577404d97d6067c94e819f20de41d42d38f091ee265dc3d583e310ba2fc483999090c6618a4457403d80863c42002c5811435000600085a7000a3f1402b817502de40b480e8189007a41bc026907501d606dc3f487a532ee15d47b8404d807a41bc0028fc502ea40b40b7901d031200042d3804d1ee2010c0e0c0e7135606da026c3bd000241c423e803d20de0d2c1e9907700d600147e2816f203a022402b800101da3c2405792cf04de52042de904920d641e402681d31fae20e43c688b31b8900f60028fc502ea40b40b7901d0312000401e81c103cb0f247b841c18b4e039c0db87e90f4a18b47af9048807b00147e28175205a05bc80e81890002169c83a80eb036e1fa43f687a510ba00f47b88f5f002203561599048807b41d401e9071087200147e28175205a00042d380eb01da0f341879076807b36ec0028fc502ea40b40b7901d0312)))) (q (q (ReplayFast.packedGroup 6 0x215c8d4400d817e41d404d8fc520ee0f940008fe30b5203f40b5902d031e02d407581b70fd21f943f687d310e621747ed8ffd034a044c006906f083646f402f845316fe027202fc09501da04bc06e400d81d616a40c781b70fda21743f488730f921f9404a83e500023f8c07692e7237a002c006809d00be046a07ecf7101d2001205fc0fd0a823c24076809b1f8a02fc77380ed23ce03f478480ed01363f1405f9079082e41dc04a83e502d643fc81680b5025e3dc40738004825f013cc688039051a49ea05ac5ab00023f8c1a4835706ba41bc83884b109a602d207ecf0901da026c7e280bf20f2105c225907700023f8ca8e84ff07fa05ac837907106924a4c81640bf882e025429f81a91a0a00d401185eb221e02bc35093c30b7a603c909409ba0ee00047f180ed012e011404d902d01c602fc00a9079089603f480e853f0352167c8f3906f096204bc7fe81032e6e3e4c2d383ff2b3a12343a191e0825f14fcac7816704ae4e34ace88f72aa103f604d902d017e41e40008fe3002a41dc0828189066606b417587c925ce05dc83787e70b3e1f749bc409ba0ee02540008fe301fa3dc40709143013640743fc81cf002a0dec837409b81fa3dc483b812f20e2450c3d388750f4620bc3d0883707ca026c83c80011fc614fc00a859f1fd641bc26884b106964c741d0850f06ee111c32a8cf4825f0f9407e809b20f23dc41ae841481fb03f41de801481fb41c483b80011fc600541e483d520de41ec258812f1ffa03f483c8fd7107246d4ab78da481fb03f489892dd15ea01cc84a8aee825f41c41a580011fc612c40358045010e03b408184d7025e41e40d18175263a0e8405d90bf31324bcc93787d10fb241ac417887703a60ddc90b850e825f3f6c8a78fd6817f0f9404d907701c6063c2d58015036e0f243f4906f23ea3f5c0ce409b9ee203840024077a0ee00047f1841709fe4ffc1d883bb077a41bc83d909509620acc8248f690be62ed2002d07720e602540008fe31ee200fc03280ed00ee41d42d4843b24b62f643d087a70f5620dc3e7884310ea21747ed846b1ffa0ffc04e809b20de12c47eb850d20e2134427f99090a564ffc1f186130c5e01e483e80dd04f263f42b78005140a226204ec883106e10ec2d4907308a6115c838907d09a61b94956861d0d624e2428886b50e9a15c41a8926d2d11026e83b807720ea16a47b8843b00023f8c01f925b0f56217423583ff2a3614ac7b8907720ea00047f1803f24b61e843e78fdb1ffa01e43d5885d110620dc2d4843b17b2026c83883e109a619449c483a30ae615c41a9819b0fe9026e05f8da280f300047f1819f034a37c481640778ac241dc0008fe31ee200fc076844b00ee026c247925b0f421e9c41b87cf108621d47ed8ffd013a0ec41e3907110de41ec2698e030746061c0d590bf00f241b4346827c813b112c076848f20ee00047f1906f193e12c47eb907109fe0eec9ff809d205a16ac576409da0f61b8c04a80ed255609e4364907d08921af4309990909a25454287409b9e12104a03bc0011fc63dc401f807707fe105c0368fc480ef169c2b0907700023f8c7b8803f013601dc3d087a7106e1f3c44188751fb63ff404e906f09623f5c286907109a213fca1c97a730ed02762d390771ee2167c2958561012a00047f1803f01da0f1c83d83b120e221bc26993690ae641f40cd92c920d9026e7b8809b078e60b41d882b320e23f140cc823f2039026e2d3907700023f8c01f906f253212c492d87a10f4e20dc43a8fd70a2641c41dd848720f642543328bb880ab0ec4838401580aa07fc12e8f71026a005403080011fc6026c082901d0122040c7fe800b020204bc83a80e5008a03b4036914307fe100c3d2907306ae4e5468281dd20f241ac21d825b205a38e42f1907d20da066c6774055826a005403080011fc6026c0818ffd020a40740d2812f20ea011407683cf20f644e41e6902d20ee16bc02a86e520fa0ba41469073013a0ab202ad075026a005403080011fc60edc8388439079a41dc89c902d008a0e746ee8db8802b04bc04b80ed002a09740c94015a0ea03940008fe3008a02643d891f5041a41ec09a81f300aa026c082901d012200540769139079a0edc816907720e216bc9be8439073e06340c790bf20da44fc83c420d83e60f3c09a41f3825e07cc0ffd5e91ee1026e0008fe3008a04d404d8f7122861e8c8da8127095657a412e806d07fe04bc0f9820d0c021a7407698d683e7097404b80ed0327612c12f409b826a0edc83a813503e641dc0ff80011fc60114838809b07fe085409387c50f9a1f6c43b819320f2134c2d4850c83270d5c0008fe31a0a64c480e852b1f0e546481681930d0a41b210ac1ff026a0d5c04d83ff09560f3c92392a52b7d026e83a9071087204d40f9907703fe03940008fe3008a03b404d87b10f6e47d43e4885d024e11ac8d485a90a0a40b483c83a309ea0f3c83d828d217d07fe0f9907501ca00047f1804520e6100c04d87b10f92049c09a80011fc6011483a907720e6100c0368f7101ca026c3db885d086e11ac282953d1bbd07ce0f98f7120ea03940008fe3008a025c16283e92bd107ce1e68135a0ea41bc97c87b10f9247d49a68f7100023f8c022813520ee07fc2578215024a38cc97c87b1106247d43d68407010e01ac172834b2312) (q (ReplayFast.packedGroup 6 0x547e2806d20ee41d483c800520e600047f1807720e201fc837840100be02e203fc06d20ee41d40769079002a3f14047913f20fa01dc838800520e60d3c03f82608173100450a407f8dca50f48fa8857095901de076808f035e116414580dc80db41e403b9071000a41cc0008fe300fe02e403684d109ce3e2c05f8ffc817300047f1807f20de012c002907300ee41c41a7843f0b4e16fc293907501d610046e7846b1ee2215c1eb91f5106241ec10983750c2617bc1bc916f097d01fe002907300ee41c41a7843f00d600047f180ed078a0f341e590751ee241ec075803f24b6009425e87a10fbe20dc1cf90bf227e41b40c6959320d649bc0d481ad203a3ff496282ff325901b6002907300ee41c421f806b011a03b4837806d089e0f4c1e88f7120f6039c80091eb004a42fc3d08d9d113209e406e81ad021e3ff2036d06f000a41cc03b9071069e10fc83a840100fe0f5c036407fa0de00148399075080203ac838907b00fe40740d480b51362215c42a91f5108a084cad190bf0a565eb205ac02501da1b94a5e907c80ff00148399075080203ac0008fe3009610fc00a8fc5016a01fc82485f32a4502d60c481050096215c42c87c90fd6049418291ae80ff0014839840101da26c431c86e320fa0a3413782ac80ef001483983b320de0d341dc9075086e10041e0806d9ee265dc006c7a110560faa002c00500fe3f1400a83b900fe3f1403b902d00023f8c00a800d20de012c002810707fe0f4c0368f7080ff02d403b902d00fe41d407580bb08aa02e205dc07f20ea01dc816800d20de00140008fe3017602f426884e309ce41c47fe8439263a02fe8a798f4817b02ec03b902d000a00047f180bd20e213fca84852b078240747fb8f70817b02ec0028f09017a3dc4c6880bf0b76502205fc0bd1ee2013c03f9075087201ac05d8077205a03ac0008fe3091a40740bf81050aa616740d7906d2396520483540bd80fe41d421c800d20de0d2c03580bb0ac201dc81680eb00023f8c02583e532ee40043d088370fb6462439a80bd0b4e123480e8089020a0624474814f258a1e2488084970572177446840bd80fe41d4006906f32ee1e9c3f5843900d602ec03b902d01d60254076804d01ba09e405e901d0a7e34142d2803500460d94c0797b7278602ba05ec0890312344205dc077205a01fc83a80eb017341e40c785ad036e003483780050fd21e94cbb8f711c661f94006906f0fd21e94cbb8f7120f201dc8168005179e02c60a88ffc80ff01dc81680050772041a03bc0011fc60034837804b000a03b403f8fc50162112c20b85c70772123c83883d307a241ec03b80d7017641f405c8ef88177025431a40b99ee221043d5807d05663da203bc0050162112c1dc9071001a41bc04a80011fc603b427a9089255641e4437901d1ffa136c08280772b0102c6006906f012a03b483a80b11ee2019407499770f4202ec83884530172037427a9261034241e480e906d087649b41428dcb04f902e604a9075017202c405d907108a6514c7fe800d20de3dc4cbb87a501d2019406b80ed12ea0a2c3dc906d311a41aa05dc0b90176514c7fe40bb8872001405c80bb001a41bc0588f7132ee1e843e787a501d20194076958120f2170424684f5203a09e4044819123f102ee0008fe30202040c6d740b9801a41bc05c87a132ee02c47b840b989a200348378005106e1f3c8c4907109c6090483c40b181de01fe002807f012f0f4c00a407f80fe025c006906f000a3dc407080b109c641e4120914d017902c67b884d1001a41bc00280011fc641c416287a1106e1f3c98e80bb10de62646ab407f800200140068fe300fe00541e98f7120de012c04a806d2bd20ffc12e814c80ff0034837800500023f8c03f8ffd020604dc83c8015016241c4437809a81630ee4002409bab02136c03bc7d910824c72006c00d1f8a01dc00a407f8226579203bc3c5000900361ab800500023f8c03f841b00b600347b8803f078a41d4074925b0f4646d403b83970956049c08181051ffa50e480e4077800a0f2c076841b2932588405c80772a3a154c04d407780ee00141e583c520ea003403f83b320e23dc407484bd116e10e483d845508ae41e487f907d217e192437284ed0d75026e076841b017e526203bc00500b603b420d949906ae15640b7400d879a00160028077001a0edc837400d80ee0d742298005001a40740589079032a00047f1810501363f1483b92e70f8a1f3c3ed8fdb029e3ff429583fd082e41d43fd811a80ef02c483c907720e2134c437800500023f8c006901d020a026c7e2830f20de01fc20d83c920ea16a444283cf0a5641ec90890bf0c922bfa002c0b120f2003480e809b1f8a41dc1f280ed1e123dc400280fd01ce41d4816844b082e01dc8388179062a4cd4cc1411ba34640b2058c0b101363f1405ac41f083a3042058c45500023f8c006901d020a026c7e2907701da02d4837811b015e63440118f7125ce1fe41fe87c5016214ac97f411b816a41bc04d8fc5023640b40bc80be823700047f19077001a407408292e70f9206243fd907505d606b419940bf9e12502205ac09b1f8a03b478494992e32502204ed36105f5003605f907520ee026c7e2800d20f2115429f951d20de00047f184b1009602747fe816b205a16bca27409d801a357c83c405f9062) (ReplayFast.packedGroup 6 0x40b40468f091cf23e2c4058fc5108246d40b587ab203a01f4082878d024a07c41ad904900b24b3a00ac007205a00547e2907500160154074803c80ab0014839800d20e23e2c42087ab000e40b400a8fc5001600047f19265007b468c7b8400d89a2001c8169453001741c47fe800d0016135c83b8011a552025c7e2400b8016001483990711f160014839834f087e3bdc41c400d9ffa41c4002907300023f8c7b8803f001a00f47c5400d80aa3dc40058ffd20e2134426d84d720f241dc0008fe3007e00148399071069e10fc008907501d2003492d4011a0e2001c816800520e63fac008852b0846464c7e28ddb108d01560008fe31ee200fc0058ffd020600148399071069e10fc003902d20de026c026907909a2135c83b805520ea3fac2959193108e47d43d28831324a01f41ba86571aed01560029073009f65dc3d0801390564632008c007205a17040d19071000a41cc076844f1fd662cc24783d10a5641ec8c98025108e4e848fa90bf3249002e0008fe31ffa040c002907320e210fc003902d01da0ffc0059075002241bc2028fc500263dc404d90790346113c2e1848f009a134426b98b320ee0f444e8404d80964c7401ec83d108245343d593633131004e0008fe302060014839843f000e40b40b583d3203a41dc0c884d725ce04e43e240119ffa002c83a907100223f140f2800520e60f1474b90768023002c83a8007205a3c2402d92cf06b5002e0029073000e40b420184011f8a41bc0bc8426800f001c00890750b5a03ac0029073088200047f1801320e2002c837804b069a10046e7846b1ee2215c1e08831140641da005c01320e2004400390750b5a063c0008fe3076e002c7b840138022001c83a818f000a41cc1a7803d20de004c83b84d3271220f43f592f6807b0014839834f000e004483a85ad01d611042008dcf08d63dc442b805523ea4e22009c011000e41d42d680eb031e0f341e584bd0fd206da008c007031e001483980011fc60044837804b002600f41e983b91ee241c4073925b0f4a043201ed077000a41cc046801120de001c220818f002600f47b880011fc612c41a683bd0b6a41c2009c007009a004c0278f7080ab001c26984db016241da027c3bd07a641c4269907680270134059827900023f8c008906f0096001483980070882004c92d87a100aa41c480084d3179e41dc7fe83d1009e41ec0128017217d01560008fe301da0ee422683bb20ee41ec7ed80251ffa0374027c00520e6069490e8078809b02cc0268f7100023f8c008906f0096001483980070882496c3d087a7106e21d498e9071077241dc2d59440809b0014839801120de0d3400380011fc60ef41e99071252641da009d14d0f4e02cc0008fe3002241bc025925a8023004480e8091002606940f2800520e6001c220818f00023f8c0768065007e039c92d87a10f4e20dc415807b0fd609e40db80dd089a41c41a78f8b0ac60fb2009c00700023f8c7fe83c91ee200fc073925b0f422f3c02a4011800e001483980011fc614b47fb81e4801700fc0e04007800a41cc003843f086e41c483a800b076241ba005d07900da00148398007086e41d4221907d20ee00047f1800b1ee200fc78887a3105e12c41a68373080a0f9c7e28ff7011e40740d48016801700148398007087e41c421b80ae800f001c83e801120da0634036907720f20014839808d00023f8c076800b1ee200fc0738f1100261e8c3d3827d0f5e1fac93780b9009a06a47e285af203a09a483a87f9251e41ba005c00720fa0044836806d20ee41e4002907300023f8c076804f001601dc13e926f036206a4824901d020a01fc1ea83c920f641bc2f9834d25ce0ddc41a87cc80ff00047f19079000e41f4076801120da013c005807704fa49bc0d4901d020a06b47fe818d00da41dc83a85af0ff60abc6ef906e801701b483b800520e600047f1800b00d641c405d9075076e41bc258840100fd02ee035819c809f41e422e806d20ee06cc0008fe31e1203ac07190751f8a023c02780170de20f5496781a920f64ae41e48d072092184483794930be608f42588aee80ef001c83e801120da01b483b818d000a41cc04687bb0f5e22643f280b91f8a47e441892f720ea0f541e4907b00ee41ba05cc18d00023f8c00a95ed036a097419e8130802701940094007802241b4142818d000a41cc04680011fc6001c7b88065007e039c009d1d91e21001e009906f002241b4142806d20ee0edc838806b000e06340029073011a03ac2d791c6802700448368285031a01b483b800520e602340008fe3096200f47b88013001601ac838807f080202be1de907480ff0014839834d00023f8c025837310661f2c0934013800a41cc046806d20ee0044836818d050a00f47b8801301d6038c83a8fc507aa41ec03b882d106e3be40ce4077800a41cc1a680011fc612c4025837706e617cc1ff80d480270014839808d031a0a1401e8f71069a00047f184b1009647e43dd87c9106247ec1b983ff080a3f1402798d104ba4b9c009948109c241aa01ec06501ce476401e405f820a4072008c00120f200440d992c30122023c0be401180da41dc83c800520e600047f180ed20ea005407585af1f8a023c89f907d00be3dc401f8dcf1e2241bc3d087ab00b6200c42e8011015e5204159825d20d641240e984e080bf))) (q (q (ReplayFast.packedGroup 6 0xcfc8d041ab835606b63e08a5e83571b4c05741a1952202ee51a807314fd02e65488a7f017601c454080b9151a1954a7f955b06da158454195c9034102e6129863b32ca2a3c35780b883432a4432a94ff2ab60d9c1b6987b113e2a0a082ca471516041454781a10ca2198c548873d22ea4eec87797d70a062a0c5448a852fb6067e430869b2d7104165238a8b0cc2067c53f86e303561ba435781048357230c46288c1113a236c8849223152243bc5448a350d42094c05d8967243618ac2fa8a85149e2a0a0d4d8af2835068654586730352540c23081a0835319cc53f806115221cf48ba93bb21de5f742818a8315122a1451a96ef0d4e5ae20d0c76d03561cf48ba93bb21de5f742818a8315126444b7793de833f2a2c06181ab233a43bcbee8a8315122a14c88846519ee461cbed40c3951606ac0618329148e2a2c8bd8a7b0d5e067c02081a1233a3a0454641a1865245ec3578a7b15060db40d18c2b1519067e0d481a11505030e5238a8b035a06c40208a7b03422a0c0cf80c31511067e0d08a83233a2a342ea873b27762a3c4fe86af0f020c2c350819e83431cec48281a1151a43a487797dd151e2a245428cf7202106d60d18a7a836306b439d8a8b03622a0c1b681a10bfa2a3445190ef2fba219c54497db150906c60d68a7d148e2a2c8ce8a7b151a0af439b8217285647f444d8819114e57d416b862509b22a120d6ca8b035701cc54841a9865229ec0398a910e7645ec52386af03524eec292919d151e2a342ea89fd06c62a220d4c6510a4a555a0d2d19d1519068e47694272a7d06862ea83ff0c56226c45381a114fa0ca43c086af14f623b452341a18baa29ec0cd8737057a1e4c2498495150a412c543419f8baa29f40cf881b1eda291a0cfc89d0c5606769b38a82833729ec3098a9100e62a2c0a994970236291a0ccc09b02a61c842aa92ef0a29026e542872b071a553c0ca809b1e250656542872b15022a24bae819398ae1d2a054ca8112f2026e35781530ab206445499611013626a4290945b234e0174926954c81371564b0889050b322a140a987211506534404d860330a1026e0488a8d2f4602a404d41918d5e1ac4546866f0bbe455c34e88f90c122a1418f8a82831f5b4c540417983f25f0a0bbd8a90c1505d61188f4682df3f0c7e3822f1e9505b6c5c905c82d71c8488a85e10d461c840b586792d624fd47b3921082d74f9c37795bf0d46178434b82672799059e8d383fc82bb51c44f14151a17e208a0a7c7211be505366098b4d166607ec5ba4139ada22f8c64381f51a2901062538040826f0c9417a413587ea1a942a8876b0e1a60e2098c72102da4f22097c55d13c1049e95e83910e262cea092d8d100a1046e16f80ec821f47cc0a9410d86ce553a083c49517f904164c582aa81fb1cac1c9954f130e312c23083e522c903be34e8889212902fe547800f8d4a241405f86ef14f603bc345917b151a291c49d8217001e0002077ca7b120a2a440388a8b2796291c3fe82df151a03b610b8000817f03b405f8a9081db1a940388a8b0d8a1bcc070d46113a2167c84a40bfafc229ec35289051fea2a3415182a71116291c3fe821700020b7c05f8383151503569838a86817f29ec54685ef053e08ac52384a7040e195c10b867d20a102d654080b9016a2a3439780bb0ee602f6b668a4681770c4c53d40b99522611453d40b5a33a1cf433a90ef2fba2a0c3ad8a89150a0db4281858681631b4c05840b38bbe0a5c30440b1885a2a2cb5d856115061c7c48297dd21de2a145448cf7146a42ac8748a81151e5f6c8c295d2815f09748bd830314fa02a6194807c8137297c1818a7c80c362ec04d81dd01525c2c0308267040902a604d82070c762eaa04dc74905c6291c53f97811516198c82f84a70c765ada04bd2a50d464fd4be3836107b90246b2a88d90103218403fc6fb22a501f651a8a7e80f70c2c03d83f5126901ee53e831714f501e60ae83f50d3e55dc10485fb0152248435f8255043501dec5391c30f7100f6ba3803c80db125429a406b8736176c3104049b28a0122032cb0f0b2d017e35097a480ab154c51f404fa6f6647cbd38544808329c454581f514a900fe2bf891505321e0a01ec2ad274e4d6200ac0510f2e0204930401396920c245b14011a3020d1a006c1eb208a410a005c3011a5d001e84590f70c3e4392002d08d0c36439a000c007205a00441ff801320de002c1d89075000a41cc2018fc506aa016c0068f7100023f8c01f80e924b61e8c8da816b203a041409384ab2d860e5a008c00d1ee200047f1803f0016004c83783b120ea03a492d87ab10ba00148398437076a41ec0089077000e40b4235846d0b5241e40d180b48027004483b80011fc600347b8803f0016001c816800520e63c241a684b106e241d422683bb20f6010482480130f46450c7e2805906b60acc9608424802700047f1801120ee12c40068f71000a41cc1a6803f000e40b441791b506e610147e2816b00be4b9a008c00d1ee2002c002907307720ecc83a804f20dd003600583b7002241dc0069075000a41cc0008fe320de012c1a6840109620dcc009882c801b0ef4005c007205a001483980011fc641c421f800b001a005401e83c920de0f4c83b931d107246d478b92e6807b3dc40008fe3007e0054006800520e641c41a7806b000e) (ReplayFast.packedGroup 6 0x1f6b69807b80c201ec54580b9152202bc53f807d151e02ec67c919d016101f6030807b151602e454893f100f62a2c03080b91522194405d867d151d01ee03d8a8f0cf201ec547890500c24f2c5468091013601f4b1082290101026e030807b13962a3a048c06100f64fc4547407b815201ec54880610122555c54080bd151a026c5238a890cb6119406a908b078a425206ac5e50d3a4b6205ec07b15224b8c03040a980f62a4403092e301d62a3204dc0610e766092048c07b0cf62a4203dc74902a601ec2ff86030cde2a343668081948e046c53d407b80f60664030890501de2a342cc8a83150a5344048407b80f62a140408a8309265be4544895711b2218425983672a9e065203dc0812df22a0454484652b7a018432c869d0bc2300c546406180c22a3c03d80bd152202e454580d50152026a06ac0d5017b291c03d8061151e2a4c05e812f1512063c54581a108c20642097c0bd00f601845478a93033a2a0423281a1025d067603d9321017b291c03d8061151e2a4c0c78a8b017a644479981a4817b01845478a47031e2a2c05e8461152601ec0c8cfa90ac23ccc0d5418f8f3601ea05ec07b017a04be3cd8a8a817b291c03d8061151e2a4c05e8a8d1e660924c3d991106ce309205ed19d00f502a605c8a8b025e01ea040c12f013501ee0548a8b01722a44541807b15020db40308a8f1526291c330808121de2a3435881b4810302a454580b915222a0c03d8a8106da01845478a931512020423282492fba2a32054ca4700c22a3c05e80a91526063c33d97ab039e020205eca93032202f4bd58080817b064405e8a930152140c53d873300c22a3c8778a8d0d6204120c8ca47015201845478a93031f2a44b7c81912f3904167878f0308c22012054c105015201845478a930cf6291cbd5808121de149c54686b114f643ec10b8109b10a4242082c0a9017b01845478a93148e5eac32d81ab010102a60308a8f152202a43328a4681532a4c54887270e9601ec46f879915222a040308a8f015219340698a8880f70354549807b0102155c877982908fa58642938a8d0ac202f454586a90cf6216c1c492a7085102f60308a8f1526590c35880bc80f7041454580d5148e1a7cb2f8a8900c22a3c3308a932fba29ec54682171e6617543fa856500f62a1a082d7ab01ab0ffc05aca910172063c54540619526035405a810901722a44352890500c211fc33e80813052256cb0c40b581aa2a4c0ce819f020a020405a8527090e3c3a0cfc16b0cee22ec040419d81aa2a4c54880b902132a2c0b580610101035654980d502122a4405c8a8b033719e4aa4410980c22a043cd867d0a4a46745458109090e2534480922d0a45042603081ad033903567c78a9101722a2c0b580d5151202e45458a93150a1e7c07e86af0de62a1a075ca7b042e291a06ac00f1526018648297d7152202e454586790d4605ac030860f2df10186beb8a9101722a2c33c80612a922a0a030d7d7152202e45458679231e236446b88611032035453f8061212a2a341b384b30e0a29ec8aa8a4681ab5f5c54880b9151639ec45a819b151902065418a890eda2a14c888cf7092603540f2867d01022a2c075819f096503ae33e86e309261cc448188ff06d60dbc1b68a810d4a447cb5c86af10c246ac6868771285223c447a810910da225c80685b3087203ac23688570fa61e3c46e85d9057d020654286a301025ae20f2ca85152202e454586790df64baa06ac0d515162a3c0f283ff031d0356547876d322202e454880d5148e19d47998a8c81ab2a3c0f28a83150a33dc398876d32222a240f580b91522291c7998a8d01aa21ac477900d23560e6435785e72c7d03567998a8d0cc221ec0f886af241e035400441f1b1f646aa0f5d295151507965418a8519ee1db4c888a891502121423288910dba218454697db22a62a2c1b381d38cde42520ceca851512486c47788612fb62a0c0ce8530835b02e4548917114f61c543b697d732222a3433e871f06160c5c53e82f505ee291ca06822d0cae085c29c9092833b02e45488a890eda11940d099110339041654580b92fae2a4205aca7f151606b45498a81150a041454680b515060704547867d039f0b643b141c186da175432993111da2227415440b595162a340d68a9303822a3c35880b48383241433e85a10d4e28d2082ca8b035a2a4c54081052b6a29f20d6c0af035906863b686e30bde0684544851506ce43bc6818a8c83430684543849b0a321594aee8a8d303604a4b4f41a18bde14643b686e30a9e503c1b38d0327da2a320ced5dd034902ee05c8a91015e02ec0d680b91eee2a4205dc0b915221ceca2c80b9152214942818a8901722a4438f8a83202242ac54040b9817602e40ce8a8e8173068405c8a9300e624948ef92bb175506860ce8a8f01722a4c039800f220e2eaa05cc74900e602e20cec74900e601c4540819d1526068405cc0b9175506c628489872476158c24b846308d21a0c690419d9522197c1ff81b1151a06743948747151106c653f86d31756262c51a41ad833a06ae8778a8c833b29fc51a8a8101862a4435094ff06da0672061c73b0a4e5162057c5ef148e06ac546865701862a0405786af14f623b4454889d2b8a06b2057c5ef148e06ac546865701862a0405781ac8357291c2f78f3f03562a040618661151e)) (q (ReplayFast.packedGroup 6 0x85634e810d15662afcac594dd15625ad4a80421383360a8c5d5419b8152298a086cabf021a2ae40cd865104262af40ca86c3157619740f14213957e066c100c66503c5066e10688df115a2364430810d15722afc1008abd02d619e40cd88b5212a2ac45038abb06ce12cc3808a95032a1abcbe581e28403083446f879904022abc0868ab900c62b041098ab70c9a1abc35891571575084e08680d3157108360318ac124462afa100c10d1572178410082058ca24b7a100c10d157217849908ab10d52018c5608abf2446080455b810705022ad2100c10d15721aa4c2c410d975601cc55f4063957e018c0868ab883eb156476c410d80e62eaa031cabf001e018c46d88630612298c9ba82051562281c414810d0ea1018eb6981f5001e2afc1008063040a2ada100c7210e861944aa7869d0bc261cc1008abd23be3164c3042018cb2300c55d40638b4e2afc55788c5112607d43a1800f12220c245d58a6326ea281cb078063157907d600781f515720804102c3091d52298a100cabf22c62adc0fa8ab915661cac4ab88d910c20804558849309660d9caa788d910c250a424988d7001e0c241638a632da61e4c3558aaf0ba6315c3048679157908060fa8ab9001e0c249ba8a6283eb2afc0fa81ff801e0c2459c8a6283eb2acc3958ab12d6a1d3c46c8861074a01c455741f38f362ac20f8c65703c507ae18b977483cb382c5ca86612446236446b889d10f644243508cb92c46266c02a85d30e02280470241e3801e0c045248309148a0c1452581dd14aa078c38f90ab0d422d0c1299537054607bc2fb8a59070a1c642f3925714ae241c52e41e383ba29540398a5a83bb02a4522800f06020ad4524402b892e15acaee964311de227443d802b262101ae39a806a826f62dc09b41d38e5a32c20e7c6311a9d06d60348bec836327cc1f741ad973e17da0d5c69b28c106960498ba283431c44bc7419f9702452a0cec5d506da46ca0ccce9527ba16349d4419582ba56fa0c9c3051c45064675f8d8080db218443d806c831f18ecb5540b38eb21a74059416986fe53720b0c3f5241e515c10441598d361c842f08c652a6e1b1a097c5e1043607743be9805249e10c2093c66103f217f4a5b82cc823717a498840fda04e45fa077ccad060a3662075c2170ffa000206ac6b10cb25cba05fcf0f259e614204fc15902d2027a01fc03f0e1202fc2bf854d210a5024155403f81aa53c4a58803f01d61e4488940eb81aa53c401f857f0f0652c407581a7222503ae38689150afe15342a3868130a100a60728de080073a1407580031e9e3d547a68f5300523d42075c04500963d2206ac0bf124a02fca5880d5137e4c9a06ac0fb0afe15343c187850e260a342a18457296215fc93081e32d96633a05fc1c901aa02fc2bf94f101de03ac3c240efa9e202fc378828d2aa503ae244928a81ab02fc2bf851d01b6032406c81c929e211d4c118451024d02fe2a694b128121c2401f82a11d8902f639194088177603c87640b5a60e1a42004c5250012003c59c801b861229da004c00928c62a9c00494630a06145c580872b016a2c7cabd874b11b2204c1c6893f001e0adc2ae8b87017207bc18482cd14ea047c100801a81734fac0a940b58012518c0398ad081630c1456640af8612299a054c309001d0026004852106362c4c04dc00f00e65b7a004c5170a4a140c04d8009063602a2055c305158d02a605488d9113a003c055800f06122ce453840ababc60c140398ace8013149404d85170a0607bc087800901531d44aaf8e64801307bc087800f00120c141848301159a29c45a18ab8801307bc00781f90012058432f800f0612237c3cc8073060a2994052920d1585002604d80090a062ca4b2a88d9113a02a459185d52fa6003a054c5030012026c59496550cb2145c58280a918ae2b9a054c0ab01fa2c4204dc50301361cac054874b11be1e642f380090dc6148400780af061229e41808ac127861abc37388691a1102beac580a90136179c28186d30e8202c405781b881633004054800f06121d042f386d303720844281809b0e561d2c46b88192ee201cc5308a9712360bfc54a40af8422003c395874b11ae20644a0830b2ee22a8a054c6650cbe55ec52a409b8012145c2818b050e82026c56c80a90cbe55ec57e40a98ea2237c4708799112e018a04dd65300e22bf2048c305001d0026004838d0a061c9c04d874b11ae442404890950cde02a42f0910b2f2e1abc570878b01fa2c2a054c76d0a42145c56c8aff01565f3cb2b40098122145c00480a900e22b62054c0090a061c9c04d874b11ae442404880a90eda02ac0398a992e362b0a054c5030e4e026c3a588d72212002446c887b012201c488586b715b606c4b8d807315850026281872701361d2c46b910911b221ec3b680910a2e2b7c57e910b2f2e1abc58e800901560f94b47409b8eda024439385170a06196432f957b15be2c7434f80ab0bce2c243a78bfd092e2bf2048c7270a2e140c23280910136197ca948afc81371c9c0c940918a061194bc88517071a553cb81856703a62bfa03ecb1315fa2b7c58f8bb716450186233800f801e01f4545400f801e018405c80af1521020633d88fa801f01ec1ff80b500c201ec05f800f01021e6c8ce8a8b19f202ea040ca7f00c201ec05f800f00fa2a2c05d80b119f1) (ReplayFast.packedGroup 6 0xac8988651293619ec10c814d1e5e15842b3856b1af635cc2a6856c829b027c059913100561ac41b38651024f560c98840b3813e4d4412091310cf644bc6c4809f0baa00ac1b391310ca217d4a4d912f1ade088c0598f191b0502ce44e88c31146219ca148d63070e48346aa402b813e088c3af8713225e526c01580b31ade09546c485d516fa266c45188671e32360ca1495251ac502ce898867b013e00aca4d82190166088c3af871303f902ce015809f0ebe1c4438a9351225e02cc483814d0602049c5b3421996de02cc6b341fd9e3254946bd94211ab505b613382f4805744c49a8875f0446027c33d80eb0e2600ac3928715225e526c3fe800100d20864a92816d17c62f0ca108bb482db1c7c85582b702da2f245d78f9f177905b618085d5120e07f40b68e4b0b065774b21834b08ca23bc5d28955119e508424c416d8b4e159c5df8247170500ae04f91310ebe1c543899351225e526c38f867b01d63c645ed8bc117aa0c241808b41156e615c1238ba900562f2a04fd1310cf6003c184800f0602027c3af9351225e2d143888715024e2e2a04fc00f0ebe1c4438a9351225e027c60a8301024e34ba04fcf19001e1d7c388871526a244bc04f8c7b329e049e151928727864ba49df409fa6a244bc594800f04b607e489886510446190c477966d102e219c12f9429013e3c649a8875f0ace486c8d591db0616086c1038c5b024e05b210dd1310ebe1c549df821a84bf3c643af871526a244bca4d8e9318ce61b412f918b0aa628da12fc30b062e4efc6e4425ba6a22c72093d40f2289027e898867d013e003c111913126a219ecbec83670612320460a8b45056e049a04fcf19013e088c9a8912f29362bc45948b1528422bfa12ac67b2261027e3af95f10e224d44897809f30da1a842a782a32e9508fe82e822f1f05027e9a88f19044644bca4d80d9047e4ffc25b815f013d08fe2cd8a3730da13147f342239eee08fc11193511e320954898912f293619f45788b29164a2c54b7a85050ace431ca4a90ce84ab526c9a88aff0447088c9a8824181d6078a11ecff9163d088e11f8a9b1e325b741208a7b047a526c54e8223154109069a88aa4847f047c3af8713303508f68978aaa84472a9c2b385052c861ac436e88ef08ca227426e82cb2bc508560548a6a841b4c9c92041ff862234c20f9ca11142639ba037cc09079603c403741d78b16459cc72419ba7420374145878082bb0a344a84109893637ba059c1f9120d025e39e8cd080d7018c1008ac1041a0424027804b0e7a1d4c39f875715762a5455b8ab30ace078c10b87fd2126088c41390a88097078c0258ab9009e003c0fc819b0212140c031871f0d423ddca9b9367155e2ad4be18ab08097012c027866d021202cc3ae404b957601ac557804b157a5c84027406b9576012c55e806b0d5e1a6c02781090a06083455b8201158219f4beb93bb0df206545598ab108c22ae42b3815c80d7083455b804f1576012c55e81090a060804560806b08c219f4beb93bb15662ac42c3836706da2ae404b977e80d7083455b820115820424281804f1a1a01aa025c109041a2adc1008ac1009e012c2b3806b8a3e2aca025c20115821ac439781090a06083455b8063009e243c485964311de23c447988f510c221b44558799112e1934004851f15622acca1485b30926454c035898f00961dc47ba88cf0c46075c16792f08213013c0ff8ab903e6013c54a823d157a083455b82011582018c10a875b0e7a1cfc0f18abb15661ac410b8505021243ea10ac1ff157219ec02741ff809e083455b8201158207fc2b085670aca2acc55a873f12ca4deca0c41ff83fe013c11e8abd04022b042c190f5157507fe0ff8ab1009e0db410a421b809e19ec10d8ab8847b013c11e875b152a1cfc55991751576083455b806303c6085c11f8ab90ffa424428281f2847f013c0f1823d0eb62a5439f8ab322ea2aec0078ff90926125c5588ab50fc60e5211ec67d009d086e1008ac1009e19d433e8abb1e662af2106c04f0e3e003c18485592812298a100c201156e013c2938201156e003c5d5830906c6298a100c04f24b2066c1068abd04022aec02780630e3e1a84c2b9367155e2ac49c58ab90baa084c315420d95662af4027820d042b3ddc557420d84022aec02780630e3e0834558855d0f362ae40f1940914c65714109d4e3241908362328063009e3e7c2828ab90bc21a7433d860906ce454c97a886507ca1e64c7393e68403169c027806325c6179c3698ab9041a2af41008ab12fba3bb4559878b0a0a4044557420d8ce24fc2100d19d009d0436004826280c7013c031810d0f362ae2086c10d009d057602785b11a1a22443578861223e5f6c5574063809e018c55c810d83c6198432b8abd01fa2aea031c651212a0d9cadf8ab1009e018c55e93f102d605745608ab70d5e22ec55985050b0d018e0f18651212a0d9c558804f0cb62aecbd5928925c643bc5598aaf15822adc23292f50a0a0ea4686404f957e084c55e8201157e085455c821b0d5e083446b9109021a2acc0318ac1152a01c40398aaf155a052c19a82032e36577c5588ab70ad6155455a804f05c2158480284d50012396a10dcabf04262af410682151572237c3cc964c842b083446b910911b221841098abd021a2acc0318ac1042a2aecbcb80d3156d))))) (q (q (q (ReplayFast.packedGroup 6 0x487c53941058cb62c5c5538af3165a124c28285671a1a16c430a88970e0d01160f18045017f02fc32b865b163d02fe58e86611649011601e9557001e01840118f7703c6012c02d8045163a2bc457081f906da141483490e10bee2322022c045163e2bbc40a8b22807b0184007804b09a200845b480231eee078c32883cf0cfa0f541e1867b00b600ac01e850515de0114578403d8ca2404c86f90e32b5e136c375402b8056011458f846515bd00aeb7a8b24804300f433d800f0096008c03081e31eee008401e865100b602fc0158045808a5a9c56b821315e500ae05f804b03c63ddc0118061004200f4328805b005613447398b1f15be2bbc10b84650a0a1b7c843893b164502fe58e804b03c63ddc0118061004200f4328805b164a00ac0fc8af115c25bd4282836d1f222824207405b801e2bb458a8b13008b1cd424984d103f239cc15b91fc805700ac7bb802300420cfca4997c9004600847bb9551122600ac007833f01fe0ab418098f900d500f6010806100463ddc0f1804b09a21d6caab8713007a016c0fe8045053602fc23094952926244c225844d07be0d9c0828129318a2434c3484e4820b2c4c58b8b1b04922c5205fc02b009613447bb80230042011415094ab0eb61c441f08f43321203643508fb080b7016c115955107c100f602584d11eee008c010803d008b5d1c022403d8eb61c44aab802100c2008c7bb81e30096134435599532c421824a4b80bf020a0ec4aa89495122604440948aa1162e2c6c58a82170d6200f2094c50515e22bdc2b3896a822304440958129195243e2095ca3b1eb504a61198fff211d0446875908104663e22082c6ab0eb61c44304837f009613441f09909101102fe01080231eee012c268814701b20116a498f428043008433b875b0e22550c3518177280a1c5402584d106fe0a9caa58479001e0a8c9268137021100860308f7703c6012c268802b067a02fc959867d028a61c40fe8021006e00c41aa822907c20d1414f82a30082385494781051fb205bc0228110804300ac7bb8061017e012c268867d03fa45c438892b3028a078c19e83970042007401d822905460d1414f80411c2a0414088990923b904461f09507030e275c5af40bf8056012c26880bf22e219f424587150e224b441ef835d067e0a8c3789473001e0bd40844105a91e3dbc119904e817f19f41f1406184b643d405f92dd0256499c9da81050aba1ff4c3688e300c102fe01580bf0eaa3ddc38f9367068a0cfc93384cf025604441be826303d24ebc09340bf8976606c72284bb303604a42ae94e506fa05d42ae84bb29ca1d6c19087110e2a04140118f7700561c7c1a280bf01fe4cd4933848f2e8e4e4c13581ec82eb15743ad83210e7a1c4438a8105009613447a183e101b603248a4805b03da09aca3182ac820b15740ba81bd020a131a0dec1750e261d6c301936682eb157412a41058c0e4bb205fd0f50ff9016e120873d0c6e1d6a011c5590045015e19282f6807b196c84b4023820a095412d85cb0ba24a7c015871f00461d5402b94ab007a502402584d12ae64a0c0c0815f024d015e047802b00461d5412d85cb0ba2012c268929f0e3e1dac01e92cf04e6015cab99283001e48ac084402384c20414011825b0096134487781e30e3e4b4402d838f0ffa02fc70a81bd02df05bc0ba8f4504663efa0bac23502e9016e7bb83972d42016cc664261a5525644c66410584b6174424481053066097e96b860c820b012c268867b004643bc38f92d125de3ddc12d85d10912012c26896110cf6008c87792d129321d6c388879b020a6332011c02304b6174401b871f0ed64b3c01898cd021a599201ec25b0ba212242e5929f0056162c5b9803c84b70d140154255b0da081a120c22b01b63fba11cc45926aa19d4472404b8096078a111c65704710866180800e834708b4af38d40824f003c084c30100d5012e084917500962bfcbeb8109824e5f7408441998bce18bc27f86908213012c0848126829b0c245394109af56003c7bb8b25163a1cfc3ad810915e207e439f875b0ca22b841b698ef11860c245399913241a2c52093c04b024e19d457f412780961d6c39e8afe80970534007804b061229d400781270cf6012c184865114c2086c53841278096003c45d8126820b599496896a130e2567c305404b829a003c38f82190ca219ec111810900962c7cc2b810506162a9c0fc8737056e085c16995af31de206a082caa72b5e0c040d185d71579012e0158219044619ec3aa8651029a003c120821b00960cfc015404b805652ac025810504da37a2082d94b2f924ea2025c7370d621dd418b87c1009624cc56f810503322c4c58484652ee509065519913048217544cd889d1186095418086af009622fc55542558e3e1b9cc2b8d0a848317542f4899a84470864328867b029a2c040078a9d15fa086e10b85d503f2266c4528801046d0866350871f0eb6615c45d9557029a184c0159537282e45141a2833f0ffa0a6c5828b010cb61ac457d8613001a524c489844d12d6411c2d590dc83fb17dc46492d0829b0a8cbeb8214824f0c2453541098e7e5cb424d981b076a042204fc6af1f4d00ae00796dd0056027c9a88a5901d62a9a059d5c328a100ae04f91310ca200ac1b380b30d62049c898867b029a027c9a880eb14a90536059809f0d62) (q (ReplayFast.packedGroup 6 0x236443d93ab12fe21349dc941d1309044639088d9109a04bc4bd93b92a5a2612043c309009601cc46c89a51326252c2f0880f10f620340258089011a074c04386af03de1a440a980b907ea041e4cf93ab13410416181896c81f31c84b699851139a4ee455b4087810e022c13240b79332573c05b89ef056a574205bc04b136a1cb405b89f10112023432f874d11b221ec088805513d64eac59c89e8816f02dc2ac8999061225dc0aa9408816f012c05b802b13dd02de4cc830113920ad4ae7405b93be0ad451c404b80b6012c4d640619f6e441a025c04b00b60c144fa405b8096018402d80b7060e573c4b640b780b6573c4cc405b816e3ddc07c805b0e3e041c082873b2ec625bc129812905e23eea082c10500b604ac09d975e8257016c07c81070253199c15a98f90d1232d2083c05b010e023404582531f91041607c805b0209017602e8044820b199c01782b5273d03e602a80b680b7016c05b40f593b20c044d2409ba756282a02dc09b00b60284053808501df4fa412982c305f20cc405d409b815a0224046809b0d4e3e6cbbc80b701ea0ad407789fb13ce27e49ed8565110223d4aef89b681df03bc044808d010e03e45118aed27560db4a0140f981f227ac18289a081f30224046808727b6159443f8881109e23d4206836d13d2577c4dc40ef93de0c144d240b782220bfc487409b815a026c05b810701de02340438105109603e2083c05b0142029c083809113d9041e042808901164fa43508c4104a61c6416191291f7a407c17c838b227e406c2d69020816f02240468a3313e2290c51493db0aca220447a95df1385026e02d8107015a154c094809b13e2015405b409b815a022404580550222026c134901e8137119404d4129a2525e8492f411193920c044cc410780aa03ba07cc40b01f1041608289eb05fe274a082c879011202349ed967c81eb03d44fb40f98136279a07ac305135d03be4f682ff01dd02de17f89de81370bfc4e6405b82e661b2025c04b00b601d6293800c80c323f4a0b405b809602140308075135a614c3858bf700b501864d6804b0602279403098530e1e4efa025c04b1256250c49388fd01364d9c48e409b801e023404493ab10fe213c00685032c6e0d9c44084950e3e021c8558909122e5bf42058931127a147c9fa89230ba61c1a025c04b135a021404d83fb02be0c244c8825316864fa47dd805926c1015e0af8553010a022404680870ed65a643878efb1db6115407880568137016c4d64075935a0186184899080b70c044f2404b91fa5de201bc7170942127424f802f070a0ce401c402b80e600dc048802b016e016c03880a92e92236404d8061185e012c618406190f601c403980612e52018e02a803d1bf1018643d8073009601846c98055007a3812030c301197100ae02d809100e600ac2848aca805701cc04880372e922b2c04880730152018453280730056236443d805b01222b2401ed7b3007a440a030c07316722fca02dc037012201cc563402bae9e00aa025c72b074a141c8cd403d82920f946204037812201cc05480371672227c649836729fe30ea01bc03d006e01cc0258e271c1a1bf432a865f1c6222d471a404b80e602a40258aed18620794039804b0e4e22d470485d50caa01cc03885ef19724abc5cd404b8e4e00f4039836d29fe012c02d850b231e236425c889d10c20c8c1658a8f116a330a02dce23116a3892025c65f244623641a0800e807b01cc01b8071015217bc0488e011bf630bc69b8b391bea142c8c788d7221200f46c88e99239e636c2b08df92bfa37fc32a879d173500f635080551bf215940838719300d00de0388073006e00f459c804b001e016c1828d2a80b753fc0c9404b80e6012c01e8b39006e0184039807100b6018c03a86fd0caa197c717407580e617bc3a48d5d1c1607cc3a3406380e601c402d8305193a2a3c68b874680c301cc038804b007a016c3a485ef006e390c0308cb7193a2a3c3a688df0f320bfc65396e504a61ba435789bf2f610186039807100c20c1469b4061809600f459c87490bde01cc01b807100b6390c396874d11b2218418083051bea36446ff96e51bf21b2c902405b8d8a41348ef87d7259a5ec48838c04807b01cc03880a9007a01cc01b805b00e202a46248c7b29fe0d9c1b6889f15d9012e03980a90d4232fc0388073006e1a84025805baa6a01cc32a94ff0dfa0d9c44f96ae809701cc01ed6fb17e900de60388b50d420aaa015c5c907f6057c0d2809c803b0074015402f806e00f2015c02f23a600aa01ec6a10bda00f2022c6a10416078401ec251004100ae3b4820b2e79008634991ef0d2d003687a802100ea01840f1800f007a0034153927104864b5c03182a300825b540a68657044641a48318fe1042e4afa006c03d2aae008403080231eee078c02584d1008a342c684800d017e018c0639513045600ac2b3805b164a2bcc10b942e80b7196cb7a402b962e196c58a400d807a555c7bb8023008a34246858461001e008403081e30096134400680630056016a006c0c701ea544c6ca822b001a2c5c58a82170d62425a031c24304bd011601e955700c2003c02584d100422da401181e3008a018c07c90f1202a135426b90f321ca08e4a8996da81f30f2407c825e80c7041458a8aa515e22ca4282831d1a1a0c5c35780630612) (ReplayFast.packedGroup 6 0xc1409d8ac9001a149c0f180c30c8a003428f81e3153e2bac57c849316160c245368ff916120ad4180820081872a7c33a8759028a2c2a011c5270046030a0a2c93b01d904ee292800d02765b8438f8b3082771494006871f060a0c245988c34826b48c4c93412f85923b92095c2a30eba534c388812f02564a94ca980bf03c504be095804b001a04bc1e690b30eba1cfcb25900f00ce534c12e87fd254e48b495483d30002417c7f4946b1faa0f0486581d1020642f49bb834b24e504be3ae873f2c96403c12e833d207a0a840c5812b255244dc7ea803b262504ae14d82a129a61ff43ae8711054623ec0f1982d044209c4041401d865a502435082a1003a4e9cc078fa70d2a1c44bab41298e761d0c04e41058e821cec593871105b603b414798851f4d0396616867e816f1cec04ec2df002702743848713068e03ec00980b701ca0a7c0948551194a04143c2854b0d9e4982072c0b7002600fc3a0834701f61cec38487150aa658443b582ad2e8e1aa414382f50b1203cc8d386070c060ebc5a840b780261d043fe834701ca02da094c29f0dda1e14082c593268d039607d8741013a1cec38487132f5e54dca2986c121522f9c9d093f722d902de009873b0e2a604c610807319360c046964013868e07243a087fd00021cec39280130ac21e1435780b7020a0a8c072812930ca3c4c6bf412982522f5c6588ebc825303b452c86591e25041e75a8bd5042e35ea072c1050e821ff4009834705461d0439d8001016e01cc0d99453020e0394aa3954f04ce04461c497d081cb158439d87250e221d344708897022203e4133826f0c0a03940048e3e81cb514c12e81b326ea0e9c80585b921623f44852909b032e10ec9bb80e5036a1eb2088c6ab0c120e34b54410797ce19fc8548d731ec6359a082c0130ac21e14146834701f61b1415640b7964e31dc0c885630209004e3a087fd068e1cec05b812900261d0439d87fd000204a41a381b3016e041c0888217183104a61a381b30e821ff405b810726e60d1c0d987410ffa02dc08381110252000410b83188253003c1a387410ffa02dc0d9810726e66052088c00f0e821cec593971d1ec65c7a083c7fd020e319c1848cf2820f00040838b3d06122d5a083c217181e0c2464b41059ada03b45e340b78e820a8c07a8073020a041c05b8e88820f0a8c0d987410e4a041c5e28e831d221994a999158820f0004388871501f205b40838c97042e2d5a083c3011a4e03b45c1410581ea06cc3a0810526e635c45e580ed1d35041607a8073054606cc3a08f63020a02dc75a4105836603d47b1800f0e221c5407c816d329d03e6616815281eb1cec00d40b78e761d045f3867f016e4354195913c816f1cec3a08be70cfe43543bb8150813b5d4c4cb409b889e55aa042c32702ae05fc0c090d7290a0be200dc00f02120214590800f056a006a042c085165e0244569800f128a0c241808a771886013a042c08516560244569800f128a0c241808a77009e022e5a182a103de02244838b268113094ca434085801e006c04882a315a5016e2af869f2da63dcc0aa8d1c80af1a8c0af83fb0cf217840bb8c650139012e0078305016e012c03980890116016c02b804b010a28f49118651013624dc9008962810b012c04589bd0e5a022434d8057016e02144d2830113b25a549b58b910386282c50e8a4d1d0d026e904985e811b07e452c408b8112077402d80570096480449b96531765022649e804b016e015c0448073295e258c0258057011252bc3a68659126e252c02d869d0602179c32881772b7e06b44a7965300420e14926408980961cb44c9804b0e5224dc393872b0e5a02dc18089bb138e26cc19480878da64dfa02dc0b70096016c396872b0e4e264c4dd89c72ef60c044d9405b8096016c05b807300ae52bc3a7874d12c61c8434e957b12b2142ca96895e80b7012c05b8073010e2a3c180805b1319021e05b804b010e04d42a894c500e603d2043c087016e012c03981df12c5021e05b804b010e0224396807303be012c05b80f300ae081c51e87e3149a00fc505874b0a1628c2044c08700ae02dc025808500e6271c4de93cb240224da043c04b016e015c07992232402194449b869b054662ec36185e7040e0a3cad393f480af02dc043808b01f2022402b80730095015e07a88fd00ad022646c887b00960224046946300e6026c51240f9809601cc51c40b986022a3a045c08b01720a8c0ac40b9934e0ad44c6408b91b2022c05c8301020902e64b983091329022e355887b011202349b3971101160c044e793ab13a5022e044808d020d021e46c887b109a02dc0258089011a01cc043825d2b96022c05c82b501f24d9cb888301020d02e604289a50602310c4ec408b91b2021c025807311ae44244108085017226f451e872d0116276412981110616285a088c77328fe0442045c08901164eb2088c6af32ca24da05cc08711ae442405c86af0222264c4d781eb056a2652088c04b00e6021c12e88d92b96213418082b501f102e62f0804b00e6021c12e88d92b96208405c80890116264c4d7921f275a265205cc8d9109a0c049e180f8810f0224025807311b221ec04680871312572c2f0811102a602e44b6897f06024eac4b984811305044639088d910f60224046811113064eac4bf812909e625ea094c08d0112))) (q (ReplayFast.packedGroup 6 0x1d3c46c886110f612cc07c8129016a1a6cb3440b58e861c441828a8f19e21b1405a41299bfa38442b1915d220503e60098e20803b007470940e581ca03e208ac7110e261e2c3bb93c681cb19e40728130813b027400741058e221c549df87792785027639d809d020a0c2463e8301056a2ada082c1050e76028c08a81290b121cec4ee96f12dc61b8c39d874318d21c547268149061215e4b404129813a045408280a302525c4439d85330e7636c439d8741164e196c3a1876d1b9a02f423285630dd504a615a809c822b5b4c04e41118d8a03e490f8114820b027408281110e7636345208a590e822c9cc0080ed05b6310cb9941118e762332082c09d022a027407c80e58e864aea04ec73b01ca04445f087431b0e0c24642809d0209044639d8de681cb0444094873b17761d0c5e382b70146039439d8741164e175439294ca82531cec3a08b270e863fe472a89dd0e761d045938ff90252124c6e041298e761d0c6e641118e761d0459385d501461d0c3848b7b1ac235b432b8ed12156354a072cbad016f1c2485540a38e861cec238409d865202da003c73b000e0ca4ba98fcc800f1cec4cb8fcc800b0014003405d813a0174b088559002500767b197b32656261a009c05d013a0a8c39080130542028c110801c8147043c02e401381460274150829b00261e04096805d0546652c8198d1e8147004c0518749288a5802009c12900ba027415187210e261c443a1874101ca0a841108111322a004c2818fa7261e60dc0c5816d07b6104c3fb416d8a061d2472284cb311205ea009c09d025205b402e82a30e821c4407286ab03760a84110899702de004a0c5d909261d004e02e809d05461c443a080e50e861d2416f92a52c96426c80580131f0240e47e8806703161de49d391431d86434c21a87a519dd05be3a48743001214a20b6d46d02d9044602e809d05461c443a080e505420884051811081cb1d240a980e532a504a602e82b5013b0174b69809d00ba1c84051815302521a742f097df128e15ec27f91470e3a5534b4e81652ac21e1a094c09d2486287a04ec05d01a60174051810f02523fb44f187790e861d2404e4129865204a202ec05d037e0cb40fb405f83023f740c2405d80ba1d2402f855f256e294416f81ca80bf306c02ec05d00bd05b63a18345002504b6b9d878280bf028c350805f02da04b49d486d907ee1e040d0878480bf0714350829b02de03ccb9e855f00be037202ec32928da05b49d4805d00bf0324a04980f0e121c2c02f405d80ba029c056816d2752028c3b481910325017e3bf845500bd064e017819480bb0ca4051853d0abe064c0be80f30bee01720cac3f70071064e05183290a7a157cc528191ab8603ca0b7c343068a527c7e687430025028e2a981910b2a164c0b780a30d425294190980f274e1e02051c1910146275460d416f8322275405182a11835028e2a985950b26163c01f816f07ea1a7c95b86db225a0374051842e832307644ea81910326306c06294d72751064e0c894d7274e3b343c287132f5e603a0c8c3f908ee3ac20c4cc650d8d04f666685e1027a19e4355860b05460b6447d94711c7904f639095590bc219e4c8a91d3027a106410e4005800a186430b907e80f70c0403d417f84ce5d620bac78129fa1dfa0a7d67f001d04fe650821716c504f62f0936523c504be2b295dc822f194c10d4113856a588a07cc11302d603e4b4a81158cf204c207cd1d30d8a4f1416d9861279608b4c7f990901f22c9c33c815081f361842f086a301f219e40bb924c822763fcac286c50bc239dcba2410b98c6456a080cc17194d012e02592f28033012c00c40df80961f0a016c13d022a045c1d684d10226042c00f80df09ce145c01640df8c2600d431390cb204a42f41f090d1307610e41d1913901be20f481e87eb0b5e06240db4035825e3c92016c115022e04fc089810b005a5b0428d80350d1258e4a3a87672a225cfa01ac1172d8204f408a83ad029e13440898035003e04048659025217a431486a8e410a5a3f5491092a907fe543a080c04b022e0454080801f00660f5c318862700023c7c7918ed51e424e4478080e9138904f632883ad0e8a00cc0ba813d261505d609f802d28e905be25488ca82db527c16841458aca15ac6b240e1ace633ea061c00d05b102f605e8b0d162202f406180e124b23a94a3192592cd6496434d9339240e2c9c68082a71af2222c72a8ff917a50386351867901c1030e0a280c302da19e473d89ca82db01cc58441458186051467f8a2b0612310c639414599fe04ee1808dd682631b140ca40c3818659e4b3a40c381865b4c061813100e23a8a098c7492412079c03882db0261030e06196e6826335cc75080ed1799030e883967119fd02f65888131027602f415a800f028a59e205ecb11018604c409d8145001e05b4b399679017a07bc90b83051236386a05ec559017a156432f94c7263e613417086a10cce5024794832101e21c2c79283d103ae2d3a0b6c145001e00acb394145801e13340a2816d099a086455b8b850cca4dd4b698db71b4e142c62b875082db133400780d3028b0c040398dd2827704c4588800f018604ec5168c43313904ee58880c32cd504c605481312dee003a098cb11001e030c588813b028a0b7c098414586020c24611413bade201ccb7640c3801e) (q (ReplayFast.packedGroup 6 0x19401a809305363ca41a2833f002a29443b3870b0e121c3c3b293a9025a020c9df8eb32306017a049c7210e3e334a032c0150e421c7c5f3993e806b294401a802b0e161d94c5793ce806b00d43908b1c806b0054390871f17ce00d43858723001600543b298af010601941168f150e46002c3468f410e42023c10b872101261ac45ef40938e422f8a047cd890d623612046c7211839019639087230016005401a87290e161d94c5784d10e121c3416e82931e6e1a4421a86af1226116c79d8f3509ee0d3c28180650e9620e446c88df108a21843cc83ed231a48dc75640358e161c8c00580150eca62bc04184d10caa00d47a089130dc2116c22b8f3b086a3cd479b834f00ca20e442283eb0806460c76f40659f163cd201ac6550baa1ca43858723001600543b298af010629442688767006a5a8c46c88df113a1e6404680650d622f949888ceb1c7611841b38309086609a463040658e461954547830918ba099c0328f06811b1c8c88d81ef279e02a4576920d251a5a5c5a18c5c806b1d9438586af0d22195439487670e421c8c01a83ff20060db41648f311a920d5cb5040358caa1c8c005803511b25d5201ac6550eca1c2c35786910e521c8c00598af01061d9c44e803504ba09a41338edf1e0e011c1168f1500d20a0c30f8f3508a601943588be526221184ad28367030e10ccad58795175d01960468a8e806b227401a8a8f061229d201ac72300161c8435881392bc5005638589f3012601943858765002a00d404798af2b55023e06d80cf011e563201ac06501ee22cc00a8093006a0f4c34c4035802a024c03280f709a21c2438f870d32da0ef427b80cf22da0b6c01a409380ca03dc0aa84d10ece1c2438f87230e1a1bdc1e783d7078613f4459803523820b8cbfc83450249005606c80d700ca1d9c3918e4725520052038c71f05bd01960328070811f235422d92d280e30554037c721040e0104770406582aa1ff438f8721040e0b7c76a8f01000221f4117807316b9018e30980ea80b7094c02d4045812602549a1401d803a0174155400b80ba01bc00582ab003b01743a4825d0d420ad402a82531236007413b94970cfe2f7416d995d0bee427c7ea800104f6075497d8f8500a642ac022401d811e028405380ef02b6055c05d400b803a00ac02e8d9b00165c44031400b813a018cb69802f00e247540cf805d003a01bc00581130a16053a005c00b029e1cb43a788df0f322e74662920d00c9002e005874f11be57845ce80650f3248340a7400b8e52002c64e409d803a00ac02e8d9a80e3017436d8071013a01bc155409d81b61a8493d824d29d25ec4a45962f1ee501c606b806f003a0174aa8855f00c602b474f805e80df017400986c50c7e1dfc0d7944b00c2017400e802b022230e2030c05500c1019608083052e29007600e806500de1564a04805d16b658443a482e1067501be2ac805d16b658445ee406580ca01c402e801d019a0194037809d11be1e6493b86af269e0a6475385852cc2268a04ec99d0ea21d3428189c103e901be00e806e80e300942cc4065803a034c051806500de197c02e809d040601c407283092df5027665d8309186501be02e8c3c80cb034c02e8c3880c701745f9401d802611ec2ac803f00ba2e44362863f26721a6c00e877f2f62162ca1b8d25038e3ce200ec5570906075c0cd820d00de3eaa009c7090026614c0098709013a019402e8013016e007403187410e8602d4072cc392d9e080c65d40b58ca219045874065803a02dc0318013007e1d043a1873b164e395466c80e5016a03d407c86511396019207cccd91a262e3c4528801027e2d8c43e823681eb1cec3a08b271a26328439282a3020a019465982bd0339039605b873b198e0bfc65981052dc502de0098709222a03d402e8063002600fc3a087430e4a1db405a80b70a0e02f457f849501ca30e432a83051a7237dc15b819c81cb004c3849852816f004c3849853002602dc38490fc816f02d407a805d00c6004c01f87410e861c9405b805d18721d3c46c886101ca197c2f98e7c81cb07ec8018fa1188a302c2f897f2816f55fc61c86cb2a6902d60098709013b1a74c2840638e7602740318c5e81470174b57409d80263aa4009803f0e761d043a18063164e39546748d611cd23fe45dd4063802601742ac870928125aba00ec0130e124452009c09d0026007456283050146027400e87250e9e236443d8aed00561d043a18cdd19c633940728a8f0cb2315c665811519be440c4c383e508c2157c4a4401d801e0274009802b00c63884051809d005602dc03180130e4a1d3c46c887b10c21d0c00e9237060a04a200ec09d0056018c00e872501461d3c05b80b506021b8c3b680bd18ae1d044ee95b2816b004c1828dfc80c7003c05b809d0e4a1d040518013003a1d3c46c887b10c21d0c05a84b306ce553c07c830506020c240318c57029e0ad461b40639bf636440318c2e81f365e41828c571bed02d60a981ef09262bfcabf8659095e65e418284091bed007605b809d0056028c00e80b500262a3c0728cfb19820bfc4ee8cae816b028c04e802b016e00741828013016a38644ee9630816b004c0728e1d060227746cf401d80261d0c3928495016a03940a98a8f03de1d3cabf88d910c20c0425983672a9e0c1400e8e24816b125400987430e4a) (ReplayFast.packedGroup 6 0x46646e340278d3a073c013406380c62bfa02fc05f00e25f5c048851f001a38740428e19017a1db469d8733010e022c356808d1c361ac4329811b06ce522c03284611c5a0c2c18b8d97224e63e2046c08701161ab402f80710a3e0034beb86750bce14dcbbe98af2951022e02f80710a3e003404897d71c3a021470c808b1c2e37e423280bd010e2ce4562836d0492386c33a85e7005e0894bbe408b80de021e02f80710a3e0034b73408580be5eac038c05f00e202f40429289001a149c02f800d0a06017c09e8b0715f22c3456d84650dbe343458586af012d01c602f80710a4e00340488cbd21de386c58480872dba2e5c69d81171c39021e038805f0a4e030a038c00f00be02140068525161202f457c8b0700be00342818aeb021200548558adb06da01c42c3830b06121abcc7c8a6c810b02445644071a436507cbed406f802a614a02fc0bd00be0214038806f04ba01a4be0406f810a017c043967300de022c038805f0d361db433c82b50bc238f4b1e82db031e34a45c2824f30160002043c06f011602140438cfa80df022c17f808500de017c0388e191a762e5c0c7879d1c35022e042807100d231ba042c01500de01c487e802a80e30214045805f197a0c2461a82b500e1022e17f8085060a0c1c5fd8087856a32aa042c085010e005403786a130a200aa043c05f0555021602f80e080e359dc02fc06f00e6021403880d300de017458880872446017c46f8b711ae21e64bce920d0d623534b298d74810f021403786650115017e02f80710d3a021c0468cfd31ee337a046c087010a017c038806f021e07bc069805d16220cf4045808d09be33b467e813504221712046ce9b0266074cb2986af19a1022e02f8b58810f017c5ac806f010a017458886b12f39021602f8071010a056467f405f861201c4037810f010a469c04380d30d3a01745888727167e31b4611815918e652bc33288df0f32017cb95808b18e2142cc7b8c5480bf034c636869d23a611842328c470712058c8cb806500bd022e03787272f221b9c085842b18e1021e038830131420216042806f2da61aac02e8b11056a034c043922311be1e6400783011b4e2adc32684090d620d9ca6e8dd4810f0ad4042806f0cca2d641808b84810b0a8c67f82b5027501c6b7680711ba60a8c751806f00ba2c4451382a1011203547504071860233ea037cd01060a387c1808dd9017a31d40378ea5145a022c1518eae80df31d415a989e80d317840c4406588e60fc202fc3251819014600a932c808f02940a14035802a445a016c013143d00a6667800c804f0a3ccb1401594a2005200bce5d1d1900560168017008e009c07d80150e3e00d41719969039a087c79580291dba17e477080511e4a0efc1e88f1f1e4603a4a2f8001051245cc0aa895280a31c8438f87230036003c0f181f9299100a638f82e30e4600a47928091309d00a62d383bf07a20f2c2e089291e4600a478e4047802a1c7c3918345008d009e00a87670eca4a941e783d707860f5491692a9030610cca1c87ef0e421c7c3b2801b008203cc0aa802704ed00b63b38723005a4aa4028402d802e00b4328871f05be0054390871f0e463bf476a80e70036003c0f1800b1e023d7c0fc87a729922c8c3f588eb2af100b63b387230bf238da00bc71f005a492c01680170e3e00543918069008f072442882e6805b011c03280170e421c2c3b280711e5262bc06e802d00be2f72023c0650e3e005401a81bf05be036406b872300161d9c3908347035e069c02389a32f7e11f40c8402d802e00543b3871f0e460eacb6c84510b9a60ba00bc0c5019201bc150802d0e42005a037c71f0e420b8c794801b03c6198ca9c4069806a1c2c3b298af01ba017c15840478ece1c341a381af034e3c9c2a2804680bf03640648c6a808f1c8438f8c82805b1c84a4f93a9040d00563908015040e005e38f82df00823c0200ac065005a0a8400b80f3002a1c7c1d6804700be0b7c0df8275184e0d1a02fc047005a0a8400b80f300e60a6c52887210e3e1c8c9ea82df2a6209d47924047802a00b4150801701e6011c38f8290808f01a41478f72802f00b40398017008e0054390870b0e1e088446399670d5e01a419b805f0616326c17a8317195d01a638586512ef9017e03987210e1e0cdc180830b05ea5cbc6f24017805a294402380150e421c2c02f829b054201a4032807305da3b3c6c4872d002e231c16a9966802f00b4528805f002a0a6c150806900ca01cc03793a90e1603cc7b9828f32ce005c22b820880df1c8468a8767037e02146f440698e121292032c71f0035017e01687210e3e081c02f887d1e020cfc64880870029017e3908723001601ccb864047802a19cc00a87091b5100b6023806f02aa1d9401a871f05b6005438587090e1a0a2cb20941b041e659c951977d09f600b40a04047802a1c244b0871f05b63c6c03781550eca4c2401a87670e421c2c38798af277e254c6a284ef0056146c5b64035a9ea286a00bc70b0e12005c32740158e421c7c00a867f002a1c8438f8be700ca3ca41a28eff067e3cb40c6871f006a2c9c00a870b0eca024c12e829b00be0364ca5912701060a4c7a0822d2306023478a8edf1e0e01a430f804701c63cd41ae80950d661ae47694095850a036426887f101be0ffc44683fd0a56164441d8f3c80bf)))) (q (q (ReplayFast.packedGroup 6 0x2c0ac80090bc200dc102975511b221ec087801d1a66017c2af84e907ca5d940f1803d275605243f9924d13c61abc6588159003a576201ec037003a21a496340378016034c004803d2eaa237c3cc9765003a078c01b8303156e011c9068cb11b5a1ac46d94047803a0564b4640378016056400e800903c600dcaea8c8f191230a201bc0d30016002401e9755006e314462b8c7e806f002c0698009007a5d5446f8799006e31ec62b8c4c806f00743588047006e307a023c00b03c6021432692da807b056400e96908017017400e8bf31672002a00ec03d00161574056801c807b00f408782b523a6015cab997470bc21a74c5780dd01fe06ec8cf80d50012059c149403d808e00f404680e0808f00f402380a31835011e023803d801200ac3a482530ffa012405a829d05460a94bac82db1f6a015402d87190002017c943821d278606c4083951b09fe1abc37786f102ae00f41ec82f90a060c2ca168e7f1d1d012600481e30e922f9c33f975511be1ffc0248b4303de094c12e829b04de08dc11d8d19067e50fc84f40498e9200245f3802b0cfe1ff40f182db01b246e4047990721b1011e0158c38808b0b7c00040378c9a2ada01ac0db0125008632e82172462480200bcde51a7e36aa004c0210012023400b905301c1005e04680090042005c45a80e0802f023400481e30e92005c01a80f305560b6cc5d8bb30ce60a3c2e49862806b00240108206802f00840158009011a002c00b98bb0d862ecc339828f28164854389824717fd005e046800900420382004cf8d0012520c2f380e30012262c36b8017043a00840238be92b861c6c38a82c12732032481840178012179c31d8253002e0084017c5f700aa0e1200bc0f300d1002607180210056078c0048869006a005c01780371b123aec73599270a1623644708897009216c423080451f1a01e2024c56114320116036805e806f00840158017008a1abc0f1802f0cca002401a80e32446235c88480371cda2f44c9b856100be0fd46ac40458bce2d5201bc1e3005e199491188d722121c9c00b83ad0e8a002402285e70ee64444357927b23a900be010802b002e0eb43a280df001200d443482a301c6179c7678eb7012e399c888850b051e027c73f401781be002401a8021005621a407182a30e92005c03888d7221200bc01b8ecf012e465201bc0210056038c0048869006a1d2400b807111c2225c01788d7221202542d8846111be1e6446c887b03c619940b0805f1c1e0f94104402f804200ac07180df0546002443480350e92005c03888df0f32078c5bb92850cca0582004c02101c6037c15186a1001202f40178037005652fc35080bd0092159c12240498056473201bc02b004240d40f18049009e019401b874d11c2225c04b809d062e35445a38d66813b00ac6d58b471b8d025e6f283171b0900de0f1866516f20c5c01b406580564ec4aad86651d15013e010802b293a51a4aad404980563b3c7248e8f1d761194248402f81be0024079802101c600ac2f3874509460eb404e809701ca192ccb386510d5e00bc2b08bd1164500be2f387450946025c1d681650a01002606f80f3004200ac35085e700be00bc07280090e8a0eb4bbe99670ca21abc36a804f22222f442b0856528d2146c02482670d2d013e010802b01c652fa004c05f0042038c01580df05461a840f1903500123b3c74794af092e01bc02785091d75002602f80e9004200ac06f82a301c6078c0378b7700123a2c6e3866518f1002606f806f00be03a40158021206a038c15186a10bce125c0048037156e2ff43a640099f1a1a8418b800900c903a60158021206a037c15186a10bce078c6c28d67295e125c5fe806f1af503962f3828f23aa1b5c7d340658056017c3a480e516ee005c0328071092e013a072c02b17623622071c6a10bce017400587410da62fbc48d8869107e4c640dc83b5281e066206fc02101bd038660d82aa809f238444b88d72212236443d802b00be2ddc29783e5207e4e3c35795451d763924ae98ece808b179c02280c701ae09341f940218d3a47dc2f396530cde05a4070804f0d3a05dc15a924d017a0082070c69d31ee47dc070866f2ca6474c2f380e523c64d942b480e50d3a47dc07186af04ce278a071c0e30d3a47dcc7b80e129ba0d9c8e9866f0bce03948f1965326ca002c8e4874f11b221840748a8f06021ef46df40e98d3a63dc00591f701c247243a788df0f32078c33286e881cb1a748fb85e70cde05dc0b49653249a275401040e38d3a179cbc0866b317605dc0c7924c81c359740ed85c4810b619c628407b892a0212027c74900f6013a05cc0b91bc9037e0158d9a81ab154c0af87f325c901a635081a904ed00ae034806f005501ce6d6830119a901b6285806c80d301cc03440b7816e017a034c02b0ab2035201bcb8d0cbe2e22004c55d001221a401b802f29ca043202bc05700d1036668783051c51035605682aa819f147c00640cd97422b1a00ac01506bd032600a827e81870054a0440bd802a54b205dc0151eb102de00a9536816b0054acb40ad802a5032054c0153255029600a9856814700542db40a1802a0d6204ec015228d025e00a871c812b2adc6bd91cf1d75024e12b8136811b0054855403d92ae45dc01e408b861229a2043c0150ed5021602a805e80e3463c78240659d1e) (q (ReplayFast.packedGroup 6 0x14046800f03c6011c006850303f219840088add2f860122008c009001e00440f181f9060201ac33082b7000a023408f800d0a06005448c80cf15b2124c833948315c100d6004800f03c607e4180806b0cc2001400685030bfa228c433807b096500561b697c308ca00ac0139725081d0016004808d0006003c0f18047001a1d64002820700820c245388a6f14ce1984232836d20ca0f148314005801e0c240048003001a1d645378a6708ca1a749e68015212a02dc0148b6106ae0dec027800514e500a6014800880230024008800f001a140c0f18047014a00d401b84b50e0a124ca7980cf15f900de0048003001e0c0403581e30dc600343ab850310ca2184450889100da2c4c56f95d30ac2033cb9a807c806b0044016c00f06020ad40354017801200340018759001e59b4b6296c88023002403a8009001e0c240068503019e078c5358a6f14c2023415b8a6729e601dc53840079e7e0022001c0090006001c00b80090022033c58240178012005c01680111e7e000c0e4808d007e06cc03c800d0a062bdc6848ae7165216e47cf88911646218433d807e805b004400181c916350046008802d002e002400181c9019e2bec0048003039200fc5768f3f001e2c540e08b13061219ec0958a6e805b000c0e4808d15b9004600480cf1e7e00dc00b8127000607240468011038a003428180350ac200b201bc72f0e622bfa01ac009006a049c00180cf1e7e005c0e4808d002207140068503006e00b4864872f2de500de0048f3f019e005c0938003039202340d9800d0a06019c2b381450d62352c013802b007a0e0438995f2806b002479f80cf002e049c00181c9011a00440e2800d0a061ccc01685610aca02dc013802b007a1a1c01b402d836616cca12888f06164424b21802d2de64322016c05d19b6009c01582f70e3600d200bc03f00f22bcc093802d00121d7438a8003038a01e40958017055900b60048f3f00f2003c33d8a59005a124c553823d164900b6004807914b23cfc06780631ad5006e33d80088023002400181c900f20234aa8800d07a204ac0e282ac80070024008800324ce3cfc0678075011a0d1c1458079007e0034ab99747055a524cad580f1030205f4013966500de56249c388bd312e322c022800103c660b411783cb1f824d3482a4011800601e400d80110301006e007803f003600b4084404b8012003c006850302f1006e00d8009019e01d4013800d02560f5c33d8f3f068e00fc0379897000202cc025401b8012033c3b4800324ce3cfc1a3828b00f205f413480a701064b2c00d404b99b6078c02f823e8007002479f80cf00ea0d1c01f800d2872049c016802b05e6336c025825d034604ac00083d7077e0f2c1e8808502e605c47f9800300be3e0c84e8fd301ce1ed2042c00930da012e0048347024e0bcc015803f005a3cfc046828b00f2012c3b480848097020c2f5974700950216004803f011a01e409380750056056c007800d2e8e0044a4981852cca4d4c9c38fcb015d01e60048739001e033c05182a300f20854043808b010a0532045c03f0116003a043c009027a2daa042c009001a140c2ea81f11da101e6057800e80ef002433d9095279a0d9cc0840738012140c1e583d121bd01c6004800d0a0648dc05b406faf3200fe01f800880db1c0ca7940698002034485384d5200d017e02f98751635017e2b5805e80cf2bfc6be85671b15019679981ff1a85018626b8afe80bf159457d405d80ae13d202dccdb2191015e06b919080ab174cc8a40518082416201cc03904b23ef434b804f88ae4e1a025d38712d1012601380c2808b011486040378056009c01b404780ea0022008c08701e209cc0084045a19214b4811403f8a4a003201ec54500bd00de2a3805e806b152402f402b82be017a013c55300bd00860059262803b1cdc8be4017818e00d200ac0273001004e033804a8017008433e801500c2002c19e8036801749640098017003a0c24005401d80c20072009c01d00265a52010c01d0356004c010833128ca008419880c501ae032c37a86f102ea1e1438a809b05fa393403b402180421b44388981c80434ce4a83401da4b2005602282a30079004e02880230026007405a83090041004e01f802307fe00ac009847b0d361b1400a8ba70c7e5ec41518329015100ae362802326d61a9c01b802326d61a9c015847b0f024a2c06082df109100ae9b586a70e2a5c5c1b49802802b0ffc00a804f005500563628b9107fe00fc0b5868f00264f443c080bb11ee0cbc17782590ef6089c00a8049040e011c16d933c805700fc883932f08f600aa027d6b30025006e08e89208013002400d404980122c9a023c00910f90116004967a807b00242c4403780125b8a010c009189d00760048cd8802f0024663400b987e002601b803d0546002c00e8017151e0024b69815303de078c1808deb004234c2005c037002e002435085e12da6054c3668749008a0024005976503c652bc46f87990cca005c06996d3003a011c039800f0602315c55b4047842e086469a8ab71a7e348a01ec037002e5b4c0a9800b04ce38f2015c6a1049a1b24bd84017806e00f41518017003a00ac05c403d805600746cd4017806e01bc005800903c61994baa88df0f321b8c00e802b007a52fc00783011bc6005c55b403d814a00de00e802b17fe) (ReplayFast.packedGroup 5 0x7c47d8081225e536401095c3040e149403983d7216e50e4a28801906963dfc8048fe5206e010c49d810301ce099c000925b1e1a426200fc01f29b2002200fc01d28720024001801f219619ec2fb9009001e008c01290c709aa02aa012c0090cf6570c29283bf00e60f5ca2890b71efe3f9422284db0099008e00490cb0cf6009400b801d21924d5485b802309ae431c2938cdb0055008e5808aff2bba2c1200fc00900061944bea8763003a50e4a4b8001320e286c4df90cd2ebe168c30c90a300ce432200ec009001e078c00e8127000e008c12e801f0cfa19ec01281f920b239441058053007601647bf88e71f9d00960018b1f16462c7435899072199008e0048011027a081c028401f803e001c01193e9024d008e00490cb004a078c38a87190c8e00448f180be803f002479f8009003e00cc0f18229004604f433e95c330c5008e00181270586007400882f705f660d412582b0803b0024001800b11f644bc008807307ae09747bf8043003240dc073925b0f461ebc0ae941b01323f3a00cc0090006008c005897c802f000c0a5923c802b000c59b401380be016a008c003055500360018b64800b0b64001c00900ea00247bb8003007e003c0028309054629a2002c009000604f400881e3001e0014b6a80fd0d3602dc02586570299001615180038012078c002800f007e2bcc5538003163e033c58084931ff22c942f38309060229d4035802f1685000e00780131022205c4338003002a0422001c00900060014553803f15e600343ac800f2c221aac013802900e21254592836700aa5b22009c009001e000c0028aa712722c5c01f8af3001a1d641848a752c221aac0138029164a004c42f86fb00e1004e39b81e3042e1254355800f056e21e440c80172d92007416b81210246176c2ee81970032004c3f08e6124750056004800d00061d643ab91d30d3a42542f095bf016e54ec0508177274a00e2008c00515c6003c18482a314cd0016007803f000a0c04035801106120ad45344011811a001401f8ad70012001401f800f00220054067830918a6001401f800f008e2bb41808db508ca00b42668e56805b003c1808009000a00fc0238aed019e27fc6da86a1016e0a84097808915fd00560048011000a00fc0678e528023001401f8aef0012001401f804715da11940f1800f001a140c180806b002a00442d840158012001401f804715da003400187570ac2159cb9a8af6802300fc023800515da19845a58894800b0014016808d00222a64551836d0069004600780110212011c589808d15be11940028049001224cc0068503099a0a8459180890aca1b7458e40118012))) (q (q (ReplayFast.packedGroup 4 0x12202ec03d200a257485080612149015e954803d244e50e494d817c808716bc2d4903a803f00dc114988524f5007601f8037001a1ff4000801d042e328c182801e805b00b401bc037004500b6004803f0086433ca8980570059010e0218aff007e01740078305006901762b3801d9a360c1400e4043807e01042b0805d01a2010c14a8e5a808700fc01187151b1e010a02ed0d300ba43441208055076a42c4c8490c3007e0ebc00d83bb078617dc0098f81145e0464358800c80bb194401c400380060192004d6dd0011016e00197e100110166001975e80ab000c4df405380062cd2028c00313b5013e0018a1a809b24ec004404b80061f52024c00309dd011e001830c808b000c0a5404380063322020c003320d00fe8978008807b526c004403b8a4e002201cd131001100de39e8008806b000c711403380062b1a017c003172500b600182b08057000c56a402980062b3a013c003152d00960018b9880471d7c0044021800634f200fc0031a8d00760018e308033000c06640178a3e0022009c0090006006482c80130cf6003c0f181f90161004e86581e30006004c00c9059046a08c47bf990f0001004e004801d00165f5cb6e8527002e004c01540198012000c00c800b027a191c33e82070e2a005c353924902fd00660038009003a) (ReplayFast.packedGroup 3 0x6e00a80a5005d00660488027002300ac014804d01d900262b3803315fe00640759708800700ec000c009002200f40008009009e051a000c009007e000402780588003002401b803f0082000c01b801f007a00fc0008023075e00c401c801b0bee078c7bc801d0089008e00480548003007c01b98f900010076004804f00aa00740048055009e00f401f80c701f603fc0098023192a2db2011c03d007e00b42d1804300a500763dc801c8007002401b801f007e013c02a804101ee01643dc80570006000400ec2f50e2a008a001c3c3007100060048001007a007401f805d0096011c028815100d2085c00d85610006)) (q (ReplayFast.packedGroup 1 0x11440e4001800600040078305001e00d40128021060203b40d18ab68003000400b800900320034005805b14b20f44009846500360054052830516a5) (ReplayFast.packedGroup 0 0x5000e0004048800f004e0adc0f18029002203b410b876d0346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42411 : (runProg 6 (evenMask 217) (s42411,get4 s42411 0) p42411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h78 h84 h88 h90 h91 h100 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,Z7224,(R u1 Z3 1)⟩,⟨Z897,Z4558,Z897,Z897⟩,⟨Z1925,(R Z5203 u90 90),Z1925,Z1925⟩,⟨Z2596,Z5607,Z2596,Z2596⟩⟩,⟨⟨(R u100 Z180 100),Z3739,Z7614,(R u100 Z180 100)⟩,⟨(R u7 Z1146 7),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),Z5298,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u117 Z2748 117),Z5796,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,(R (R (R Z3986 u12 12) u76 76) u90 90),Z387,Z387⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z4873 u12 12) u76 76),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2241,(R Z5395 u90 90),Z2241,Z2241⟩,⟨(R u57 Z2945 57),(R Z6362 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4222,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1743,(R Z5104 u84 84),Z1743,Z1743⟩,⟨Z2431,(R Z5492 u91 91),Z2431,Z2431⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6844 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3591,Z7340,(R u65 Z22 65)⟩,⟨Z942,Z4618,Z942,Z942⟩,⟨Z1962,Z5225,Z1962,Z1962⟩,⟨Z2634,Z5632,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z287 78),Z3780,(R Z7734 u28 28),(R u78 Z287 78)⟩,⟨(R u88 Z1222 88),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u121 Z2119 121),(R (R Z5325 u90 90) u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z5823,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z450,(R (R Z4014 u12 12) u76 76),Z450,Z450⟩,⟨Z1578,(R (R Z4892 u12 12) u76 76),Z1578,Z1578⟩,⟨(R u100 Z2279 100),(R Z5417 u90 90),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6546 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4283 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1789 u36 36),(R Z5126 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2451,Z5519,Z2451,Z2451⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7481,(R u1 Z38 1)⟩,⟨Z1028,Z4724,Z1028,Z1028⟩,⟨(R u7 Z1992 7),Z5246,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2658,Z5735,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),Z3826,(R Z7754 u28 28),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R (R Z4825 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,(R Z5346 u90 90),Z2175,Z2175⟩,⟨(R Z2851 u53 53),Z5846,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4042 u12 12) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1638,(R Z5066 u84 84),Z1638,Z1638⟩,⟨Z2339,(R Z5438 u91 91),Z2339,Z2339⟩,⟨(R u121 Z3055 121),Z6710,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z788 78),(R Z4352 u91 91),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1853 100),(R Z5158 u84 84),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2487,Z5549,Z2487,Z2487⟩,⟨Z3388,(R Z6949 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R Z7530 u28 28),(R u65 Z71 65)⟩,⟨(R u30 Z1084 30),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2030,Z5276,Z2030,Z2030⟩,⟨Z2679,Z5771,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z335 7),Z3863,Z7813,(R u7 Z335 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z4854 u12 12) u76 76),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2217,(R Z5375 u90 90),Z2217,Z2217⟩,⟨Z2876,Z6110,Z2876,Z2876⟩⟩,⟨⟨Z638,(R Z4166 u84 84),Z638,Z638⟩,⟨(R u65 Z1701 65),(R (R Z5085 u84 84) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,(R Z5471 u91 91),Z2401,Z2401⟩,⟨Z3121,(R Z6769 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z847 65),Z4412,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1869 100),(R Z5181 u84 84),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5571,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3446,Z7093,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R Z7252 u28 28),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z4566,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5208 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2607,Z5612,Z2607,Z2607⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,Z7624,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u100 Z2074 100),Z5304,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u117 Z2757 117),Z5802,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z3991 u12 12) u76 76) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z4877 u12 12) u76 76),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2248,(R Z5400 u90 90),Z2248,Z2248⟩,⟨(R u121 Z2949 121),(R Z6410 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4231,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1750 100),(R Z5109 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2435,(R Z5498 u91 91),Z2435,Z2435⟩,⟨Z3317,Z6865,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7401 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4639,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1971,Z5232,Z1971,Z1971⟩,⟨Z2642,Z5638,Z2642,Z2642⟩⟩,⟨⟨(R u78 Z291 78),Z3786,(R Z7739 u28 28),(R u78 Z291 78)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u121 Z2128 121),(R Z5330 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z2815 126),Z5829,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4022 u12 12) u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1583,(R (R Z4897 u12 12) u76 76),Z1583,Z1583⟩,⟨(R Z2291 u76 76),(R Z5423 u91 91),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u57 Z3020 57),(R Z6562 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4304 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1796 100),(R Z5141 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2459,Z5535,Z2459,Z2459⟩,⟨Z3357,Z6892,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z7491 u28 28),(R u1 Z42 1)⟩,⟨(R Z1049 u53 53),(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1997 7),Z5261,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2662,Z5742,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z322 71),Z3830,(R Z7760 u28 28),(R u71 Z322 71)⟩,⟨Z1296,(R (R Z4830 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2185,(R Z5351 u90 90),Z2185,Z2185⟩,⟨(R u117 Z2855 117),Z5855,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z599,(R (R Z4126 u84 84) u90 90),Z599,Z599⟩,⟨Z1659,(R Z5071 u84 84),Z1659,Z1659⟩,⟨(R Z2346 u125 125),(R Z5454 u91 91),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3071,Z6723,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z800 78),Z4371,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u100 Z1857 100),(R Z5164 u84 84),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2501 u128 128),Z5554,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3415,Z6976,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,Z7562,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z1105 88),(R (R Z4774 u12 12) u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2050,Z5283,Z2050,Z2050⟩,⟨(R Z2689 u36 36),Z5777,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),Z3875,Z7827,(R u7 Z341 7)⟩,⟨(R u30 Z1455 30),(R (R Z4859 u12 12) u76 76),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2223,(R Z5380 u90 90),Z2223,Z2223⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z6162,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4184 u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1718,(R (R Z5089 u84 84) u91 91),Z1718,Z1718⟩,⟨Z2411,(R Z5476 u91 91),Z2411,Z2411⟩,⟨(R u126 Z3207 126),(R Z6796 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4431,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5186 u84 84),Z1893,Z1893⟩,⟨(R u121 Z2548 121),Z5576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3471,(R Z7135 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,Z7258,(R u1 Z14 1)⟩,⟨Z917,Z4582,Z917,Z917⟩,⟨Z1951,(R Z5215 u91 91),Z1951,Z1951⟩,⟨Z2612,Z5619,Z2612,Z2612⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,Z7628,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z5312,Z2083,Z2083⟩,⟨(R (R u117 Z2766 117) u125 125),Z5808,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3996 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,(R (R Z4882 u12 12) u76 76),Z1557,Z1557⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5405 u90 90),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z2955 121),Z6430,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4247,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1754 100),(R Z5114 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2440,Z5510,Z2440,Z2440⟩,⟨Z3322,Z6874,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7421,(R u65 Z30 65)⟩,⟨Z974,Z4651,Z974,Z974⟩,⟨Z1975,Z5237,Z1975,Z1975⟩,⟨Z2646,Z5646,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),Z3800,(R Z7744 u28 28),(R u7 Z304 7)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4816 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2151,(R Z5337 u90 90),Z2151,Z2151⟩,⟨Z2830,Z5836,Z2830,Z2830⟩⟩,⟨⟨Z506,(R (R Z4027 u12 12) u76 76),Z506,Z506⟩,⟨Z1595,(R (R Z5057 u84 84) u90 90),Z1595,Z1595⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5428 u91 91),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u57 Z3030 57),Z6622,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z754,(R Z4314 u91 91),Z754,Z754⟩,⟨(R u100 Z1845 100),(R Z5148 u84 84),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5540,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3375,Z6896,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7499,(R u65 Z63 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2013 71),Z5267,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2666,Z5750,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z327 71),Z3837,(R Z7764 u28 28),(R u71 Z327 71)⟩,⟨Z1358,(R (R Z4835 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2189,(R Z5366 u90 90),Z2189,Z2189⟩,⟨Z2860,Z5866,Z2860,Z2860⟩⟩,⟨⟨(R Z623 u14 14),(R Z4136 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u1 Z1674 1),(R (R Z5075 u84 84) u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2382 126),(R Z5458 u91 91),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6741,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4390,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1861 100),(R Z5169 u84 84),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2506 u128 128),Z5559,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3424,(R Z6997 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3725,(R Z7590 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1115 88),(R (R Z4778 u12 12) u76 76),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R Z2056 u36 36),Z5287,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2697,Z5782,Z2697,Z2697⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z3883,Z7844,(R u88 (R u71 Z363 71) 88)⟩,⟨Z1485,(R (R Z4863 u12 12) u76 76),Z1485,Z1485⟩,⟨Z2233,(R Z5384 u90 90),Z2233,Z2233⟩,⟨(R u88 Z2914 88),Z6202,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u78 Z685 78),Z4198,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1733 u36 36),(R (R Z5094 u84 84) u91 91),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2422,(R Z5481 u91 91),Z2422,Z2422⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6808 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z866,Z4459,Z866,Z866⟩,⟨(R u117 Z1900 117),(R Z5194 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2570,Z5585,Z2570,Z2570⟩,⟨Z3498,Z7167,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7288,(R u1 Z18 1)⟩,⟨Z932,Z4595,Z932,Z932⟩,⟨Z1955,(R Z5220 u91 91),Z1955,Z1955⟩,⟨Z2620,Z5626,Z2620,Z2620⟩⟩,⟨⟨(R Z268 u14 14),Z3763,(R Z7647 u28 28),(R Z268 u14 14)⟩,⟨(R u71 Z1175 71),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),(R (R Z5320 u90 90) u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u117 Z2771 117) u125 125),Z5817,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4008 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1569,(R (R Z4887 u12 12) u76 76),Z1569,Z1569⟩,⟨Z2271,(R Z5410 u90 90),Z2271,Z2271⟩,⟨(R u121 Z2962 121),Z6474,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4263 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5120 u84 84),Z1765,Z1765⟩,⟨Z2446,Z5514,Z2446,Z2446⟩,⟨Z3335,Z6882,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7449 u28 28),(R u65 Z34 65)⟩,⟨(R Z994 u28 28),Z4683,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1984 7),Z5241,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2651,Z5709,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z3822,(R Z7750 u28 28),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R (R Z4820 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5342 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2842,Z5841,Z2842,Z2842⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4037 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1604 u91 91),(R Z5062 u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2325,(R Z5434 u91 91),Z2325,Z2325⟩,⟨(R u57 Z3034 57),Z6670,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z782 u14 14),(R Z4331 u91 91),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u100 Z1849 100),(R Z5154 u84 84),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5544,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3382,Z6900,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,(R Z7526 u28 28),(R u65 Z67 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2021 71),Z5271,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2671,Z5765,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z331 71),Z3859,(R Z7768 u28 28),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z4850 u12 12) u76 76),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2204,(R Z5371 u90 90),Z2204,Z2204⟩,⟨(R u117 Z2865 117),Z6030,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4151 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1694 65),(R (R Z5080 u84 84) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5466 u91 91),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3117,Z6751,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z827 1),Z4399,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1865 100),(R Z5176 u84 84),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2516 57),Z5564,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3430,Z7039,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3733,(R Z7594 u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨Z1129,(R (R Z4783 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u100 Z2062 100),Z5292,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u100 Z2704 100),Z5790,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7849,(R u71 Z367 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z4868 u12 12) u76 76),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2237,(R Z5390 u90 90),Z2237,Z2237⟩,⟨(R Z2925 u128 128),(R Z6254 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4209,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1738 u36 36),(R (R Z5099 u84 84) u91 91),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2427,(R Z5486 u91 91),Z2427,Z2427⟩,⟨Z3255,(R Z6839 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z879,Z4523,Z879,Z879⟩,⟨(R u117 Z1911 117),(R Z5199 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2584 u58 58),Z5600,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3505,Z7202,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,Z7225,(R u1 Z4 1)⟩,⟨Z909,Z4562,Z909,Z909⟩,⟨Z1928,(R Z5205 u90 90),Z1928,Z1928⟩,⟨Z2599,Z5608,Z2599,Z2599⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3750,Z7615,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z5300,Z2070,Z2070⟩,⟨(R u117 Z2749 117),Z5797,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z3987 u12 12) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z4874 u12 12) u76 76),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2242,(R Z5396 u90 90),Z2242,Z2242⟩,⟨(R u57 Z2946 57),Z6374,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4223,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1744,(R Z5106 u84 84),Z1744,Z1744⟩,⟨Z2432,(R Z5493 u91 91),Z2432,Z2432⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6845 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3609,(R Z7357 u28 28),(R u65 Z23 65)⟩,⟨Z943,Z4623,Z943,Z943⟩,⟨Z1963,Z5227,Z1963,Z1963⟩,⟨Z2635,Z5633,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z288 78),Z3782,(R Z7736 u28 28),(R u78 Z288 78)⟩,⟨(R u88 Z1223 88),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u121 Z2121 121),(R (R Z5326 u90 90) u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2809 126),Z5825,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z460,(R (R Z4015 u12 12) u76 76),Z460,Z460⟩,⟨Z1579,(R (R Z4893 u12 12) u76 76),Z1579,Z1579⟩,⟨Z2280,(R Z5420 u91 91),Z2280,Z2280⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6550 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4290 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1790 u36 36),(R Z5138 u84 84),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2452,Z5520,Z2452,Z2452⟩,⟨Z3352,Z6888,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7484,(R u1 Z39 1)⟩,⟨Z1044,Z4727,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5258,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2659,Z5738,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),Z3827,(R Z7755 u28 28),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R (R Z4827 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,(R Z5347 u90 90),Z2177,Z2177⟩,⟨(R u117 Z2852 117),Z5851,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4043 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u88 Z1640 88),(R Z5067 u84 84),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R Z2342 u125 125),(R Z5440 u91 91),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 Z3056 121),Z6713,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z794,(R Z4359 u91 91),Z794,Z794⟩,⟨(R u100 Z1854 100),(R Z5159 u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2489,Z5550,Z2489,Z2489⟩,⟨Z3390,Z6957,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z7544,Z87⟩,⟨(R u30 Z1093 30),(R (R Z4770 u12 12) u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2038,Z5277,Z2038,Z2038⟩,⟨Z2681,Z5773,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z336 7),Z3864,Z7823,(R u7 Z336 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4856 u12 12) u76 76),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2220,(R Z5376 u90 90),Z2220,Z2220⟩,⟨Z2878,Z6114,Z2878,Z2878⟩⟩,⟨⟨Z641,(R Z4167 u84 84),Z641,Z641⟩,⟨(R u65 Z1703 65),(R (R Z5086 u84 84) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2402,(R Z5472 u91 91),Z2402,Z2402⟩,⟨(R Z3123 u128 128),Z6779,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4414,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1870 100),(R Z5182 u84 84),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u121 Z2541 121),Z5572,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3449,(R Z7097 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R Z7253 u28 28),(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4567,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5211 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2608,Z5614,Z2608,Z2608⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,Z7625,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u100 Z2075 100),Z5306,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u117 Z2758 117),Z5804,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3993 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R (R Z4878 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2254,(R Z5401 u90 90),Z2254,Z2254⟩,⟨(R u121 Z2951 121),Z6418,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4234,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1751 100),(R Z5110 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2437,(R Z5502 u91 91),Z2437,Z2437⟩,⟨Z3318,Z6866,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7409,(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4640,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1972,Z5233,Z1972,Z1972⟩,⟨Z2643,Z5640,Z2643,Z2643⟩⟩,⟨⟨Z292,Z3787,(R Z7740 u28 28),Z292⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2136,(R Z5332 u90 90),Z2136,Z2136⟩,⟨(R u126 Z2816 126),Z5830,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4023 u12 12) u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1588,(R (R Z4901 u12 12) u76 76),Z1588,Z1588⟩,⟨Z2295,(R Z5424 u91 91),Z2295,Z2295⟩,⟨(R u57 Z3021 57),(R Z6566 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4306 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1797 100),(R Z5142 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2461,Z5536,Z2461,Z2461⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,Z7494,(R u1 Z44 1)⟩,⟨Z1051,(R (R (R Z4755 u12 12) u76 76) u84 84),Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z5262,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2663,Z5744,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z324 71),Z3831,(R Z7761 u28 28),(R u71 Z324 71)⟩,⟨(R u30 Z1305 30),(R (R Z4831 u12 12) u76 76),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2186,(R Z5363 u90 90),Z2186,Z2186⟩,⟨Z2856,Z5856,Z2856,Z2856⟩⟩,⟨⟨Z615,(R (R Z4127 u84 84) u90 90),Z615,Z615⟩,⟨(R u1 Z1663 1),(R Z5072 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2347 u125 125),(R Z5455 u91 91),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6729,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z804,Z4378,Z804,Z804⟩,⟨(R u100 Z1858 100),(R Z5165 u84 84),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2503 u128 128),Z5556,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3417,(R Z6993 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 Z1106 88),(R (R Z4775 u12 12) u76 76),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2052 u36 36),Z5284,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2693,Z5778,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z343 7),Z3880,Z7828,(R u7 Z343 7)⟩,⟨Z1461,(R (R Z4860 u12 12) u76 76),Z1461,Z1461⟩,⟨Z2224,(R Z5381 u90 90),Z2224,Z2224⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z6178,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4190 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1720,(R (R Z5091 u84 84) u91 91),Z1720,Z1720⟩,⟨Z2413,(R Z5478 u91 91),Z2413,Z2413⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6799,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z856 65),Z4439,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u53 53),(R Z5190 u84 84),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5578,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,Z7155,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z7283,(R u1 Z15 1)⟩,⟨Z919,Z4584,Z919,Z919⟩,⟨Z1952,(R Z5216 u91 91),Z1952,Z1952⟩,⟨Z2613,Z5622,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,Z7630,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4798 u12 12) u76 76) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R (R Z5313 u90 90) u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u117 Z2767 117) u125 125),Z5810,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3998 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1560,(R (R Z4883 u12 12) u76 76),Z1560,Z1560⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5406 u90 90),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u121 Z2956 121),Z6438,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4255 u90 90) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,(R Z5116 u84 84),Z1755,Z1755⟩,⟨Z2441,Z5511,Z2441,Z2441⟩,⟨Z3323,Z6876,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7445 u28 28),(R u65 Z31 65)⟩,⟨Z980,Z4663,Z980,Z980⟩,⟨Z1976,Z5238,Z1976,Z1976⟩,⟨Z2647,Z5650,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z305 7),Z3818,(R Z7746 u28 28),(R u7 Z305 7)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z4817 u12 12) u76 76),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5338 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2831,Z5837,Z2831,Z2831⟩⟩,⟨⟨Z509,(R (R Z4028 u12 12) u76 76),Z509,Z509⟩,⟨(R Z1600 u91 91),(R (R Z5058 u84 84) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5429 u91 91),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u57 Z3031 57),Z6626,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z758,(R Z4315 u91 91),Z758,Z758⟩,⟨(R u100 Z1846 100),(R Z5150 u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5541,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3376,Z6897,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R Z7522 u28 28),(R u65 Z64 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2016 71),Z5268,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2667,Z5755,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z328 71),Z3840,(R Z7765 u28 28),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R (R Z4836 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,(R Z5367 u90 90),Z2194,Z2194⟩,⟨(R u117 Z2862 117),Z5872,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z625,(R Z4140 u84 84),Z625,Z625⟩,⟨(R u1 Z1675 1),(R (R Z5077 u84 84) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5462 u91 91),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3105,Z6743,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z817 1),Z4391,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1862 100),(R Z5170 u84 84),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2507,Z5560,Z2507,Z2507⟩,⟨Z3425,(R Z6998 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3727,(R Z7591 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z1118 88),(R (R Z4779 u12 12) u76 76),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u100 Z2057 100),Z5289,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u100 Z2698 100),Z5786,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z364 71),Z3884,Z7846,(R u71 Z364 71)⟩,⟨Z1487,(R (R Z4865 u12 12) u76 76),Z1487,Z1487⟩,⟨Z2234,(R Z5385 u90 90),Z2234,Z2234⟩,⟨(R u88 Z2917 88),Z6206,(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨(R u78 Z687 78),Z4199,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1734 u36 36),(R (R Z5095 u84 84) u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2423,(R Z5482 u91 91),Z2423,Z2423⟩,⟨(R (R Z3233 u61 61) u64 64),Z6811,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z873,Z4460,Z873,Z873⟩,⟨(R u117 Z1903 117),(R Z5195 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2576,Z5586,Z2576,Z2576⟩,⟨Z3500,(R Z7192 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7295,(R u65 Z19 65)⟩,⟨Z935,Z4598,Z935,Z935⟩,⟨Z1957,(R Z5221 u91 91),Z1957,Z1957⟩,⟨Z2623,Z5627,Z2623,Z2623⟩⟩,⟨⟨(R Z269 u14 14),Z3775,(R Z7648 u28 28),(R Z269 u14 14)⟩,⟨(R u88 Z1210 88),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u121 Z2112 121),(R (R Z5321 u90 90) u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z5818,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4010 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1571,(R (R Z4888 u12 12) u76 76),Z1571,Z1571⟩,⟨(R u100 Z2273 100),(R Z5411 u90 90),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z2963 121),(R Z6534 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4271 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1779,(R Z5121 u84 84),Z1779,Z1779⟩,⟨Z2448,Z5515,Z2448,Z2448⟩,⟨Z3337,Z6884,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7450 u28 28),Z35⟩,⟨(R (R Z996 u24 24) u28 28),Z4688,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u7 Z1986 7),Z5242,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2652,Z5716,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z3823,(R Z7751 u28 28),(R u7 Z315 7)⟩,⟨(R u57 Z1244 57),(R (R Z4821 u12 12) u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2164,(R Z5343 u90 90),Z2164,Z2164⟩,⟨(R Z2846 u53 53),Z5842,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4038 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1605 u91 91),(R Z5063 u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2332,(R Z5435 u91 91),Z2332,Z2332⟩,⟨(R u121 Z3045 121),Z6682,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4335 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1850 100),(R Z5155 u84 84),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2481,Z5545,Z2481,Z2481⟩,⟨Z3384,Z6920,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R Z7527 u28 28),(R u65 Z68 65)⟩,⟨Z1070,(R (R (R Z4766 u12 12) u76 76) u84 84),Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z5272,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2673,Z5766,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z332 71),Z3860,Z7789,(R u71 Z332 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z4851 u12 12) u76 76),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2207,(R Z5372 u90 90),Z2207,Z2207⟩,⟨(R u117 Z2866 117),Z6038,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4152 u84 84),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1695 65),(R (R Z5081 u84 84) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),(R Z5467 u91 91),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R Z3118 u128 128),Z6760,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4402,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1866 100),(R Z5177 u84 84),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2521 57),Z5566,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3441,Z7050,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3735,(R Z7595 u28 28),(R Z164 u36 36)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z4784 u12 12) u76 76) u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,Z5293,Z2064,Z2064⟩,⟨(R u100 Z2706 100),Z5791,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z3982 u12 12) u76 76),Z7851,(R u88 (R u71 Z368 71) 88)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z4869 u12 12) u76 76),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2238,(R Z5391 u90 90),Z2238,Z2238⟩,⟨(R u57 Z2939 57),Z6270,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4211,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u100 Z1739 100),(R (R Z5100 u84 84) u91 91),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2428,(R Z5488 u91 91),Z2428,Z2428⟩,⟨Z3256,(R Z6841 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z882,Z4527,Z882,Z882⟩,⟨(R u117 Z1914 117),(R Z5200 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5601,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3506,(R Z7205 u28 28),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R Z7248 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4563,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,(R Z5206 u90 90),Z1931,Z1931⟩,⟨Z2602,Z5609,Z2602,Z2602⟩⟩,⟨⟨Z194,Z3752,Z7616,Z194⟩,⟨(R u7 Z1149 7),(R (R (R Z4790 u12 12) u76 76) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5301,Z2071,Z2071⟩,⟨(R u117 Z2751 117),Z5799,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z4875 u12 12) u76 76),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2243,(R Z5397 u90 90),Z2243,Z2243⟩,⟨(R u57 Z2947 57),Z6386,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4227,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1746,(R Z5107 u84 84),Z1746,Z1746⟩,⟨Z2433,(R Z5496 u91 91),Z2433,Z2433⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6846 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3610,(R Z7360 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4627,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1966,Z5228,Z1966,Z1966⟩,⟨Z2637,Z5635,Z2637,Z2637⟩⟩,⟨⟨Z289,Z3783,(R Z7737 u28 28),Z289⟩,⟨(R u88 Z1224 88),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u121 Z2125 121),(R Z5327 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2812 126),Z5826,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4018 u12 12) u76 76),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1581,(R (R Z4895 u12 12) u76 76),Z1581,Z1581⟩,⟨(R u100 Z2282 100),(R Z5421 u91 91),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3018,(R Z6554 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z742 71),(R Z4291 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R Z5139 u84 84),Z1791,Z1791⟩,⟨Z2453,Z5532,Z2453,Z2453⟩,⟨Z3353,Z6889,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7486,(R u1 Z40 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1995 7),Z5259,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2660,Z5740,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z320 71),Z3828,(R Z7757 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4828 u12 12) u76 76),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2180,(R Z5349 u90 90),Z2180,Z2180⟩,⟨(R u117 Z2853 117),Z5852,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4044 u12 12) u76 76),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u88 Z1649 88),(R Z5068 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2344 u125 125),(R Z5441 u91 91),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u121 Z3058 121),Z6717,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z798 78),(R Z4366 u91 91),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u100 Z1855 100),(R Z5160 u84 84),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2495,Z5552,Z2495,Z2495⟩,⟨Z3412,(R Z6961 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,Z7559,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R Z4771 u12 12) u76 76),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z2044,Z5278,Z2044,Z2044⟩,⟨Z2684,Z5774,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z338 7),Z3866,Z7825,(R u7 Z338 7)⟩,⟨Z1447,(R (R Z4857 u12 12) u76 76),Z1447,Z1447⟩,⟨Z2221,(R Z5377 u90 90),Z2221,Z2221⟩,⟨Z2884,(R Z6130 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z644,(R Z4170 u84 84),Z644,Z644⟩,⟨(R u65 Z1704 65),(R (R Z5087 u84 84) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2404,(R Z5474 u91 91),Z2404,Z2404⟩,⟨(R u126 Z3204 126),Z6780,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4415,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5184 u84 84),Z1871,Z1871⟩,⟨(R u121 Z2542 121),Z5574,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3469,(R Z7132 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R Z7254 u28 28),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),Z4568,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5212 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2610,Z5616,Z2610,Z2610⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,Z7626,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2076,Z5310,Z2076,Z2076⟩,⟨(R u117 Z2761 117),Z5805,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3994 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R (R Z4880 u12 12) u76 76),Z1554,Z1554⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5402 u90 90),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z2952 121),Z6422,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4243,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1752 100),(R Z5112 u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2438,(R Z5506 u91 91),Z2438,Z2438⟩,⟨Z3319,Z6867,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7413 u28 28),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),Z4644,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1973,Z5234,Z1973,Z1973⟩,⟨Z2644,Z5642,Z2644,Z2644⟩⟩,⟨⟨(R u78 Z293 78),Z3789,(R Z7742 u28 28),(R u78 Z293 78)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4813 u12 12) u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2140,(R Z5333 u90 90),Z2140,Z2140⟩,⟨(R u126 Z2818 126),Z5831,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4025 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1589,(R (R Z4902 u12 12) u76 76),Z1589,Z1589⟩,⟨Z2310,(R Z5425 u91 91),Z2310,Z2310⟩,⟨(R u57 Z3022 57),Z6594,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4307 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1799 100),(R Z5146 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2463,Z5537,Z2463,Z2463⟩,⟨Z3372,Z6894,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z7496,(R u1 Z45 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),Z5263,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2664,Z5745,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z325 71),Z3833,(R Z7762 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4832 u12 12) u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2187,(R Z5364 u90 90),Z2187,Z2187⟩,⟨Z2858,Z5860,Z2858,Z2858⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4128 u84 84) u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1666 1),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2377 126),(R Z5456 u91 91),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6731,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z809 u76 76),Z4379,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1859 100),(R Z5166 u84 84),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2504 u128 128),Z5557,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3420,(R Z6995 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,(R Z7588 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R Z4776 u12 12) u76 76),Z1108,Z1108⟩,⟨(R Z2053 u36 36),Z5285,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2694,Z5780,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z361 71),Z3881,Z7830,(R u71 Z361 71)⟩,⟨(R Z1473 u61 61),(R (R Z4861 u12 12) u76 76),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2226,(R Z5382 u90 90),Z2226,Z2226⟩,⟨(R u88 Z2908 88),Z6182,(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4191 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1729,(R (R Z5092 u84 84) u91 91),Z1729,Z1729⟩,⟨Z2417,(R Z5479 u91 91),Z2417,Z2417⟩,⟨Z3211,Z6801,Z3211,Z3211⟩⟩,⟨⟨Z859,Z4443,Z859,Z859⟩,⟨(R Z1897 u53 53),(R Z5191 u84 84),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5580,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,Z7158,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,Z7285,(R u1 Z16 1)⟩,⟨Z924,Z4590,Z924,Z924⟩,⟨Z1953,(R Z5217 u91 91),Z1953,Z1953⟩,⟨Z2614,Z5624,Z2614,Z2614⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3761,Z7631,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R (R Z5317 u90 90) u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u117 Z2769 117) u125 125),Z5815,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4006 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,(R (R Z4884 u12 12) u76 76),Z1564,Z1564⟩,⟨Z2269,(R Z5407 u90 90),Z2269,Z2269⟩,⟨(R u121 Z2957 121),Z6442,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4259 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5117 u84 84),Z1758,Z1758⟩,⟨Z2443,Z5512,Z2443,Z2443⟩,⟨Z3326,Z6878,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7446 u28 28),(R u65 Z32 65)⟩,⟨Z986,Z4667,Z986,Z986⟩,⟨Z1977,Z5239,Z1977,Z1977⟩,⟨Z2648,Z5651,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z306 7),Z3820,(R Z7747 u28 28),(R u7 Z306 7)⟩,⟨Z1235,(R (R Z4818 u12 12) u76 76),Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5339 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2832,Z5838,Z2832,Z2832⟩⟩,⟨⟨Z512,(R (R Z4030 u12 12) u76 76),Z512,Z512⟩,⟨(R Z1601 u91 91),(R Z5059 u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5430 u91 91),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3032 57),Z6646,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z4319 u91 91),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u100 Z1847 100),(R Z5151 u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5542,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3378,Z6898,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R Z7523 u28 28),(R u65 Z65 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2018 71),Z5269,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2668,Z5759,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),Z3854,(R Z7766 u28 28),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R (R Z4837 u12 12) u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,(R Z5368 u90 90),Z2196,Z2196⟩,⟨(R u117 Z2863 117),(R Z5990 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4147 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1689 65),(R (R Z5078 u84 84) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2386 126),(R Z5463 u91 91),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3106,Z6745,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z823 1),Z4395,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1863 100),(R Z5172 u84 84),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2509 57),Z5561,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3427,(R Z6999 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3729,(R Z7592 u28 28),Z141⟩,⟨Z1121,(R (R Z4781 u12 12) u76 76),Z1121,Z1121⟩,⟨Z2058,Z5290,Z2058,Z2058⟩,⟨(R u100 Z2700 100),Z5787,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z365 71),Z3885,Z7847,(R u71 Z365 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z4866 u12 12) u76 76),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2235,(R Z5388 u90 90),Z2235,Z2235⟩,⟨(R u88 Z2920 88),Z6214,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨(R u78 Z689 78),Z4200,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1735 u36 36),(R (R Z5096 u84 84) u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2425,(R Z5483 u91 91),Z2425,Z2425⟩,⟨(R (R Z3234 u61 61) u64 64),Z6813,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z875,Z4463,Z875,Z875⟩,⟨(R u117 Z1905 117),(R Z5197 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5598,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3501,Z7195,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7322 u28 28),(R u65 Z20 65)⟩,⟨Z938,Z4599,Z938,Z938⟩,⟨Z1959,Z5222,Z1959,Z1959⟩,⟨Z2630,Z5629,Z2630,Z2630⟩⟩,⟨⟨Z270,Z3776,(R Z7649 u28 28),Z270⟩,⟨(R u88 Z1212 88),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u121 Z2115 121),(R (R Z5322 u90 90) u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z5820,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z436,(R (R Z4011 u12 12) u76 76),Z436,Z436⟩,⟨Z1572,(R (R Z4889 u12 12) u76 76),Z1572,Z1572⟩,⟨Z2274,(R Z5415 u90 90),Z2274,Z2274⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6538 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4272 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1787 u36 36),(R Z5122 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2449,Z5516,Z2449,Z2449⟩,⟨Z3339,Z6885,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7451 u28 28),(R u1 Z36 1)⟩,⟨Z1023,Z4691,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5244,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2656,Z5730,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),Z3824,(R Z7752 u28 28),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R (R Z4823 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,(R Z5344 u90 90),Z2166,Z2166⟩,⟨(R Z2848 u53 53),Z5844,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z519,(R (R Z4039 u12 12) u76 76),Z519,Z519⟩,⟨Z1606,(R Z5064 u84 84),Z1606,Z1606⟩,⟨Z2334,(R Z5436 u91 91),Z2334,Z2334⟩,⟨(R u121 Z3046 121),Z6702,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z784 u12 12) u14 14),(R Z4347 u91 91),(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨(R u100 Z1851 100),(R Z5156 u84 84),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2482,Z5546,Z2482,Z2482⟩,⟨Z3385,(R Z6936 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R Z7528 u28 28),(R u65 Z69 65)⟩,⟨Z1076,(R (R (R Z4767 u12 12) u76 76) u84 84),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5274,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2675,Z5768,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z333 71),Z3861,Z7792,(R u71 Z333 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z4852 u12 12) u76 76),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2210,(R Z5373 u90 90),Z2210,Z2210⟩,⟨Z2868,(R Z6062 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z632 78),(R Z4154 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1698 65),(R (R Z5082 u84 84) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5468 u91 91),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨(R Z3119 u128 128),Z6761,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4410,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1867 100),(R Z5178 u84 84),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2522 57),Z5567,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3443,Z7088,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3737,(R Z7596 u28 28),(R (R Z165 u12 12) u36 36)⟩,⟨(R u7 Z1143 7),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),Z5296,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u100 Z2709 100),Z5793,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z3983 u12 12) u76 76),Z7852,(R u71 Z369 71)⟩,⟨(R Z1499 u125 125),(R (R Z4870 u12 12) u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2239,(R Z5392 u90 90),Z2239,Z2239⟩,⟨(R u57 Z2940 57),(R Z6310 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4213,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u100 Z1740 100),(R (R Z5101 u84 84) u91 91),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2429,(R Z5489 u91 91),Z2429,Z2429⟩,⟨Z3257,(R Z6842 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z884,Z4554,Z884,Z884⟩,⟨Z1919,(R Z5201 u90 90),Z1919,Z1919⟩,⟨(R (R Z2586 u54 54) u58 58),Z5602,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3509,(R Z7217 u28 28),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R Z7250 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4564,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,(R Z5207 u90 90),Z1937,Z1937⟩,⟨Z2605,Z5610,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3753,Z7623,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u100 Z2073 100),Z5302,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u117 Z2755 117),Z5800,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3990 u12 12) u76 76) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z4876 u12 12) u76 76),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2245,(R Z5398 u90 90),Z2245,Z2245⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6394,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z705,Z4230,Z705,Z705⟩,⟨(R u100 Z1749 100),(R Z5108 u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2434,(R Z5497 u91 91),Z2434,Z2434⟩,⟨(R Z3263 u125 125),Z6864,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3611,Z7398,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z4628,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,Z5229,Z1969,Z1969⟩,⟨Z2640,Z5637,Z2640,Z2640⟩⟩,⟨⟨(R u78 Z290 78),Z3784,(R Z7738 u28 28),(R u78 Z290 78)⟩,⟨(R u88 Z1228 88),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u121 Z2126 121),(R Z5329 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2813 126),Z5827,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4019 u12 12) u76 76),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1582,(R (R Z4896 u12 12) u76 76),Z1582,Z1582⟩,⟨(R u100 Z2285 100),(R Z5422 u91 91),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u57 Z3019 57),(R Z6558 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4303 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1792 100),(R Z5140 u84 84),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2454,Z5534,Z2454,Z2454⟩,⟨Z3355,(R Z6891 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7488,(R u1 Z41 1)⟩,⟨(R Z1047 u53 53),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1996 7),Z5260,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2661,Z5741,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),Z3829,(R Z7759 u28 28),(R u71 Z321 71)⟩,⟨(R u30 Z1294 30),(R (R Z4829 u12 12) u76 76),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2183,(R Z5350 u90 90),Z2183,Z2183⟩,⟨(R u117 Z2854 117),Z5854,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4046 u12 12) u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5070 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2345 u125 125),(R Z5442 u91 91),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3069 u91 91),Z6718,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4367 u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1856 100),(R Z5163 u84 84),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2498,Z5553,Z2498,Z2498⟩,⟨Z3413,Z6969,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,Z7561,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 Z1103 88),(R (R Z4773 u12 12) u76 76),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2046,Z5280,Z2046,Z2046⟩,⟨(R Z2687 u36 36),Z5776,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z339 7),Z3868,Z7826,(R u7 Z339 7)⟩,⟨(R u30 Z1450 30),(R (R Z4858 u12 12) u76 76),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2222,(R Z5379 u90 90),Z2222,Z2222⟩,⟨(R (R Z2899 u54 54) u64 64),Z6150,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z651,(R Z4172 u84 84),Z651,Z651⟩,⟨Z1712,(R (R Z5088 u84 84) u91 91),Z1712,Z1712⟩,⟨Z2407,(R Z5475 u91 91),Z2407,Z2407⟩,⟨(R u126 Z3205 126),Z6791,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4427,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,(R Z5185 u84 84),Z1873,Z1873⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5575,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,(R Z7134 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3530,(R Z7255 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4580,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5213 u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2611,Z5618,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3758,Z7627,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4796 u12 12) u76 76) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2080,Z5311,Z2080,Z2080⟩,⟨(R u117 Z2764 117),Z5806,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3995 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1555,(R (R Z4881 u12 12) u76 76),Z1555,Z1555⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5403 u90 90),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 Z2953 121),Z6426,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4246,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1753 100),(R Z5113 u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2439,(R Z5508 u91 91),Z2439,Z2439⟩,⟨Z3321,Z6870,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7418,(R u65 Z29 65)⟩,⟨Z973,Z4646,Z973,Z973⟩,⟨Z1974,Z5236,Z1974,Z1974⟩,⟨Z2645,Z5644,Z2645,Z2645⟩⟩,⟨⟨Z296,Z3799,(R Z7743 u28 28),Z296⟩,⟨(R u88 Z1232 88),(R (R Z4815 u12 12) u76 76),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2145,(R Z5334 u90 90),Z2145,Z2145⟩,⟨Z2825,Z5835,Z2825,Z2825⟩⟩,⟨⟨Z493,(R (R Z4026 u12 12) u76 76),Z493,Z493⟩,⟨Z1594,(R (R Z4903 u12 12) u76 76),Z1594,Z1594⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5426 u91 91),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u57 Z3029 57),Z6602,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4311 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1817,(R Z5147 u84 84),Z1817,Z1817⟩,⟨Z2472,Z5539,Z2472,Z2472⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7497,(R u65 Z62 65)⟩,⟨Z1054,(R (R (R Z4758 u12 12) u76 76) u84 84),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z5266,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2665,Z5746,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),Z3835,(R Z7763 u28 28),(R u71 Z326 71)⟩,⟨Z1355,(R (R Z4833 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2188,(R Z5365 u90 90),Z2188,Z2188⟩,⟨Z2859,Z5861,Z2859,Z2859⟩⟩,⟨⟨(R Z621 u14 14),(R Z4135 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1672 1),(R (R Z5074 u84 84) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2380 126),(R Z5457 u91 91),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6740,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z811,Z4383,Z811,Z811⟩,⟨(R u100 Z1860 100),(R Z5167 u84 84),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2505 u128 128),Z5558,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3422,(R Z6996 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R Z7589 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 Z1114 88),(R (R Z4777 u12 12) u76 76),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2055 u36 36),Z5286,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u100 Z2695 100),Z5781,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z362 71),Z3882,Z7831,(R u71 Z362 71)⟩,⟨Z1484,(R (R Z4862 u12 12) u76 76),Z1484,Z1484⟩,⟨Z2232,(R Z5383 u90 90),Z2232,Z2232⟩,⟨(R u88 Z2911 88),(R Z6194 u28 28),(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4192 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1732,(R (R Z5093 u84 84) u91 91),Z1732,Z1732⟩,⟨Z2420,(R Z5480 u91 91),Z2420,Z2420⟩,⟨Z3231,Z6802,Z3231,Z3231⟩⟩,⟨⟨Z864,Z4447,Z864,Z864⟩,⟨Z1899,(R (R Z5193 u90 90) u91 91),Z1899,Z1899⟩,⟨Z2560,Z5584,Z2560,Z2560⟩,⟨Z3489,Z7165,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,Z7287,(R u1 Z17 1)⟩,⟨Z926,Z4594,Z926,Z926⟩,⟨Z1954,(R Z5219 u91 91),Z1954,Z1954⟩,⟨Z2619,Z5625,Z2619,Z2619⟩⟩,⟨⟨Z247,Z3762,Z7632,Z247⟩,⟨(R u71 Z1174 71),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R (R Z5318 u90 90) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u117 Z2770 117) u125 125),Z5816,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4007 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,(R (R Z4886 u12 12) u76 76),Z1566,Z1566⟩,⟨(R u100 Z2270 100),(R Z5409 u90 90),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2961 121),(R Z6454 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4260 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5119 u84 84),Z1763,Z1763⟩,⟨Z2444,Z5513,Z2444,Z2444⟩,⟨Z3328,Z6879,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R Z7448 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z992 u24 24) u28 28),Z4670,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u7 Z1981 7),Z5240,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2649,Z5652,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),Z3821,(R Z7749 u28 28),(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),(R (R Z4819 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5341 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2834,Z5840,Z2834,Z2834⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4031 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1602 u91 91),(R Z5060 u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2323,(R Z5432 u91 91),Z2323,Z2323⟩,⟨(R u57 Z3033 57),Z6666,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z4327 u91 91),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u100 Z1848 100),(R Z5152 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2479 u64 64),Z5543,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3380,Z6899,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R Z7524 u28 28),(R u65 Z66 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2019 71),Z5270,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2670,Z5760,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z330 71),Z3858,(R Z7767 u28 28),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R (R Z4849 u12 12) u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,(R Z5370 u90 90),Z2198,Z2198⟩,⟨(R u117 Z2864 117),Z6022,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4150 u84 84),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1692 65),(R (R Z5079 u84 84) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2388 126),(R Z5464 u91 91),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3107,Z6750,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z825 1),Z4398,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1864 100),(R Z5173 u84 84),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2515 57),Z5563,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3428,Z7029,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3732,(R Z7593 u28 28),(R Z162 u12 12)⟩,⟨(R Z1127 u94 94),(R (R Z4782 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2061 100),Z5291,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2703,Z5789,Z2703,Z2703⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7848,(R u88 (R u71 Z366 71) 88)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z4867 u12 12) u76 76),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2236,(R Z5389 u90 90),Z2236,Z2236⟩,⟨(R u88 Z2923 88),Z6230,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R u78 Z691 78),Z4203,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1736 u36 36),(R (R Z5097 u84 84) u91 91),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2426,(R Z5485 u91 91),Z2426,Z2426⟩,⟨Z3254,Z6814,Z3254,Z3254⟩⟩,⟨⟨Z877,Z4467,Z877,Z877⟩,⟨(R u117 Z1909 117),(R Z5198 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5599,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3503,Z7198,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7338,(R u65 Z21 65)⟩,⟨Z940,Z4602,Z940,Z940⟩,⟨Z1960,Z5224,Z1960,Z1960⟩,⟨Z2632,Z5630,Z2632,Z2632⟩⟩,⟨⟨Z286,Z3778,(R Z7650 u28 28),Z286⟩,⟨(R u88 Z1217 88),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u121 Z2117 121),(R (R Z5324 u90 90) u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z5821,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z440,(R (R Z4012 u12 12) u76 76),Z440,Z440⟩,⟨Z1574,(R (R Z4891 u12 12) u76 76),Z1574,Z1574⟩,⟨(R u100 Z2276 100),(R Z5416 u90 90),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6542 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4275 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1788 u36 36),(R Z5124 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2450,Z5518,Z2450,Z2450⟩,⟨Z3341,Z6886,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7470,(R u1 Z37 1)⟩,⟨Z1025,Z4704,Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z5245,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2657,Z5733,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),Z3825,(R Z7753 u28 28),(R u7 Z317 7)⟩,⟨(R u57 Z1250 57),(R (R Z4824 u12 12) u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2171,(R Z5345 u90 90),Z2171,Z2171⟩,⟨Z2850,Z5845,Z2850,Z2850⟩⟩,⟨⟨Z532,(R (R Z4040 u12 12) u76 76),Z532,Z532⟩,⟨(R u88 Z1637 88),(R Z5065 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2336,(R Z5437 u91 91),Z2336,Z2336⟩,⟨(R u121 Z3047 121),Z6706,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z787 78),(R Z4350 u91 91),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u100 Z1852 100),(R Z5157 u84 84),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2485,Z5548,Z2485,Z2485⟩,⟨Z3386,Z6946,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R Z7529 u28 28),(R u65 Z70 65)⟩,⟨Z1082,(R (R (R Z4768 u12 12) u76 76) u90 90),Z1082,Z1082⟩,⟨Z2024,Z5275,Z2024,Z2024⟩,⟨Z2677,Z5769,Z2677,Z2677⟩⟩,⟨⟨Z334,Z3862,Z7808,Z334⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z4853 u12 12) u76 76),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2212,(R Z5374 u90 90),Z2212,Z2212⟩,⟨Z2869,Z6094,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z635 78),(R Z4163 u84 84),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1700 65),(R (R Z5083 u84 84) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5470 u91 91),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨(R Z3120 u128 128),Z6762,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4411,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1868 100),(R Z5180 u84 84),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2535 121),Z5569,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3445,Z7091,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3738,Z7613,(R (R Z166 u12 12) u36 36)⟩,⟨(R u7 Z1145 7),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2068 100),Z5297,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2714 u84 84),Z5794,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z4871 u12 12) u76 76),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2240,(R Z5394 u90 90),Z2240,Z2240⟩,⟨(R u57 Z2941 57),Z6342,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4215,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u100 Z1741 100),(R Z5102 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2430,(R Z5491 u91 91),Z2430,Z2430⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6843 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z887,Z4556,Z887,Z887⟩,⟨Z1924,(R Z5202 u90 90),Z1924,Z1924⟩,⟨Z2590,Z5603,Z2590,Z2590⟩,⟨Z3512,Z7223,Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42411 ok42411)
